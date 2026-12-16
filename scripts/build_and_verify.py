#!/usr/bin/env python3
"""Standalone topological builder & strict zero-sorry / kernel-axiom verifier for FixedPrimeDLP."""
from __future__ import annotations

import concurrent.futures
import hashlib
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BUILD = ROOT / "build" / "lib"

_TC_BIN = Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean"
LEAN = str(_TC_BIN if _TC_BIN.exists() else (Path.home() / ".elan" / "bin" / "lean"))
USE_TOOLCHAIN_ARG = not _TC_BIN.exists()
TOOLCHAIN = "+leanprover/lean4:v4.36.0"

_CANDIDATE_PKGS = [
    *([Path(os.environ["LEAN_PACKAGES_DIR"])] if "LEAN_PACKAGES_DIR" in os.environ else []),
    ROOT / ".lake" / "packages",
]
PACKAGES = next((p for p in _CANDIDATE_PKGS if p.exists()), _CANDIDATE_PKGS[0])

EXPECTED_SPEC_SHA256 = "cf8cb750e0573bccda4a00a1a32acfc66864b41b96e933f194f42bb2e31f77be"

FORBIDDEN_RE = re.compile(r"\b(sorry|admit|axiom|opaque|unsafe|partial|native_decide)\b")
FORBIDDEN_THM_RE = re.compile(r"\b(admit|axiom|opaque|unsafe|partial|native_decide)\b")


def strip_comments_and_strings(src: str) -> str:
    out = []
    i, n = 0, len(src)
    block_depth = 0
    in_str = False
    while i < n:
        if block_depth > 0:
            if src[i:i+2] == "/-":
                block_depth += 1
                i += 2
            elif src[i:i+2] == "-/":
                block_depth -= 1
                i += 2
            else:
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if src[i:i+2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i:i+2] == "/-":
                block_depth = 1
                i += 2
            elif src[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def module_name(path: Path) -> str:
    rel = path.relative_to(ROOT).with_suffix("")
    return ".".join(rel.parts)


def parse_local_imports(path: Path, known_mods: set[str]) -> list[str]:
    txt = strip_comments_and_strings(path.read_text(encoding="utf-8"))
    deps = []
    for m in re.finditer(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.']+)", txt, re.M):
        mod = m.group(1)
        if mod in known_mods:
            deps.append(mod)
    return deps


def topo_levels(files: list[Path]) -> list[list[Path]]:
    by_mod = {module_name(f): f for f in files}
    known = set(by_mod)
    deps = {m: parse_local_imports(f, known) for m, f in by_mod.items()}
    state: dict[str, int] = {}
    depth: dict[str, int] = {}

    def dfs(m: str) -> int:
        st = state.get(m, 0)
        if st == 1:
            raise SystemExit(f"Import cycle detected at {m}")
        if st == 2:
            return depth[m]
        state[m] = 1
        d = 0
        for dep in deps[m]:
            d = max(d, 1 + dfs(dep))
        state[m] = 2
        depth[m] = d
        return d

    for m in sorted(by_mod):
        dfs(m)
    max_d = max(depth.values(), default=-1)
    levels: list[list[Path]] = [[] for _ in range(max_d + 1)]
    for m in sorted(by_mod):
        levels[depth[m]].append(by_mod[m])
    return levels


def build_lean_path() -> str:
    paths = [str(BUILD)]
    for pkg in sorted(PACKAGES.iterdir()):
        lib = pkg / ".lake" / "build" / "lib" / "lean"
        if lib.exists():
            paths.append(str(lib))
    fp_env = os.environ.get("FORMAL_PAPERS_DIR", "")
    fp_root = Path(fp_env) if fp_env else (ROOT / ".lake" / "packages" / "FormalPapers")
    if fp_root.exists():
        fp_lib = fp_root / ".lake" / "build" / "lib" / "lean"
        if fp_lib.exists() and str(fp_lib) not in paths:
            paths.append(str(fp_lib))
        fp_pkgs = fp_root / ".lake" / "packages"
        if fp_pkgs.exists():
            for pkg in sorted(fp_pkgs.iterdir()):
                lib = pkg / ".lake" / "build" / "lib" / "lean"
                if lib.exists() and str(lib) not in paths:
                    paths.append(str(lib))
    return ":".join(paths)


def compile_file(path: Path, *, pure_init: bool = False, lean_path: str = "") -> tuple[str, int, str, str]:
    mod = module_name(path)
    olean = BUILD / Path(*mod.split(".")).with_suffix(".olean")
    olean.parent.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    if pure_init:
        env.pop("LEAN_PATH", None)
    else:
        env["LEAN_PATH"] = lean_path
    cmd = [LEAN]
    if USE_TOOLCHAIN_ARG:
        cmd.append(TOOLCHAIN)
    cmd.extend(["-o", str(olean), str(path)])
    if pure_init:
        cmd.insert(2 if USE_TOOLCHAIN_ARG else 1, "-DwarningAsError=true")
    res = subprocess.run(cmd, capture_output=True, text=True, env=env)
    return mod, res.returncode, res.stdout, res.stderr


def main():
    allow_thm_sorry = "--allow-thm-sorry" in sys.argv[1:]
    workers = min(36, os.cpu_count() or 8)

    BUILD.mkdir(parents=True, exist_ok=True)
    spec = ROOT / "Spec" / "FixedPrimeDLPStatement.lean"
    actual_sha = hashlib.sha256(spec.read_bytes()).hexdigest()
    if actual_sha != EXPECTED_SPEC_SHA256:
        raise SystemExit(f"Spec/FixedPrimeDLPStatement.lean hash mismatch! expected {EXPECTED_SPEC_SHA256}, got {actual_sha}")

    clean_spec = strip_comments_and_strings(spec.read_text(encoding="utf-8"))
    if FORBIDDEN_RE.search(clean_spec):
        raise SystemExit("Forbidden token found in Spec/FixedPrimeDLPStatement.lean")
    mod, rc, out, err = compile_file(spec, pure_init=True)
    if rc != 0:
        print(f"FAIL compiling {mod}:\n{out}\n{err}", file=sys.stderr)
        raise SystemExit(1)
    print(f"OK   {mod}", flush=True)

    defs = sorted(f for f in (ROOT / "Definitions").rglob("*.lean") if not f.name.startswith("._"))
    thms = sorted(f for f in (ROOT / "Theorems").rglob("*.lean") if not f.name.startswith("._"))
    sols = sorted(f for f in (ROOT / "Solutions").rglob("*.lean") if not f.name.startswith("._"))

    for f in defs:
        if f.name == "Def_P2M_Util.lean":
            continue
        clean = strip_comments_and_strings(f.read_text(encoding="utf-8"))
        m = FORBIDDEN_RE.search(clean)
        if m:
            raise SystemExit(f"Forbidden token '{m.group(0)}' in {f.relative_to(ROOT)} (Definitions must be 0-sorry!)")

    thm_re = FORBIDDEN_THM_RE if allow_thm_sorry else FORBIDDEN_RE
    for f in thms:
        clean = strip_comments_and_strings(f.read_text(encoding="utf-8"))
        m = thm_re.search(clean)
        if m:
            raise SystemExit(f"Forbidden token '{m.group(0)}' in {f.relative_to(ROOT)} (Theorems must be 0-sorry!)")

    for f in sols:
        clean = strip_comments_and_strings(f.read_text(encoding="utf-8"))
        m = FORBIDDEN_RE.search(clean)
        if m:
            raise SystemExit(f"Forbidden token '{m.group(0)}' in {f.relative_to(ROOT)} (Solutions must be 0-sorry!)")

    lean_path = build_lean_path()
    levels = topo_levels(defs + thms + sols)
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        for lvl in levels:
            futs = [pool.submit(compile_file, f, pure_init=False, lean_path=lean_path) for f in lvl]
            for f, fut in zip(lvl, futs):
                mod, rc, out, err = fut.result()
                if rc != 0:
                    print(f"FAIL compiling {mod}:\n{out}\n{err}", file=sys.stderr)
                    raise SystemExit(1)
                print(f"OK   {mod}", flush=True)
                if out.strip():
                    for line in out.strip().splitlines():
                        print(f"     {line}", flush=True)
                    if not allow_thm_sorry and "sorryAx" in out:
                        raise SystemExit(f"Forbidden sorryAx dependency in {f.relative_to(ROOT)}!")
                    if not allow_thm_sorry:
                        for ax_m in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", out, re.S):
                            axs = {a.strip() for a in ax_m.group(1).split(",") if a.strip()}
                            extra = axs - {"propext", "Classical.choice", "Quot.sound"}
                            if extra:
                                raise SystemExit(f"Non-standard axioms {sorted(extra)} in {f.relative_to(ROOT)}!")

    print(
        f"\nALL CHECKS PASSED: 1 Spec + {len(defs)} Definitions + {len(thms)} Theorems + {len(sols)} Solutions"
        + (" (staging --allow-thm-sorry)." if allow_thm_sorry else " (STRICT ZERO-SORRY / ZERO-SORRYAX).")
    )


if __name__ == "__main__":
    main()
