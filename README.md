# Deterministic Polynomial-Time Discrete Logarithms in Finite Fields of Fixed Characteristic

Lean 4 (`leanprover/lean4:v4.36.0`) formalization accompanying the paper:

> **A Deterministic Polynomial-time Algorithm for the Discrete Logarithm Problem in Finite Fields of Fixed Characteristic**  
> Shuchang Liu, Bingsheng Zhang, and Kui Ren (Zhejiang University)

## Overview

This repository contains **924 Lean 4 modules** (`1` standalone specification + `6` definitions + `9` theorem cards + `908` proof modules) establishing `FixedPrimeDLP.AllFixedCharacteristicsInP`: for every fixed prime characteristic $p \ge 2$, the discrete logarithm problem in $\mathbb{F}_{p^n}^\times$ presented by any monic irreducible degree-$n$ modulus over $\mathbb{F}_p$ is solved by a deterministic single-tape Turing machine halting in polynomial time.

- **Trusted Specification Boundary (`Spec/FixedPrimeDLPStatement.lean`)**: Imports only `Lean.Init` (zero Mathlib imports), defining raw base-$p$ polynomial encodings, irreducibility, least-period / least-exponent / certified non-membership output validity, and deterministic single-tape Turing-machine polynomial-time execution (`SHA-256: cf8cb750e0573bccda4a00a1a32acfc66864b41b96e933f194f42bb2e31f77be`).
- **Kernel Soundness**: Every module compiles under Lean `v4.36.0` with **zero `sorry`**, **zero `sorryAx`**, **zero `axiom`**, **zero `opaque`**, **zero `admit`**, and **zero `native_decide`**, depending solely on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`, and passes `leanchecker` kernel replay across all 924 modules.
- **Paper-to-Lean Correspondence**: See [`PAPER_LEAN_MAP.md`](PAPER_LEAN_MAP.md) for the mapping between the paper's theorems/lemmas and the upper-layer Lean 4 declarations (`M01`–`M08` and `Main`).

## Repository Layout

- `Spec/FixedPrimeDLPStatement.lean` — Standalone `Init`-only problem statement and Turing-machine complexity predicates.
- `Definitions/` — Formal algebraic/geometric interfaces (`SpecBridge`, `Parameters`, `CurveAndVolcano`, `CircleAndRecovery`, `Algorithm`).
- `Theorems/` — Top-level theorem statement `Thm_Main_AllFixedCharacteristicsInP.lean` and milestone theorems `Thm_M01`–`Thm_M08`.
- `Solutions/` — Complete zero-`sorry` proofs of `M01`–`M08`, `Sol_OddSolver_Correctness.lean`, and `Sol_Main_AllFixedCharacteristicsInP.lean`.
- `scripts/build_and_verify.py` — Automated SHA-256 specification check, forbidden-token scanner, parallel topological compiler, type-equality check, and `[propext, Classical.choice, Quot.sound]` axiom whitelist verifier.

## Verification

Requires Lean `v4.36.0` (`elan toolchain install leanprover/lean4:v4.36.0`), prebuilt `Mathlib` (`v4.36.0`), `TauCeti` (`v4.36.0`), and `FormalPapers` (`PaperLib` for `v4.36.0`, via `.lake/packages/FormalPapers` or `FORMAL_PAPERS_DIR`):

```bash
python3 scripts/build_and_verify.py
```

## License & Third-Party Notices

Original code in this repository is distributed under the Apache License 2.0 / MIT License. Portions of the characteristic-two branch and Turing-machine complexity library in `Solutions/` are adapted from Kaiyi Zhang's `binary-logarithms` formalization (MIT / CC BY 4.0), alongside upstream Lean `v4.36.0` libraries `Mathlib`, `TauCeti`, and Google Research `FormalPapers` (`PaperLib`, Apache License 2.0).
