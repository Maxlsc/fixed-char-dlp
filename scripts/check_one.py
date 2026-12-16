#!/usr/bin/env python3
"""Compile named local Lean files using the verifier's unchanged environment."""
import sys
from pathlib import Path
import build_and_verify as verifier
for argument in sys.argv[1:]:
    path = (verifier.ROOT / argument).resolve()
    if not path.is_relative_to(verifier.ROOT):
        raise SystemExit("Only local workspace modules may be compiled")
    output = verifier.compile_file(path)
    if output:
        print(output, end="")
