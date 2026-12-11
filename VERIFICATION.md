# Verification Protocol for ARR-2026-2MF2AYPVBX9V5T7Y (v2)

## 1. Lean 4.36.0 Formal Proof Verification
- Toolchain: `leanprover/lean4:v4.36.0` (zero Mathlib, zero external Lake dependencies).
- Compiler flags: `-DwarningAsError=true` across all 6 library targets.
- Audit command:
  ```bash
  lake build
  lake env lean lean/AuditAxioms.lean
  ```
- Expected result: 50 audited declarations (`^'LSIDoobAssembly\.`), 0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`, axioms strictly within `[propext, Classical.choice, Quot.sound]`.

## 2. Zero-Float Exact Rational & Symbolic Verification
- Command:
  ```bash
  python3 src/verify_zero_float.py
  pytest -v -W error tests/
  ```
- Expected result: AST zero-float guard reports 0 violations across `src/verify_zero_float.py` and `tests/test_lsi_doob_assembly.py`; 5/5 SymPy suites PASSED; 6/6 pytest tests PASSED with `-W error`.

## 3. Manuscript & Figures
- Figures regenerated via `python3 scripts/generate_figures.py`.
- PDF compiled with `pdflatex` + `bibtex` (0 LaTeX warnings, 0 overfull hboxes, 15 A4 pages) and stamped with the canonical AIRR.SCIENCE v2 Page-1 vertical left-margin stamp.
