# From Uniform Log-Sobolev Inequalities to Transfer-Matrix Mass Gaps (ARR-2026-2MF2AYPVBX9V5T7Y, v2)

Canonical AIRR.SCIENCE record: <https://airr.science/papers/ARR-2026-2MF2AYPVBX9V5T7Y/>

## Overview

This repository accompanies Version 2 of `ARR-2026-2MF2AYPVBX9V5T7Y`:

1. **Standalone Zero-Mathlib Lean 4.36.0 Formalization (`lean/`):**
   - `OrderedFieldFoundations.lean` (Theorems 1--10): Archimedean ordered-field Markov calculus (`Rat` instance), weighted Cauchy--Schwarz, variance identities, reversible self-adjointness, Dirichlet--Laplacian identity, Bernoulli's inequality.
   - `DiscreteLSIAndRothaus.lean` (Theorems 11--20): $2\alpha_{\mathrm{LSI}} \le \alpha_{\mathrm{MLSI}} \le \lambda_{\mathrm{gap}}$, logarithmic-mean kernel, exact Rothaus defective-to-tight conversion, asymmetric Bernoulli $\mathrm{Ber}(p)$ gap $= 1$ vs. $\alpha_{\mathrm{LSI}}(2^{-r}) < 3/(2r)$, two-block product tensorization.
   - `WindowedConditionalAssembly.lean` (Theorems 21--30): Sharp two-subspace alternating-projection variance contraction (saturated identically by the two-spin ferromagnetic Ising bridge), entropy quasi-factorization, $d$-dimensional recursive binary covers, Dobrushin $\ell^\infty$ contraction, and conditional clustering-to-gap assembly.
   - `TransferMatrixDoobBackend.lean` (Theorems 31--42): Canonical Perron--Frobenius Doob $h$-transform repair $P_{\mathrm{Doob}} = \lambda_0^{-1}\Psi_0^{-1}K\Psi_0$, universal $2\times 2$ row-normalization gap underestimation, exact $3\times 3$ SPD gap-overestimation counterexample $K_3$ refuting v1 Remark 2.8, exact $(2+1)$D $\mathbb{Z}_2$ single-plaquette slab opposite weak-coupling asymptotics, reflection-positivity log-convexity, and gauge-projector commutation.
   - `SharpObstructionsAndScope.lean` (Theorems 43--50): Archimedean power-domination gap theorem, broken-window interface collapse, linear-in-$\beta$ fiber oscillation, naive Holley--Stroock collapse, v1 Section 9 exact audit, non-RP signed counterexample, and four-axis irreducibility ledger.
   - `AuditAxioms.lean`: Machine-checked axiom audit verifying all 50 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

2. **AST-Audited Zero-Float Exact SymPy Suite (`src/verify_zero_float.py`, `tests/`):**
   - Built-in AST guard asserting 0 float literals, 0 `float`/`evalf`/`N` calls, and 0 numerical-float imports.
   - 5 exact symbolic/rational suites and 6 `pytest -W error` tests mirroring the Lean theorems 1:1.

3. **Segregated Figure Generator (`scripts/generate_figures.py`):**
   - Reproduces `figures/fig1_bernoulli_lsi_mlsi_gap.pdf`, `figures/fig2_doob_vs_rownorm_z2_slabs.pdf`, `figures/fig3_two_window_collapse_and_effective_mass.pdf`, and `data/numerical_summary.json`.

## Reproducing All Checks

```bash
lake build
lake env lean lean/AuditAxioms.lean
python3 src/verify_zero_float.py
pytest -v -W error tests/
```

## License

Code and data are released under the MIT License (`LICENSES/MIT.txt`); the manuscript is licensed under CC-BY-4.0 (`LICENSES/CC-BY-4.0.txt`); metadata under CC0-1.0 (`LICENSES/CC0-1.0.txt`).
