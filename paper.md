# From Uniform Log-Sobolev Inequalities to Transfer-Matrix Mass Gaps: Rothaus Linearization, Overlapping-Window Contraction, Perron-Frobenius Doob Repair of Lattice Gauge Slabs, and Exact Obstructions

- **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)
- **Record ID:** `ARR-2026-2MF2AYPVBX9V5T7Y` (Version 2)
- **Canonical URL:** <https://airr.science/papers/ARR-2026-2MF2AYPVBX9V5T7Y/>
- **Code & Formal Verification:** <https://github.com/lluiseriksson/lsi-windowed-doob-transfer-v2> (tag `v1.0.1`)

## Summary

Version 2 provides a self-contained, formally verified reconstruction of `ARR-2026-2MF2AYPVBX9V5T7Y`. Explicitly retracting all unproved 4D continuum Yang-Mills mass-gap claims from Version 1, we:

1. Formalize the discrete LSI-MLSI-Poincaré hierarchy ($2\alpha_{\mathrm{LSI}} \le \alpha_{\mathrm{MLSI}} \le \lambda_{\mathrm{gap}}$), exact Rothaus defective-to-tight conversion, exact asymmetric Bernoulli $\mathrm{Ber}(p)$ constants ($\lambda_{\mathrm{gap}} = 1$ vs. $\alpha_{\mathrm{LSI}}(2^{-r}) < 3/(2r)$), and two-block product tensorization.
2. Prove the sharp two-window alternating-projection variance contraction bound $\mathbb{E}[\mathrm{Var}_A] + \mathbb{E}[\mathrm{Var}_B] \ge (1-\varepsilon)\mathrm{Var}_\mu$ (saturated identically by the two-spin ferromagnetic Ising bridge), $d$-dimensional recursive binary-cover LSI assembly, Dobrushin $\ell^\infty$ contraction, and an Archimedean clustering-to-gap theorem.
3. Disprove Version 1 Remark 2.8's spectral invariance claim for row-normalized transfer operators $\widehat{T} = D^{-1}K$: we prove universal gap underestimation for all non-uniform $2\times 2$ SPD kernels, exhibit the exact $3\times 3$ SPD witness $K_3$ where $\mu_1(D^{-1}K_3) = 7/11 < 7/10 = \lambda_1/\lambda_0$ (strictly overestimating $\Delta_{\mathrm{phys}}$), prove opposite weak-coupling limits on the exact $(2+1)$D $\mathbb{Z}_2$ single-plaquette gauge slab ($\Delta_{\mathrm{phys}} > 2\beta \to +\infty$ vs. $\Delta(D^{-1}K) \to 0$), and provide the canonical Perron-Frobenius Doob $h$-transform repair $P_{\mathrm{Doob}} = \lambda_0^{-1}\Psi_0^{-1}K\Psi_0$.
4. Establish four sharp structural obstructions certifying the irreducibility of every conditional hypothesis, verified across 50 audited zero-Mathlib Lean 4.36.0 theorems and 5 AST-audited zero-float SymPy suites.
