"""Segregated numerical & figure-generation script for ARR-2026-2MF2AYPVBX9V5T7Y (v2).

Generates three publication-grade vector PDF figures and exact summary JSON data
under figures/ and data/. Strictly separated from the AST-audited zero-float
verification suite in src/ and tests/.
"""

from __future__ import annotations

import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "figure.dpi": 150,
    "savefig.bbox": "tight",
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def compute_bernoulli_mlsi(p: float) -> float:
    q = 1.0 - p
    rs = np.geomspace(1e-5, 1e5, 30000)
    rs = rs[np.abs(rs - 1.0) > 1e-6]
    e_flnf = p * q * (rs - 1.0) * np.log(rs)
    mean_f = p * rs + q
    ent_f = p * rs * np.log(rs) - mean_f * np.log(mean_f)
    return float(np.min(e_flnf / (2.0 * ent_f)))


def fig1_bernoulli_separation(fig_dir: Path) -> dict[str, object]:
    ps = np.geomspace(1e-3, 0.5, 120)
    lam_gap = np.ones_like(ps)
    two_alpha_lsi = np.array([1.0 if abs(p - 0.5) < 1e-9 else 2.0 * (1.0 - 2.0 * p) / np.log((1.0 - p) / p) for p in ps])
    alpha_mlsi = np.array([1.0 if abs(p - 0.5) < 1e-9 else compute_bernoulli_mlsi(p) for p in ps])
    ceil_r = np.array([min(1.0, 3.0 / (-np.log2(p))) if p < 0.25 else np.nan for p in ps])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6))

    ax1.semilogx(ps, lam_gap, "k--", lw=1.6, label=r"Poincaré gap $\lambda_{\mathrm{gap}}(p) = 1$")
    ax1.semilogx(ps, alpha_mlsi, color="#1f77b4", lw=2.0, label=r"Modified LSI $\alpha_{\mathrm{MLSI}}(p) \in (\frac{1}{2}, 1]$")
    ax1.semilogx(ps, two_alpha_lsi, color="#d62728", lw=2.0, label=r"$2\alpha_{\mathrm{LSI}}(p) = \frac{2(1-2p)}{\ln((1-p)/p)}$")
    ax1.axhline(0.5, color="#1f77b4", ls=":", lw=1.1, alpha=0.8)
    ax1.set_xlabel(r"Bernoulli weight $p \in [10^{-3}, 1/2]$ (log scale)")
    ax1.set_ylabel("Functional inequality constant")
    ax1.set_title(r"(a) Three-way separation $2\alpha_{\mathrm{LSI}} < \alpha_{\mathrm{MLSI}} < \lambda_{\mathrm{gap}}$")
    ax1.set_ylim(0.0, 1.08)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)
    ax1.grid(True, which="both", alpha=0.25)

    # Panel (b): Rothaus tight constant alpha_tight / alpha_def vs D for several lam/alpha_def ratios
    D_vals = np.linspace(0.0, 10.0, 200)
    for ratio, col, ls in [(2.0, "#2ca02c", "-"), (1.0, "#1f77b4", "--"), (0.5, "#ff7f0e", "-."), (0.2, "#d62728", ":")]:
        y = ratio / (ratio + (D_vals + 2.0))
        ax2.plot(D_vals, y, color=col, ls=ls, lw=1.9, label=rf"$\lambda_{{\mathrm{{gap}}}}/\alpha_{{\mathrm{{def}}}} = {ratio:g}$")
    ax2.set_xlabel(r"Defective entropy constant $D \geq 0$")
    ax2.set_ylabel(r"Tightening ratio $\alpha_{\mathrm{tight}} / \alpha_{\mathrm{def}}$")
    ax2.set_title(r"(b) Rothaus tightening $\alpha_{\mathrm{tight}} = \frac{\alpha_{\mathrm{def}}\lambda_{\mathrm{gap}}}{\lambda_{\mathrm{gap}} + (D+2)\alpha_{\mathrm{def}}}$")
    ax2.set_ylim(0.0, 0.55)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)
    ax2.grid(True, alpha=0.25)

    fig.tight_layout()
    fig.savefig(fig_dir / "fig1_bernoulli_lsi_mlsi_gap.pdf")
    plt.close(fig)
    return {"ber_0.1_two_lsi": float(2.0 * 0.8 / np.log(9.0)), "ber_0.1_mlsi": compute_bernoulli_mlsi(0.1)}


def z2_1plaq_gaps(beta: float) -> tuple[float, float, float, float]:
    x = np.exp(0.5 * beta)
    c = np.cosh(beta)
    s = np.sinh(beta)
    K = np.array([
        [x**2 * (c**4 + s**4), (c**4 - s**4)],
        [(c**4 - s**4), x**(-2) * (c**4 + s**4)],
    ], dtype=float)
    evK = np.sort(np.linalg.eigvalsh(K))[::-1]
    r_phys = evK[1] / evK[0]
    D = K.sum(axis=1)
    T = np.diag(1.0 / np.sqrt(D)) @ K @ np.diag(1.0 / np.sqrt(D))
    evT = np.sort(np.linalg.eigvalsh(T))[::-1]
    mu1 = evT[1]
    return float(r_phys), float(mu1), float(-np.log(r_phys)), float(-np.log(mu1))


def z2_2plaq_gaps(beta: float) -> tuple[float, float, float, float]:
    x = np.exp(0.5 * beta)
    c = np.cosh(beta)
    s = np.sinh(beta)
    states = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    K = np.zeros((4, 4), dtype=float)
    for i, (w1, w2) in enumerate(states):
        for j, (u1, u2) in enumerate(states):
            K[i, j] = (x**(w1 + w2 + u1 + u2)) * (
                c**7 + c**3 * s**4 * (w1 * u1 + w2 * u2) + c * s**6 * (w1 * w2 * u1 * u2)
            )
    evK = np.sort(np.linalg.eigvalsh(K))[::-1]
    r_phys = evK[1] / evK[0]
    D = K.sum(axis=1)
    T = np.diag(1.0 / np.sqrt(D)) @ K @ np.diag(1.0 / np.sqrt(D))
    evT = np.sort(np.linalg.eigvalsh(T))[::-1]
    mu1 = evT[1]
    return float(r_phys), float(mu1), float(-np.log(r_phys)), float(-np.log(mu1))


def fig2_doob_vs_rownorm(fig_dir: Path) -> dict[str, object]:
    betas = np.linspace(0.2, 3.0, 120)
    r1, m1, g1_phys, g1_row = [], [], [], []
    r2, m2, g2_phys, g2_row = [], [], [], []
    for b in betas:
        rp, mu, gp, gr = z2_1plaq_gaps(b)
        r1.append(rp); m1.append(mu); g1_phys.append(gp); g1_row.append(gr)
        rp2, mu2, gp2, gr2 = z2_2plaq_gaps(b)
        r2.append(rp2); m2.append(mu2); g2_phys.append(gp2); g2_row.append(gr2)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6))

    ax1.plot(betas, g1_phys, color="#1f77b4", lw=2.1, label=r"1-plaq $\Delta_{\mathrm{phys}}(K) = \Delta(P_{\mathrm{Doob}})$")
    ax1.plot(betas, g2_phys, color="#2ca02c", lw=1.9, ls="--", label=r"2-plaq $\Delta_{\mathrm{phys}}(K) = \Delta(P_{\mathrm{Doob}})$")
    ax1.plot(betas, g1_row, color="#d62728", lw=2.1, label=r"1-plaq row-norm $\Delta(D^{-1}K) \to 0$")
    ax1.plot(betas, g2_row, color="#ff7f0e", lw=1.9, ls="-.", label=r"2-plaq row-norm $\Delta(D^{-1}K) \to 0$")
    ax1.plot(betas, 2.0 * betas, "k:", lw=1.2, alpha=0.75, label=r"Asymptotic lower bound $2\beta$")
    ax1.set_xlabel(r"Inverse coupling $\beta$")
    ax1.set_ylabel("Spectral gap $\\Delta$")
    ax1.set_title(r"(a) $(2+1)$D $Z_2$ slab: opposite weak-coupling limits")
    ax1.set_ylim(0.0, 6.4)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.8)
    ax1.grid(True, alpha=0.25)

    # Panel (b): Correlation decay on K3 = [[8,1,2],[1,8,2],[2,2,2]] (v1 Remark 2.8 refutation!)
    ns = np.arange(0, 11)
    c_doob = (8.0 / 9.0) * (7.0 / 10.0) ** ns
    c_row = (11.0 / 14.0) * (7.0 / 11.0) ** ns
    # Also exact finite-L=12 periodic trace correlation tr(K^{L-n} O K^n O) / tr(K^L)
    K3 = np.array([[8.0, 1.0, 2.0], [1.0, 8.0, 2.0], [2.0, 2.0, 2.0]])
    O3 = np.diag([1.0, -1.0, 0.0])
    L = 12
    Z_L = np.trace(np.linalg.matrix_power(K3, L))
    c_per = np.array([
        np.trace(np.linalg.matrix_power(K3, L - int(n)) @ O3 @ np.linalg.matrix_power(K3, int(n)) @ O3) / Z_L
        for n in ns
    ])
    ax2.semilogy(ns, c_doob, "o-", color="#1f77b4", lw=2.0, ms=4.5, label=r"Doob $\langle O, P_{\mathrm{Doob}}^n O\rangle_{\pi} = \frac{8}{9}(\frac{7}{10})^n$")
    ax2.semilogy(ns, c_per, "s--", color="#2ca02c", lw=1.5, ms=4.0, label=r"Periodic $L=12$: $\mathrm{Tr}(K^{L-n}OK^nO)/\mathrm{Tr}(K^L)$")
    ax2.semilogy(ns, c_row, "^-.", color="#d62728", lw=2.0, ms=4.5, label=r"Row-norm $\langle O, \widehat{T}^n O\rangle_{\nu} = \frac{11}{14}(\frac{7}{11})^n$ (biased!)")
    ax2.set_xlabel(r"Temporal separation $n$")
    ax2.set_ylabel(r"Two-point correlator $C(n)$ (log scale)")
    ax2.set_title(r"(b) $3\times 3$ SPD witness $K_3$: row-norm overestimates $\Delta_{\mathrm{phys}}$")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.6)
    ax2.grid(True, which="both", alpha=0.25)

    fig.tight_layout()
    fig.savefig(fig_dir / "fig2_doob_vs_rownorm_z2_slabs.pdf")
    plt.close(fig)
    return {
        "z2_1plaq_beta_2ln3": z2_1plaq_gaps(2.0 * np.log(3.0)),
        "z2_2plaq_beta_2ln3": z2_2plaq_gaps(2.0 * np.log(3.0)),
    }


def fig3_obstructions(fig_dir: Path) -> dict[str, object]:
    J_vals = np.linspace(0.0, 3.0, 150)
    lam_bridge = 1.0 - np.tanh(J_vals)
    exp_upper = 2.0 * np.exp(-2.0 * J_vals)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.6))

    ax1.semilogy(J_vals, np.ones_like(J_vals), "k--", lw=1.5, label=r"Local window gap $\lambda_{\mathrm{win}} = 1$")
    ax1.semilogy(J_vals, lam_bridge, color="#d62728", lw=2.1, label=r"Global gap $1 - \tanh(\beta b) = \frac{2}{e^{2\beta b}+1}$")
    ax1.semilogy(J_vals, exp_upper, color="#1f77b4", ls=":", lw=1.6, label=r"Exponential ceiling $2 e^{-2\beta b}$")
    ax1.set_xlabel(r"Interface coupling $\beta b$")
    ax1.set_ylabel("Spectral gap (log scale)")
    ax1.set_title(r"(a) Broken-window collapse ($\lambda_{\mathrm{win}} = 1$ yet $\lambda_{\mathrm{glob}} \to 0$)")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=8.0)
    ax1.grid(True, which="both", alpha=0.25)

    # Panel (b): RP monotone effective mass vs non-RP alternating sign
    ns = np.arange(0, 7)
    # Positive RP correlator: C_RP(n) = 0.5*(0.7)^n + 0.5*(0.1)^n -> monotone effective mass converging to -ln(0.7)
    c_rp = 0.5 * (0.7 ** ns) + 0.5 * (0.1 ** ns)
    meff_rp = np.log(c_rp[:-1] / c_rp[1:])
    gap_true = -np.log(0.7)
    ax2.plot(ns[:-1], meff_rp, "o-", color="#1f77b4", lw=2.0, ms=5.0, label=r"RP $K_3 \geq 0$: $m_{\mathrm{eff}}(n) = \ln\frac{C(n)}{C(n+1)} \downarrow \Delta_{\mathrm{phys}}$")
    ax2.axhline(gap_true, color="#2ca02c", ls="--", lw=1.6, label=rf"True gap $\Delta_{{\mathrm{{phys}}}} = -\ln(7/10) \approx {gap_true:.4f}$")
    ax2.axhline(-np.log(7.0 / 11.0), color="#d62728", ls="-.", lw=1.6, label=rf"Biased row-norm $\Delta(\widehat{{T}}_3) = -\ln(7/11) \approx {-np.log(7.0/11.0):.4f}$")
    ax2.set_xlabel(r"Euclidean time $n$")
    ax2.set_ylabel(r"Effective mass $m_{\mathrm{eff}}(n)$")
    ax2.set_title(r"(b) Reflection-positivity effective-mass monotonicity")
    ax2.set_ylim(0.25, 0.95)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.6)
    ax2.grid(True, alpha=0.25)

    fig.tight_layout()
    fig.savefig(fig_dir / "fig3_two_window_collapse_and_effective_mass.pdf")
    plt.close(fig)
    return {"K3_gap_true": float(gap_true), "K3_gap_row": float(-np.log(7.0 / 11.0))}


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    fig_dir = root / "figures"
    data_dir = root / "data"
    fig_dir.mkdir(exist_ok=True)
    data_dir.mkdir(exist_ok=True)
    summary = {
        "fig1": fig1_bernoulli_separation(fig_dir),
        "fig2": fig2_doob_vs_rownorm(fig_dir),
        "fig3": fig3_obstructions(fig_dir),
    }
    (data_dir / "numerical_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("Generated 3 vector PDF figures and data/numerical_summary.json:")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
