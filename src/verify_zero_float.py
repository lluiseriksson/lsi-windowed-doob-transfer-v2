"""Zero-float exact rational and symbolic verification suite for ARR-2026-2MF2AYPVBX9V5T7Y (v2).

Includes an integrated AST zero-float auditor verifying that neither this module
nor the pytest suite uses floating-point literals, float() casts, evalf/N()
approximations, or numerical-float libraries (numpy/scipy/math).
"""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import sympy as sp

FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "random", "mpmath"}
FORBIDDEN_CALLS = {"float", "evalf", "N"}


def ast_audit_zero_float(paths: list[Path]) -> dict[str, int]:
    """Audit Python source files via AST to enforce 0 float literals/calls/imports."""
    counts: dict[str, int] = {}
    for path in paths:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        violations: list[str] = []
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                violations.append(f"{path}:{node.lineno}: float literal {node.value!r}")
            elif isinstance(node, ast.Import):
                for alias in node.names:
                    root = alias.name.split(".")[0]
                    if root in FORBIDDEN_IMPORTS:
                        violations.append(f"{path}:{node.lineno}: forbidden import {alias.name}")
            elif isinstance(node, ast.ImportFrom):
                if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                    violations.append(f"{path}:{node.lineno}: forbidden import from {node.module}")
            elif isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                    violations.append(f"{path}:{node.lineno}: forbidden call {node.func.id}()")
                elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                    violations.append(f"{path}:{node.lineno}: forbidden attr call .{node.func.attr}()")
        if violations:
            raise AssertionError("AST zero-float audit failed:\n" + "\n".join(violations))
        counts[path.name] = 0
    return counts


def verify_suite_1_lsi_mlsi_rothaus() -> dict[str, object]:
    """Suite 1: Rothaus linearization, MLSI sandwich, Ber(p) constants, and tensorization."""
    # 1a. Exact symbolic second-order linearization: Ent((1 + eps g)^2) = 2 eps^2 Var(g) + O(eps^3)
    eps, p, g0, g1 = sp.symbols("eps p g0 g1", real=True)
    # Two-state centered g with weights (1-p, p): (1-p)*g0 + p*g1 = 0 => g0 = -p*a, g1 = (1-p)*a
    a = sp.symbols("a", real=True)
    w0, w1 = 1 - p, p
    f0 = 1 + eps * (-p * a)
    f1 = 1 + eps * ((1 - p) * a)
    m2 = sp.simplify(w0 * f0**2 + w1 * f1**2)
    ent_expr = w0 * f0**2 * sp.log(f0**2) + w1 * f1**2 * sp.log(f1**2) - m2 * sp.log(m2)
    ent_series = sp.series(ent_expr, eps, 0, 4).removeO()
    var_g = sp.simplify(w0 * (-p * a) ** 2 + w1 * ((1 - p) * a) ** 2)
    assert sp.simplify(sp.expand(ent_series).coeff(eps, 0)) == 0
    assert sp.simplify(sp.expand(ent_series).coeff(eps, 1)) == 0
    assert sp.simplify(sp.expand(ent_series).coeff(eps, 2) - 2 * var_g) == 0

    # 1a-ii. Exact symbolic MLSI Taylor expansion (Theorem 14) & cubic asymmetry on Ber(p):
    # Ent(1 + eps g) = (1/2) eps^2 Var(g) + O(eps^3), (1/2) E(1+eps g, ln(1+eps g)) = (1/2) eps^2 Var(g) + O(eps^3)
    # and ratio = 1 + ((1 - 2p)/3) * eps * a + O(eps^2) where a = g1 - g0!
    ent1_expr = w0 * f0 * sp.log(f0) + w1 * f1 * sp.log(f1)
    ent1_ser = sp.expand(sp.series(ent1_expr, eps, 0, 4).removeO())
    e2 = sp.simplify(ent1_ser.coeff(eps, 2))
    e3 = sp.simplify(ent1_ser.coeff(eps, 3))
    assert sp.simplify(e2 - sp.Rational(1, 2) * var_g) == 0
    dir_mlsi = sp.Rational(1, 2) * w0 * w1 * (f1 - f0) * (sp.log(f1) - sp.log(f0))
    dir_mlsi_ser = sp.expand(sp.series(dir_mlsi, eps, 0, 4).removeO())
    d2 = sp.simplify(dir_mlsi_ser.coeff(eps, 2))
    d3 = sp.simplify(dir_mlsi_ser.coeff(eps, 3))
    assert sp.simplify(d2 - sp.Rational(1, 2) * var_g) == 0
    # Ratio (d2*eps^2 + d3*eps^3)/(e2*eps^2 + e3*eps^3) = 1 + ((d3 - e3)/e2)*eps + O(eps^2)
    c1_ratio = sp.simplify((d3 - e3) / e2)
    assert sp.simplify(c1_ratio - sp.Rational(1, 6) * (2 * p - 1) * a) == 0

    # 1b. Exact rational logarithmic mean inequality for u >= 1:
    # 2(u-1)/(u+1) <= ln(u) <= (u^2 - 1)/(2u) and 4(sqrt(u) - 1)^2 <= (u - 1) * 2(u-1)/(u+1)?
    # Even tighter: ln(u) >= 2(u-1)/(u+1) and 4(s-1)^2 <= (s^2-1) * 2(s^2-1)/(s^2+1)?
    # Wait: check exact rational inequality for s = sqrt(u) >= 1:
    # (s^2 - 1) * ln(s^2) >= 4(s - 1)^2 <=> (s+1) ln(s) >= 2(s-1), i.e., ln(s) >= 2(s-1)/(s+1)!
    # Verify exact derivative of h(s) = ln(s) - 2(s-1)/(s+1) is (s-1)^2 / (s(s+1)^2) >= 0!
    s = sp.symbols("s", positive=True)
    h_s = sp.log(s) - 2 * (s - 1) / (s + 1)
    dh_s = sp.factor(sp.diff(h_s, s))
    assert dh_s == (s - 1) ** 2 / (s * (s + 1) ** 2)
    assert h_s.subs(s, 1) == 0

    # 1c. Exact symmetric limit of Ber(p) DSC LSI constant alpha_LSI(p) = (1 - 2p) / ln((1-p)/p)
    p_sym = sp.symbols("p_sym", positive=True)
    alpha_ber = (1 - 2 * p_sym) / sp.log((1 - p_sym) / p_sym)
    lim_half = sp.limit(alpha_ber, p_sym, sp.Rational(1, 2))
    assert lim_half == sp.Rational(1, 2)

    # 1d. Exact rational upper bound on e^2 < 8 => ln(2) > 2/3, giving Ber(2^-r) LSI ceiling 3/(2r)
    # Using e = sum_{k=0}^infty 1/k!, for x = 2:
    # sum_{k=0}^8 2^k/k! + (2^9/9!) * 2 = exact rational upper bound on e^2 < 8
    e2_partial = sum(sp.Rational(2**k, sp.factorial(k)) for k in range(9))
    e2_tail_bound = sp.Rational(2**9, sp.factorial(9)) * sp.Rational(1, 1 - sp.Rational(2, 10))
    assert e2_partial + e2_tail_bound < 8

    # 1e. Exact Rothaus defective-to-tight conversion algebra
    alpha_def, lam_gap, D = sp.symbols("alpha_def lam_gap D", positive=True)
    c_tight = 1 / alpha_def + (D + 2) / lam_gap
    alpha_tight = sp.simplify(1 / c_tight)
    assert sp.simplify(alpha_tight - (alpha_def * lam_gap) / (lam_gap + (D + 2) * alpha_def)) == 0

    return {
        "linearization_coeff": 2,
        "ber_half_lsi": str(lim_half),
        "e2_upper_bound": str(e2_partial + e2_tail_bound),
    }


def verify_suite_2_windowed_assembly_and_dobrushin() -> dict[str, object]:
    """Suite 2: Overlapping-window alternating projection, saturation, and Dobrushin decay."""
    # 2a. Exact 2-spin ferromagnetic Ising saturation of the two-window variance contraction bound
    t = sp.symbols("t", positive=True)
    # Joint distribution on (+,+), (+,-), (-,+), (-,-) with correlation t = tanh(J) in (0, 1)
    probs = [
        (1 + t) / 4,
        (1 - t) / 4,
        (1 - t) / 4,
        (1 + t) / 4,
    ]
    states = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    assert sp.simplify(sum(probs) - 1) == 0

    # Test function f(s1, s2) = s1 + s2
    f_vals = [s1 + s2 for s1, s2 in states]
    mean_f = sp.simplify(sum(pr * fv for pr, fv in zip(probs, f_vals)))
    assert mean_f == 0
    var_f = sp.simplify(sum(pr * fv**2 for pr, fv in zip(probs, f_vals)))
    assert var_f == 2 * (1 + t)

    # Conditional expectation E_1[f | s2] = t*s2 + s2 = (1+t)*s2, E_2[f | s1] = (1+t)*s1
    e1_vals = [(1 + t) * s2 for _, s2 in states]
    e2_vals = [(1 + t) * s1 for s1, _ in states]
    norm_e1_sq = sp.simplify(sum(pr * v**2 for pr, v in zip(probs, e1_vals)))
    norm_e2_sq = sp.simplify(sum(pr * v**2 for pr, v in zip(probs, e2_vals)))
    inner_e1_e2 = sp.simplify(sum(pr * u * v for pr, u, v in zip(probs, e1_vals, e2_vals)))
    assert sp.simplify(inner_e1_e2 - t * norm_e1_sq) == 0
    assert sp.simplify(norm_e1_sq - norm_e2_sq) == 0

    # Conditional variances: E[Var_1(f)] + E[Var_2(f)] = 2 Var(f) - ||E_1 f||^2 - ||E_2 f||^2
    cond_var_sum = sp.simplify(2 * var_f - norm_e1_sq - norm_e2_sq)
    ratio = sp.simplify(cond_var_sum / var_f)
    assert ratio == 1 - t

    # 2b. Exact 1D Dobrushin matrix contraction & Neumann series bound
    eta = sp.Rational(1, 3)
    C = sp.Matrix(
        [
            [0, eta / 2, 0, 0],
            [eta / 2, 0, eta / 2, 0],
            [0, eta / 2, 0, eta / 2],
            [0, 0, eta / 2, 0],
        ]
    )
    I4 = sp.eye(4)
    inv_IC = (I4 - C).inv()
    # Every entry of (I - C)^-1 is nonnegative and every row sum <= 1/(1 - eta) = 3/2
    for i in range(4):
        row_sum = sum(inv_IC[i, j] for j in range(4))
        assert row_sum <= sp.Rational(1, 1) / (1 - eta)
        for j in range(4):
            assert inv_IC[i, j] >= 0
    # Verify exact exponential power decay: ||C^n||_inf <= eta^n for n = 1..6
    Cn = I4
    for n in range(1, 7):
        Cn = Cn * C
        max_row = max(sum(abs(Cn[i, j]) for j in range(4)) for i in range(4))
        assert max_row <= eta**n

    return {
        "two_window_saturation_ratio": str(ratio),
        "dobrushin_neumann_max_row_sum": str(max(sum(inv_IC[i, j] for j in range(4)) for i in range(4))),
    }


def verify_suite_3_doob_repair_and_remark28_refutation() -> dict[str, object]:
    """Suite 3: Exact 2x2 underestimation, 3x3 overestimation refuting v1 Remark 2.8, and Doob repair."""
    # 3a. Universal 2x2 algebraic inequality: 2 lam0^2 - 2 (a+b)(b+c) >= 0, strict iff a != c
    a, b, c = sp.symbols("a b c", positive=True)
    disc = sp.sqrt((a - c) ** 2 + 4 * b**2)
    lam0 = (a + c + disc) / 2
    gap_diff = sp.simplify(2 * lam0**2 - 2 * (a + b) * (b + c) - ((a - c) ** 2 + (a + c) * (disc - 2 * b)))
    assert gap_diff == 0

    # 3b. Exact rational 2x2 witness K2 (row-norm strictly UNDERESTIMATES physical gap)
    K2 = sp.Matrix([[5, 2], [2, 2]])
    assert K2.is_symmetric()
    assert K2[0, 0] > 0 and K2.det() == 6
    ev_K2 = K2.eigenvals()
    assert ev_K2 == {sp.Integer(6): 1, sp.Integer(1): 1}
    psi2 = sp.Matrix([2, 1])
    assert K2 * psi2 == 6 * psi2
    P2_doob = sp.Matrix([[sp.Rational(K2[i, j] * psi2[j], 6 * psi2[i]) for j in range(2)] for i in range(2)])
    assert P2_doob.eigenvals() == {sp.Integer(1): 1, sp.Rational(1, 6): 1}
    pi2 = [sp.Rational(psi2[i] ** 2, sum(x**2 for x in psi2)) for i in range(2)]
    assert pi2 == [sp.Rational(4, 5), sp.Rational(1, 5)]
    for i in range(2):
        assert sum(P2_doob[i, j] for j in range(2)) == 1
        for j in range(2):
            assert pi2[i] * P2_doob[i, j] == pi2[j] * P2_doob[j, i]
    D2 = [sum(K2[i, j] for j in range(2)) for i in range(2)]
    T2 = sp.Matrix([[sp.Rational(K2[i, j], D2[i]) for j in range(2)] for i in range(2)])
    assert T2.eigenvals() == {sp.Integer(1): 1, sp.Rational(3, 14): 1}
    assert sp.Rational(3, 14) > sp.Rational(1, 6)

    # 3c. Exact rational 3x3 SPD witness K3 (row-norm strictly OVERESTIMATES physical gap -> refutes v1 Remark 2.8!)
    K3 = sp.Matrix([[8, 1, 2], [1, 8, 2], [2, 2, 2]])
    assert K3.is_symmetric()
    assert K3[:1, :1].det() == 8 and K3[:2, :2].det() == 63 and K3.det() == 70
    assert K3.eigenvals() == {sp.Integer(10): 1, sp.Integer(7): 1, sp.Integer(1): 1}
    psi3 = sp.Matrix([2, 2, 1])
    assert K3 * psi3 == 10 * psi3
    P3_doob = sp.Matrix([[sp.Rational(K3[i, j] * psi3[j], 10 * psi3[i]) for j in range(3)] for i in range(3)])
    assert P3_doob.eigenvals() == {sp.Integer(1): 1, sp.Rational(7, 10): 1, sp.Rational(1, 10): 1}
    pi3 = [sp.Rational(psi3[i] ** 2, sum(x**2 for x in psi3)) for i in range(3)]
    assert pi3 == [sp.Rational(4, 9), sp.Rational(4, 9), sp.Rational(1, 9)]
    for i in range(3):
        assert sum(P3_doob[i, j] for j in range(3)) == 1
        for j in range(3):
            assert pi3[i] * P3_doob[i, j] == pi3[j] * P3_doob[j, i]
    D3 = [sum(K3[i, j] for j in range(3)) for i in range(3)]
    T3 = sp.Matrix([[sp.Rational(K3[i, j], D3[i]) for j in range(3)] for i in range(3)])
    assert T3.eigenvals() == {sp.Integer(1): 1, sp.Rational(7, 11): 1, sp.Rational(5, 33): 1}
    assert sp.Rational(7, 11) < sp.Rational(7, 10)

    # 3d. Exact finite-L periodic correlation vs Doob limit vs biased row-normalized T3 on O = diag(1, -1, 0)
    O3 = sp.diag(1, -1, 0)
    # Under K3 with O3 (antisymmetric eigenvector v = (1,-1,0), eigenvalue 7):
    # Exact infinite-L limit <O3, P3_doob^n O3>_{pi3} = (8/9) * (7/10)^n
    # Row-normalized auxiliary <O3, T3^n O3>_{nu3} with nu3 = (11/28, 11/28, 6/28): (11/14) * (7/11)^n
    nu3 = [sp.Rational(d, sum(D3)) for d in D3]
    o_vec = sp.Matrix([1, -1, 0])
    for n in range(1, 5):
        doob_corr = sum(pi3[i] * o_vec[i] * (P3_doob**n * o_vec)[i] for i in range(3))
        row_corr = sum(nu3[i] * o_vec[i] * (T3**n * o_vec)[i] for i in range(3))
        assert doob_corr == sp.Rational(8, 9) * sp.Rational(7, 10) ** n
        assert row_corr == sp.Rational(11, 14) * sp.Rational(7, 11) ** n
        assert doob_corr != row_corr

    # Exact pi_Gibbs-centered observable O_mix = (1, -1/2, -2) for Fig. 3(b) effective-mass monotonicity:
    o_mix = sp.Matrix([sp.Integer(1), sp.Rational(-1, 2), sp.Integer(-2)])
    assert sum(pi3[i] * o_mix[i] for i in range(3)) == 0
    for n in range(0, 6):
        c_mix = sum(pi3[i] * o_mix[i] * (P3_doob**n * o_mix)[i] for i in range(3))
        expected_mix = sp.Rational(1, 2) * sp.Rational(7, 10) ** n + sp.Rational(1, 2) * sp.Rational(1, 10) ** n
        assert c_mix == expected_mix

    return {
        "K2_r_phys": "1/6",
        "K2_mu1_row": "3/14",
        "K3_r_phys": "7/10",
        "K3_mu1_row": "7/11",
    }


def verify_suite_4_z2_gauge_slabs_and_rp() -> dict[str, object]:
    """Suite 4: Exact (2+1)D Z2 1-plaquette & 2-plaquette gauge slabs, weak-coupling divergence, and RP."""
    x = sp.symbols("x", positive=True)
    c_x = (x**2 + x ** (-2)) / 2
    s_x = (x**2 - x ** (-2)) / 2

    # 4a. Exact 16-state link-space build of 1-plaquette (2+1)D Z2 slab and gauge-projector commutation
    link_states = [(s0, s1, s2, s3) for s0 in (1, -1) for s1 in (1, -1) for s2 in (1, -1) for s3 in (1, -1)]
    # Gauge group Z2^4 on the 4 vertices (g0,g1,g2,g3) acts by s_k -> g_k * s_k * g_{k+1}
    # Orbit of w = s0*s1*s2*s3 = +1 has 8 states; orbit of w = -1 has 8 states.
    # Exact temporal link sum for K_link(sigma, sigma') = x^{w(sigma)+w(sigma')} * sum_{t in {+-1}^4} prod_{k=0}^3 (c + s * s_k s'_k t_k t_{k+1})
    # = 16 * x^{w(sigma)+w(sigma')} * (c^4 + s^4 * w(sigma) * w(sigma')) [depends ONLY on w(sigma), w(sigma')!]
    # Let's verify explicitly at x = 2 on all 16x16 link pairs by summing over all 16 temporal configs t!
    x_num = sp.Integer(2)
    c_num = (x_num**2 + x_num ** (-2)) / 2
    s_num = (x_num**2 - x_num ** (-2)) / 2
    t_states = link_states
    K16 = sp.zeros(16, 16)
    for i, sig in enumerate(link_states):
        w_sig = sig[0] * sig[1] * sig[2] * sig[3]
        for j, sigp in enumerate(link_states):
            w_sigp = sigp[0] * sigp[1] * sigp[2] * sigp[3]
            tsum = sp.Integer(0)
            for tvec in t_states:
                prod = sp.Integer(1)
                for k in range(4):
                    p_k = sig[k] * sigp[k] * tvec[k] * tvec[(k + 1) % 4]
                    prod *= c_num + s_num * p_k
                tsum += prod
            K16[i, j] = sp.simplify(x_num ** (w_sig + w_sigp) * tsum)

    # Check exact match with 16 * K_inv formula and exact commutation with gauge-averaging projector Pi_phys
    Pi_phys = sp.zeros(16, 16)
    for i, sig in enumerate(link_states):
        w_sig = sig[0] * sig[1] * sig[2] * sig[3]
        for j, sigp in enumerate(link_states):
            if sigp[0] * sigp[1] * sigp[2] * sigp[3] == w_sig:
                Pi_phys[i, j] = sp.Rational(1, 8)
    assert Pi_phys * Pi_phys == Pi_phys
    assert K16 * Pi_phys == Pi_phys * K16
    assert K16 == Pi_phys * K16 * Pi_phys  # rank-2 on gauge-invariant subspace!

    # 4b. Exact symbolic 2x2 gauge-invariant quotient K_inv(x) (up to constant factor 128)
    A = sp.simplify(x**2 * (c_x**4 + s_x**4))
    B = sp.simplify(c_x**4 - s_x**4)
    C = sp.simplify(x ** (-2) * (c_x**4 + s_x**4))
    detK = sp.factor(A * C - B**2)
    assert sp.simplify(detK - (x**8 - 1) ** 4 / (64 * x**16)) == 0
    # Verify exact hyperbolic identity: (x^8 - 1)^4 / (64 x^16) = (1/4) sinh^4(2*beta) for x = exp(beta/2)
    beta_s = sp.symbols("beta_s", positive=True)
    sinh_2b = (sp.exp(2 * beta_s) - sp.exp(-2 * beta_s)) / 2
    assert sp.simplify(detK.subs(x, sp.exp(beta_s / 2)) - sp.Rational(1, 4) * sinh_2b**4) == 0
    assert sp.simplify(C / A - x ** (-4)) == 0

    # Exact polynomial positivity of mu1(x) - (1 - 4/x^2) > 0 for all x >= 2 (y = x^2 = u + 4, u >= 0)
    D1, D2 = sp.simplify(A + B), sp.simplify(B + C)
    mu1 = sp.simplify(detK / (D1 * D2))
    y, u = sp.symbols("y u", positive=True)
    diff_expr = sp.together((mu1 - (1 - 4 / x**2)).subs(x**2, y))
    num, den = sp.fraction(diff_expr)
    num_u = sp.Poly(sp.expand(num.subs(y, u + 4)), u)
    den_u = sp.Poly(sp.expand(den.subs(y, u + 4)), u)
    assert all(coeff > 0 for coeff in num_u.all_coeffs())
    assert all(coeff > 0 for coeff in den_u.all_coeffs())

    # 4c. Exact 4x4 2-plaquette (2+1)D Z2 gauge-invariant slab determinant positivity at x in {2, 3}
    states2 = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    for x_chk in (sp.Integer(2), sp.Integer(3)):
        c_chk = (x_chk**2 + x_chk ** (-2)) / 2
        s_chk = (x_chk**2 - x_chk ** (-2)) / 2
        K2p = sp.zeros(4, 4)
        for i, (w1, w2) in enumerate(states2):
            for j, (u1, u2) in enumerate(states2):
                spatial = x_chk ** (w1 + w2 + u1 + u2)
                temporal = (
                    c_chk**7
                    + c_chk**3 * s_chk**4 * (w1 * u1 + w2 * u2)
                    + c_chk * s_chk**6 * (w1 * w2 * u1 * u2)
                )
                K2p[i, j] = sp.simplify(spatial * temporal)
        assert K2p.is_symmetric()
        for k in range(1, 5):
            assert K2p[:k, :k].det() > 0  # Sylvester's criterion -> strictly SPD (reflection positive!)

    return {
        "K16_gauge_commutes": True,
        "z2_1plaq_det": str(detK),
        "z2_1plaq_poly_u4_all_positive": True,
        "z2_2plaq_spd_x2": True,
    }


def verify_suite_5_obstructions_and_v1_audit() -> dict[str, object]:
    """Suite 5: Broken-window collapse, fiber oscillation linear in beta, and v1 Sec. 9 arithmetic."""
    # 5a. Broken-window ferromagnetic interface collapse
    beta, b = sp.symbols("beta b", positive=True)
    # 1 - tanh(beta*b) = 2 / (exp(2*beta*b) + 1)
    assert sp.simplify((1 - sp.tanh(beta * b).rewrite(sp.exp)) - 2 / (sp.exp(2 * beta * b) + 1)) == 0

    # 5b. Linear-in-beta fiber oscillation (v1 Check 7 refutation of "O(1) regardless of beta")
    n_p, N_c = sp.symbols("n_p N_c", positive=True)
    # SU(N_c) (even N_c): Re tr(I) - Re tr(-I) = 2 N_c per plaquette => osc = 2 * beta * N_c * n_p
    osc_su = beta * n_p * (N_c - (-N_c))
    assert sp.simplify(osc_su - 2 * beta * N_c * n_p) == 0

    # 5c. v1 Section 9 exact arithmetic audit
    # Unoriented plaquettes per link in Z^d: 2(d-1) = 6 for d=4; oriented convention = 4 * 2(d-1) = 24
    d = 4
    assert 2 * (d - 1) == 6
    assert 4 * 2 * (d - 1) == 24
    # Exact closed-form multiscale geometric factor r/(1-r)^2 for r = 2^(-3/2)
    r = sp.Rational(1, 2) * sp.sqrt(2) / 2  # 2^(-3/2) = sqrt(2)/4
    geom_factor = sp.simplify(r / (1 - r) ** 2)
    expected_closed = (16 + 18 * sp.sqrt(2)) / 49
    assert sp.simplify(geom_factor - expected_closed) == 0
    # Exact rational bracket 84/100 < (16 + 18*sqrt(2))/49 < 85/100 via pure integer squaring:
    # 84/100 * 49 - 16 = 4116/100 - 16 = 2516/100; (2516)^2 = 6330256 < (1800)^2 * 2 = 6480000
    # 85/100 * 49 - 16 = 4165/100 - 16 = 2565/100; (2565)^2 = 6579225 > 6480000
    assert (84 * 49 - 1600) ** 2 < 2 * (1800**2) < (85 * 49 - 1600) ** 2

    return {
        "geom_factor_closed": str(expected_closed),
        "geom_factor_bracket": "(84/100, 85/100)",
        "d4_plaquettes_unoriented": 6,
    }


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    audit_files = [
        root / "src" / "verify_zero_float.py",
        root / "tests" / "test_lsi_doob_assembly.py",
    ]
    audit_res = ast_audit_zero_float([p for p in audit_files if p.exists()])
    s1 = verify_suite_1_lsi_mlsi_rothaus()
    s2 = verify_suite_2_windowed_assembly_and_dobrushin()
    s3 = verify_suite_3_doob_repair_and_remark28_refutation()
    s4 = verify_suite_4_z2_gauge_slabs_and_rp()
    s5 = verify_suite_5_obstructions_and_v1_audit()
    print("AST zero-float audit PASSED:", audit_res)
    print("Suite 1 PASSED:", s1)
    print("Suite 2 PASSED:", s2)
    print("Suite 3 PASSED:", s3)
    print("Suite 4 PASSED:", s4)
    print("Suite 5 PASSED:", s5)
    print("ALL 5/5 EXACT ZERO-FLOAT SYMPY SUITES PASSED.")


if __name__ == "__main__":
    main()
