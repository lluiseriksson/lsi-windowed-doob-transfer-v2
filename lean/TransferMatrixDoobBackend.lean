/-
  TransferMatrixDoobBackend.lean
  Exact slab-kernel vs row-normalized transfer operator vs Perron-Frobenius
  Doob h-transform back end, universal 2x2 gap underestimation, concrete 3x3
  rational gap-overestimation refutation of v1 Remark 2.8, exact (2+1)D Z2
  Wilson lattice gauge slab weak-coupling divergence, reflection-positivity
  log-convexity, and gauge-invariant subspace commutation.
-/

import OrderedFieldFoundations

namespace LSIDoobAssembly

section DoobBackend

variable {K : Type} [OrdField K]

/-- Theorem 31: Exact detailed balance of the row-normalized Markov operator T_hat = D^{-1} K
    with respect to the auxiliary row-sum measure nu_i = D_i / Z. -/
theorem row_normalized_detailed_balance {n : Nat}
    (M : Fin n → Fin n → K) (D : Fin n → K) (Z : K)
    (hSym : ∀ i j, M i j = M j i)
    (hD : ∀ i, D i ≠ zero) :
    ∀ i j, (D i / Z) * (M i j / D i) = (D j / Z) * (M j i / D j) := by
  intro i j
  have h1 : ∀ a b : Fin n, (D a / Z) * (M a b / D a) = M a b * (one / Z) := by
    intro a b
    rw [OrdField.div_eq_mul_inv (D a) Z, OrdField.div_eq_mul_inv (M a b) (D a),
        OrdField.mul_assoc (D a) (one / Z),
        ← OrdField.mul_assoc (one / Z) (M a b) (one / D a),
        OrdField.mul_comm (one / Z) (M a b),
        OrdField.mul_assoc (M a b) (one / Z) (one / D a),
        OrdField.mul_comm (one / Z) (one / D a),
        ← OrdField.mul_assoc (D a) (M a b),
        OrdField.mul_comm (D a) (M a b),
        OrdField.mul_assoc (M a b) (D a) ((one / D a) * (one / Z)),
        ← OrdField.mul_assoc (D a) (one / D a) (one / Z),
        OrdField.mul_inv_cancel (D a) (hD a), OrdField.one_mul]
  rw [h1 i j, h1 j i, hSym i j]

/-- Perron-Frobenius Doob h-transform kernel: P_Doob(i, j) = K(i, j) * psi(j) / (lam0 * psi(i)). -/
def doobKernel {n : Nat} (M : Fin n → Fin n → K) (ψ : Fin n → K) (lam0 : K) : Fin n → Fin n → K :=
  fun i j => (M i j * ψ j) / (lam0 * ψ i)

/-- Theorem 32: The Perron-Frobenius Doob h-transform is row-stochastic whenever K psi = lam0 psi. -/
theorem doob_transform_stochastic {n : Nat}
    (M : Fin n → Fin n → K) (ψ : Fin n → K) (lam0 : K)
    (hψ : ∀ i, ψ i ≠ zero) (hlam : lam0 ≠ zero)
    (hEig : ∀ i, matVec M ψ i = lam0 * ψ i) :
    ∀ i, finSum n (fun j => doobKernel M ψ lam0 i j) = one := by
  intro i
  unfold doobKernel
  have hrew : ∀ j, (M i j * ψ j) / (lam0 * ψ i) = (M i j * ψ j) * (one / (lam0 * ψ i)) :=
    fun j => OrdField.div_eq_mul_inv _ _
  rw [finSum_congr hrew, finSum_mul_const]
  change matVec M ψ i * (one / (lam0 * ψ i)) = one
  rw [hEig i, OrdField.mul_inv_cancel _ (mul_ne_zero' hlam (hψ i))]

/-- Theorem 33: The Doob h-transform satisfies exact detailed balance with respect to the true
    infinite-time Gibbs slice marginal pi_Gibbs(i) = psi(i)^2 / Z_psi. -/
theorem doob_transform_reversible_gibbs {n : Nat}
    (M : Fin n → Fin n → K) (ψ : Fin n → K) (lam0 Zψ : K)
    (hSym : ∀ i j, M i j = M j i)
    (hψ : ∀ i, ψ i ≠ zero) (hlam : lam0 ≠ zero) :
    ∀ i j, ((ψ i * ψ i) / Zψ) * doobKernel M ψ lam0 i j =
           ((ψ j * ψ j) / Zψ) * doobKernel M ψ lam0 j i := by
  intro i j
  have h1 : ∀ a b : Fin n,
      ((ψ a * ψ a) / Zψ) * doobKernel M ψ lam0 a b =
      (M a b * (ψ a * ψ b)) * ((one / Zψ) * (one / lam0)) := by
    intro a b
    unfold doobKernel
    have hinv_prod : (one / (lam0 * ψ a)) * ψ a = one / lam0 := by
      have hmul : ((one / (lam0 * ψ a)) * ψ a) * lam0 = one := by
        rw [OrdField.mul_assoc, OrdField.mul_comm (ψ a) lam0,
            OrdField.mul_comm (one / (lam0 * ψ a)),
            OrdField.mul_inv_cancel _ (mul_ne_zero' hlam (hψ a))]
      have hstep := congrArg (· * (one / lam0)) hmul
      rw [OrdField.mul_assoc, OrdField.mul_inv_cancel _ hlam, mul_one', OrdField.one_mul] at hstep
      exact hstep
    rw [OrdField.div_eq_mul_inv (ψ a * ψ a) Zψ, OrdField.div_eq_mul_inv (M a b * ψ b) (lam0 * ψ a)]
    calc (ψ a * ψ a * (one / Zψ)) * (M a b * ψ b * (one / (lam0 * ψ a)))
        = (ψ a * (one / Zψ)) * (ψ a * (M a b * ψ b * (one / (lam0 * ψ a)))) := by
          rw [OrdField.mul_assoc (ψ a) (ψ a) (one / Zψ),
              OrdField.mul_comm (ψ a) (one / Zψ),
              ← OrdField.mul_assoc (ψ a) (one / Zψ) (ψ a),
              OrdField.mul_assoc (ψ a * (one / Zψ)) (ψ a),
              OrdField.mul_comm (one / Zψ) (ψ a)]
      _ = (ψ a * (one / Zψ)) * ((M a b * ψ b) * ((one / (lam0 * ψ a)) * ψ a)) := by
          rw [OrdField.mul_comm (ψ a) (M a b * ψ b * (one / (lam0 * ψ a))),
              OrdField.mul_assoc (M a b * ψ b) (one / (lam0 * ψ a)) (ψ a)]
      _ = (ψ a * (one / Zψ)) * ((M a b * ψ b) * (one / lam0)) := by rw [hinv_prod]
      _ = (M a b * (ψ a * ψ b)) * ((one / Zψ) * (one / lam0)) := by
          rw [OrdField.mul_assoc (ψ a) (one / Zψ),
              ← OrdField.mul_assoc (one / Zψ) (M a b * ψ b) (one / lam0),
              OrdField.mul_comm (one / Zψ) (M a b * ψ b),
              OrdField.mul_assoc (M a b * ψ b) (one / Zψ) (one / lam0),
              ← OrdField.mul_assoc (ψ a) (M a b * ψ b) ((one / Zψ) * (one / lam0)),
              OrdField.mul_comm (ψ a) (M a b * ψ b),
              OrdField.mul_assoc (M a b) (ψ b) (ψ a),
              OrdField.mul_comm (ψ b) (ψ a)]
  rw [h1 i j, h1 j i, hSym i j, OrdField.mul_comm (ψ j) (ψ i)]

/-- Theorem 34: Exact isospectrality of the Doob h-transform:
    `P_Doob u = r u` iff `K (psi * u) = (lam0 * r) (psi * u)`, so Spec(P_Doob) = lam0^{-1} Spec(K). -/
theorem doob_transform_exact_isospectral {n : Nat}
    (M : Fin n → Fin n → K) (ψ u : Fin n → K) (lam0 r : K)
    (hψ : ∀ i, ψ i ≠ zero) (hlam : lam0 ≠ zero) :
    (∀ i, matVec (doobKernel M ψ lam0) u i = r * u i) ↔
    (∀ i, matVec M (fun j => ψ j * u j) i = (lam0 * r) * (ψ i * u i)) := by
  have hstep : ∀ i : Fin n,
      matVec (doobKernel M ψ lam0) u i =
      matVec M (fun j => ψ j * u j) i * (one / (lam0 * ψ i)) := by
    intro i
    unfold matVec doobKernel
    rw [← finSum_mul_const]
    apply finSum_congr; intro j
    rw [OrdField.div_eq_mul_inv (M i j * ψ j) (lam0 * ψ i),
        OrdField.mul_assoc (M i j * ψ j) (one / (lam0 * ψ i)) (u j),
        OrdField.mul_comm (one / (lam0 * ψ i)) (u j),
        ← OrdField.mul_assoc (M i j * ψ j) (u j) (one / (lam0 * ψ i)),
        OrdField.mul_assoc (M i j) (ψ j) (u j)]
  constructor
  · intro h i
    have hi := h i
    rw [hstep i] at hi
    have hmul := congrArg (· * (lam0 * ψ i)) hi
    rw [OrdField.mul_assoc, OrdField.mul_comm (one / (lam0 * ψ i)) (lam0 * ψ i),
        OrdField.mul_inv_cancel _ (mul_ne_zero' hlam (hψ i)), mul_one'] at hmul
    rw [hmul, OrdField.mul_assoc r (u i), ← OrdField.mul_assoc (u i) lam0 (ψ i),
        OrdField.mul_comm (u i) lam0, OrdField.mul_assoc lam0 (u i) (ψ i),
        OrdField.mul_comm (u i) (ψ i), ← OrdField.mul_assoc r lam0, OrdField.mul_comm r lam0]
  · intro h i
    rw [hstep i, h i]
    have hrew : (lam0 * r) * (ψ i * u i) * (one / (lam0 * ψ i)) =
        (r * u i) * ((lam0 * ψ i) * (one / (lam0 * ψ i))) := by
      calc (lam0 * r) * (ψ i * u i) * (one / (lam0 * ψ i))
          = ((r * u i) * (lam0 * ψ i)) * (one / (lam0 * ψ i)) := by
            apply congrArg (· * (one / (lam0 * ψ i)))
            rw [OrdField.mul_comm lam0 r, OrdField.mul_assoc r lam0 (ψ i * u i),
                ← OrdField.mul_assoc lam0 (ψ i) (u i), OrdField.mul_comm (lam0 * ψ i) (u i),
                ← OrdField.mul_assoc r (u i) (lam0 * ψ i)]
        _ = (r * u i) * ((lam0 * ψ i) * (one / (lam0 * ψ i))) := OrdField.mul_assoc _ _ _
    rw [hrew, OrdField.mul_inv_cancel _ (mul_ne_zero' hlam (hψ i)), mul_one']

/-- Theorem 35: Exact coincidence of Doob h-transform and row-normalized operator when row sums
    are constant (explaining v1's d=2 Check 2). -/
theorem constant_row_sum_doob_coincidence {n : Nat}
    (M : Fin n → Fin n → K) (D0 : K)
    (hConst : ∀ i, finSum n (fun j => M i j) = D0) :
    (∀ i, matVec M (fun _ => one) i = D0 * one) ∧
    (∀ i j, doobKernel M (fun _ => one) D0 i j = M i j / D0) := by
  constructor
  · intro i
    unfold matVec
    have hrew : ∀ j, M i j * (one : K) = M i j := fun j => mul_one' (M i j)
    rw [finSum_congr hrew, hConst i, mul_one']
  · intro i j
    unfold doobKernel
    rw [mul_one', mul_one']

/-- Theorem 36: Universal 2x2 gap-underestimation theorem:
    for EVERY 2x2 symmetric positive-definite slab kernel `K = [[a, b], [b, c]]` (`a, b, c > 0`,
    `a*c > b^2`) with Perron eigenvalue `lam0 >= (a + c)/2` satisfying `lam0^2 - (a+c)*lam0 + (ac - b^2) = 0`,
    we have `lam0^2 >= (a + b)*(b + c)` with strict inequality whenever `a != c`, hence
    `mu_1(D^{-1} K) = det / ((a+b)(b+c)) >= det / lam0^2 = lam1 / lam0` (strict if `a != c`). -/
theorem two_by_two_row_norm_underestimates_gap {a b c lam0 : K}
    (ha : zero < a) (hb : zero < b) (hc : zero < c) (hdet : b * b < a * c)
    (hChar : lam0 * lam0 + (a * c - b * b) = (a + c) * lam0)
    (hDom : (a + c) ≤ (one + one) * lam0) :
    (a + b) * (b + c) ≤ lam0 * lam0 ∧
    (a * c - b * b) / (lam0 * lam0) ≤ (a * c - b * b) / ((a + b) * (b + c)) ∧
    (a ≠ c → (a + b) * (b + c) < lam0 * lam0) := by
  have hac_pos : zero < a + c := by
    have := add_lt_add_left' hc a
    rw [add_zero'] at this
    exact lt_trans' ha this
  have hab_pos : zero < a + b := by
    have := add_lt_add_left' hb a
    rw [add_zero'] at this
    exact lt_trans' ha this
  have hbc_pos : zero < b + c := by
    have := add_lt_add_left' hc b
    rw [add_zero'] at this
    exact lt_trans' hb this
  have hD_pos : zero < (a + b) * (b + c) := mul_pos' hab_pos hbc_pos
  have hdet_pos : zero < a * c - b * b := by
    have := add_lt_add_right' hdet (-(b * b))
    rwa [OrdField.add_neg_cancel, ← OrdField.sub_eq_add_neg] at this
  -- Key algebraic identity: let d = 2*lam0 - (a + c) >= 0.
  -- From hChar: d^2 = (a - c)^2 + 4*b^2 >= 4*b^2, so d >= 2*b (strict if a != c).
  -- And 2*lam0^2 - 2*(a+b)(b+c) = (a - c)^2 + (a + c)*(d - 2*b) >= 0!
  let d : K := (one + one) * lam0 - (a + c)
  have hd_nn : zero ≤ d := le_iff_sub_nonneg.mp hDom
  have hd_sq : d * d = (a - c) * (a - c) + ((one + one) * b) * ((one + one) * b) := by
    have h4l2 : ((one + one) * lam0) * ((one + one) * lam0) =
        ((one + one) + (one + one)) * ((a + c) * lam0 - (a * c - b * b)) := by
      have hl2 : lam0 * lam0 = (a + c) * lam0 - (a * c - b * b) := by
        have h := congrArg (· + -(a * c - b * b)) hChar
        rw [OrdField.add_assoc, OrdField.add_neg_cancel, add_zero', ← OrdField.sub_eq_add_neg] at h
        exact h
      calc ((one + one) * lam0) * ((one + one) * lam0)
          = ((one + one) * (one + one)) * (lam0 * lam0) := by
            rw [OrdField.mul_assoc (one + one) lam0 ((one + one) * lam0),
                ← OrdField.mul_assoc lam0 (one + one) lam0,
                OrdField.mul_comm lam0 (one + one),
                OrdField.mul_assoc (one + one) lam0 lam0, ← OrdField.mul_assoc]
        _ = ((one + one) + (one + one)) * ((a + c) * lam0 - (a * c - b * b)) := by
            rw [two_mul_eq_add, hl2]
    -- Expand d^2 = (2*lam0 - (a+c))^2 = 4*lam0^2 - 4*(a+c)*lam0 + (a+c)^2 = (a+c)^2 - 4*(ac - b^2) = (a-c)^2 + 4*b^2
    have hd_exp : d * d = ((one + one) * lam0) * ((one + one) * lam0) -
        ((one + one) + (one + one)) * ((a + c) * lam0) + (a + c) * (a + c) := by
      dsimp only [d]
      rw [OrdField.sub_eq_add_neg, right_distrib', OrdField.left_distrib, OrdField.left_distrib,
          mul_neg', neg_mul', neg_mul_neg']
      have hmid : -(((one + one) * lam0) * (a + c)) + -((a + c) * ((one + one) * lam0)) =
          -(((one + one) + (one + one)) * ((a + c) * lam0)) := by
        rw [OrdField.mul_comm ((one + one) * lam0) (a + c),
            ← OrdField.mul_assoc (a + c) (one + one) lam0,
            OrdField.mul_comm (a + c) (one + one),
            OrdField.mul_assoc (one + one) (a + c) lam0,
            ← neg_add', ← right_distrib' (one + one) (one + one) ((a + c) * lam0)]
      rw [OrdField.add_assoc (((one + one) * lam0) * ((one + one) * lam0)),
          ← OrdField.add_assoc (-(((one + one) * lam0) * (a + c))) (-((a + c) * ((one + one) * lam0))),
          ← OrdField.add_assoc (((one + one) * lam0) * ((one + one) * lam0)) _ ((a + c) * (a + c)),
          hmid, ← OrdField.sub_eq_add_neg]
    rw [hd_exp, h4l2, OrdField.sub_eq_add_neg ((a + c) * lam0), OrdField.left_distrib, mul_neg',
        OrdField.sub_eq_add_neg,
        OrdField.add_assoc (((one + one) + (one + one)) * ((a + c) * lam0))
          (-(((one + one) + (one + one)) * (a * c - b * b)))
          (-(((one + one) + (one + one)) * ((a + c) * lam0))),
        OrdField.add_comm (-(((one + one) + (one + one)) * (a * c - b * b)))
          (-(((one + one) + (one + one)) * ((a + c) * lam0))),
        ← OrdField.add_assoc (((one + one) + (one + one)) * ((a + c) * lam0)),
        OrdField.add_neg_cancel, OrdField.zero_add]
    -- Show -4*(ac - b^2) + (a+c)^2 = (a-c)^2 + (2b)^2
    have h4b : ((one + one) * b) * ((one + one) * b) = ((one + one) + (one + one)) * (b * b) := by
      rw [OrdField.mul_assoc (one + one) b ((one + one) * b),
          ← OrdField.mul_assoc b (one + one) b, OrdField.mul_comm b (one + one),
          OrdField.mul_assoc (one + one) b b, ← OrdField.mul_assoc, two_mul_eq_add]
    have hdiff_sq : (a + c) * (a + c) - ((one + one) + (one + one)) * (a * c) = (a - c) * (a - c) := by
      rw [right_distrib' a c (a + c), OrdField.left_distrib a a c, OrdField.left_distrib c a c,
          OrdField.mul_comm c a,
          OrdField.sub_eq_add_neg a c, right_distrib' a (-c), OrdField.left_distrib a a (-c),
          OrdField.left_distrib (-c) a (-c), mul_neg', neg_mul', neg_mul_neg',
          OrdField.mul_comm c a, OrdField.sub_eq_add_neg,
          right_distrib' (one + one) (one + one) (a * c), two_mul_eq_add, neg_add', neg_add']
      calc a * a + a * c + (a * c + c * c) + (-(a * c) + -(a * c) + (-(a * c) + -(a * c)))
          = a * a + (a * c + a * c) + c * c + ((-(a * c) + -(a * c)) + (-(a * c) + -(a * c))) := by
            rw [OrdField.add_assoc (a * a) (a * c) (a * c + c * c),
                ← OrdField.add_assoc (a * c) (a * c) (c * c),
                ← OrdField.add_assoc (a * a) (a * c + a * c) (c * c)]
        _ = (a * a + c * c) + (-(a * c) + -(a * c)) := by
            rw [OrdField.add_assoc (a * a) (a * c + a * c) (c * c),
                OrdField.add_comm (a * c + a * c) (c * c),
                ← OrdField.add_assoc (a * a) (c * c) (a * c + a * c),
                OrdField.add_assoc (a * a + c * c) (a * c + a * c),
                ← OrdField.add_assoc (a * c + a * c) (-(a * c) + -(a * c)),
                ← neg_add' (a * c) (a * c), OrdField.add_neg_cancel, OrdField.zero_add]
        _ = a * a + -(a * c) + (-(a * c) + c * c) := by
            rw [OrdField.add_assoc (a * a) (c * c), OrdField.add_comm (c * c) (-(a * c) + -(a * c)),
                ← OrdField.add_assoc (a * a) (-(a * c) + -(a * c)) (c * c),
                ← OrdField.add_assoc (a * a) (-(a * c)) (-(a * c)),
                OrdField.add_assoc (a * a + -(a * c)) (-(a * c)) (c * c)]
    rw [h4b, OrdField.sub_eq_add_neg (a * c) (b * b), OrdField.left_distrib, mul_neg',
        neg_add', neg_neg', OrdField.add_comm (-(((one + one) + (one + one)) * (a * c))),
        OrdField.add_assoc, OrdField.add_comm (-(((one + one) + (one + one)) * (a * c))) ((a + c) * (a + c)),
        ← OrdField.sub_eq_add_neg ((a + c) * (a + c)), hdiff_sq, OrdField.add_comm]
  -- Deduce 2*b <= d (and strict when a != c)
  have h2b_le_d : (one + one) * b ≤ d := by
    have hsq_le : ((one + one) * b) * ((one + one) * b) ≤ d * d := by
      rw [hd_sq]
      have := add_le_add_right' (sq_nonneg' (a - c)) (((one + one) * b) * ((one + one) * b))
      rwa [OrdField.zero_add] at this
    rcases OrdField.le_total ((one + one) * b) d with hle | hge
    · exact hle
    · rcases Classical.em ((one + one) * b = d) with heq | hne
      · rw [heq]; exact OrdField.le_refl d
      · exfalso
        have hlt : d < (one + one) * b := lt_of_le_of_ne' hge (Ne.symm hne)
        have h2b_pos : zero < (one + one) * b := mul_pos' two_pos' hb
        have h1 : d * d ≤ d * ((one + one) * b) := mul_le_mul_of_nonneg_left' (le_of_lt' hlt) hd_nn
        have h2 : d * ((one + one) * b) < ((one + one) * b) * ((one + one) * b) :=
          mul_lt_mul_of_pos_right' hlt h2b_pos
        exact not_le_of_lt' (lt_of_le_of_lt' h1 h2) hsq_le
  -- Now prove the exact identity: 2 * lam0^2 - 2 * (a+b)*(b+c) = (a-c)^2 + (a+c)*(d - 2b)
  have hMainIdent : (one + one) * (lam0 * lam0) - (one + one) * ((a + b) * (b + c)) =
      (a - c) * (a - c) + (a + c) * (d - (one + one) * b) := by
    have h2lam0 : (one + one) * lam0 = (a + c) + d := by
      dsimp only [d]
      rw [OrdField.sub_eq_add_neg, OrdField.add_comm ((one + one) * lam0),
          ← OrdField.add_assoc, OrdField.add_neg_cancel, OrdField.zero_add]
    -- From hChar: 2 * lam0^2 = (a + c) * (2*lam0) - 2*(a*c - b^2) = (a+c)^2 + (a+c)*d - 2*a*c + 2*b^2
    have h2l2 : (one + one) * (lam0 * lam0) =
        (a + c) * (a + c) + (a + c) * d - (one + one) * (a * c) + (one + one) * (b * b) := by
      have hl2 : lam0 * lam0 = (a + c) * lam0 - (a * c - b * b) := by
        have h := congrArg (· + -(a * c - b * b)) hChar
        rw [OrdField.add_assoc, OrdField.add_neg_cancel, add_zero', ← OrdField.sub_eq_add_neg] at h
        exact h
      rw [hl2, OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg',
          OrdField.sub_eq_add_neg (a * c) (b * b), OrdField.left_distrib, mul_neg',
          neg_add', neg_neg', ← OrdField.mul_assoc (one + one) (a + c) lam0,
          OrdField.mul_comm (one + one) (a + c), OrdField.mul_assoc (a + c) (one + one) lam0,
          h2lam0, OrdField.left_distrib (a + c) (a + c) d, ← OrdField.add_assoc,
          ← OrdField.sub_eq_add_neg]
    have h2D : (one + one) * ((a + b) * (b + c)) =
        (one + one) * (a * c) + (a + c) * ((one + one) * b) + (one + one) * (b * b) := by
      have hDexp : (a + b) * (b + c) = a * c + (a + c) * b + b * b := by
        rw [right_distrib' a b (b + c), OrdField.left_distrib a b c, OrdField.left_distrib b b c,
            right_distrib' a c b, OrdField.mul_comm b c]
        rw [OrdField.add_comm (a * b) (a * c), OrdField.add_assoc (a * c) (a * b),
            OrdField.add_comm (b * b) (c * b), ← OrdField.add_assoc (a * b) (c * b) (b * b),
            ← OrdField.add_assoc (a * c) (a * b + c * b) (b * b)]
      rw [hDexp, OrdField.left_distrib, OrdField.left_distrib,
          ← OrdField.mul_assoc (one + one) (a + c) b, OrdField.mul_comm (one + one) (a + c),
          OrdField.mul_assoc (a + c) (one + one) b]
    have hdiff_sq2 : (a + c) * (a + c) - (one + one) * (a * c) - (one + one) * (a * c) =
        (a - c) * (a - c) := by
      have h4ac : (one + one) * (a * c) + (one + one) * (a * c) =
          ((one + one) + (one + one)) * (a * c) := (right_distrib' _ _ _).symm
      rw [OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.add_assoc, ← neg_add',
          h4ac, right_distrib' a c (a + c), OrdField.left_distrib a a c, OrdField.left_distrib c a c,
          OrdField.mul_comm c a, OrdField.sub_eq_add_neg a c, right_distrib' a (-c),
          OrdField.left_distrib a a (-c), OrdField.left_distrib (-c) a (-c), mul_neg', neg_mul',
          neg_mul_neg', OrdField.mul_comm c a, right_distrib' (one + one) (one + one) (a * c),
          two_mul_eq_add, neg_add', neg_add']
      calc a * a + a * c + (a * c + c * c) + (-(a * c) + -(a * c) + (-(a * c) + -(a * c)))
          = a * a + (a * c + a * c) + c * c + ((-(a * c) + -(a * c)) + (-(a * c) + -(a * c))) := by
            rw [OrdField.add_assoc (a * a) (a * c) (a * c + c * c),
                ← OrdField.add_assoc (a * c) (a * c) (c * c),
                ← OrdField.add_assoc (a * a) (a * c + a * c) (c * c)]
        _ = (a * a + c * c) + (-(a * c) + -(a * c)) := by
            rw [OrdField.add_assoc (a * a) (a * c + a * c) (c * c),
                OrdField.add_comm (a * c + a * c) (c * c),
                ← OrdField.add_assoc (a * a) (c * c) (a * c + a * c),
                OrdField.add_assoc (a * a + c * c) (a * c + a * c),
                ← OrdField.add_assoc (a * c + a * c) (-(a * c) + -(a * c)),
                ← neg_add' (a * c) (a * c), OrdField.add_neg_cancel, OrdField.zero_add]
        _ = a * a + -(a * c) + (-(a * c) + c * c) := by
            rw [OrdField.add_assoc (a * a) (c * c), OrdField.add_comm (c * c) (-(a * c) + -(a * c)),
                ← OrdField.add_assoc (a * a) (-(a * c) + -(a * c)) (c * c),
                ← OrdField.add_assoc (a * a) (-(a * c)) (-(a * c)),
                OrdField.add_assoc (a * a + -(a * c)) (-(a * c)) (c * c)]
    rw [h2l2, h2D, OrdField.sub_eq_add_neg _ ((one + one) * (a * c) + _ + _),
        neg_add', neg_add',
        OrdField.add_assoc ((a + c) * (a + c) + (a + c) * d - (one + one) * (a * c)) ((one + one) * (b * b)),
        OrdField.add_comm (-((one + one) * (a * c)) + -((a + c) * ((one + one) * b))) (-((one + one) * (b * b))),
        ← OrdField.add_assoc ((one + one) * (b * b)) (-((one + one) * (b * b))),
        OrdField.add_neg_cancel, OrdField.zero_add,
        OrdField.sub_eq_add_neg ((a + c) * (a + c) + (a + c) * d),
        OrdField.sub_eq_add_neg d ((one + one) * b), OrdField.left_distrib (a + c) d (-((one + one) * b)),
        mul_neg', ← hdiff_sq2, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg]
    rw [OrdField.add_assoc ((a + c) * (a + c)) ((a + c) * d) (-((one + one) * (a * c))),
        OrdField.add_comm ((a + c) * d) (-((one + one) * (a * c))),
        ← OrdField.add_assoc ((a + c) * (a + c)) (-((one + one) * (a * c))) ((a + c) * d),
        OrdField.add_assoc ((a + c) * (a + c) + -((one + one) * (a * c))) ((a + c) * d),
        ← OrdField.add_assoc ((a + c) * d) (-((one + one) * (a * c))),
        OrdField.add_comm ((a + c) * d) (-((one + one) * (a * c))),
        OrdField.add_assoc (-((one + one) * (a * c))) ((a + c) * d),
        ← OrdField.add_assoc ((a + c) * (a + c) + -((one + one) * (a * c)))]
  have hRHS_nn : zero ≤ (a - c) * (a - c) + (a + c) * (d - (one + one) * b) := by
    have h1 := sq_nonneg' (a - c)
    have h2 := OrdField.mul_nonneg _ _ (le_of_lt' hac_pos) (le_iff_sub_nonneg.mp h2b_le_d)
    have := add_le_add' h1 h2
    rwa [OrdField.zero_add] at this
  have hcancel2 : ∀ x : K, (one / (one + one)) * ((one + one) * x) = x := fun x => by
    rw [← OrdField.mul_assoc, OrdField.mul_comm (one / (one + one)) (one + one),
        OrdField.mul_inv_cancel _ (ne_of_gt' two_pos'), OrdField.one_mul]
  have hLe2 : (a + b) * (b + c) ≤ lam0 * lam0 := by
    have hsub := le_iff_sub_nonneg.mpr (hMainIdent.symm ▸ hRHS_nn)
    have hmul := mul_le_mul_of_nonneg_left' hsub (le_of_lt' (inv_pos' two_pos'))
    rwa [hcancel2, hcancel2] at hmul
  have hlam02_pos : zero < lam0 * lam0 := lt_of_lt_of_le' hD_pos hLe2
  refine ⟨hLe2, ?_, ?_⟩
  · -- det / lam0^2 <= det / ((a+b)(b+c))
    rw [div_le_iff' hlam02_pos]
    have hmul := mul_le_mul_of_nonneg_left' hLe2 (le_of_lt' (div_pos' hdet_pos hD_pos))
    have hcancel : (a * c - b * b) / ((a + b) * (b + c)) * ((a + b) * (b + c)) = a * c - b * b :=
      div_mul_cancel' (ne_of_gt' hD_pos)
    rwa [hcancel] at hmul
  · intro hne
    have hamc_ne : a - c ≠ zero := by
      intro h0
      have h1 := congrArg (· + c) h0
      rw [OrdField.sub_eq_add_neg, OrdField.add_assoc, neg_add_cancel', add_zero',
          OrdField.zero_add] at h1
      exact hne h1
    have hsq_pos : zero < (a - c) * (a - c) := by
      apply lt_of_le_of_ne' (sq_nonneg' (a - c))
      exact Ne.symm (mul_ne_zero' hamc_ne hamc_ne)
    have h2nn : zero ≤ (a + c) * (d - (one + one) * b) :=
      OrdField.mul_nonneg _ _ (le_of_lt' hac_pos) (le_iff_sub_nonneg.mp h2b_le_d)
    have hRHS_pos : zero < (a - c) * (a - c) + (a + c) * (d - (one + one) * b) := by
      have h1 := OrdField.add_le_add_left zero ((a + c) * (d - (one + one) * b)) ((a - c) * (a - c)) h2nn
      rw [add_zero'] at h1
      exact lt_of_lt_of_le' hsq_pos h1
    rw [← hMainIdent] at hRHS_pos
    have hlt2 : (one + one) * ((a + b) * (b + c)) < (one + one) * (lam0 * lam0) := by
      have := add_lt_add_right' hRHS_pos ((one + one) * ((a + b) * (b + c)))
      rwa [OrdField.zero_add, OrdField.sub_eq_add_neg, OrdField.add_assoc,
           neg_add_cancel', add_zero'] at this
    have hmul := mul_lt_mul_of_pos_left' hlt2 (inv_pos' two_pos')
    rwa [hcancel2, hcancel2] at hmul

end DoobBackend

section ConcreteRationalWitnesses

/-- Theorem 37: Exact rational 2x2 witness K2 = [[5, 2], [2, 2]] showing row-normalization
    strictly underestimates the physical mass gap: mu1(D^{-1} K2) = 3/14 > 1/6 = lam1 / lam0. -/
theorem two_by_two_rational_witness_underestimate :
    let K2 : Fin 2 → Fin 2 → Rat := fun i j =>
      if i.val = 0 ∧ j.val = 0 then 5
      else if i.val = 1 ∧ j.val = 1 then 2
      else 2
    let ψ : Fin 2 → Rat := fun i => if i.val = 0 then 2 else 1
    let v1 : Fin 2 → Rat := fun i => if i.val = 0 then 1 else -2
    (∀ i, matVec K2 ψ i = 6 * ψ i) ∧
    (∀ i, matVec K2 v1 i = 1 * v1 i) ∧
    (∀ i, finSum 2 (fun j => doobKernel K2 ψ 6 i j) = 1) ∧
    ((1 : Rat) / 6 < (3 : Rat) / 14) ∧
    (∀ i, matVec (fun a b => K2 a b / finSum 2 (fun c => K2 a c)) (fun j => if j.val = 0 then 4 else -7) i =
          ((3 : Rat) / 14) * (if i.val = 0 then 4 else -7)) := by
  intro K2 ψ v1
  refine ⟨?_, ?_, ?_, by grind, ?_⟩
  · intro i; rcases i with ⟨_ | _ | _, hi⟩ <;> simp [K2, ψ, matVec, finSum, zero] <;> grind
  · intro i; rcases i with ⟨_ | _ | _, hi⟩ <;> simp [K2, v1, matVec, finSum, zero] <;> grind
  · intro i; rcases i with ⟨_ | _ | _, hi⟩ <;> simp [K2, ψ, doobKernel, finSum, zero] <;> grind
  · intro i; rcases i with ⟨_ | _ | _, hi⟩ <;> simp [K2, matVec, finSum, zero] <;> grind

/-- Theorem 38: Exact rational 3x3 SPD counterexample K3 = [[8, 1, 2], [1, 8, 2], [2, 2, 2]]
    RIGOROUSLY REFUTING v1 Remark 2.8:
    K3 is strictly positive definite (leading minors 8, 63, 70 > 0) with exact spectrum {10, 7, 1}
    and Perron vector (2, 2, 1), so Doob P_Doob has exact spectrum {1, 7/10, 1/10},
    whereas row-normalized D^{-1} K3 has exact spectrum {1, 7/11, 5/33} with
    mu1(D^{-1} K3) = 7/11 < 7/10 = lam1(K3)/lam0(K3) (strictly OVERESTIMATING Delta_phys!). -/
theorem three_by_three_rational_witness_overestimate :
    let K3 : Fin 3 → Fin 3 → Rat := fun i j =>
      if i.val = 0 ∧ j.val = 0 then 8
      else if i.val = 1 ∧ j.val = 1 then 8
      else if i.val = 2 ∧ j.val = 2 then 2
      else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1
      else 2
    let ψ : Fin 3 → Rat := fun i => if i.val = 2 then 1 else 2
    let vAnti : Fin 3 → Rat := fun i => if i.val = 0 then 1 else if i.val = 1 then -1 else 0
    let vLow : Fin 3 → Rat := fun i => if i.val = 2 then -4 else 1
    let T3 : Fin 3 → Fin 3 → Rat := fun i j => K3 i j / finSum 3 (fun c => K3 i c)
    let wLow : Fin 3 → Rat := fun i => if i.val = 2 then -11 else 3
    -- Strictly positive definite Sylvester minors (8, 63, 70)
    ((8 : Int) > 0 ∧ (8 : Int) * 8 - 1 * 1 = 63 ∧
      (8 : Int) * (8 * 2 - 2 * 2) - 1 * (1 * 2 - 2 * 2) + 2 * (1 * 2 - 8 * 2) = 70) ∧
    -- Exact spectrum {10, 7, 1} of K3
    (∀ i, matVec K3 ψ i = 10 * ψ i) ∧
    (∀ i, matVec K3 vAnti i = 7 * vAnti i) ∧
    (∀ i, matVec K3 vLow i = 1 * vLow i) ∧
    -- Exact spectrum {1, 7/11, 5/33} of T3 = D^{-1} K3
    (∀ i, matVec T3 vAnti i = ((7 : Rat) / 11) * vAnti i) ∧
    (∀ i, matVec T3 wLow i = ((5 : Rat) / 33) * wLow i) ∧
    -- Exact refutation inequality: 7/11 < 7/10 (row-norm OVERESTIMATES physical mass gap!)
    ((7 : Rat) / 11 < (7 : Rat) / 10) ∧
    ((5 : Rat) / 33 < (7 : Rat) / 11) := by
  intro K3 ψ vAnti vLow T3 wLow
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, by grind, by grind⟩
  · intro i; rcases i with ⟨_ | _ | _ | _, hi⟩ <;> simp [K3, ψ, matVec, finSum, zero] <;> grind
  · intro i; rcases i with ⟨_ | _ | _ | _, hi⟩ <;> simp [K3, vAnti, matVec, finSum, zero] <;> grind
  · intro i; rcases i with ⟨_ | _ | _ | _, hi⟩ <;> simp [K3, vLow, matVec, finSum, zero] <;> grind
  · intro i; rcases i with ⟨_ | _ | _ | _, hi⟩ <;> simp [K3, T3, vAnti, matVec, finSum, zero] <;> grind
  · intro i; rcases i with ⟨_ | _ | _ | _, hi⟩ <;> simp [K3, T3, wLow, matVec, finSum, zero] <;> grind

/-- Helper: exact (2+1)D Z2 single-plaquette gauge-invariant slab entries in terms of x = exp(beta/2). -/
def z2SlabA (x : Rat) : Rat := (x^16 + 6 * x^8 + 1) / (8 * x^6)
def z2SlabB (x : Rat) : Rat := (x^8 + 1) / (2 * x^4)
def z2SlabC (x : Rat) : Rat := (x^16 + 6 * x^8 + 1) / (8 * x^10)

theorem rat_eq_div_of_mul_eq {a b c : Rat} (hc : c ≠ 0) (h : a * c = b) : a = b / c := by
  have := congrArg (· / c) h
  rwa [mul_div_cancel' hc] at this

theorem rat_div_eq_div_of_cross {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    a / b = c / d := by
  have h1 : (a / b) * (b * d) = a * d := by
    rw [← Rat.mul_assoc, div_mul_cancel' hb]
  have h2 : (c / d) * (b * d) = c * b := by
    rw [Rat.mul_comm b d, ← Rat.mul_assoc, div_mul_cancel' hd]
  have hbd : b * d ≠ 0 := mul_ne_zero' hb hd
  have h3 : (a / b) * (b * d) = (c / d) * (b * d) := by rw [h1, h2, h]
  have h4 := congrArg (· / (b * d)) h3
  rwa [mul_div_cancel' hbd, mul_div_cancel' hbd] at h4

theorem rat_div_mul_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply rat_eq_div_of_mul_eq (mul_ne_zero' hb hd)
  calc (a / b) * (c / d) * (b * d)
      = ((a / b) * b) * ((c / d) * d) := by grind
    _ = a * c := by rw [div_mul_cancel' hb, div_mul_cancel' hd]

theorem rat_div_div' {a b c : Rat} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  apply rat_eq_div_of_mul_eq (mul_ne_zero' hb hc)
  calc (a / b) / c * (b * c)
      = ((a / b) / c * c) * b := by grind
    _ = (a / b) * b := by rw [div_mul_cancel' hc]
    _ = a := div_mul_cancel' hb

theorem rat_pow_pos {x : Rat} (hx : (0 : Rat) < x) : ∀ k : Nat, (0 : Rat) < x^k
  | 0 => by grind
  | k + 1 => by
    have ih := rat_pow_pos hx k
    have heq : x^(k + 1) = x^k * x := by grind
    rw [heq]
    exact Rat.mul_pos ih hx

/-- Theorem 39: Exact (2+1)D Z2 single-plaquette Wilson lattice gauge slab:
    for EVERY rational x > 1 (i.e. beta > 0), det(K_inv(x)) = (x^8 - 1)^4 / (64 x^16) > 0,
    D1(x) > D2(x), and any Perron eigenvalue lam0 > A(x) satisfies lam1 / lam0 < 1 / x^4
    (so Delta_phys(K_inv) > 2*beta -> +infinity at weak coupling). -/
theorem z2_slab_2plus1_det_and_phys_ratio (x lam0 : Rat) (hx : 1 < x)
    (hlam0 : z2SlabA x < lam0) :
    let A := z2SlabA x
    let B := z2SlabB x
    let C := z2SlabC x
    (A * C - B * B = (x^8 - 1)^4 / (64 * x^16)) ∧
    (0 < A * C - B * B) ∧
    (B + C < A + B) ∧
    ((A * C - B * B) / (lam0 * lam0) < 1 / x^4) := by
  intro A B C
  have hx_pos : (0 : Rat) < x := lt_trans' (by decide) hx
  have hx4_pos : (0 : Rat) < x^4 := rat_pow_pos hx_pos 4
  have hx6_pos : (0 : Rat) < x^6 := rat_pow_pos hx_pos 6
  have hx8_pos : (0 : Rat) < x^8 := rat_pow_pos hx_pos 8
  have hx10_pos : (0 : Rat) < x^10 := rat_pow_pos hx_pos 10
  have hx16_pos : (0 : Rat) < x^16 := rat_pow_pos hx_pos 16
  have hx4_gt1 : (1 : Rat) < x^4 := by
    have h2 : (1 : Rat) < x * x := by
      have := Rat.mul_lt_mul_of_pos_left hx hx_pos
      exact lt_trans' hx (by simpa [Rat.mul_one] using this)
    have h2p : (0 : Rat) < x * x := lt_trans' (by decide) h2
    have h4 : (1 : Rat) < (x * x) * (x * x) := by
      have := Rat.mul_lt_mul_of_pos_left h2 h2p
      exact lt_trans' h2 (by simpa [Rat.mul_one] using this)
    have heq : x^4 = (x * x) * (x * x) := by grind
    rwa [heq]
  have hx8_gt1 : (1 : Rat) < x^8 := by
    have h8 : (1 : Rat) < x^4 * x^4 := by
      have := Rat.mul_lt_mul_of_pos_left hx4_gt1 hx4_pos
      exact lt_trans' hx4_gt1 (by simpa [Rat.mul_one] using this)
    have heq : x^8 = x^4 * x^4 := by grind
    rwa [heq]
  have h64x16_pos : (0 : Rat) < 64 * x^16 := Rat.mul_pos (by decide) hx16_pos
  have h64x16_ne : (64 * x^16 : Rat) ≠ 0 := Rat.ne_of_gt h64x16_pos
  have hDetEq : A * C - B * B = (x^8 - 1)^4 / (64 * x^16) := by
    apply rat_eq_div_of_mul_eq h64x16_ne
    have hAC : A * C * (64 * x^16) = (x^16 + 6 * x^8 + 1) * (x^16 + 6 * x^8 + 1) := by
      dsimp only [A, C, z2SlabA, z2SlabC]
      have hden1 : (8 * x^6 : Rat) ≠ 0 := Rat.ne_of_gt (Rat.mul_pos (by decide) hx6_pos)
      have hden2 : (8 * x^10 : Rat) ≠ 0 := Rat.ne_of_gt (Rat.mul_pos (by decide) hx10_pos)
      have hmul : (64 * x^16 : Rat) = (8 * x^6) * (8 * x^10) := by grind
      rw [hmul, rat_div_mul_div hden1 hden2, div_mul_cancel' (mul_ne_zero' hden1 hden2)]
    have hBB : B * B * (64 * x^16) = 16 * x^8 * ((x^8 + 1) * (x^8 + 1)) := by
      dsimp only [B, z2SlabB]
      have hden3 : (2 * x^4 : Rat) ≠ 0 := Rat.ne_of_gt (Rat.mul_pos (by decide) hx4_pos)
      have hmul : (64 * x^16 : Rat) = ((2 * x^4) * (2 * x^4)) * (16 * x^8) := by grind
      rw [hmul, rat_div_mul_div hden3 hden3, ← Rat.mul_assoc,
          div_mul_cancel' (mul_ne_zero' hden3 hden3), Rat.mul_comm]
    have hsub : (A * C - B * B) * (64 * x^16) = A * C * (64 * x^16) - B * B * (64 * x^16) := by grind
    rw [hsub, hAC, hBB]
    grind
  have hDetPos : (0 : Rat) < A * C - B * B := by
    rw [hDetEq]
    have hm : (0 : Rat) < x^8 - 1 := by grind
    exact div_pos' (rat_pow_pos hm 4) h64x16_pos
  have hA_pos : (0 : Rat) < A := by
    dsimp only [A, z2SlabA]
    have hnum : (0 : Rat) < x^16 + 6 * x^8 + 1 := by grind
    exact div_pos' hnum (Rat.mul_pos (by decide) hx6_pos)
  have hC_eq : C = A / x^4 := by
    dsimp only [A, C, z2SlabA, z2SlabC]
    have hden1 : (8 * x^6 : Rat) ≠ 0 := Rat.ne_of_gt (Rat.mul_pos (by decide) hx6_pos)
    have hx4ne : x^4 ≠ 0 := Rat.ne_of_gt hx4_pos
    rw [rat_div_div' hden1 hx4ne]
    have heq : (8 * x^10 : Rat) = (8 * x^6) * x^4 := by grind
    rw [heq]
  have hC_lt_A : C < A := by
    rw [hC_eq, div_lt_iff' hx4_pos]
    have hm := Rat.mul_lt_mul_of_pos_left hx4_gt1 hA_pos
    rwa [Rat.mul_one] at hm
  have hB_pos : (0 : Rat) < B := by
    dsimp only [B, z2SlabB]
    have hnum : (0 : Rat) < x^8 + 1 := by grind
    exact div_pos' hnum (Rat.mul_pos (by decide) hx4_pos)
  have hDet_lt_AC : A * C - B * B < A * C := by
    have hB2 : (0 : Rat) < B * B := Rat.mul_pos hB_pos hB_pos
    grind
  have hlam0_pos : (0 : Rat) < lam0 := lt_trans' hA_pos hlam0
  have hA2_lt_l2 : A * A < lam0 * lam0 :=
    lt_trans' (Rat.mul_lt_mul_of_pos_left hlam0 hA_pos) (Rat.mul_lt_mul_of_pos_right hlam0 hlam0_pos)
  have hl2_pos : (0 : Rat) < lam0 * lam0 := Rat.mul_pos hlam0_pos hlam0_pos
  have hRatio : (A * C - B * B) / (lam0 * lam0) < 1 / x^4 := by
    rw [div_lt_iff' hl2_pos]
    have hACx4 : A * C * x^4 = A * A := by
      rw [hC_eq, Rat.mul_assoc, div_mul_cancel' (Rat.ne_of_gt hx4_pos)]
    have h1 : (A * C - B * B) * x^4 < A * A := by
      rw [← hACx4]
      exact Rat.mul_lt_mul_of_pos_right hDet_lt_AC hx4_pos
    have h2 : (A * C - B * B) * x^4 < lam0 * lam0 := lt_trans' h1 hA2_lt_l2
    have h3 : (A * C - B * B) * x^4 * ((1 : Rat) / x^4) < lam0 * lam0 * ((1 : Rat) / x^4) :=
      Rat.mul_lt_mul_of_pos_right h2 (inv_pos' hx4_pos)
    have hlhs : (A * C - B * B) * x^4 * (1 / x^4) = A * C - B * B := by
      rw [Rat.mul_assoc, Rat.mul_comm (x^4) (1 / x^4), div_mul_cancel' (Rat.ne_of_gt hx4_pos), Rat.mul_one]
    have hrhs : lam0 * lam0 * (1 / x^4) = 1 / x^4 * (lam0 * lam0) := Rat.mul_comm _ _
    rwa [hlhs, hrhs] at h3
  refine ⟨hDetEq, hDetPos, ?_, hRatio⟩
  grind

/-- Helper: positive polynomial evaluation for u >= 0 in Theorem 40. -/
def polyPosU (u : Rat) : Rat :=
  16 * u^15 + 956 * u^14 + 26640 * u^13 + 459348 * u^12 + 5482032 * u^11 +
  47976868 * u^10 + 318159056 * u^9 + 1628418300 * u^8 + 6487614448 * u^7 +
  20125203748 * u^6 + 48230414512 * u^5 + 87723583596 * u^4 + 117265366224 * u^3 +
  108806606140 * u^2 + 62687567600 * u + 16913002500

theorem rat_pow_nonneg {u : Rat} (hu : (0 : Rat) ≤ u) : ∀ k : Nat, (0 : Rat) ≤ u^k
  | 0 => by grind
  | k + 1 => by
    have ih := rat_pow_nonneg hu k
    have : u^(k + 1) = u^k * u := by grind
    rw [this]
    exact Rat.mul_nonneg ih hu

/-- Theorem 40: Weak-coupling collapse of row-normalized gap on the (2+1)D Z2 Wilson slab:
    for EVERY rational x >= 2 (beta >= 2 ln 2), `mu_1(D^{-1} K_inv(x)) > 1 - 4 / x^2`,
    proving opposite weak-coupling asymptotics `Delta(D^{-1} K_inv) -> 0` while `Delta_phys(K_inv) -> +infinity`. -/
theorem z2_slab_2plus1_row_norm_collapse (x : Rat) (hx : 2 ≤ x) :
    let A := z2SlabA x
    let B := z2SlabB x
    let C := z2SlabC x
    1 - 4 / x^2 < (A * C - B * B) / ((A + B) * (B + C)) := by
  intro A B C
  have hx_pos : (0 : Rat) < x := lt_of_lt_of_le' (by decide) hx
  let y : Rat := x * x
  have hy_ge4 : (4 : Rat) ≤ y := by
    dsimp only [y]
    have h1 : (4 : Rat) ≤ 2 * x := by
      have hm := Rat.mul_le_mul_of_nonneg_left hx (by decide : (0 : Rat) ≤ 2)
      exact Rat.le_trans (by grind : (4 : Rat) ≤ 2 * 2) hm
    have h2 := Rat.mul_le_mul_of_nonneg_right hx (Rat.le_of_lt hx_pos)
    exact Rat.le_trans h1 h2
  have hy_pos : (0 : Rat) < y := lt_of_lt_of_le' (by decide) hy_ge4
  let u : Rat := y - 4
  have hu : (0 : Rat) ≤ u := by dsimp only [u]; grind
  have hpoly_pos : (0 : Rat) < polyPosU u := by
    unfold polyPosU
    have h1 := rat_pow_nonneg hu 1
    have h2 := rat_pow_nonneg hu 2
    have h3 := rat_pow_nonneg hu 3
    have h4 := rat_pow_nonneg hu 4
    have h5 := rat_pow_nonneg hu 5
    have h6 := rat_pow_nonneg hu 6
    have h7 := rat_pow_nonneg hu 7
    have h8 := rat_pow_nonneg hu 8
    have h9 := rat_pow_nonneg hu 9
    have h10 := rat_pow_nonneg hu 10
    have h11 := rat_pow_nonneg hu 11
    have h12 := rat_pow_nonneg hu 12
    have h13 := rat_pow_nonneg hu 13
    have h14 := rat_pow_nonneg hu 14
    have h15 := rat_pow_nonneg hu 15
    grind
  let P1 : Rat := y^8 + 4 * y^7 + 6 * y^4 + 4 * y^3 + 1
  let P2 : Rat := y^8 + 4 * y^5 + 6 * y^4 + 4 * y + 1
  have hP1 : (0 : Rat) < P1 := by
    dsimp only [P1]
    have h3 := rat_pow_pos hy_pos 3
    have h4 := rat_pow_pos hy_pos 4
    have h7 := rat_pow_pos hy_pos 7
    have h8 := rat_pow_pos hy_pos 8
    grind
  have hP2 : (0 : Rat) < P2 := by
    dsimp only [P2]
    have h4 := rat_pow_pos hy_pos 4
    have h5 := rat_pow_pos hy_pos 5
    have h8 := rat_pow_pos hy_pos 8
    grind
  have hy3_ne : (8 * y^3 : Rat) ≠ 0 := Rat.ne_of_gt (Rat.mul_pos (by decide) (rat_pow_pos hy_pos 3))
  have hy5_ne : (8 * y^5 : Rat) ≠ 0 := Rat.ne_of_gt (Rat.mul_pos (by decide) (rat_pow_pos hy_pos 5))
  have hy2_ne : (2 * y^2 : Rat) ≠ 0 := Rat.ne_of_gt (Rat.mul_pos (by decide) (rat_pow_pos hy_pos 2))
  have h64y8_ne : (64 * y^8 : Rat) ≠ 0 := Rat.ne_of_gt (Rat.mul_pos (by decide) (rat_pow_pos hy_pos 8))
  have hAB : A + B = P2 / (8 * y^3) := by
    apply rat_eq_div_of_mul_eq hy3_ne
    have hA_mul : A * (8 * y^3) = y^8 + 6 * y^4 + 1 := by
      dsimp only [A, z2SlabA, y]
      have hden : (8 * x^6 : Rat) = 8 * (x * x)^3 := by grind
      rw [hden, div_mul_cancel' hy3_ne]
      grind
    have hB_mul : B * (8 * y^3) = 4 * y * (y^4 + 1) := by
      dsimp only [B, z2SlabB, y]
      have hden : (2 * x^4 : Rat) = 2 * (x * x)^2 := by grind
      have hfac : (8 * (x * x)^3 : Rat) = (2 * (x * x)^2) * (4 * (x * x)) := by grind
      rw [hden, hfac, ← Rat.mul_assoc, div_mul_cancel' hy2_ne]
      grind
    rw [Rat.add_mul, hA_mul, hB_mul]
    dsimp only [P2]
    grind
  have hBC : B + C = P1 / (8 * y^5) := by
    apply rat_eq_div_of_mul_eq hy5_ne
    have hB_mul : B * (8 * y^5) = 4 * y^3 * (y^4 + 1) := by
      dsimp only [B, z2SlabB, y]
      have hden : (2 * x^4 : Rat) = 2 * (x * x)^2 := by grind
      have hfac : (8 * (x * x)^5 : Rat) = (2 * (x * x)^2) * (4 * (x * x)^3) := by grind
      rw [hden, hfac, ← Rat.mul_assoc, div_mul_cancel' hy2_ne]
      grind
    have hC_mul : C * (8 * y^5) = y^8 + 6 * y^4 + 1 := by
      dsimp only [C, z2SlabC, y]
      have hden : (8 * x^10 : Rat) = 8 * (x * x)^5 := by grind
      rw [hden, div_mul_cancel' hy5_ne]
      grind
    rw [Rat.add_mul, hB_mul, hC_mul]
    dsimp only [P1]
    grind
  have hDet : A * C - B * B = (y^4 - 1)^4 / (64 * y^8) := by
    have h1 := (z2_slab_2plus1_det_and_phys_ratio x (z2SlabA x + 1) (lt_of_lt_of_le' (by decide) hx) (by grind)).1
    rw [h1]
    have hnum : (x^8 - 1 : Rat)^4 = (y^4 - 1)^4 := by dsimp only [y]; grind
    have hden : (64 * x^16 : Rat) = 64 * y^8 := by dsimp only [y]; grind
    rw [hnum, hden]
  have hMu : (A * C - B * B) / ((A + B) * (B + C)) = (y^4 - 1)^4 / (P1 * P2) := by
    rw [hDet, hAB, hBC, rat_div_mul_div hy3_ne hy5_ne]
    have h64 : (8 * y^3) * (8 * y^5) = 64 * y^8 := by grind
    rw [h64]
    have hP12_ne : P1 * P2 ≠ 0 := Rat.ne_of_gt (Rat.mul_pos hP1 hP2)
    have hdiv_ne : (P2 * P1) / (64 * y^8) ≠ 0 := by
      rw [Rat.mul_comm P2 P1]
      exact Rat.ne_of_gt (div_pos' (Rat.mul_pos hP1 hP2) (Rat.mul_pos (by decide) (rat_pow_pos hy_pos 8)))
    apply rat_div_eq_div_of_cross hdiv_ne hP12_ne
    have hcomm : (y^4 - 1)^4 / (64 * y^8) * (P1 * P2) = (y^4 - 1)^4 * ((P2 * P1) / (64 * y^8)) := by
      rw [Rat.mul_comm P2 P1]
      have hstep : ((y^4 - 1)^4 / (64 * y^8) * (P1 * P2)) * (64 * y^8) = (y^4 - 1)^4 * (P1 * P2) := by
        rw [Rat.mul_assoc, Rat.mul_comm (P1 * P2) (64 * y^8), ← Rat.mul_assoc, div_mul_cancel' h64y8_ne]
      have hstep2 : ((y^4 - 1)^4 * ((P1 * P2) / (64 * y^8))) * (64 * y^8) = (y^4 - 1)^4 * (P1 * P2) := by
        rw [Rat.mul_assoc, div_mul_cancel' h64y8_ne]
      have hstep3 : ((y^4 - 1)^4 / (64 * y^8) * (P1 * P2)) * (64 * y^8) =
          ((y^4 - 1)^4 * ((P1 * P2) / (64 * y^8))) * (64 * y^8) := hstep.trans hstep2.symm
      have hstep4 := congrArg (· / (64 * y^8)) hstep3
      rwa [mul_div_cancel' h64y8_ne, mul_div_cancel' h64y8_ne] at hstep4
    exact hcomm
  have hx2_y : x^2 = y := by dsimp only [y]; grind
  rw [hMu, hx2_y]
  have hLHS : 1 - 4 / y = (y - 4) / y := by
    apply rat_eq_div_of_mul_eq (Rat.ne_of_gt hy_pos)
    have hsub : (1 - 4 / y) * y = 1 * y - (4 / y) * y := by grind
    rw [hsub, Rat.one_mul, div_mul_cancel' (Rat.ne_of_gt hy_pos)]
  rw [hLHS, div_lt_iff' hy_pos]
  have hPolyId : y * (y^4 - 1)^4 - (y - 4) * (P1 * P2) = polyPosU u := by
    have hy_u : y = u + 4 := by dsimp only [u]; grind
    dsimp only [P1, P2]
    rw [hy_u]
    unfold polyPosU
    grind
  have hlt_poly : (y - 4) * (P1 * P2) < y * (y^4 - 1)^4 := by grind
  have hmul : (y - 4) * (P1 * P2) * ((1 : Rat) / (P1 * P2)) < y * (y^4 - 1)^4 * ((1 : Rat) / (P1 * P2)) :=
    Rat.mul_lt_mul_of_pos_right hlt_poly (inv_pos' (Rat.mul_pos hP1 hP2))
  have hlhs2 : (y - 4) * (P1 * P2) * ((1 : Rat) / (P1 * P2)) = y - 4 := by
    rw [Rat.mul_assoc, Rat.mul_comm (P1 * P2) ((1 : Rat) / (P1 * P2)),
        div_mul_cancel' (Rat.ne_of_gt (Rat.mul_pos hP1 hP2)), Rat.mul_one]
  have hrhs2 : y * (y^4 - 1)^4 * ((1 : Rat) / (P1 * P2)) = (y^4 - 1)^4 / (P1 * P2) * y := by
    rw [Rat.mul_comm y ((y^4 - 1)^4), Rat.mul_assoc ((y^4 - 1)^4) y,
        Rat.mul_comm y ((1 : Rat) / (P1 * P2)), ← Rat.mul_assoc ((y^4 - 1)^4)]
    have hdiv : (y^4 - 1)^4 * ((1 : Rat) / (P1 * P2)) = (y^4 - 1)^4 / (P1 * P2) := by
      exact (OrdField.div_eq_mul_inv ((y^4 - 1)^4) (P1 * P2)).symm
    rw [hdiv]
  rwa [hlhs2, hrhs2] at hmul

end ConcreteRationalWitnesses

section ReflectionPositivityAndGauge

variable {K : Type} [OrdField K]

/-- Theorem 41: Osterwalder-Seiler reflection-positivity spectral positivity and
    effective-mass log-convexity:
    (a) If `M = A^T A` (Gram factorization), then `v^T M v = ||A v||^2 >= 0` for all `v`;
    (b) Any nonnegative-weight positive-eigenvalue correlator `C(n) = sum_j w_j * r_j^n` (`w_j >= 0, r_j >= 0`)
        satisfies `C(n) >= 0` and log-convexity `C(n + 1)^2 <= C(n) * C(n + 2)`. -/
theorem reflection_positivity_gram_and_log_convexity {m n : Nat}
    (A : Fin m → Fin n → K) (v : Fin n → K)
    (w r : Fin n → K) (hw : ∀ j, zero ≤ w j) (hr : ∀ j, zero ≤ r j) (k : Nat) :
    zero ≤ finSum n (fun i => v i * finSum n (fun j => finSum m (fun p => A p i * A p j) * v j)) ∧
    zero ≤ finSum n (fun j => w j * fpow (r j) k) ∧
    (finSum n (fun j => w j * fpow (r j) (k + 1))) * (finSum n (fun j => w j * fpow (r j) (k + 1))) ≤
    finSum n (fun j => w j * fpow (r j) k) * finSum n (fun j => w j * fpow (r j) (k + 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Rewrite v^T (A^T A) v = sum_p (sum_i A_{p,i} v_i)^2 >= 0
    have hGram : finSum n (fun i => v i * finSum n (fun j => finSum m (fun p => A p i * A p j) * v j)) =
        finSum m (fun p => (finSum n (fun i => A p i * v i)) * (finSum n (fun j => A p j * v j))) := by
      have h1 : ∀ i, v i * finSum n (fun j => finSum m (fun p => A p i * A p j) * v j) =
          finSum m (fun p => (A p i * v i) * finSum n (fun j => A p j * v j)) := by
        intro i
        rw [← finSum_const_mul]
        have h2 : ∀ j, v i * (finSum m (fun p => A p i * A p j) * v j) =
            finSum m (fun p => (A p i * v i) * (A p j * v j)) := by
          intro j
          rw [← finSum_mul_const, ← finSum_const_mul]
          apply finSum_congr; intro p
          calc v i * (A p i * A p j * v j)
              = (v i * A p i) * (A p j * v j) := by
                rw [OrdField.mul_assoc (A p i) (A p j) (v j), ← OrdField.mul_assoc]
            _ = (A p i * v i) * (A p j * v j) := by rw [OrdField.mul_comm (v i) (A p i)]
        rw [finSum_congr h2, finSum_swap]
        apply finSum_congr; intro p
        rw [finSum_const_mul]
      rw [finSum_congr h1, finSum_swap]
      apply finSum_congr; intro p
      rw [finSum_mul_const]
    rw [hGram]
    exact finSum_nonneg (fun p => sq_nonneg' _)
  · exact finSum_nonneg (fun j => OrdField.mul_nonneg _ _ (hw j) (fpow_nonneg (hr j) k))
  · -- Apply weighted Cauchy-Schwarz with weights `w_j * r_j^k >= 0`, `f_j = 1`, `g_j = r_j`
    let wk : Fin n → K := fun j => w j * fpow (r j) k
    have hwk : ∀ j, zero ≤ wk j := fun j => OrdField.mul_nonneg _ _ (hw j) (fpow_nonneg (hr j) k)
    have hcs := finSum_cauchy_schwarz_sq wk (fun _ => one) r hwk
    have hB : finSum n (fun j => wk j * one * r j) = finSum n (fun j => w j * fpow (r j) (k + 1)) := by
      apply finSum_congr; intro j
      dsimp only [wk]
      rw [mul_one', fpow_succ, OrdField.mul_assoc]
    have hA : finSum n (fun j => wk j * (one * one)) = finSum n (fun j => w j * fpow (r j) k) := by
      apply finSum_congr; intro j
      dsimp only [wk]
      rw [OrdField.one_mul, mul_one']
    have hC : finSum n (fun j => wk j * (r j * r j)) = finSum n (fun j => w j * fpow (r j) (k + 2)) := by
      apply finSum_congr; intro j
      dsimp only [wk]
      rw [fpow_succ, fpow_succ, OrdField.mul_assoc (w j) (fpow (r j) k),
          OrdField.mul_assoc (fpow (r j) k) (r j) (r j)]
    rwa [hA, hB, hC] at hcs

/-- Theorem 42: Gauge-invariant subspace preservation under Doob h-transform:
    if a gauge projector `GProj` commutes with the slab kernel `M` (`GProj M = M GProj`) and leaves the
    Perron ground state invariant (`psi` constant on every gauge orbit),
    then `GProj` commutes with `P_Doob`, so `P_Doob` preserves the physical gauge-invariant subspace. -/
theorem gauge_commuting_kernel_preserves_phys {n : Nat}
    (M GProj : Fin n → Fin n → K) (ψ u : Fin n → K) (lam0 : K)
    (hComm : ∀ i j, finSum n (fun k => GProj i k * M k j) = finSum n (fun k => M i k * GProj k j))
    (hPsiConst : ∀ i j, GProj i j ≠ zero → ψ i = ψ j) :
    ∀ i, matVec GProj (matVec (doobKernel M ψ lam0) u) i =
         matVec (doobKernel M ψ lam0) (matVec GProj u) i := by
  intro i
  have hPsiComm : ∀ a b, GProj a b * ψ b = ψ a * GProj a b := by
    intro a b
    by_cases h0 : GProj a b = zero
    · rw [h0, zero_mul', mul_zero']
    · rw [hPsiConst a b h0, OrdField.mul_comm]
  have hInvComm : ∀ a b, GProj a b * (one / (lam0 * ψ b)) = (one / (lam0 * ψ a)) * GProj a b := by
    intro a b
    by_cases h0 : GProj a b = zero
    · rw [h0, zero_mul', mul_zero']
    · rw [hPsiConst a b h0, OrdField.mul_comm]
  unfold matVec doobKernel
  have hLHS : finSum n (fun k => GProj i k * finSum n (fun j => (M k j * ψ j) / (lam0 * ψ k) * u j)) =
      (one / (lam0 * ψ i)) * finSum n (fun j => finSum n (fun k => GProj i k * M k j) * (ψ j * u j)) := by
    have h1 : ∀ k, GProj i k * finSum n (fun j => (M k j * ψ j) / (lam0 * ψ k) * u j) =
        finSum n (fun j => (one / (lam0 * ψ i)) * ((GProj i k * M k j) * (ψ j * u j))) := by
      intro k
      rw [← finSum_const_mul]
      apply finSum_congr; intro j
      rw [OrdField.div_eq_mul_inv (M k j * ψ j) (lam0 * ψ k)]
      calc GProj i k * (M k j * ψ j * (one / (lam0 * ψ k)) * u j)
          = (GProj i k * (one / (lam0 * ψ k))) * (M k j * (ψ j * u j)) := by
            rw [OrdField.mul_assoc (M k j * ψ j) (one / (lam0 * ψ k)) (u j),
                OrdField.mul_comm (one / (lam0 * ψ k)) (u j),
                ← OrdField.mul_assoc (M k j * ψ j) (u j) (one / (lam0 * ψ k)),
                OrdField.mul_assoc (M k j) (ψ j) (u j),
                OrdField.mul_comm (M k j * (ψ j * u j)) (one / (lam0 * ψ k)),
                ← OrdField.mul_assoc]
        _ = ((one / (lam0 * ψ i)) * GProj i k) * (M k j * (ψ j * u j)) := by rw [hInvComm i k]
        _ = (one / (lam0 * ψ i)) * ((GProj i k * M k j) * (ψ j * u j)) := by
            rw [OrdField.mul_assoc (one / (lam0 * ψ i)) (GProj i k), ← OrdField.mul_assoc (GProj i k) (M k j)]
    rw [finSum_congr h1, finSum_swap, finSum_congr (fun j => finSum_const_mul _ _), finSum_const_mul]
    apply congrArg ((one / (lam0 * ψ i)) * ·)
    apply finSum_congr; intro j
    rw [finSum_mul_const]
  have hRHS : finSum n (fun k => (M i k * ψ k) / (lam0 * ψ i) * finSum n (fun j => GProj k j * u j)) =
      (one / (lam0 * ψ i)) * finSum n (fun j => finSum n (fun k => M i k * GProj k j) * (ψ j * u j)) := by
    have h1 : ∀ k, (M i k * ψ k) / (lam0 * ψ i) * finSum n (fun j => GProj k j * u j) =
        finSum n (fun j => (one / (lam0 * ψ i)) * ((M i k * GProj k j) * (ψ j * u j))) := by
      intro k
      rw [← finSum_const_mul]
      apply finSum_congr; intro j
      rw [OrdField.div_eq_mul_inv (M i k * ψ k) (lam0 * ψ i)]
      calc M i k * ψ k * (one / (lam0 * ψ i)) * (GProj k j * u j)
          = (one / (lam0 * ψ i)) * (M i k * ((ψ k * GProj k j) * u j)) := by
            rw [OrdField.mul_comm (M i k * ψ k) (one / (lam0 * ψ i)),
                OrdField.mul_assoc (one / (lam0 * ψ i)) (M i k * ψ k) (GProj k j * u j),
                OrdField.mul_assoc (M i k) (ψ k) (GProj k j * u j),
                ← OrdField.mul_assoc (ψ k) (GProj k j) (u j)]
        _ = (one / (lam0 * ψ i)) * (M i k * ((GProj k j * ψ j) * u j)) := by
            rw [← hPsiComm k j]
        _ = (one / (lam0 * ψ i)) * ((M i k * GProj k j) * (ψ j * u j)) := by
            rw [OrdField.mul_assoc (GProj k j) (ψ j) (u j), ← OrdField.mul_assoc (M i k) (GProj k j)]
    rw [finSum_congr h1, finSum_swap, finSum_congr (fun j => finSum_const_mul _ _), finSum_const_mul]
    apply congrArg ((one / (lam0 * ψ i)) * ·)
    apply finSum_congr; intro j
    rw [finSum_mul_const]
  rw [hLHS, hRHS]
  apply congrArg ((one / (lam0 * ψ i)) * ·)
  apply finSum_congr; intro j
  rw [hComm i j]

end ReflectionPositivityAndGauge
end LSIDoobAssembly
