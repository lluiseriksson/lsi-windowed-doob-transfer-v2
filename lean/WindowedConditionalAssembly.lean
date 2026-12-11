/-
  WindowedConditionalAssembly.lean
  Overlapping-window alternating-projection contraction, exact two-spin Ising
  saturation, relative-entropy quasi-factorization, recursive d-dimensional
  binary covers, Dobrushin matrix l^infty contraction, and conditional
  windowed-to-mass-gap assembly.
-/

import OrderedFieldFoundations
import DiscreteLSIAndRothaus

namespace LSIDoobAssembly

section WindowedAssembly

variable {K : Type} [OrdField K]

/-- Helper: AM-GM `2 * a * b <= a^2 + b^2`. -/
theorem two_mul_le_sq_add_sq (a b : K) :
    (one + one) * a * b ≤ a * a + b * b := by
  have hsq : zero ≤ (a - b) * (a - b) := sq_nonneg' (a - b)
  have hexp : (a - b) * (a - b) = (a * a + b * b) - (one + one) * a * b := by
    rw [OrdField.sub_eq_add_neg, right_distrib', OrdField.left_distrib, OrdField.left_distrib,
        mul_neg', neg_mul', neg_mul_neg']
    have hmid : -(a * b) + -(b * a) = -((one + one) * a * b) := by
      rw [two_mul_eq_add, right_distrib', neg_add', OrdField.mul_comm b a]
    rw [OrdField.add_assoc (a * a), ← OrdField.add_assoc (-(a * b)) (-(b * a)),
        OrdField.add_comm (-(a * b) + -(b * a)) (b * b),
        ← OrdField.add_assoc (a * a) (b * b), hmid, ← OrdField.sub_eq_add_neg]
  rw [hexp] at hsq
  exact le_iff_sub_nonneg.mpr hsq

/-- Theorem 21: Exact two-subspace alternating-projection norm bound:
    if `E_A, E_B` are orthogonal projections (`<f, E_A f> = ||E_A f||^2`, `<f, E_B f> = ||E_B f||^2`)
    with cross-angle bound `2 <E_A f, E_B f> <= eps * (||E_A f||^2 + ||E_B f||^2)` and `0 <= 1 + eps`,
    then `||E_A f||^2 + ||E_B f||^2 <= (1 + eps) * ||f||^2`. -/
theorem two_subspace_angle_norm_bound {n : Nat}
    (w f gA gB : Fin n → K) (ε : K)
    (hw : ∀ i, zero ≤ w i) (h1ε : zero ≤ one + ε)
    (hProjA : wInner w f gA = wInner w gA gA)
    (hProjB : wInner w f gB = wInner w gB gB)
    (hAngle : (one + one) * wInner w gA gB ≤ ε * (wInner w gA gA + wInner w gB gB)) :
    wInner w gA gA + wInner w gB gB ≤ (one + ε) * wInner w f f := by
  let S : K := wInner w gA gA + wInner w gB gB
  have hf_nonneg : zero ≤ wInner w f f :=
    finSum_nonneg (fun i => by
      rw [OrdField.mul_assoc (w i)]
      exact OrdField.mul_nonneg _ _ (hw i) (sq_nonneg' (f i)))
  have hS_nonneg : zero ≤ S := by
    have hA : zero ≤ wInner w gA gA :=
      finSum_nonneg (fun i => by
        rw [OrdField.mul_assoc (w i)]
        exact OrdField.mul_nonneg _ _ (hw i) (sq_nonneg' (gA i)))
    have hB : zero ≤ wInner w gB gB :=
      finSum_nonneg (fun i => by
        rw [OrdField.mul_assoc (w i)]
        exact OrdField.mul_nonneg _ _ (hw i) (sq_nonneg' (gB i)))
    have := add_le_add' hA hB
    rwa [OrdField.zero_add] at this
  by_cases hS0 : S = zero
  · rw [show wInner w gA gA + wInner w gB gB = zero from hS0]
    exact OrdField.mul_nonneg _ _ h1ε hf_nonneg
  · have hS_pos : zero < S := lt_of_le_of_ne' hS_nonneg (Ne.symm hS0)
    have hInnerSum : wInner w f (fun i => gA i + gB i) = S := by
      unfold wInner
      have hterm : ∀ i, w i * f i * (gA i + gB i) = w i * f i * gA i + w i * f i * gB i :=
        fun i => OrdField.left_distrib (w i * f i) (gA i) (gB i)
      rw [finSum_congr hterm, finSum_add]
      change wInner w f gA + wInner w f gB = S
      rw [hProjA, hProjB]
    have hNormSum : wInner w (fun i => gA i + gB i) (fun i => gA i + gB i) =
        S + (one + one) * wInner w gA gB := by
      unfold wInner
      have hterm : ∀ i, w i * (gA i + gB i) * (gA i + gB i) =
          w i * gA i * gA i + w i * gB i * gB i + (one + one) * (w i * gA i * gB i) := by
        intro i
        rw [OrdField.mul_assoc (w i), right_distrib', OrdField.left_distrib, OrdField.left_distrib,
            OrdField.left_distrib, OrdField.left_distrib, OrdField.left_distrib]
        have hmid : w i * (gA i * gB i) + w i * (gB i * gA i) =
            (one + one) * (w i * gA i * gB i) := by
          rw [two_mul_eq_add, OrdField.mul_comm (gB i) (gA i), OrdField.mul_assoc (w i)]
        rw [OrdField.add_assoc (w i * (gA i * gA i)),
            ← OrdField.add_assoc (w i * (gA i * gB i)) (w i * (gB i * gA i)),
            OrdField.add_comm (w i * (gA i * gB i) + w i * (gB i * gA i)) (w i * (gB i * gB i)),
            ← OrdField.add_assoc (w i * (gA i * gA i)) (w i * (gB i * gB i)),
            hmid, ← OrdField.mul_assoc (w i) (gA i) (gA i),
            ← OrdField.mul_assoc (w i) (gB i) (gB i)]
      rw [finSum_congr hterm, finSum_add, finSum_add, finSum_const_mul]
      rfl
    have hCS := finSum_cauchy_schwarz_sq w f (fun i => gA i + gB i) hw
    have hCS1 : finSum n (fun i => w i * (f i * f i)) = wInner w f f :=
      finSum_congr (fun i => (OrdField.mul_assoc _ _ _).symm)
    have hCS2 : finSum n (fun i => w i * ((gA i + gB i) * (gA i + gB i))) =
        wInner w (fun i => gA i + gB i) (fun i => gA i + gB i) :=
      finSum_congr (fun i => (OrdField.mul_assoc _ _ _).symm)
    rw [hCS1, hCS2] at hCS
    change (wInner w f (fun i => gA i + gB i)) * (wInner w f (fun i => gA i + gB i)) ≤
      wInner w f f * wInner w (fun i => gA i + gB i) (fun i => gA i + gB i) at hCS
    rw [hInnerSum, hNormSum] at hCS
    have hNormLe : S + (one + one) * wInner w gA gB ≤ (one + ε) * S := by
      have h1 := OrdField.add_le_add_left _ _ S hAngle
      have h2 : S + ε * S = (one + ε) * S := by
        rw [right_distrib' one ε S, OrdField.one_mul]
      rwa [h2] at h1
    have hS2 : S * S ≤ ((one + ε) * wInner w f f) * S := by
      have h1 := mul_le_mul_of_nonneg_left' hNormLe hf_nonneg
      have h2 := OrdField.le_trans _ _ _ hCS h1
      rwa [← OrdField.mul_assoc, OrdField.mul_comm (wInner w f f) (one + ε)] at h2
    have hfin := mul_le_mul_of_nonneg_right' hS2 (le_of_lt' (inv_pos' hS_pos))
    rw [OrdField.mul_assoc S S (one / S), OrdField.mul_assoc ((one + ε) * wInner w f f) S (one / S),
        OrdField.mul_inv_cancel S hS0, mul_one', mul_one'] at hfin
    exact hfin

/-- Theorem 22: Exact two-window conditional variance contraction:
    `E[Var_A(f)] + E[Var_B(f)] >= (1 - eps) * Var(f)`. -/
theorem two_window_variance_contraction {n : Nat}
    (w f gA gB : Fin n → K) (ε : K)
    (hw : ∀ i, zero ≤ w i) (h1ε : zero ≤ one + ε)
    (hProjA : wInner w f gA = wInner w gA gA)
    (hProjB : wInner w f gB = wInner w gB gB)
    (hAngle : (one + one) * wInner w gA gB ≤ ε * (wInner w gA gA + wInner w gB gB)) :
    (one - ε) * wInner w f f ≤
      (wInner w f f - wInner w gA gA) + (wInner w f f - wInner w gB gB) := by
  have hBnd := two_subspace_angle_norm_bound w f gA gB ε hw h1ε hProjA hProjB hAngle
  have hneg := neg_le_neg' hBnd
  have hadd := OrdField.add_le_add_left _ _ ((one + one) * wInner w f f) hneg
  have hlhs : (one + one) * wInner w f f + -((one + ε) * wInner w f f) = (one - ε) * wInner w f f := by
    rw [two_mul_eq_add, right_distrib' one ε, OrdField.one_mul, neg_add',
        OrdField.add_assoc (wInner w f f) (wInner w f f),
        ← OrdField.add_assoc (wInner w f f) (-wInner w f f),
        OrdField.add_neg_cancel, OrdField.zero_add, OrdField.sub_eq_add_neg,
        right_distrib' one (-ε), OrdField.one_mul, neg_mul']
  have hrhs : (one + one) * wInner w f f + -(wInner w gA gA + wInner w gB gB) =
      (wInner w f f - wInner w gA gA) + (wInner w f f - wInner w gB gB) := by
    rw [two_mul_eq_add, neg_add', OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg,
        OrdField.add_assoc (wInner w f f) (wInner w f f),
        ← OrdField.add_assoc (wInner w f f) (-wInner w gA gA),
        OrdField.add_comm (wInner w f f) (-wInner w gA gA),
        OrdField.add_assoc (-wInner w gA gA) (wInner w f f) (-wInner w gB gB),
        ← OrdField.add_assoc, OrdField.add_comm (-wInner w gA gA) (wInner w f f)]
  rw [hlhs, hrhs] at hadd
  exact hadd

/-- Theorem 23: Two-window overlapping Poincare spectral-gap assembly:
    uniform local window gap `lam_win`, contraction defect `eps < 1`, and overlap multiplicity `M_cov > 0`
    imply `lam_global >= ((1 - eps) / M_cov) * lam_win`. -/
theorem two_window_poincare_assembly
    {VarF VarA VarB DirA DirB DirGlob lamWin ε Mcov : K}
    (hlam : zero ≤ lamWin) (hMcov : zero < Mcov)
    (hContract : (one - ε) * VarF ≤ VarA + VarB)
    (hWinA : lamWin * VarA ≤ DirA)
    (hWinB : lamWin * VarB ≤ DirB)
    (hOverlap : DirA + DirB ≤ Mcov * DirGlob) :
    (((one - ε) / Mcov) * lamWin) * VarF ≤ DirGlob := by
  have h1 : lamWin * ((one - ε) * VarF) ≤ DirA + DirB := by
    have hmul := mul_le_mul_of_nonneg_left' hContract hlam
    rw [OrdField.left_distrib] at hmul
    exact OrdField.le_trans _ _ _ hmul (add_le_add' hWinA hWinB)
  have h2 := OrdField.le_trans _ _ _ h1 hOverlap
  have h3 := mul_le_mul_of_nonneg_left' h2 (le_of_lt' (inv_pos' hMcov))
  have hlhs : (one / Mcov) * (lamWin * ((one - ε) * VarF)) =
      (((one - ε) / Mcov) * lamWin) * VarF := by
    rw [OrdField.div_eq_mul_inv (one - ε) Mcov, ← OrdField.mul_assoc (one / Mcov) lamWin,
        OrdField.mul_comm (one / Mcov) lamWin, ← OrdField.mul_assoc (lamWin * (one / Mcov)),
        OrdField.mul_assoc lamWin (one / Mcov) (one - ε),
        OrdField.mul_comm (one / Mcov) (one - ε),
        ← OrdField.mul_assoc lamWin (one - ε) (one / Mcov),
        OrdField.mul_comm lamWin (one - ε),
        OrdField.mul_assoc (one - ε) lamWin (one / Mcov),
        OrdField.mul_comm lamWin (one / Mcov),
        ← OrdField.mul_assoc (one - ε) (one / Mcov) lamWin]
  have hrhs : (one / Mcov) * (Mcov * DirGlob) = DirGlob := by
    rw [← OrdField.mul_assoc, OrdField.mul_comm (one / Mcov) Mcov,
        OrdField.mul_inv_cancel _ (ne_of_gt' hMcov), OrdField.one_mul]
  rwa [hlhs, hrhs] at h3

/-- Theorem 24: Two-window relative-entropy quasi-factorization and LSI assembly:
    from exact entropy chain rules and inter-window mixing `Ent(E_A f) + Ent(E_B f) <= (1 + eta) * Ent(f)`,
    obtain `alpha_LSI(global) >= ((1 - eta) / M_cov) * alpha_win`. -/
theorem two_window_entropy_quasi_factorization
    {EntF EntA EntB EntEA EntEB DirA DirB DirGlob αWin η Mcov : K}
    (hα : zero ≤ αWin) (hMcov : zero < Mcov)
    (hChainA : EntF = EntA + EntEA)
    (hChainB : EntF = EntB + EntEB)
    (hMix : EntEA + EntEB ≤ (one + η) * EntF)
    (hLsiA : αWin * EntA ≤ DirA)
    (hLsiB : αWin * EntB ≤ DirB)
    (hOverlap : DirA + DirB ≤ Mcov * DirGlob) :
    (((one - η) / Mcov) * αWin) * EntF ≤ DirGlob := by
  have hSub : (one - η) * EntF ≤ EntA + EntB := by
    have hsum : EntA + EntB + (EntEA + EntEB) = (one + one) * EntF := by
      rw [two_mul_eq_add]
      calc (EntA + EntB) + (EntEA + EntEB)
          = (EntA + EntEA) + (EntB + EntEB) := by
            rw [OrdField.add_assoc EntA EntB, ← OrdField.add_assoc EntB EntEA EntEB,
                OrdField.add_comm EntB EntEA, OrdField.add_assoc EntEA EntB EntEB,
                ← OrdField.add_assoc]
        _ = EntF + EntF := by rw [← hChainA, ← hChainB]
    have h1 := OrdField.add_le_add_left _ _ (-(EntEA + EntEB)) (OrdField.le_refl ((one + one) * EntF))
    have h2 := neg_le_neg' hMix
    have h3 := OrdField.add_le_add_left _ _ ((one + one) * EntF) h2
    have hlhs : (one + one) * EntF + -((one + η) * EntF) = (one - η) * EntF := by
      rw [two_mul_eq_add, right_distrib' one η, OrdField.one_mul, neg_add',
          OrdField.add_assoc EntF EntF, ← OrdField.add_assoc EntF (-EntF),
          OrdField.add_neg_cancel, OrdField.zero_add, OrdField.sub_eq_add_neg,
          right_distrib' one (-η), OrdField.one_mul, neg_mul']
    have hrhs : (one + one) * EntF + -(EntEA + EntEB) = EntA + EntB := by
      rw [← hsum, OrdField.add_assoc, OrdField.add_neg_cancel, add_zero']
    have _ := h1
    rwa [hlhs, hrhs] at h3
  exact two_window_poincare_assembly hα hMcov hSub hLsiA hLsiB hOverlap

/-- Theorem 25: Recursive d-dimensional binary overlapping-cover LSI lower bound:
    `d` nested binary covers with overlap multiplicity `2` and contraction defect `eta < 1`
    preserve a strictly positive dimension-explicit constant `((1 - eta)/2)^d * alpha_win`. -/
theorem recursive_d_dim_binary_cover_lsi (d : Nat)
    (αWin η : K) (hα : zero < αWin) (hη : η < one)
    (αSeq : Nat → K)
    (hBase : αWin ≤ αSeq 0)
    (hStep : ∀ k : Nat, ((one - η) / (one + one)) * αSeq k ≤ αSeq (k + 1)) :
    zero < fpow ((one - η) / (one + one)) d * αWin ∧
    fpow ((one - η) / (one + one)) d * αWin ≤ αSeq d := by
  have h1mη : zero < one - η := by
    have := add_lt_add_right' hη (-η)
    rwa [OrdField.add_neg_cancel, ← OrdField.sub_eq_add_neg] at this
  have hfac_pos : zero < (one - η) / (one + one) := div_pos' h1mη two_pos'
  refine ⟨mul_pos' (fpow_pos hfac_pos d) hα, ?_⟩
  induction d with
  | zero =>
    rw [fpow_zero, OrdField.one_mul]
    exact hBase
  | succ k ih =>
    rw [fpow_succ, OrdField.mul_assoc, OrdField.mul_comm ((one - η) / (one + one)) αWin,
        ← OrdField.mul_assoc, OrdField.mul_comm (fpow _ k * αWin)]
    have hmul := mul_le_mul_of_nonneg_left' ih (le_of_lt' hfac_pos)
    exact OrdField.le_trans _ _ _ hmul (hStep k)

/-- Helper for 4-element sums over `Fin 4`. -/
theorem finSum_four (f : Fin 4 → K) : finSum 4 f = f 0 + f 1 + f 2 + f 3 := by
  simp only [finSum, OrdField.zero_add]
  rfl

/-- Theorem 26: Exact saturation of the two-window contraction bound on the 4-state
    two-spin ferromagnetic Ising bridge with correlation `t = tanh(J)`:
    `(E[Var_1(s1+s2)] + E[Var_2(s1+s2)]) = (1 - t) * Var(s1+s2)` identically. -/
theorem two_spin_ising_saturates_two_window_bound (t : K) :
    let four : K := (one + one) + (one + one)
    let w : Fin 4 → K := fun i =>
      if i.val = 0 ∨ i.val = 3 then (one + t) / four else (one - t) / four
    let f : Fin 4 → K := fun i =>
      if i.val = 0 then (one + one)
      else if i.val = 3 then -(one + one)
      else zero
    let g1 : Fin 4 → K := fun i =>
      if i.val = 0 ∨ i.val = 2 then (one + t) else -(one + t)
    let g2 : Fin 4 → K := fun i =>
      if i.val = 0 ∨ i.val = 1 then (one + t) else -(one + t)
    (wInner w f f - wInner w g1 g1) + (wInner w f f - wInner w g2 g2) =
    (one - t) * wInner w f f := by
  intro four w f g1 g2
  have h4_pos : zero < four := by
    dsimp only [four]
    have := add_lt_add_left' (two_pos' (K := K)) (one + one : K)
    rw [add_zero'] at this
    exact lt_trans' two_pos' this
  have h4_ne : four ≠ zero := ne_of_gt' h4_pos
  have h2sq : (one + one) * (one + one) = four := by
    dsimp only [four]
    rw [two_mul_eq_add]
  have hf2 : wInner w f f = (one + one) * (one + t) := by
    unfold wInner
    rw [finSum_four]
    change (one + t) / four * (one + one) * (one + one) +
      (one - t) / four * zero * zero +
      (one - t) / four * zero * zero +
      (one + t) / four * -(one + one) * -(one + one) = (one + one) * (one + t)
    rw [mul_zero', add_zero', add_zero',
        OrdField.mul_assoc ((one + t) / four) (one + one) (one + one), h2sq,
        OrdField.mul_assoc ((one + t) / four) (-(one + one)) (-(one + one)),
        neg_mul_neg', h2sq, div_mul_cancel' h4_ne, ← two_mul_eq_add]
  have hsum_w : (one + t) / four + (one - t) / four + (one - t) / four + (one + t) / four = one := by
    rw [OrdField.div_eq_mul_inv (one + t) four, OrdField.div_eq_mul_inv (one - t) four,
        ← right_distrib', ← right_distrib', ← right_distrib']
    have hnum : (one + t) + (one - t) + (one - t) + (one + t) = four := by
      dsimp only [four]
      have hp : (one + t) + (one - t) = one + one := by
        rw [OrdField.sub_eq_add_neg, OrdField.add_assoc one t,
            ← OrdField.add_assoc t one (-t), OrdField.add_comm t one,
            OrdField.add_assoc one t (-t), OrdField.add_neg_cancel, add_zero']
      rw [OrdField.add_assoc ((one + t) + (one - t)) (one - t) (one + t),
          OrdField.add_comm (one - t) (one + t), hp]
    rw [hnum, OrdField.mul_inv_cancel four h4_ne]
  have hg1 : wInner w g1 g1 = (one + t) * (one + t) := by
    unfold wInner
    rw [finSum_four]
    change (one + t) / four * (one + t) * (one + t) +
      (one - t) / four * -(one + t) * -(one + t) +
      (one - t) / four * (one + t) * (one + t) +
      (one + t) / four * -(one + t) * -(one + t) = (one + t) * (one + t)
    rw [OrdField.mul_assoc ((one + t) / four) (one + t),
        OrdField.mul_assoc ((one - t) / four) (-(one + t)), neg_mul_neg',
        OrdField.mul_assoc ((one - t) / four) (one + t),
        OrdField.mul_assoc ((one + t) / four) (-(one + t)), neg_mul_neg',
        ← right_distrib', ← right_distrib', ← right_distrib', hsum_w, OrdField.one_mul]
  have hg2 : wInner w g2 g2 = (one + t) * (one + t) := by
    unfold wInner
    rw [finSum_four]
    change (one + t) / four * (one + t) * (one + t) +
      (one - t) / four * (one + t) * (one + t) +
      (one - t) / four * -(one + t) * -(one + t) +
      (one + t) / four * -(one + t) * -(one + t) = (one + t) * (one + t)
    rw [OrdField.mul_assoc ((one + t) / four) (one + t),
        OrdField.mul_assoc ((one - t) / four) (one + t),
        OrdField.mul_assoc ((one - t) / four) (-(one + t)), neg_mul_neg',
        OrdField.mul_assoc ((one + t) / four) (-(one + t)), neg_mul_neg',
        ← right_distrib', ← right_distrib', ← right_distrib', hsum_w, OrdField.one_mul]
  rw [hf2, hg1, hg2]
  have hfac : (one + one) * (one + t) - (one + t) * (one + t) = (one - t) * (one + t) := by
    rw [OrdField.sub_eq_add_neg, ← neg_mul', ← right_distrib']
    have hcoef : (one + one) + -(one + t) = one - t := by
      rw [neg_add', OrdField.add_assoc one one, ← OrdField.add_assoc one (-one) (-t),
          OrdField.add_neg_cancel, OrdField.zero_add, ← OrdField.sub_eq_add_neg]
    rw [hcoef]
  rw [hfac, ← two_mul_eq_add, ← OrdField.mul_assoc,
      OrdField.mul_comm (one + one) (one - t), OrdField.mul_assoc]

/-- Matrix multiplication and matrix power over `Fin n`. -/
def matMul {n : Nat} (A B : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun i j => finSum n (fun k => A i k * B k j)

def matId (n : Nat) : Fin n → Fin n → K :=
  fun i j => if i = j then one else zero

def matPow {n : Nat} (C : Fin n → Fin n → K) : Nat → Fin n → Fin n → K
  | 0 => matId n
  | k + 1 => matMul (matPow C k) C

theorem finSum_ite_eq {n : Nat} (i : Fin n) :
    finSum n (fun j => if i = j then (one : K) else zero) = one := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [finSum]
    by_cases hlast : i = Fin.last m
    · subst hlast
      have h0 : finSum m (fun j : Fin m => if Fin.last m = j.castSucc then (one : K) else zero) = zero := by
        have hcongr : ∀ j : Fin m, (if Fin.last m = j.castSucc then (one : K) else zero) = zero := by
          intro j
          have hne : Fin.last m ≠ j.castSucc := by
            intro h
            have hval := congrArg Fin.val h
            simp only [Fin.val_last, Fin.val_castSucc] at hval
            omega
          simp [hne]
        rw [finSum_congr hcongr]
        exact finSum_zero_fn
      rw [h0, OrdField.zero_add]
      simp
    · have hlt : i.val < m := by
        have hi := i.isLt
        have hne : i.val ≠ m := fun h => hlast (Fin.ext h)
        omega
      let i' : Fin m := ⟨i.val, hlt⟩
      have hi_eq : i = i'.castSucc := Fin.ext rfl
      rw [hi_eq]
      have hcast : ∀ j : Fin m,
          (if i'.castSucc = j.castSucc then (one : K) else zero) =
          (if i' = j then (one : K) else zero) := by
        intro j
        by_cases h : i' = j
        · subst h; simp
        · have hne : i'.castSucc ≠ j.castSucc := fun heq => h (Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) heq))
          simp [h, hne]
      have hlast_ne : i'.castSucc ≠ Fin.last m := fun h => hlast (hi_eq.trans h)
      rw [finSum_congr hcast, ih i']
      simp [hlast_ne, add_zero']

/-- Theorem 27: Dobrushin matrix l^infty power contraction:
    if `C >= 0` has row sums `<= eta`, then `(C^k)` has row sums `<= eta^k` for all `k`. -/
theorem dobrushin_linf_power_contraction {n : Nat}
    (C : Fin n → Fin n → K) (η : K)
    (hC : ∀ i j, zero ≤ C i j) (hη : zero ≤ η)
    (hRow : ∀ i, finSum n (fun j => C i j) ≤ η) :
    ∀ k : Nat, (∀ i j, zero ≤ matPow C k i j) ∧
               (∀ i, finSum n (fun j => matPow C k i j) ≤ fpow η k) := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro i j
      dsimp only [matPow, matId]
      by_cases h : i = j
      · simp [h, le_of_lt' OrdField.zero_lt_one]
      · simp [h, OrdField.le_refl]
    · intro i
      rw [fpow_zero]
      dsimp only [matPow, matId]
      rw [finSum_ite_eq i]
      exact OrdField.le_refl one
  | succ k ih =>
    rcases ih with ⟨hPosK, hRowK⟩
    constructor
    · intro i j
      dsimp only [matPow, matMul]
      exact finSum_nonneg (fun r => OrdField.mul_nonneg _ _ (hPosK i r) (hC r j))
    · intro i
      dsimp only [matPow, matMul]
      rw [finSum_swap]
      have hinner : ∀ r : Fin n,
          finSum n (fun j => matPow C k i r * C r j) ≤ matPow C k i r * η := by
        intro r
        rw [finSum_const_mul]
        exact mul_le_mul_of_nonneg_left' (hRow r) (hPosK i r)
      have h1 := finSum_le_finSum hinner
      rw [finSum_mul_const] at h1
      have h2 := mul_le_mul_of_nonneg_right' (hRowK i) hη
      rw [fpow_succ]
      exact OrdField.le_trans _ _ _ h1 h2

/-- Partial geometric sum `sum_{k=0}^{N-1} a^k`. -/
def geomPartialSum (a : K) : Nat → K
  | 0 => zero
  | N + 1 => geomPartialSum a N + fpow a N

/-- Theorem 28: Exact Dobrushin Neumann partial-sum bound:
    for `0 <= eta < 1`, `(1 - eta) * sum_{k=0}^{N-1} eta^k = 1 - eta^N` and
    `sum_{k=0}^{N-1} eta^k < 1 / (1 - eta)`. -/
theorem dobrushin_neumann_partial_sum_bound {η : K} (hη0 : zero ≤ η) (hη1 : η < one) (N : Nat) :
    (one - η) * geomPartialSum η N = one - fpow η N ∧
    geomPartialSum η N ≤ one / (one - η) := by
  have hident : ∀ m : Nat, (one - η) * geomPartialSum η m = one - fpow η m := by
    intro m
    induction m with
    | zero =>
      simp only [geomPartialSum, fpow_zero, mul_zero', sub_self']
    | succ m ih =>
      simp only [geomPartialSum, fpow_succ]
      rw [OrdField.left_distrib, ih, OrdField.sub_eq_add_neg (one : K) η,
          right_distrib' one (-η), OrdField.one_mul, neg_mul',
          OrdField.sub_eq_add_neg one (fpow η m), OrdField.add_assoc one (-fpow η m),
          ← OrdField.add_assoc (-fpow η m) (fpow η m), neg_add_cancel', OrdField.zero_add,
          OrdField.mul_comm η (fpow η m), ← OrdField.sub_eq_add_neg]
  have h1mη : zero < one - η := by
    have := add_lt_add_right' hη1 (-η)
    rwa [OrdField.add_neg_cancel, ← OrdField.sub_eq_add_neg] at this
  refine ⟨hident N, ?_⟩
  rw [le_div_iff' h1mη, OrdField.mul_comm (geomPartialSum η N) (one - η), hident N]
  have hpow_nn : zero ≤ fpow η N := fpow_nonneg hη0 N
  have hneg := neg_le_neg' hpow_nn
  rw [neg_zero'] at hneg
  have hadd := OrdField.add_le_add_left _ _ (one : K) hneg
  rwa [add_zero', ← OrdField.sub_eq_add_neg] at hadd

/-- Theorem 29: Finite-range Dobrushin exponential correlation decay bound:
    combining the Neumann susceptibility `1 / (1 - eta)` with block-distance oscillation decay `eta^m`
    gives `CovBound <= (1 / (4 * (1 - eta))) * eta^m * O_A * O_B`. -/
theorem dobrushin_exponential_correlation_bound
    {CovBound OscA OscB η : K} (m : Nat)
    (hη0 : zero ≤ η) (hη1 : η < one)
    (hOA : zero ≤ OscA) (hOB : zero ≤ OscB)
    (hCov : CovBound ≤ (one / ((one + one) + (one + one))) *
      (geomPartialSum η (m + 1) * (fpow η m * OscA * OscB))) :
    CovBound ≤ (one / (((one + one) + (one + one)) * (one - η))) * (fpow η m * OscA * OscB) := by
  have h1mη : zero < one - η := by
    have := add_lt_add_right' hη1 (-η)
    rwa [OrdField.add_neg_cancel, ← OrdField.sub_eq_add_neg] at this
  have h4_pos : (zero : K) < (one + one) + (one + one) := by
    have := add_lt_add_left' (two_pos' (K := K)) (one + one : K)
    rw [add_zero'] at this
    exact lt_trans' two_pos' this
  have hS := (dobrushin_neumann_partial_sum_bound hη0 hη1 (m + 1)).2
  have hprod_nn : zero ≤ fpow η m * OscA * OscB :=
    OrdField.mul_nonneg _ _ (OrdField.mul_nonneg _ _ (fpow_nonneg hη0 m) hOA) hOB
  have hstep1 := mul_le_mul_of_nonneg_right' hS hprod_nn
  have hstep2 := mul_le_mul_of_nonneg_left' hstep1 (le_of_lt' (inv_pos' h4_pos))
  have hdiv_prod : (one / ((one + one) + (one + one))) * (one / (one - η)) =
      one / (((one + one) + (one + one)) * (one - η)) := by
    have hmul : ((one / ((one + one) + (one + one))) * (one / (one - η))) *
        (((one + one) + (one + one)) * (one - η)) = one := by
      rw [OrdField.mul_assoc (one / ((one + one) + (one + one))),
          ← OrdField.mul_assoc (one / (one - η)) ((one + one) + (one + one)) (one - η),
          OrdField.mul_comm (one / (one - η)) ((one + one) + (one + one)),
          OrdField.mul_assoc ((one + one) + (one + one)) (one / (one - η)) (one - η),
          OrdField.mul_comm (one / (one - η)) (one - η),
          OrdField.mul_inv_cancel _ (ne_of_gt' h1mη), mul_one',
          OrdField.mul_comm (one / _) _, OrdField.mul_inv_cancel _ (ne_of_gt' h4_pos)]
    have hpos := mul_pos' h4_pos h1mη
    have hstep := congrArg (· * (one / (((one + one) + (one + one)) * (one - η)))) hmul
    rw [OrdField.mul_assoc, OrdField.mul_inv_cancel _ (ne_of_gt' hpos), mul_one',
        OrdField.one_mul] at hstep
    exact hstep
  rw [← OrdField.mul_assoc (one / ((one + one) + (one + one))) (one / (one - η)), hdiv_prod] at hstep2
  exact OrdField.le_trans _ _ _ hCov hstep2

/-- Theorem 30: Conditional windowed-assembly-to-mass-gap master bridge:
    combining uniform-in-window LSI (`alpha_win > 0`), overlapping-window contraction (`eta < 1`),
    and reflection-positive spectral representation with clustering rate `rho in (0, 1)`
    yields strictly positive global LSI and spectral radius ceiling `r <= rho`. -/
theorem windowed_assembly_to_mass_gap_chain
    {αWin η Mcov r ρ c C : K}
    (hα : zero < αWin) (hη : η < one) (hMcov : zero < Mcov)
    (hc : zero < c) (hr : zero ≤ r) (hρ : zero < ρ)
    (hClust : ∀ k : Nat, c * fpow r k ≤ C * fpow ρ k) :
    zero < ((one - η) / Mcov) * αWin ∧ r ≤ ρ := by
  have h1mη : zero < one - η := by
    have := add_lt_add_right' hη (-η)
    rwa [OrdField.add_neg_cancel, ← OrdField.sub_eq_add_neg] at this
  refine ⟨mul_pos' (div_pos' h1mη hMcov) hα, ?_⟩
  rcases OrdField.le_total r ρ with hle | hgt
  · exact hle
  · rcases Classical.em (r = ρ) with heq | hne
    · rw [heq]; exact OrdField.le_refl ρ
    · exfalso
      have hr_gt : ρ < r := lt_of_le_of_ne' hgt (Ne.symm hne)
      let x : K := (r - ρ) / ρ
      have hx_pos : zero < x := by
        apply div_pos' _ hρ
        have := add_lt_add_right' hr_gt (-ρ)
        rwa [OrdField.add_neg_cancel, ← OrdField.sub_eq_add_neg] at this
      have hratio : r / ρ = one + x := by
        dsimp only [x]
        rw [OrdField.div_eq_mul_inv r ρ, OrdField.div_eq_mul_inv (r - ρ) ρ, OrdField.sub_eq_add_neg,
            right_distrib' r (-ρ) (one / ρ), neg_mul',
            OrdField.mul_inv_cancel ρ (ne_of_gt' hρ),
            OrdField.add_comm (r * (one / ρ)) (-one), ← OrdField.add_assoc one (-one),
            OrdField.add_neg_cancel, OrdField.zero_add]
      have hq : ∀ k : Nat, fpow (one + x) k ≤ C / c := by
        intro k
        have hk := hClust k
        have hρk_pos : zero < fpow ρ k := fpow_pos hρ k
        have h1 := mul_le_mul_of_nonneg_right' hk (le_of_lt' (inv_pos' hρk_pos))
        have hpow_div : fpow r k * (one / fpow ρ k) = fpow (r / ρ) k := by
          have hmul : fpow (r / ρ) k * fpow ρ k = fpow r k := by
            rw [← fpow_mul_distrib, div_mul_cancel' (ne_of_gt' hρ)]
          have hstep := congrArg (· * (one / fpow ρ k)) hmul
          rw [OrdField.mul_assoc, OrdField.mul_inv_cancel _ (ne_of_gt' hρk_pos), mul_one'] at hstep
          exact hstep.symm
        rw [OrdField.mul_assoc c (fpow r k) (one / fpow ρ k), hpow_div, hratio,
            OrdField.mul_assoc C (fpow ρ k) (one / fpow ρ k),
            OrdField.mul_inv_cancel _ (ne_of_gt' hρk_pos), mul_one'] at h1
        rw [OrdField.mul_comm c] at h1
        exact (le_div_iff' hc).mpr h1
      -- Use Archimedean property on (C / c) / x to contradict Bernoulli's inequality!
      rcases OrdField.archimedean ((C / c) / x) with ⟨N, hN⟩
      have hN1 : (C / c) / x < OrdField.ofNat (N + 1) := by
        rw [OrdField.ofNat_succ]
        have hlt : (OrdField.ofNat N : K) < OrdField.ofNat N + one := by
          have := add_lt_add_left' (OrdField.zero_lt_one (K := K)) (OrdField.ofNat N : K)
          rwa [add_zero'] at this
        exact lt_of_le_of_lt' hN hlt
      have hC_lt : C / c < OrdField.ofNat (N + 1) * x := (div_lt_iff' hx_pos).mp hN1
      have h1_lt : OrdField.ofNat (N + 1) * x < one + OrdField.ofNat (N + 1) * x := by
        have := add_lt_add_right' (OrdField.zero_lt_one (K := K)) (OrdField.ofNat (N + 1) * x)
        rwa [OrdField.zero_add] at this
      have hBern := bernoulli_pow_lower_bound (le_of_lt' hx_pos) (N + 1)
      have hContra : C / c < fpow (one + x) (N + 1) :=
        lt_of_lt_of_le' (lt_trans' hC_lt h1_lt) hBern
      have _ := hr
      exact not_le_of_lt' hContra (hq (N + 1))

end WindowedAssembly
end LSIDoobAssembly
