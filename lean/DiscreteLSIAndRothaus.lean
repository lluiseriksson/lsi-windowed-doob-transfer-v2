/-
  DiscreteLSIAndRothaus.lean
  Rothaus linearization (2 * alpha_LSI <= alpha_MLSI <= lambda_gap),
  defective-to-tight Rothaus conversion, exact two-point Bernoulli constants,
  asymmetric LSI-vs-Poincare separation, and two-block product tensorization.
-/

import OrderedFieldFoundations

namespace LSIDoobAssembly

section DiscreteLSI

variable {K : Type} [OrdField K]

/-- Helper: If `A <= B + M * eps` for all `eps > 0` (with `M >= 0`), then `A <= B`. -/
theorem le_of_forall_pos_add_le {A B M : K} (hM : zero ≤ M)
    (h : ∀ ε : K, zero < ε → A ≤ B + M * ε) : A ≤ B := by
  rcases OrdField.le_total A B with hle | hge
  · exact hle
  · rcases Classical.em (A = B) with heq | hne
    · rw [heq]; exact OrdField.le_refl B
    · exfalso
      have hdiff : zero < A - B := by
        have hlt := lt_of_le_of_ne' hge (Ne.symm hne)
        have h1 := add_lt_add_right' hlt (-B)
        rw [OrdField.add_neg_cancel, ← OrdField.sub_eq_add_neg] at h1
        exact h1
      have hden_pos : zero < M + one := by
        have h1 := add_le_add' hM (OrdField.le_refl (one : K))
        rw [OrdField.zero_add] at h1
        exact lt_of_lt_of_le' OrdField.zero_lt_one h1
      let ε : K := (A - B) / ((one + one) * (M + one))
      have h2m_pos : zero < (one + one) * (M + one) := mul_pos' two_pos' hden_pos
      have hε_pos : zero < ε := div_pos' hdiff h2m_pos
      have hbound := h ε hε_pos
      have hM_le : M ≤ M + one := by
        have := OrdField.add_le_add_left zero one M (le_of_lt' OrdField.zero_lt_one)
        rwa [add_zero'] at this
      have hMε : M * ε ≤ (A - B) / (one + one) := by
        have h1 : M * ε ≤ (M + one) * ε := mul_le_mul_of_nonneg_right' hM_le (le_of_lt' hε_pos)
        have h2 : (M + one) * ε = (A - B) / (one + one) := by
          dsimp only [ε]
          rw [OrdField.div_eq_mul_inv, OrdField.mul_comm (M + one) ((A - B) * _),
              OrdField.mul_assoc (A - B)]
          have hinv : (one / ((one + one) * (M + one))) * (M + one) = one / (one + one) := by
            have hmul : ((one / ((one + one) * (M + one))) * (M + one)) * (one + one) = one := by
              rw [OrdField.mul_assoc, OrdField.mul_comm (M + one) (one + one),
                  OrdField.mul_comm (one / _), OrdField.mul_inv_cancel _ (ne_of_gt' h2m_pos)]
            have hstep := congrArg (· * (one / (one + one))) hmul
            rw [OrdField.mul_assoc, OrdField.mul_inv_cancel _ (ne_of_gt' two_pos'),
                mul_one', OrdField.one_mul] at hstep
            exact hstep
          rw [hinv, ← OrdField.div_eq_mul_inv]
        rw [h2] at h1
        exact h1
      have hAB : A ≤ B + (A - B) / (one + one) :=
        OrdField.le_trans _ _ _ hbound (OrdField.add_le_add_left _ _ B hMε)
      have hsub : A - B ≤ (A - B) / (one + one) := by
        have h1 := add_le_add_right' hAB (-B)
        rw [← OrdField.sub_eq_add_neg, OrdField.add_comm B _, OrdField.add_assoc,
            OrdField.add_neg_cancel, add_zero'] at h1
        exact h1
      have hmul2 := (le_div_iff' two_pos').mp hsub
      rw [OrdField.mul_comm (A - B) (one + one), two_mul_eq_add] at hmul2
      have hle0 : A - B ≤ zero := by
        have h1 := add_le_add_right' hmul2 (-(A - B))
        rw [OrdField.add_assoc, OrdField.add_neg_cancel, add_zero'] at h1
        exact h1
      exact not_le_of_lt' hdiff hle0

/-- Theorem 11: Second-order Rothaus linearization: LSI(alpha) implies Poincare gap >= 2 * alpha. -/
theorem lsi_implies_poincare_linearization {n : Nat}
    (π : Fin n → K) (P : Fin n → Fin n → K) (g : Fin n → K)
    (EntSq : (Fin n → K) → K) (α M : K)
    (hα : zero ≤ α) (hM : zero ≤ M)
    (hLSI : ∀ f : Fin n → K, α * EntSq f ≤ dirichlet π P f)
    (hLin : ∀ ε : K, zero < ε →
      (one + one) * (ε * ε) * dVar π g - M * (ε * ε * ε) ≤
      EntSq (fun i => one + ε * g i)) :
    (one + one) * α * dVar π g ≤ dirichlet π P g := by
  have hDirScale : ∀ ε : K,
      dirichlet π P (fun i => one + ε * g i) = (ε * ε) * dirichlet π P g := by
    intro ε
    unfold dirichlet dirichletBilin
    have hinner :
        finSum n (fun i => finSum n (fun j =>
          π i * P i j * ((one + ε * g i) - (one + ε * g j)) *
          ((one + ε * g i) - (one + ε * g j)))) =
        (ε * ε) * finSum n (fun i => finSum n (fun j =>
          π i * P i j * (g i - g j) * (g i - g j))) := by
      rw [← finSum_const_mul]
      apply finSum_congr; intro i
      rw [← finSum_const_mul]
      apply finSum_congr; intro j
      have hd : (one + ε * g i) - (one + ε * g j) = ε * (g i - g j) := by
        rw [OrdField.sub_eq_add_neg, neg_add', OrdField.add_assoc one (ε * g i),
            OrdField.add_comm (ε * g i) (-one + -(ε * g j)),
            OrdField.add_assoc (-one) (-(ε * g j)) (ε * g i),
            ← OrdField.add_assoc one (-one),
            OrdField.add_neg_cancel, OrdField.zero_add, OrdField.add_comm (-(ε * g j)) (ε * g i),
            ← mul_neg', ← OrdField.left_distrib, ← OrdField.sub_eq_add_neg]
      rw [hd]
      calc π i * P i j * (ε * (g i - g j)) * (ε * (g i - g j))
          = (π i * P i j) * ((ε * (g i - g j)) * (ε * (g i - g j))) := OrdField.mul_assoc _ _ _
        _ = (π i * P i j) * ((ε * ε) * ((g i - g j) * (g i - g j))) := by
            rw [OrdField.mul_assoc ε (g i - g j), ← OrdField.mul_assoc (g i - g j) ε (g i - g j),
                OrdField.mul_comm (g i - g j) ε, OrdField.mul_assoc ε (g i - g j) (g i - g j),
                ← OrdField.mul_assoc ε ε]
        _ = (ε * ε) * ((π i * P i j) * ((g i - g j) * (g i - g j))) := by
            rw [← OrdField.mul_assoc, OrdField.mul_comm (π i * P i j) (ε * ε), OrdField.mul_assoc]
        _ = (ε * ε) * (π i * P i j * (g i - g j) * (g i - g j)) := by
            rw [← OrdField.mul_assoc (π i * P i j) (g i - g j) (g i - g j)]
    rw [hinner, ← OrdField.mul_assoc, OrdField.mul_comm (one / (one + one)) (ε * ε),
        OrdField.mul_assoc]
  apply le_of_forall_pos_add_le (OrdField.mul_nonneg α M hα hM)
  intro ε hε
  have h1 := hLSI (fun i => one + ε * g i)
  rw [hDirScale ε] at h1
  have h2 := mul_le_mul_of_nonneg_left' (hLin ε hε) hα
  have h3 := OrdField.le_trans _ _ _ h2 h1
  have hε2 : zero < ε * ε := mul_pos' hε hε
  have h4 := mul_le_mul_of_nonneg_left' h3 (le_of_lt' (inv_pos' hε2))
  have hlhs : (one / (ε * ε)) * (α * ((one + one) * (ε * ε) * dVar π g - M * (ε * ε * ε))) =
      (one + one) * α * dVar π g - (α * M) * ε := by
    rw [OrdField.sub_eq_add_neg, OrdField.left_distrib α, mul_neg',
        OrdField.left_distrib (one / (ε * ε)), mul_neg', ← OrdField.sub_eq_add_neg]
    have ht1 : (one / (ε * ε)) * (α * ((one + one) * (ε * ε) * dVar π g)) =
        (one + one) * α * dVar π g := by
      have hre : α * ((one + one) * (ε * ε) * dVar π g) =
          (ε * ε) * ((one + one) * α * dVar π g) := by
        calc α * ((one + one) * (ε * ε) * dVar π g)
            = α * ((ε * ε) * ((one + one) * dVar π g)) := by
              rw [OrdField.mul_comm (one + one) (ε * ε), OrdField.mul_assoc]
          _ = (ε * ε) * (α * ((one + one) * dVar π g)) := by
              rw [← OrdField.mul_assoc, OrdField.mul_comm α (ε * ε), OrdField.mul_assoc]
          _ = (ε * ε) * ((one + one) * α * dVar π g) := by
              rw [← OrdField.mul_assoc α (one + one), OrdField.mul_comm α (one + one)]
      rw [hre, ← OrdField.mul_assoc, OrdField.mul_comm (one / (ε * ε)) (ε * ε),
          OrdField.mul_inv_cancel _ (ne_of_gt' hε2), OrdField.one_mul]
    have ht2 : (one / (ε * ε)) * (α * (M * (ε * ε * ε))) = (α * M) * ε := by
      have hre : α * (M * (ε * ε * ε)) = (ε * ε) * ((α * M) * ε) := by
        calc α * (M * (ε * ε * ε))
            = (α * M) * ((ε * ε) * ε) := (OrdField.mul_assoc α M _).symm
          _ = (ε * ε) * ((α * M) * ε) := by
              rw [← OrdField.mul_assoc (α * M) (ε * ε) ε, OrdField.mul_comm (α * M) (ε * ε),
                  OrdField.mul_assoc]
      rw [hre, ← OrdField.mul_assoc, OrdField.mul_comm (one / (ε * ε)) (ε * ε),
          OrdField.mul_inv_cancel _ (ne_of_gt' hε2), OrdField.one_mul]
    rw [ht1, ht2]
  have hrhs : (one / (ε * ε)) * ((ε * ε) * dirichlet π P g) = dirichlet π P g := by
    rw [← OrdField.mul_assoc, OrdField.mul_comm (one / (ε * ε)) (ε * ε),
        OrdField.mul_inv_cancel _ (ne_of_gt' hε2), OrdField.one_mul]
  rw [hlhs, hrhs] at h4
  have h5 := add_le_add_right' h4 ((α * M) * ε)
  rw [OrdField.sub_eq_add_neg, OrdField.add_assoc, neg_add_cancel', add_zero'] at h5
  exact h5

/-- Theorem 12: Exact rational algebraic core of the logarithmic-mean MLSI inequality:
    (s^2 - 1) * (4(s - 1)/(s + 1)) = 4(s - 1)^2 for all s > 0. -/
theorem rational_log_mean_mlsi_kernel {s : K} (hs : zero < s) :
    (s * s - one) * (((one + one) + (one + one)) * (s - one) / (s + one)) =
    ((one + one) + (one + one)) * ((s - one) * (s - one)) := by
  have hs1 : zero < s + one := by
    have := add_lt_add_right' hs one
    rw [OrdField.zero_add] at this
    exact lt_trans' OrdField.zero_lt_one this
  have hdiff : s * s - one = (s - one) * (s + one) := by
    rw [OrdField.left_distrib (s - one) s one, mul_one', OrdField.sub_eq_add_neg,
        OrdField.sub_eq_add_neg, right_distrib' s (-one) s, neg_mul', OrdField.one_mul,
        OrdField.add_assoc (s * s) (-s), ← OrdField.add_assoc (-s) s (-one),
        neg_add_cancel', OrdField.zero_add]
  rw [hdiff, OrdField.div_eq_mul_inv,
      OrdField.mul_assoc (s - one) (s + one),
      ← OrdField.mul_assoc (s + one) (((one + one) + (one + one)) * (s - one)) (one / (s + one)),
      OrdField.mul_comm (s + one) (((one + one) + (one + one)) * (s - one)),
      OrdField.mul_assoc (((one + one) + (one + one)) * (s - one)) (s + one) (one / (s + one)),
      OrdField.mul_inv_cancel _ (ne_of_gt' hs1), mul_one',
      ← OrdField.mul_assoc (s - one) ((one + one) + (one + one)) (s - one),
      OrdField.mul_comm (s - one) ((one + one) + (one + one)),
      OrdField.mul_assoc ((one + one) + (one + one)) (s - one) (s - one)]

/-- Theorem 13: Modified LSI dominates 2 * alpha_LSI:
    given pointwise log-mean domination `4 (s_i - s_j)^2 <= (s_i^2 - s_j^2)(L_i - L_j)`,
    we obtain `2 * alpha_LSI * Ent <= (1/2) * E(s^2, L)`. -/
theorem mlsi_dominates_two_lsi {n : Nat}
    (π : Fin n → K) (P : Fin n → Fin n → K)
    (s L : Fin n → K) (EntVal αLSI : K)
    (hπ : ∀ i, zero ≤ π i) (hP : ∀ i j, zero ≤ P i j)
    (hLSI : αLSI * EntVal ≤ dirichlet π P s)
    (hKernel : ∀ i j, ((one + one) + (one + one)) * ((s i - s j) * (s i - s j)) ≤
                      (s i * s i - s j * s j) * (L i - L j)) :
    (one + one) * αLSI * EntVal ≤
      (one / (one + one)) * dirichletBilin π P (fun i => s i * s i) L := by
  have hDir4 : ((one + one) + (one + one)) * dirichlet π P s ≤
      dirichletBilin π P (fun i => s i * s i) L := by
    unfold dirichlet dirichletBilin
    have h4 : ((one + one) + (one + one)) *
        ((one / (one + one)) * finSum n (fun i => finSum n (fun j =>
          π i * P i j * (s i - s j) * (s i - s j)))) =
        (one / (one + one)) * finSum n (fun i => finSum n (fun j =>
          π i * P i j * (((one + one) + (one + one)) * ((s i - s j) * (s i - s j))))) := by
      rw [← OrdField.mul_assoc, OrdField.mul_comm ((one + one) + (one + one)) (one / (one + one)),
          OrdField.mul_assoc, ← finSum_const_mul]
      apply congrArg ((one / (one + one)) * ·)
      apply finSum_congr; intro i
      rw [← finSum_const_mul]
      apply finSum_congr; intro j
      rw [OrdField.mul_assoc (π i * P i j) (s i - s j) (s i - s j),
          ← OrdField.mul_assoc ((one + one) + (one + one)),
          OrdField.mul_comm ((one + one) + (one + one)) (π i * P i j),
          OrdField.mul_assoc]
    rw [h4]
    apply mul_le_mul_of_nonneg_left' _ (le_of_lt' (inv_pos' two_pos'))
    apply finSum_le_finSum; intro i
    apply finSum_le_finSum; intro j
    rw [OrdField.mul_assoc (π i * P i j) (s i * s i - s j * s j) (L i - L j)]
    exact mul_le_mul_of_nonneg_left' (hKernel i j) (OrdField.mul_nonneg _ _ (hπ i) (hP i j))
  have h2 := mul_le_mul_of_nonneg_left' hDir4 (le_of_lt' (inv_pos' two_pos'))
  have h4div2 : (one / (one + one)) * ((one + one) + (one + one)) = (one + one : K) := by
    rw [OrdField.left_distrib, OrdField.mul_comm (one / (one + one)) (one + one),
        OrdField.mul_inv_cancel _ (ne_of_gt' (two_pos' (K := K)))]
  rw [← OrdField.mul_assoc, h4div2] at h2
  have hstep := mul_le_mul_of_nonneg_left' hLSI (le_of_lt' two_pos')
  rw [← OrdField.mul_assoc] at hstep
  exact OrdField.le_trans _ _ _ hstep h2

/-- Theorem 14: Poincare gap dominates MLSI constant via second-order linearization:
    `alpha_MLSI <= lambda_gap`. -/
theorem poincare_dominates_mlsi_linearization {n : Nat}
    (π : Fin n → K) (P : Fin n → Fin n → K) (g : Fin n → K)
    (Ent1 : (Fin n → K) → K) (LogF : (Fin n → K) → (Fin n → K))
    (αMLSI M1 M2 : K)
    (hα : zero ≤ αMLSI) (hM1 : zero ≤ M1) (hM2 : zero ≤ M2)
    (hMLSI : ∀ f : Fin n → K, αMLSI * Ent1 f ≤ (one / (one + one)) * dirichletBilin π P f (LogF f))
    (hEntLin : ∀ ε : K, zero < ε →
      (one / (one + one)) * (ε * ε) * dVar π g - M1 * (ε * ε * ε) ≤
      Ent1 (fun i => one + ε * g i))
    (hDirLin : ∀ ε : K, zero < ε →
      (one / (one + one)) * dirichletBilin π P (fun i => one + ε * g i) (LogF (fun i => one + ε * g i)) ≤
      (one / (one + one)) * (ε * ε) * dirichlet π P g + M2 * (ε * ε * ε)) :
    αMLSI * dVar π g ≤ dirichlet π P g := by
  let Mtot : K := (one + one) * (αMLSI * M1 + M2)
  have hMtot : zero ≤ Mtot := by
    apply OrdField.mul_nonneg (one + one) _ (le_of_lt' two_pos')
    have := add_le_add' (OrdField.mul_nonneg _ _ hα hM1) hM2
    rwa [OrdField.zero_add] at this
  apply le_of_forall_pos_add_le hMtot
  intro ε hε
  have h1 := hMLSI (fun i => one + ε * g i)
  have h2 := mul_le_mul_of_nonneg_left' (hEntLin ε hε) hα
  have h3 := OrdField.le_trans _ _ _ h2 (OrdField.le_trans _ _ _ h1 (hDirLin ε hε))
  have hε2 : zero < ε * ε := mul_pos' hε hε
  have hscale : zero ≤ (one + one) / (ε * ε) := le_of_lt' (div_pos' two_pos' hε2)
  have h4 := mul_le_mul_of_nonneg_left' h3 hscale
  have hcancel_half : ((one + one) / (ε * ε)) * ((one / (one + one)) * (ε * ε)) = one := by
    rw [OrdField.div_eq_mul_inv, OrdField.mul_assoc (one + one) (one / (ε * ε)),
        ← OrdField.mul_assoc (one / (ε * ε)) (one / (one + one)) (ε * ε),
        OrdField.mul_comm (one / (ε * ε)) (one / (one + one)),
        OrdField.mul_assoc (one / (one + one)) (one / (ε * ε)) (ε * ε),
        OrdField.mul_comm (one / (ε * ε)) (ε * ε),
        OrdField.mul_inv_cancel _ (ne_of_gt' hε2), mul_one',
        OrdField.mul_inv_cancel _ (ne_of_gt' two_pos')]
  have hcancel_cube : ((one + one) / (ε * ε)) * (ε * ε * ε) = (one + one) * ε := by
    rw [OrdField.div_eq_mul_inv, OrdField.mul_assoc (one + one) (one / (ε * ε)),
        ← OrdField.mul_assoc (one / (ε * ε)) (ε * ε) ε,
        OrdField.mul_comm (one / (ε * ε)) (ε * ε),
        OrdField.mul_inv_cancel _ (ne_of_gt' hε2), OrdField.one_mul]
  have hlhs : ((one + one) / (ε * ε)) *
      (αMLSI * ((one / (one + one)) * (ε * ε) * dVar π g - M1 * (ε * ε * ε))) =
      αMLSI * dVar π g - (one + one) * (αMLSI * M1) * ε := by
    rw [OrdField.sub_eq_add_neg, OrdField.left_distrib αMLSI, mul_neg',
        OrdField.left_distrib ((one + one) / (ε * ε)), mul_neg', ← OrdField.sub_eq_add_neg]
    have t1 : ((one + one) / (ε * ε)) * (αMLSI * ((one / (one + one)) * (ε * ε) * dVar π g)) =
        αMLSI * dVar π g := by
      have hr : αMLSI * ((one / (one + one)) * (ε * ε) * dVar π g) =
          ((one / (one + one)) * (ε * ε)) * (αMLSI * dVar π g) := by
        rw [← OrdField.mul_assoc αMLSI, OrdField.mul_comm αMLSI ((one / (one + one)) * (ε * ε)),
            OrdField.mul_assoc]
      rw [hr, ← OrdField.mul_assoc, hcancel_half, OrdField.one_mul]
    have t2 : ((one + one) / (ε * ε)) * (αMLSI * (M1 * (ε * ε * ε))) =
        (one + one) * (αMLSI * M1) * ε := by
      rw [← OrdField.mul_assoc αMLSI M1 (ε * ε * ε),
          ← OrdField.mul_assoc ((one + one) / (ε * ε)) (αMLSI * M1),
          OrdField.mul_comm ((one + one) / (ε * ε)) (αMLSI * M1),
          OrdField.mul_assoc (αMLSI * M1), hcancel_cube,
          ← OrdField.mul_assoc (αMLSI * M1) (one + one) ε,
          OrdField.mul_comm (αMLSI * M1) (one + one)]
    rw [t1, t2]
  have hrhs : ((one + one) / (ε * ε)) *
      ((one / (one + one)) * (ε * ε) * dirichlet π P g + M2 * (ε * ε * ε)) =
      dirichlet π P g + (one + one) * M2 * ε := by
    rw [OrdField.left_distrib]
    have t1 : ((one + one) / (ε * ε)) * ((one / (one + one)) * (ε * ε) * dirichlet π P g) =
        dirichlet π P g := by
      rw [← OrdField.mul_assoc, hcancel_half, OrdField.one_mul]
    have t2 : ((one + one) / (ε * ε)) * (M2 * (ε * ε * ε)) = (one + one) * M2 * ε := by
      rw [← OrdField.mul_assoc ((one + one) / (ε * ε)) M2,
          OrdField.mul_comm ((one + one) / (ε * ε)) M2,
          OrdField.mul_assoc M2, hcancel_cube,
          ← OrdField.mul_assoc M2 (one + one) ε, OrdField.mul_comm M2 (one + one)]
    rw [t1, t2]
  rw [hlhs, hrhs] at h4
  have h5 := add_le_add_right' h4 ((one + one) * (αMLSI * M1) * ε)
  rw [OrdField.sub_eq_add_neg, OrdField.add_assoc, neg_add_cancel', add_zero'] at h5
  have hcomb : (dirichlet π P g + (one + one) * M2 * ε) + (one + one) * (αMLSI * M1) * ε =
      dirichlet π P g + Mtot * ε := by
    dsimp only [Mtot]
    rw [OrdField.add_assoc, OrdField.add_comm ((one + one) * M2 * ε) ((one + one) * (αMLSI * M1) * ε),
        ← right_distrib', ← OrdField.left_distrib]
  rw [hcomb] at h5
  exact h5

/-- Theorem 15: Exact Rothaus defective-to-tight LSI conversion formula.
    Combining Rothaus centering, defective LSI, and Poincare gap yields tight LSI with
    `alpha_tight = (alpha_def * lam_gap) / (lam_gap + (D + 2) * alpha_def)`. -/
theorem rothaus_defective_to_tight_lsi
    {EntF EntC VarF DirF αDef lamGap D : K}
    (hα : zero < αDef) (hlam : zero < lamGap) (hD : zero ≤ D)
    (hRothaus : EntF ≤ EntC + (one + one) * VarF)
    (hDef : EntC ≤ (one / αDef) * DirF + D * VarF)
    (hPoinc : lamGap * VarF ≤ DirF) :
    ((αDef * lamGap) / (lamGap + (D + (one + one)) * αDef)) * EntF ≤ DirF := by
  have hD2 : zero < D + (one + one) := by
    have h1 := add_le_add' hD (OrdField.le_refl (one + one : K))
    rw [OrdField.zero_add] at h1
    exact lt_of_lt_of_le' two_pos' h1
  have hden : zero < lamGap + (D + (one + one)) * αDef := by
    have hpos := mul_pos' hD2 hα
    have h1 := add_lt_add_left' hpos lamGap
    rw [add_zero'] at h1
    exact lt_trans' hlam h1
  have hVar : VarF ≤ (one / lamGap) * DirF := by
    have h1 := mul_le_mul_of_nonneg_left' hPoinc (le_of_lt' (inv_pos' hlam))
    rw [← OrdField.mul_assoc, OrdField.mul_comm (one / lamGap) lamGap,
        OrdField.mul_inv_cancel _ (ne_of_gt' hlam), OrdField.one_mul] at h1
    exact h1
  have hEnt1 : EntF ≤ (one / αDef) * DirF + (D + (one + one)) * VarF := by
    have h1 := add_le_add_right' hDef ((one + one) * VarF)
    rw [OrdField.add_assoc, ← right_distrib' D (one + one) VarF] at h1
    exact OrdField.le_trans _ _ _ hRothaus h1
  have hEnt2 : EntF ≤ (one / αDef + (D + (one + one)) * (one / lamGap)) * DirF := by
    have h1 := mul_le_mul_of_nonneg_left' hVar (le_of_lt' hD2)
    rw [← OrdField.mul_assoc] at h1
    have h2 := OrdField.add_le_add_left _ _ ((one / αDef) * DirF) h1
    rw [← right_distrib'] at h2
    exact OrdField.le_trans _ _ _ hEnt1 h2
  have hcoeff : ((αDef * lamGap) / (lamGap + (D + (one + one)) * αDef)) *
      (one / αDef + (D + (one + one)) * (one / lamGap)) = one := by
    have hsum : (αDef * lamGap) * (one / αDef + (D + (one + one)) * (one / lamGap)) =
        lamGap + (D + (one + one)) * αDef := by
      rw [OrdField.left_distrib]
      have t1 : (αDef * lamGap) * (one / αDef) = lamGap := by
        rw [OrdField.mul_comm αDef lamGap, OrdField.mul_assoc,
            OrdField.mul_inv_cancel _ (ne_of_gt' hα), mul_one']
      have t2 : (αDef * lamGap) * ((D + (one + one)) * (one / lamGap)) =
          (D + (one + one)) * αDef := by
        rw [← OrdField.mul_assoc (αDef * lamGap) (D + (one + one)),
            OrdField.mul_comm (αDef * lamGap) (D + (one + one)),
            OrdField.mul_assoc (D + (one + one)) (αDef * lamGap) (one / lamGap),
            OrdField.mul_assoc αDef lamGap (one / lamGap),
            OrdField.mul_inv_cancel _ (ne_of_gt' hlam), mul_one']
      rw [t1, t2]
    rw [OrdField.div_eq_mul_inv, OrdField.mul_assoc (αDef * lamGap),
        OrdField.mul_comm (one / _) (one / αDef + _), ← OrdField.mul_assoc, hsum,
        OrdField.mul_inv_cancel _ (ne_of_gt' hden)]
  have htight_pos : zero < (αDef * lamGap) / (lamGap + (D + (one + one)) * αDef) :=
    div_pos' (mul_pos' hα hlam) hden
  have hfinal := mul_le_mul_of_nonneg_left' hEnt2 (le_of_lt' htight_pos)
  rw [← OrdField.mul_assoc, hcoeff, OrdField.one_mul] at hfinal
  exact hfinal

/-- Theorem 16: Strict monotonicity and ceiling bounds on the Rothaus tight LSI constant. -/
theorem rothaus_tight_constant_monotone_and_bounds {αDef lamGap D : K}
    (hα : zero < αDef) (hlam : zero < lamGap) (hD : zero ≤ D) :
    let αTight := (αDef * lamGap) / (lamGap + (D + (one + one)) * αDef)
    zero < αTight ∧ αTight < αDef ∧ αTight < lamGap / (D + (one + one)) := by
  have hD2 : zero < D + (one + one) := by
    have h1 := add_le_add' hD (OrdField.le_refl (one + one : K))
    rw [OrdField.zero_add] at h1
    exact lt_of_lt_of_le' two_pos' h1
  have hD2α : zero < (D + (one + one)) * αDef := mul_pos' hD2 hα
  have hden : zero < lamGap + (D + (one + one)) * αDef := by
    have h1 := add_lt_add_left' hD2α lamGap
    rw [add_zero'] at h1
    exact lt_trans' hlam h1
  refine ⟨div_pos' (mul_pos' hα hlam) hden, ?_, ?_⟩
  · rw [div_lt_iff' hden]
    have h1 : lamGap < lamGap + (D + (one + one)) * αDef := by
      have := add_lt_add_left' hD2α lamGap
      rwa [add_zero'] at this
    exact mul_lt_mul_of_pos_left' h1 hα
  · rw [div_lt_iff' hden]
    have h1 : (D + (one + one)) * αDef < lamGap + (D + (one + one)) * αDef := by
      have := add_lt_add_right' hlam ((D + (one + one)) * αDef)
      rwa [OrdField.zero_add] at this
    have h2 := mul_lt_mul_of_pos_left' h1 hlam
    have h3 := mul_lt_mul_of_pos_right' h2 (inv_pos' hD2)
    have hlhs : lamGap * ((D + (one + one)) * αDef) * (one / (D + (one + one))) = αDef * lamGap := by
      rw [OrdField.mul_comm (D + (one + one)) αDef, ← OrdField.mul_assoc lamGap αDef (D + (one + one)),
          OrdField.mul_assoc (lamGap * αDef) (D + (one + one)) (one / (D + (one + one))),
          OrdField.mul_inv_cancel _ (ne_of_gt' hD2), mul_one', OrdField.mul_comm lamGap αDef]
    have hrhs : lamGap * (lamGap + (D + (one + one)) * αDef) * (one / (D + (one + one))) =
        lamGap / (D + (one + one)) * (lamGap + (D + (one + one)) * αDef) := by
      rw [OrdField.div_eq_mul_inv lamGap (D + (one + one)), OrdField.mul_assoc lamGap (lamGap + _),
          OrdField.mul_comm (lamGap + _) (one / (D + (one + one))), ← OrdField.mul_assoc]
    rwa [hlhs, hrhs] at h3

/-- Helper for 2-element sums over `Fin 2`. -/
theorem finSum_two (f : Fin 2 → K) : finSum 2 f = f 0 + f 1 := by
  simp only [finSum, OrdField.zero_add]
  rfl

/-- Theorem 17: Exact Poincare spectral gap = 1 for the asymmetric 2-point Bernoulli chain Ber(p). -/
theorem bernoulli_two_point_exact_poincare (p : K) (f : Fin 2 → K) :
    let π : Fin 2 → K := fun i => if i.val = 0 then one - p else p
    let P : Fin 2 → Fin 2 → K := fun _ j => π j
    dirichlet π P f = dVar π f := by
  intro π P
  have hπ1 : finSum 2 π = one := by
    rw [finSum_two]
    change (one - p) + p = one
    rw [OrdField.sub_eq_add_neg, OrdField.add_assoc, neg_add_cancel', add_zero']
  have hdir : dirichlet π P f = (one - p) * p * ((f 0 - f 1) * (f 0 - f 1)) := by
    unfold dirichlet dirichletBilin
    rw [finSum_two, finSum_two, finSum_two]
    change (one / (one + one)) *
      (((one - p) * (one - p) * (f 0 - f 0) * (f 0 - f 0) +
        (one - p) * p * (f 0 - f 1) * (f 0 - f 1)) +
       (p * (one - p) * (f 1 - f 0) * (f 1 - f 0) +
        p * p * (f 1 - f 1) * (f 1 - f 1))) =
      (one - p) * p * ((f 0 - f 1) * (f 0 - f 1))
    rw [sub_self', sub_self', mul_zero', mul_zero',
        OrdField.zero_add, add_zero']
    have hflip : (f 1 - f 0) * (f 1 - f 0) = (f 0 - f 1) * (f 0 - f 1) := by
      have hn : f 1 - f 0 = -(f 0 - f 1) := by
        rw [OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, neg_add', neg_neg', OrdField.add_comm]
      rw [hn, neg_mul_neg']
    rw [OrdField.mul_assoc ((one - p) * p) (f 0 - f 1) (f 0 - f 1),
        OrdField.mul_assoc (p * (one - p)) (f 1 - f 0) (f 1 - f 0), hflip,
        OrdField.mul_comm p (one - p),
        ← two_mul_eq_add ((one - p) * p * ((f 0 - f 1) * (f 0 - f 1))),
        ← OrdField.mul_assoc, OrdField.mul_comm (one / (one + one)) (one + one),
        OrdField.mul_inv_cancel _ (ne_of_gt' two_pos'), OrdField.one_mul]
  have hvar : dVar π f = (one - p) * p * ((f 0 - f 1) * (f 0 - f 1)) := by
    unfold dVar dCov dMean
    rw [finSum_two, finSum_two]
    change (one - p) * (f 0 - ((one - p) * f 0 + p * f 1)) * (f 0 - ((one - p) * f 0 + p * f 1)) +
      p * (f 1 - ((one - p) * f 0 + p * f 1)) * (f 1 - ((one - p) * f 0 + p * f 1)) =
      (one - p) * p * ((f 0 - f 1) * (f 0 - f 1))
    have hd0 : f 0 - ((one - p) * f 0 + p * f 1) = p * (f 0 - f 1) := by
      rw [OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, right_distrib' one (-p) (f 0),
          OrdField.one_mul, neg_mul', neg_add', neg_add', neg_neg',
          ← OrdField.add_assoc (f 0) (-f 0 + p * f 0),
          ← OrdField.add_assoc (f 0) (-f 0) (p * f 0),
          OrdField.add_neg_cancel, OrdField.zero_add, ← mul_neg',
          ← OrdField.left_distrib, ← OrdField.sub_eq_add_neg]
    have hd1 : f 1 - ((one - p) * f 0 + p * f 1) = -((one - p) * (f 0 - f 1)) := by
      have hsub1 : f 1 + -(p * f 1) = (one - p) * f 1 := by
        rw [OrdField.sub_eq_add_neg, right_distrib' one (-p) (f 1), OrdField.one_mul, neg_mul']
      rw [OrdField.sub_eq_add_neg, neg_add', OrdField.add_comm (-((one - p) * f 0)) (-(p * f 1)),
          ← OrdField.add_assoc, hsub1, ← mul_neg', ← OrdField.left_distrib,
          OrdField.sub_eq_add_neg (f 0) (f 1), OrdField.left_distrib, OrdField.left_distrib,
          mul_neg', mul_neg', neg_add', neg_neg', OrdField.add_comm]
    rw [hd0, hd1, mul_neg', mul_neg', neg_mul', neg_neg']
    have ht0 : (one - p) * (p * (f 0 - f 1)) * (p * (f 0 - f 1)) =
        p * ((one - p) * p * ((f 0 - f 1) * (f 0 - f 1))) := by
      calc (one - p) * (p * (f 0 - f 1)) * (p * (f 0 - f 1))
          = ((one - p) * p) * ((f 0 - f 1) * (p * (f 0 - f 1))) := by
            rw [← OrdField.mul_assoc (one - p) p (f 0 - f 1), OrdField.mul_assoc]
        _ = ((one - p) * p) * (p * ((f 0 - f 1) * (f 0 - f 1))) := by
            rw [← OrdField.mul_assoc (f 0 - f 1) p (f 0 - f 1), OrdField.mul_comm (f 0 - f 1) p,
                OrdField.mul_assoc p (f 0 - f 1) (f 0 - f 1)]
        _ = p * ((one - p) * p * ((f 0 - f 1) * (f 0 - f 1))) := by
            rw [← OrdField.mul_assoc, OrdField.mul_comm ((one - p) * p) p, OrdField.mul_assoc]
    have ht1 : p * ((one - p) * (f 0 - f 1)) * ((one - p) * (f 0 - f 1)) =
        (one - p) * ((one - p) * p * ((f 0 - f 1) * (f 0 - f 1))) := by
      calc p * ((one - p) * (f 0 - f 1)) * ((one - p) * (f 0 - f 1))
          = (p * (one - p)) * ((f 0 - f 1) * ((one - p) * (f 0 - f 1))) := by
            rw [← OrdField.mul_assoc p (one - p) (f 0 - f 1), OrdField.mul_assoc]
        _ = ((one - p) * p) * ((one - p) * ((f 0 - f 1) * (f 0 - f 1))) := by
            rw [OrdField.mul_comm p (one - p), ← OrdField.mul_assoc (f 0 - f 1) (one - p) (f 0 - f 1),
                OrdField.mul_comm (f 0 - f 1) (one - p), OrdField.mul_assoc (one - p) (f 0 - f 1) (f 0 - f 1)]
        _ = (one - p) * ((one - p) * p * ((f 0 - f 1) * (f 0 - f 1))) := by
            rw [← OrdField.mul_assoc, OrdField.mul_comm ((one - p) * p) (one - p), OrdField.mul_assoc]
    rw [ht0, ht1, ← right_distrib', OrdField.add_comm p (one - p),
        OrdField.sub_eq_add_neg, OrdField.add_assoc, neg_add_cancel', add_zero', OrdField.one_mul]
  rw [hdir, hvar]

/-- Theorem 18: Exact symmetric Bernoulli Ber(1/2) saturation:
    at p = 1/2, `dirichlet / (2 * Var) = 1/2`, saturating `2 * alpha_LSI = alpha_MLSI = lambda_gap = 1`. -/
theorem bernoulli_symmetric_lsi_mlsi_gap_coincidence (f : Fin 2 → K) :
    let half : K := one / (one + one)
    let π : Fin 2 → K := fun i => if i.val = 0 then one - half else half
    let P : Fin 2 → Fin 2 → K := fun _ j => π j
    (one + one) * (half * dVar π f) = dirichlet π P f := by
  intro half π P
  rw [bernoulli_two_point_exact_poincare half f, ← OrdField.mul_assoc]
  dsimp only [half]
  rw [OrdField.mul_inv_cancel _ (ne_of_gt' two_pos'), OrdField.one_mul]

/-- Theorem 19: Exact asymmetric Bernoulli LSI-vs-Poincare separation ceiling:
    for `p = 1 / 2^r` and indicator test function `f = (0, 1)`, any LSI constant satisfying
    `alpha * (p * L) <= p * (1 - p)` with `L >= (2/3) * r` obeys `alpha < 3 / (2 * r)`
    while `lambda_gap(Ber(p)) = 1`. -/
theorem bernoulli_asymmetric_lsi_rational_ceiling (r : Nat) (hr : 0 < r)
    (α L : K)
    (hp_def : K)
    (hp_pos : zero < hp_def) (_hp_lt1 : hp_def < one)
    (hL : ((one + one) / (one + one + one)) * OrdField.ofNat r ≤ L)
    (hLSI_ind : α * (hp_def * L) ≤ hp_def * (one - hp_def)) :
    α < (one + one + one) / ((one + one) * OrdField.ofNat r) := by
  have h3_pos : (zero : K) < one + one + one := by
    have := add_lt_add_right' two_pos' (one : K)
    rw [OrdField.zero_add] at this
    exact lt_trans' OrdField.zero_lt_one this
  have hr_pos : zero < (OrdField.ofNat r : K) := by
    cases r with
    | zero => contradiction
    | succ m =>
      rw [OrdField.ofNat_succ]
      have hge0 : ∀ k : Nat, zero ≤ (OrdField.ofNat k : K) := by
        intro k
        induction k with
        | zero => rw [OrdField.ofNat_zero]; exact OrdField.le_refl zero
        | succ k ih =>
          rw [OrdField.ofNat_succ]
          have := add_le_add' ih (le_of_lt' OrdField.zero_lt_one)
          rwa [OrdField.zero_add] at this
      have h1 := add_le_add_right' (hge0 m) (one : K)
      rw [OrdField.zero_add] at h1
      exact lt_of_lt_of_le' OrdField.zero_lt_one h1
  have h2r_pos : zero < (one + one) * OrdField.ofNat r := mul_pos' two_pos' hr_pos
  have hfrac_pos : zero < ((one + one) / (one + one + one)) * OrdField.ofNat r :=
    mul_pos' (div_pos' two_pos' h3_pos) hr_pos
  have hL_pos : zero < L := lt_of_lt_of_le' hfrac_pos hL
  -- Cancel hp_def > 0 from hLSI_ind: alpha * L <= 1 - p < 1
  have hαL : α * L ≤ one - hp_def := by
    have h1 := mul_le_mul_of_nonneg_left' hLSI_ind (le_of_lt' (inv_pos' hp_pos))
    have hL1 : (one / hp_def) * (α * (hp_def * L)) = α * L := by
      rw [← OrdField.mul_assoc α hp_def L, OrdField.mul_comm α hp_def,
          OrdField.mul_assoc hp_def α L, ← OrdField.mul_assoc (one / hp_def) hp_def,
          OrdField.mul_comm (one / hp_def) hp_def,
          OrdField.mul_inv_cancel _ (ne_of_gt' hp_pos), OrdField.one_mul]
    have hR1 : (one / hp_def) * (hp_def * (one - hp_def)) = one - hp_def := by
      rw [← OrdField.mul_assoc, OrdField.mul_comm (one / hp_def) hp_def,
          OrdField.mul_inv_cancel _ (ne_of_gt' hp_pos), OrdField.one_mul]
    rw [hL1, hR1] at h1
    exact h1
  have h1mp_lt1 : one - hp_def < one := by
    have hneg : -hp_def < zero := by
      have := add_lt_add_right' hp_pos (-hp_def)
      rwa [OrdField.zero_add, OrdField.add_neg_cancel] at this
    have := add_lt_add_left' hneg (one : K)
    rwa [add_zero', ← OrdField.sub_eq_add_neg] at this
  have hαL_lt1 : α * L < one := lt_of_le_of_lt' hαL h1mp_lt1
  rcases OrdField.le_total α zero with hα_neg | hα_nonneg
  · exact lt_of_le_of_lt' hα_neg (div_pos' h3_pos h2r_pos)
  · have hα_low : α * (((one + one) / (one + one + one)) * OrdField.ofNat r) < one :=
      lt_of_le_of_lt' (mul_le_mul_of_nonneg_left' hL hα_nonneg) hαL_lt1
    rw [lt_div_iff' h2r_pos]
    have hmul3 := mul_lt_mul_of_pos_right' hα_low h3_pos
    rw [OrdField.one_mul] at hmul3
    have hrew : α * (((one + one) / (one + one + one)) * OrdField.ofNat r) * (one + one + one) =
        α * ((one + one) * OrdField.ofNat r) := by
      rw [OrdField.mul_assoc α, OrdField.mul_assoc ((one + one) / (one + one + one)),
          OrdField.mul_comm (OrdField.ofNat r) (one + one + one),
          ← OrdField.mul_assoc ((one + one) / (one + one + one)),
          div_mul_cancel' (ne_of_gt' h3_pos)]
    rwa [hrew] at hmul3

/-- Theorem 20: Exact two-block product tensorization of variance and Poincare spectral gap:
    if `Var(f) <= E_A[Var_B(f)] + E_B[Var_A(f)]` and each factor has gap `>= lam_min`,
    then `lam_min * Var(f) <= E_A[E_B(f)] + E_B[E_A(f)]`. -/
theorem product_two_block_poincare_tensorization
    {VarAB EVarA EVarB EDirA EDirB lamA lamB lamMin : K}
    (hSubadd : VarAB ≤ EVarA + EVarB)
    (hVarA : zero ≤ EVarA) (hVarB : zero ≤ EVarB)
    (hMinA : lamMin ≤ lamA) (hMinB : lamMin ≤ lamB)
    (hPoincA : lamA * EVarA ≤ EDirA)
    (hPoincB : lamB * EVarB ≤ EDirB)
    (hMinPos : zero ≤ lamMin) :
    lamMin * VarAB ≤ EDirA + EDirB := by
  have h1 := mul_le_mul_of_nonneg_left' hSubadd hMinPos
  rw [OrdField.left_distrib] at h1
  have hA : lamMin * EVarA ≤ EDirA :=
    OrdField.le_trans _ (lamA * EVarA) _ (mul_le_mul_of_nonneg_right' hMinA hVarA) hPoincA
  have hB : lamMin * EVarB ≤ EDirB :=
    OrdField.le_trans _ (lamB * EVarB) _ (mul_le_mul_of_nonneg_right' hMinB hVarB) hPoincB
  exact OrdField.le_trans _ _ _ h1 (add_le_add' hA hB)

end DiscreteLSI
end LSIDoobAssembly
