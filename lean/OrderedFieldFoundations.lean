/-
  OrderedFieldFoundations.lean
  Standalone zero-Mathlib ordered-field & finite-sum Markov foundation
  for ARR-2026-2MF2AYPVBX9V5T7Y (v2).
-/

namespace LSIDoobAssembly

/-- Minimal axiomatic Archimedean ordered field interface, instantiated below by `Rat`. -/
class OrdField (K : Type) extends Add K, Sub K, Mul K, Div K, Neg K, LE K, LT K where
  zero : K
  one : K
  ofNat : Nat → K
  add_comm : ∀ a b : K, a + b = b + a
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  zero_add : ∀ a : K, zero + a = a
  add_neg_cancel : ∀ a : K, a + (-a) = zero
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  one_mul : ∀ a : K, one * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ a : K, a ≠ zero → a * (one / a) = one
  div_eq_mul_inv : ∀ a b : K, a / b = a * (one / b)
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ a b c : K, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : K, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ (a ≤ b ∧ ¬ b ≤ a)
  add_le_add_left : ∀ a b c : K, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ a b : K, zero ≤ a → zero ≤ b → zero ≤ a * b
  zero_lt_one : zero < one
  ofNat_zero : ofNat 0 = zero
  ofNat_succ : ∀ n : Nat, ofNat (n + 1) = ofNat n + one
  archimedean : ∀ x : K, ∃ n : Nat, x ≤ ofNat n

export OrdField (zero one)

section BasicOrdField

variable {K : Type} [OrdField K]

theorem add_zero' (a : K) : a + zero = a := by
  rw [OrdField.add_comm, OrdField.zero_add]

theorem neg_add_cancel' (a : K) : (-a) + a = zero := by
  rw [OrdField.add_comm, OrdField.add_neg_cancel]

theorem sub_self' (a : K) : a - a = zero := by
  rw [OrdField.sub_eq_add_neg, OrdField.add_neg_cancel]

theorem mul_one' (a : K) : a * one = a := by
  rw [OrdField.mul_comm, OrdField.one_mul]

theorem right_distrib' (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [OrdField.mul_comm, OrdField.left_distrib, OrdField.mul_comm c a, OrdField.mul_comm c b]

theorem mul_zero' (a : K) : a * zero = zero := by
  have h1 : a * zero + a * zero = a * zero := by
    rw [← OrdField.left_distrib, OrdField.zero_add]
  have h2 : (a * zero + a * zero) + (-(a * zero)) = a * zero + (-(a * zero)) :=
    congrArg (· + (-(a * zero))) h1
  rw [OrdField.add_assoc, OrdField.add_neg_cancel, add_zero'] at h2
  exact h2

theorem zero_mul' (a : K) : zero * a = zero := by
  rw [OrdField.mul_comm, mul_zero']

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = zero) : -a = b := by
  have h1 : (-a) + (a + b) = (-a) + zero := congrArg ((-a) + ·) h
  rw [← OrdField.add_assoc, neg_add_cancel', OrdField.zero_add, add_zero'] at h1
  exact h1.symm

theorem neg_neg' (a : K) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel' a)

theorem neg_zero' : -(zero : K) = zero :=
  neg_eq_of_add_eq_zero (OrdField.zero_add zero)

theorem neg_add' (a b : K) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
      = (a + (-a)) + (b + (-b)) := by
        rw [OrdField.add_assoc, ← OrdField.add_assoc b (-a) (-b), OrdField.add_comm b (-a),
            OrdField.add_assoc (-a) b (-b), ← OrdField.add_assoc]
    _ = zero + zero := by rw [OrdField.add_neg_cancel, OrdField.add_neg_cancel]
    _ = zero := OrdField.zero_add zero

theorem mul_neg' (a b : K) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← OrdField.left_distrib, OrdField.add_neg_cancel, mul_zero']

theorem neg_mul' (a b : K) : (-a) * b = -(a * b) := by
  rw [OrdField.mul_comm, mul_neg', OrdField.mul_comm]

theorem neg_mul_neg' (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul', mul_neg', neg_neg']

theorem add_le_add_right' {a b : K} (h : a ≤ b) (c : K) : a + c ≤ b + c := by
  rw [OrdField.add_comm a c, OrdField.add_comm b c]
  exact OrdField.add_le_add_left a b c h

theorem add_le_add' {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrdField.le_trans _ (b + c) _ (add_le_add_right' h1 c) (OrdField.add_le_add_left c d b h2)

theorem le_iff_sub_nonneg {a b : K} : a ≤ b ↔ zero ≤ b - a := by
  constructor
  · intro h
    have h1 := OrdField.add_le_add_left a b (-a) h
    rw [neg_add_cancel', OrdField.add_comm (-a) b, ← OrdField.sub_eq_add_neg] at h1
    exact h1
  · intro h
    have h1 := OrdField.add_le_add_left zero (b - a) a h
    rw [add_zero', OrdField.sub_eq_add_neg, OrdField.add_comm b (-a), ← OrdField.add_assoc,
        OrdField.add_neg_cancel, OrdField.zero_add] at h1
    exact h1

theorem neg_le_neg' {a b : K} (h : a ≤ b) : -b ≤ -a := by
  have h1 := OrdField.add_le_add_left a b (-a + -b) h
  have lhs : (-a + -b) + a = -b := by
    rw [OrdField.add_comm (-a) (-b), OrdField.add_assoc, neg_add_cancel', add_zero']
  have rhs : (-a + -b) + b = -a := by
    rw [OrdField.add_assoc, neg_add_cancel', add_zero']
  rw [lhs, rhs] at h1
  exact h1

theorem neg_nonneg_of_nonpos {a : K} (h : a ≤ zero) : zero ≤ -a := by
  have h1 := neg_le_neg' h
  rw [neg_zero'] at h1
  exact h1

theorem sq_nonneg' (a : K) : zero ≤ a * a := by
  rcases OrdField.le_total zero a with h | h
  · exact OrdField.mul_nonneg a a h h
  · have hn : zero ≤ -a := neg_nonneg_of_nonpos h
    have hsq : zero ≤ (-a) * (-a) := OrdField.mul_nonneg (-a) (-a) hn hn
    rw [neg_mul_neg'] at hsq
    exact hsq

theorem mul_le_mul_of_nonneg_left' {a b c : K} (h : a ≤ b) (hc : zero ≤ c) : c * a ≤ c * b := by
  rw [le_iff_sub_nonneg] at h ⊢
  have h1 : zero ≤ c * (b - a) := OrdField.mul_nonneg c (b - a) hc h
  rw [OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg', ← OrdField.sub_eq_add_neg] at h1
  exact h1

theorem mul_le_mul_of_nonneg_right' {a b c : K} (h : a ≤ b) (hc : zero ≤ c) : a * c ≤ b * c := by
  rw [OrdField.mul_comm a c, OrdField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left' h hc

theorem lt_of_le_of_lt' {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [OrdField.lt_iff_le_not_le] at h2 ⊢
  exact ⟨OrdField.le_trans a b c h1 h2.1, fun hca => h2.2 (OrdField.le_trans c a b hca h1)⟩

theorem lt_of_lt_of_le' {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [OrdField.lt_iff_le_not_le] at h1 ⊢
  exact ⟨OrdField.le_trans a b c h1.1 h2, fun hca => h1.2 (OrdField.le_trans b c a h2 hca)⟩

theorem lt_trans' {a b c : K} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le' h1 ((OrdField.lt_iff_le_not_le b c).mp h2).1

theorem le_of_lt' {a b : K} (h : a < b) : a ≤ b :=
  ((OrdField.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt' {a b : K} (h : a < b) : ¬ b ≤ a :=
  ((OrdField.lt_iff_le_not_le a b).mp h).2

theorem lt_of_le_of_ne' {a b : K} (hle : a ≤ b) (hne : a ≠ b) : a < b :=
  (OrdField.lt_iff_le_not_le a b).mpr ⟨hle, fun hba => hne (OrdField.le_antisymm a b hle hba)⟩

theorem ne_of_gt' {a b : K} (h : b < a) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact not_le_of_lt' h (OrdField.le_refl b)

theorem ne_of_lt' {a b : K} (h : a < b) : a ≠ b :=
  Ne.symm (ne_of_gt' h)

theorem add_lt_add_left' {a b : K} (h : a < b) (c : K) : c + a < c + b := by
  rw [OrdField.lt_iff_le_not_le] at h ⊢
  refine ⟨OrdField.add_le_add_left a b c h.1, fun hle => h.2 ?_⟩
  have h1 := OrdField.add_le_add_left (c + b) (c + a) (-c) hle
  rw [← OrdField.add_assoc, ← OrdField.add_assoc, neg_add_cancel',
      OrdField.zero_add, OrdField.zero_add] at h1
  exact h1

theorem add_lt_add_right' {a b : K} (h : a < b) (c : K) : a + c < b + c := by
  rw [OrdField.add_comm a c, OrdField.add_comm b c]
  exact add_lt_add_left' h c

theorem inv_pos' {a : K} (ha : zero < a) : zero < one / a := by
  have hne : a ≠ zero := ne_of_gt' ha
  rcases OrdField.le_total (one / a) zero with hle | hge
  · exfalso
    have hneg : zero ≤ -(one / a) := neg_nonneg_of_nonpos hle
    have hmul : zero ≤ a * (-(one / a)) := OrdField.mul_nonneg a (-(one / a)) (le_of_lt' ha) hneg
    rw [mul_neg', OrdField.mul_inv_cancel a hne] at hmul
    have h1 : (one : K) ≤ zero := by
      have := OrdField.add_le_add_left zero (-one) one hmul
      rw [add_zero', OrdField.add_neg_cancel] at this
      exact this
    exact not_le_of_lt' (OrdField.zero_lt_one (K := K)) h1
  · rw [OrdField.lt_iff_le_not_le]
    refine ⟨hge, fun hle => ?_⟩
    have heq : one / a = zero := OrdField.le_antisymm _ _ hle hge
    have h1 := OrdField.mul_inv_cancel a hne
    rw [heq, mul_zero'] at h1
    exact ne_of_gt' (OrdField.zero_lt_one (K := K)) h1.symm

theorem mul_pos' {a b : K} (ha : zero < a) (hb : zero < b) : zero < a * b := by
  rw [OrdField.lt_iff_le_not_le]
  refine ⟨OrdField.mul_nonneg a b (le_of_lt' ha) (le_of_lt' hb), fun hle => ?_⟩
  have h0 : a * b = zero := OrdField.le_antisymm _ _ hle (OrdField.mul_nonneg a b (le_of_lt' ha) (le_of_lt' hb))
  have h1 : (one / a) * (a * b) = zero := by rw [h0, mul_zero']
  rw [← OrdField.mul_assoc, OrdField.mul_comm (one / a) a,
      OrdField.mul_inv_cancel a (ne_of_gt' ha), OrdField.one_mul] at h1
  exact ne_of_gt' hb h1

theorem mul_lt_mul_of_pos_left' {a b c : K} (h : a < b) (hc : zero < c) : c * a < c * b := by
  have hsub : zero < b - a := by
    have := add_lt_add_right' h (-a)
    rw [OrdField.add_neg_cancel, ← OrdField.sub_eq_add_neg] at this
    exact this
  have hm := mul_pos' hc hsub
  rw [OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg'] at hm
  have := add_lt_add_right' hm (c * a)
  rw [OrdField.zero_add, OrdField.add_assoc, neg_add_cancel', add_zero'] at this
  exact this

theorem mul_lt_mul_of_pos_right' {a b c : K} (h : a < b) (hc : zero < c) : a * c < b * c := by
  rw [OrdField.mul_comm a c, OrdField.mul_comm b c]
  exact mul_lt_mul_of_pos_left' h hc

theorem div_pos' {a b : K} (ha : zero < a) (hb : zero < b) : zero < a / b := by
  rw [OrdField.div_eq_mul_inv]
  exact mul_pos' ha (inv_pos' hb)

theorem div_nonneg' {a b : K} (ha : zero ≤ a) (hb : zero < b) : zero ≤ a / b := by
  rw [OrdField.div_eq_mul_inv]
  exact OrdField.mul_nonneg a (one / b) ha (le_of_lt' (inv_pos' hb))

theorem mul_div_cancel' {a b : K} (hb : b ≠ zero) : (a * b) / b = a := by
  rw [OrdField.div_eq_mul_inv, OrdField.mul_assoc, OrdField.mul_inv_cancel b hb, mul_one']

theorem div_mul_cancel' {a b : K} (hb : b ≠ zero) : (a / b) * b = a := by
  rw [OrdField.div_eq_mul_inv, OrdField.mul_assoc, OrdField.mul_comm (one / b) b,
      OrdField.mul_inv_cancel b hb, mul_one']

theorem mul_ne_zero' {a b : K} (ha : a ≠ zero) (hb : b ≠ zero) : a * b ≠ zero := by
  intro h
  have h1 : (one / a) * (a * b) = zero := by rw [h, mul_zero']
  rw [← OrdField.mul_assoc, OrdField.mul_comm (one / a) a, OrdField.mul_inv_cancel a ha,
      OrdField.one_mul] at h1
  exact hb h1

theorem le_div_iff' {a b c : K} (hc : zero < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' h (le_of_lt' hc)
    rw [div_mul_cancel' (ne_of_gt' hc)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' h (le_of_lt' (inv_pos' hc))
    rw [OrdField.mul_assoc, OrdField.mul_inv_cancel c (ne_of_gt' hc), mul_one',
        ← OrdField.div_eq_mul_inv] at h1
    exact h1

theorem div_le_iff' {a b c : K} (hc : zero < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' h (le_of_lt' hc)
    rw [div_mul_cancel' (ne_of_gt' hc)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' h (le_of_lt' (inv_pos' hc))
    rw [OrdField.mul_assoc, OrdField.mul_inv_cancel c (ne_of_gt' hc), mul_one',
        ← OrdField.div_eq_mul_inv] at h1
    exact h1

theorem lt_div_iff' {a b c : K} (hc : zero < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' h hc
    rw [div_mul_cancel' (ne_of_gt' hc)] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right' h (inv_pos' hc)
    rw [OrdField.mul_assoc, OrdField.mul_inv_cancel c (ne_of_gt' hc), mul_one',
        ← OrdField.div_eq_mul_inv] at h1
    exact h1

theorem div_lt_iff' {a b c : K} (hc : zero < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' h hc
    rw [div_mul_cancel' (ne_of_gt' hc)] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right' h (inv_pos' hc)
    rw [OrdField.mul_assoc, OrdField.mul_inv_cancel c (ne_of_gt' hc), mul_one',
        ← OrdField.div_eq_mul_inv] at h1
    exact h1

theorem two_pos' : (zero : K) < one + one :=
  lt_trans' OrdField.zero_lt_one (by
    have := add_lt_add_left' OrdField.zero_lt_one (one : K)
    rw [add_zero'] at this
    exact this)

theorem two_mul_eq_add (a : K) : (one + one) * a = a + a := by
  rw [right_distrib', OrdField.one_mul]

/-- Power in an `OrdField`. -/
def fpow (a : K) : Nat → K
  | 0 => one
  | n + 1 => fpow a n * a

theorem fpow_zero (a : K) : fpow a 0 = one := rfl
theorem fpow_succ (a : K) (n : Nat) : fpow a (n + 1) = fpow a n * a := rfl

theorem fpow_nonneg {a : K} (ha : zero ≤ a) : ∀ n : Nat, zero ≤ fpow a n
  | 0 => le_of_lt' OrdField.zero_lt_one
  | n + 1 => OrdField.mul_nonneg _ _ (fpow_nonneg ha n) ha

theorem fpow_pos {a : K} (ha : zero < a) : ∀ n : Nat, zero < fpow a n
  | 0 => OrdField.zero_lt_one
  | n + 1 => mul_pos' (fpow_pos ha n) ha

theorem fpow_mul_distrib (a b : K) : ∀ n : Nat, fpow (a * b) n = fpow a n * fpow b n
  | 0 => by simp [fpow, OrdField.one_mul]
  | n + 1 => by
    rw [fpow_succ, fpow_mul_distrib a b n, fpow_succ, fpow_succ]
    calc (fpow a n * fpow b n) * (a * b)
        = fpow a n * (fpow b n * (a * b)) := OrdField.mul_assoc _ _ _
      _ = fpow a n * (a * (fpow b n * b)) := by
          rw [← OrdField.mul_assoc (fpow b n) a b, OrdField.mul_comm (fpow b n) a, OrdField.mul_assoc]
      _ = (fpow a n * a) * (fpow b n * b) := (OrdField.mul_assoc _ _ _).symm

theorem fpow_le_fpow {a b : K} (ha : zero ≤ a) (hab : a ≤ b) : ∀ n : Nat, fpow a n ≤ fpow b n
  | 0 => OrdField.le_refl one
  | n + 1 => by
    rw [fpow_succ, fpow_succ]
    have hb : zero ≤ b := OrdField.le_trans _ _ _ ha hab
    exact OrdField.le_trans _ (fpow a n * b) _
      (mul_le_mul_of_nonneg_left' hab (fpow_nonneg ha n))
      (mul_le_mul_of_nonneg_right' (fpow_le_fpow ha hab n) hb)

/-- Finite sum over `Fin n`. -/
def finSum : (n : Nat) → (Fin n → K) → K
  | 0, _ => zero
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSum_zero (f : Fin 0 → K) : finSum 0 f = zero := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum, OrdField.zero_add]
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    calc (finSum n (fun i => f i.castSucc) + finSum n (fun i => g i.castSucc)) +
           (f (Fin.last n) + g (Fin.last n))
        = (finSum n (fun i => f i.castSucc) + f (Fin.last n)) +
          (finSum n (fun i => g i.castSucc) + g (Fin.last n)) := by
          rw [OrdField.add_assoc, ← OrdField.add_assoc (finSum n (fun i => g i.castSucc)),
              OrdField.add_comm (finSum n (fun i => g i.castSucc)) (f (Fin.last n)),
              OrdField.add_assoc (f (Fin.last n)), ← OrdField.add_assoc]

theorem finSum_sub {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => simp [finSum, sub_self']
  | succ n ih =>
    simp only [finSum]
    rw [ih, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, neg_add']
    calc (finSum n (fun i => f i.castSucc) + -finSum n (fun i => g i.castSucc)) +
           (f (Fin.last n) + -g (Fin.last n))
        = (finSum n (fun i => f i.castSucc) + f (Fin.last n)) +
          (-finSum n (fun i => g i.castSucc) + -g (Fin.last n)) := by
          rw [OrdField.add_assoc, ← OrdField.add_assoc (-finSum n (fun i => g i.castSucc)),
              OrdField.add_comm (-finSum n (fun i => g i.castSucc)) (f (Fin.last n)),
              OrdField.add_assoc (f (Fin.last n)), ← OrdField.add_assoc]

theorem finSum_const_mul {n : Nat} (c : K) (f : Fin n → K) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum, mul_zero']
  | succ n ih =>
    simp only [finSum]
    rw [ih, ← OrdField.left_distrib]

theorem finSum_mul_const {n : Nat} (f : Fin n → K) (c : K) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum, zero_mul']
  | succ n ih =>
    simp only [finSum]
    rw [ih, ← right_distrib']

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, zero ≤ f i) :
    zero ≤ finSum n f := by
  induction n with
  | zero => exact OrdField.le_refl zero
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    have h3 := add_le_add' h1 h2
    rw [OrdField.zero_add] at h3
    exact h3

theorem finSum_le_finSum {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact OrdField.le_refl zero
  | succ n ih =>
    simp only [finSum]
    exact add_le_add' (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_zero_fn {n : Nat} : finSum n (fun _ => (zero : K)) = zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, OrdField.zero_add]

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → K) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero_fn
  | succ m ihm =>
    simp only [finSum]
    rw [ihm, ← finSum_add]

theorem finSum_neg {n : Nat} (f : Fin n → K) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => simp [finSum, neg_zero']
  | succ n ih => simp only [finSum, ih, neg_add']

/-- Discrete mean, weighted inner product, covariance, variance, and Markov Dirichlet form. -/
def dMean {n : Nat} (w f : Fin n → K) : K :=
  finSum n (fun i => w i * f i)

def wInner {n : Nat} (w f g : Fin n → K) : K :=
  finSum n (fun i => w i * f i * g i)

def dCov {n : Nat} (w f g : Fin n → K) : K :=
  let mf := dMean w f
  let mg := dMean w g
  finSum n (fun i => w i * (f i - mf) * (g i - mg))

def dVar {n : Nat} (w f : Fin n → K) : K :=
  dCov w f f

def matVec {n : Nat} (P : Fin n → Fin n → K) (f : Fin n → K) : Fin n → K :=
  fun i => finSum n (fun j => P i j * f j)

def dirichletBilin {n : Nat} (π : Fin n → K) (P : Fin n → Fin n → K) (f g : Fin n → K) : K :=
  (one / (one + one)) *
    finSum n (fun i => finSum n (fun j => π i * P i j * (f i - f j) * (g i - g j)))

def dirichlet {n : Nat} (π : Fin n → K) (P : Fin n → Fin n → K) (f : Fin n → K) : K :=
  dirichletBilin π P f f

-- ============================================================================
-- HEADLINE THEOREMS (1 - 10)
-- ============================================================================

/-- Theorem 1: Nonnegativity of a quadratic polynomial from its discriminant condition. -/
theorem quadratic_nonneg_of_disc_le {A B C : K} (hA : zero < A) (hD : B * B ≤ A * C) (t : K) :
    zero ≤ A * (t * t) + (one + one) * B * t + C := by
  have hsq : zero ≤ (A * t + B) * (A * t + B) := sq_nonneg' (A * t + B)
  have hrem : zero ≤ A * C - B * B := le_iff_sub_nonneg.mp hD
  have hsum : zero ≤ (A * t + B) * (A * t + B) + (A * C - B * B) := by
    have := add_le_add' hsq hrem
    rw [OrdField.zero_add] at this
    exact this
  have hident : (A * t + B) * (A * t + B) + (A * C - B * B) =
      A * (A * (t * t) + (one + one) * B * t + C) := by
    rw [OrdField.left_distrib (A * t + B) (A * t) B, right_distrib' (A * t) B (A * t),
        right_distrib' (A * t) B B, OrdField.left_distrib, OrdField.left_distrib,
        OrdField.sub_eq_add_neg]
    have hAt : A * t * (A * t) = A * (A * (t * t)) := by
      rw [OrdField.mul_assoc A t (A * t), ← OrdField.mul_assoc t A t,
          OrdField.mul_comm t A, OrdField.mul_assoc A t t]
    have hmid : B * (A * t) + A * t * B = A * ((one + one) * B * t) := by
      rw [two_mul_eq_add, right_distrib', OrdField.left_distrib]
      have h1 : A * t * B = A * (B * t) := by
        rw [OrdField.mul_assoc, OrdField.mul_comm t B]
      have h2 : B * (A * t) = A * (B * t) := by
        rw [← OrdField.mul_assoc, OrdField.mul_comm B A, OrdField.mul_assoc]
      rw [h1, h2]
    calc ((A * t * (A * t) + B * (A * t)) + (A * t * B + B * B)) + (A * C + -(B * B))
        = (A * t * (A * t) + (B * (A * t) + A * t * B)) + (B * B + (A * C + -(B * B))) := by
          rw [OrdField.add_assoc (A * t * (A * t)) (B * (A * t)) (A * t * B + B * B),
              ← OrdField.add_assoc (B * (A * t)) (A * t * B) (B * B),
              ← OrdField.add_assoc (A * t * (A * t)) (B * (A * t) + A * t * B) (B * B),
              OrdField.add_assoc (A * t * (A * t) + (B * (A * t) + A * t * B)) (B * B)]
      _ = (A * (A * (t * t)) + A * ((one + one) * B * t)) + A * C := by
          rw [hAt, hmid, OrdField.add_comm (A * C) (-(B * B)), ← OrdField.add_assoc (B * B),
              OrdField.add_neg_cancel, OrdField.zero_add]
  rw [hident] at hsum
  have hfin := mul_le_mul_of_nonneg_left' hsum (le_of_lt' (inv_pos' hA))
  rw [mul_zero', ← OrdField.mul_assoc, OrdField.mul_comm (one / A) A,
      OrdField.mul_inv_cancel A (ne_of_gt' hA), OrdField.one_mul] at hfin
  exact hfin

/-- Theorem 2: Weighted Cauchy-Schwarz inequality over finite index sets. -/
theorem finSum_cauchy_schwarz_sq {n : Nat} (w f g : Fin n → K) (hw : ∀ i, zero ≤ w i) :
    (finSum n (fun i => w i * f i * g i)) * (finSum n (fun i => w i * f i * g i)) ≤
    finSum n (fun i => w i * (f i * f i)) * finSum n (fun i => w i * (g i * g i)) := by
  let A := finSum n (fun i => w i * (f i * f i))
  let B := finSum n (fun i => w i * f i * g i)
  let C := finSum n (fun i => w i * (g i * g i))
  show B * B ≤ A * C
  have hQ : ∀ t : K, zero ≤ A * (t * t) + (one + one) * B * t + C := by
    intro t
    have hpt : ∀ i : Fin n, zero ≤ w i * ((t * f i + g i) * (t * f i + g i)) :=
      fun i => OrdField.mul_nonneg _ _ (hw i) (sq_nonneg' _)
    have hsum := finSum_nonneg hpt
    have hexp : finSum n (fun i => w i * ((t * f i + g i) * (t * f i + g i))) =
        A * (t * t) + (one + one) * B * t + C := by
      have hterm : ∀ i : Fin n,
          w i * ((t * f i + g i) * (t * f i + g i)) =
          (w i * (f i * f i)) * (t * t) + (w i * f i * g i) * ((one + one) * t) + w i * (g i * g i) := by
        intro i
        rw [right_distrib', OrdField.left_distrib, OrdField.left_distrib,
            OrdField.left_distrib, OrdField.left_distrib, OrdField.left_distrib]
        have h1 : w i * (t * f i * (t * f i)) = (w i * (f i * f i)) * (t * t) := by
          rw [OrdField.mul_assoc t (f i) (t * f i), ← OrdField.mul_assoc (f i) t (f i),
              OrdField.mul_comm (f i) t, OrdField.mul_assoc t (f i) (f i),
              ← OrdField.mul_assoc t t (f i * f i), OrdField.mul_comm (t * t) (f i * f i),
              ← OrdField.mul_assoc (w i) (f i * f i) (t * t)]
        have h2 : w i * (t * f i * g i) + w i * (g i * (t * f i)) =
            (w i * f i * g i) * ((one + one) * t) := by
          have ha : w i * (t * f i * g i) = (w i * f i * g i) * t := by
            rw [← OrdField.mul_assoc (w i), ← OrdField.mul_assoc (w i),
                OrdField.mul_comm (w i) t, OrdField.mul_assoc t (w i) (f i),
                OrdField.mul_assoc t (w i * f i) (g i), OrdField.mul_comm t]
          have hb : w i * (g i * (t * f i)) = (w i * f i * g i) * t := by
            rw [OrdField.mul_comm (g i) (t * f i)]
            exact ha
          rw [ha, hb, two_mul_eq_add, OrdField.left_distrib]
        rw [OrdField.add_assoc (w i * (t * f i * (t * f i))) (w i * (t * f i * g i)),
            ← OrdField.add_assoc (w i * (t * f i * g i)) (w i * (g i * (t * f i))),
            ← OrdField.add_assoc (w i * (t * f i * (t * f i))) _ (w i * (g i * g i)),
            h1, h2]
      rw [finSum_congr hterm, finSum_add, finSum_add, finSum_mul_const, finSum_mul_const]
      have hB : B * ((one + one) * t) = (one + one) * B * t := by
        rw [← OrdField.mul_assoc, OrdField.mul_comm B (one + one)]
      rw [hB]
    rw [hexp] at hsum
    exact hsum
  have hA0 : zero ≤ A := finSum_nonneg (fun i => OrdField.mul_nonneg _ _ (hw i) (sq_nonneg' (f i)))
  by_cases hAeq : A = zero
  · have hB0 : B = zero := by
      rcases Classical.em (B = zero) with hB0 | hBne
      · exact hB0
      · exfalso
        have h2Bne : (one + one) * B ≠ zero := mul_ne_zero' (ne_of_gt' two_pos') hBne
        have htest := hQ ((-(C + one)) / ((one + one) * B))
        rw [hAeq, zero_mul', OrdField.zero_add, OrdField.mul_comm ((one + one) * B),
            div_mul_cancel' h2Bne, neg_add', OrdField.add_comm (-C) (-one),
            OrdField.add_assoc (-one) (-C) C, neg_add_cancel', add_zero'] at htest
        have h1 : (one : K) ≤ zero := by
          have := OrdField.add_le_add_left zero (-one) one htest
          rw [add_zero', OrdField.add_neg_cancel] at this
          exact this
        exact not_le_of_lt' (OrdField.zero_lt_one (K := K)) h1
    rw [hAeq, hB0, zero_mul', zero_mul']
    exact OrdField.le_refl zero
  · have hApos : zero < A := lt_of_le_of_ne' hA0 (Ne.symm hAeq)
    have htest := hQ ((-B) / A)
    have h1 : A * (((-B) / A) * ((-B) / A)) = (B * B) / A := by
      rw [OrdField.div_eq_mul_inv (-B) A, OrdField.mul_assoc (-B) (one / A),
          ← OrdField.mul_assoc (one / A) (-B), OrdField.mul_comm (one / A) (-B),
          OrdField.mul_assoc (-B) (one / A) (one / A), ← OrdField.mul_assoc (-B) (-B),
          neg_mul_neg', ← OrdField.mul_assoc A (B * B), OrdField.mul_comm A (B * B),
          OrdField.mul_assoc (B * B) A ((one / A) * (one / A)),
          ← OrdField.mul_assoc A (one / A) (one / A), OrdField.mul_inv_cancel A hAeq,
          OrdField.one_mul, ← OrdField.div_eq_mul_inv]
    have h2 : (one + one) * B * ((-B) / A) = -((one + one) * ((B * B) / A)) := by
      rw [OrdField.div_eq_mul_inv, neg_mul', mul_neg', OrdField.mul_assoc (one + one) B (B * (one / A)),
          ← OrdField.mul_assoc B B (one / A), ← OrdField.div_eq_mul_inv]
    rw [h1, h2, two_mul_eq_add, neg_add', ← OrdField.add_assoc ((B * B) / A),
        OrdField.add_neg_cancel, OrdField.zero_add] at htest
    have h3 := OrdField.add_le_add_left zero (-((B * B) / A) + C) ((B * B) / A) htest
    rw [add_zero', ← OrdField.add_assoc, OrdField.add_neg_cancel, OrdField.zero_add] at h3
    have h4 := (div_le_iff' hApos).mp h3
    rw [OrdField.mul_comm C A] at h4
    exact h4

/-- Theorem 3: Shift invariance of discrete variance for normalized probability weights. -/
theorem discrete_variance_shift_invariance {n : Nat} (w f : Fin n → K) (c : K)
    (hw1 : finSum n w = one) :
    dVar w (fun i => f i + c) = dVar w f := by
  have hm : dMean w (fun i => f i + c) = dMean w f + c := by
    unfold dMean
    have h1 : finSum n (fun i => w i * (f i + c)) =
        finSum n (fun i => w i * f i) + finSum n (fun i => w i * c) := by
      rw [← finSum_add]
      exact finSum_congr (fun i => OrdField.left_distrib (w i) (f i) c)
    rw [h1, finSum_mul_const, hw1, OrdField.one_mul]
  unfold dVar dCov
  rw [hm]
  apply finSum_congr
  intro i
  have hdiff : (f i + c) - (dMean w f + c) = f i - dMean w f := by
    rw [OrdField.sub_eq_add_neg, neg_add', OrdField.add_assoc (f i) c,
        OrdField.add_comm c (-dMean w f + -c), OrdField.add_assoc (-dMean w f) (-c) c,
        neg_add_cancel', add_zero', ← OrdField.sub_eq_add_neg]
  rw [hdiff]

/-- Theorem 4: Algebraic expansion of discrete variance: Var(f) = E[f^2] - (E[f])^2. -/
theorem discrete_variance_expand {n : Nat} (w f : Fin n → K) (hw1 : finSum n w = one) :
    dVar w f = dMean w (fun i => f i * f i) - dMean w f * dMean w f := by
  let m := dMean w f
  unfold dVar dCov
  change finSum n (fun i => w i * (f i - m) * (f i - m)) = dMean w (fun i => f i * f i) - m * m
  have hterm : ∀ i : Fin n,
      w i * (f i - m) * (f i - m) =
      w i * (f i * f i) - (one + one) * m * (w i * f i) + w i * (m * m) := by
    intro i
    rw [OrdField.sub_eq_add_neg, OrdField.mul_assoc (w i), right_distrib',
        OrdField.left_distrib, OrdField.left_distrib, OrdField.left_distrib,
        OrdField.left_distrib, OrdField.left_distrib, mul_neg', neg_mul', neg_mul_neg',
        mul_neg', mul_neg']
    have hmid : -(w i * (f i * m)) + -(w i * (m * f i)) = -((one + one) * m * (w i * f i)) := by
      rw [two_mul_eq_add, right_distrib', neg_add']
      have ha : w i * (f i * m) = m * (w i * f i) := by
        rw [OrdField.mul_comm (f i) m, ← OrdField.mul_assoc, OrdField.mul_comm (w i) m, OrdField.mul_assoc]
      have hb : w i * (m * f i) = m * (w i * f i) := by
        rw [← OrdField.mul_assoc, OrdField.mul_comm (w i) m, OrdField.mul_assoc]
      rw [ha, hb]
    rw [OrdField.add_assoc (w i * (f i * f i)),
        ← OrdField.add_assoc (-(w i * (f i * m))) (-(w i * (m * f i))),
        ← OrdField.add_assoc (w i * (f i * f i)) _ (w i * (m * m)),
        hmid, ← OrdField.sub_eq_add_neg]
  rw [finSum_congr hterm, finSum_add, finSum_sub, finSum_const_mul, finSum_mul_const, hw1,
      OrdField.one_mul]
  change dMean w (fun i => f i * f i) - (one + one) * m * m + m * m =
    dMean w (fun i => f i * f i) - m * m
  rw [OrdField.sub_eq_add_neg, OrdField.mul_assoc (one + one) m m, two_mul_eq_add, neg_add',
      OrdField.add_assoc, OrdField.add_assoc (-(m * m)) (-(m * m)) (m * m),
      neg_add_cancel', add_zero', ← OrdField.sub_eq_add_neg]

/-- Theorem 5: Covariance Cauchy-Schwarz inequality: Cov(f, g)^2 <= Var(f) * Var(g). -/
theorem discrete_cov_cauchy_schwarz {n : Nat} (w f g : Fin n → K) (hw : ∀ i, zero ≤ w i) :
    dCov w f g * dCov w f g ≤ dVar w f * dVar w g := by
  unfold dVar dCov
  have hcs := finSum_cauchy_schwarz_sq w (fun i => f i - dMean w f) (fun i => g i - dMean w g) hw
  have h1 : finSum n (fun i => w i * ((f i - dMean w f) * (f i - dMean w f))) =
      finSum n (fun i => w i * (f i - dMean w f) * (f i - dMean w f)) :=
    finSum_congr (fun i => (OrdField.mul_assoc _ _ _).symm)
  have h2 : finSum n (fun i => w i * ((g i - dMean w g) * (g i - dMean w g))) =
      finSum n (fun i => w i * (g i - dMean w g) * (g i - dMean w g)) :=
    finSum_congr (fun i => (OrdField.mul_assoc _ _ _).symm)
  rw [h1, h2] at hcs
  exact hcs

/-- Theorem 6: Exact Pythagorean / Law of Total Variance decomposition under orthogonal projection. -/
theorem discrete_law_of_total_variance {n : Nat} (w f g : Fin n → K)
    (hm : dMean w g = dMean w f)
    (horth : wInner w (fun i => f i - g i) (fun i => g i - dMean w g) = zero) :
    dVar w f = dMean w (fun i => (f i - g i) * (f i - g i)) + dVar w g := by
  unfold dVar dCov
  rw [← hm]
  unfold dMean
  let m := finSum n (fun i => w i * g i)
  change finSum n (fun i => w i * (f i - m) * (f i - m)) =
    finSum n (fun i => w i * ((f i - g i) * (f i - g i))) +
    finSum n (fun i => w i * (g i - m) * (g i - m))
  have hterm : ∀ i : Fin n,
      w i * (f i - m) * (f i - m) =
      w i * ((f i - g i) * (f i - g i)) +
      (one + one) * (w i * (f i - g i) * (g i - m)) +
      w i * (g i - m) * (g i - m) := by
    intro i
    have hsplit : f i - m = (f i - g i) + (g i - m) := by
      rw [OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg,
          OrdField.add_assoc (f i) (-g i), ← OrdField.add_assoc (-g i) (g i) (-m),
          neg_add_cancel', OrdField.zero_add]
    rw [hsplit, OrdField.mul_assoc (w i), right_distrib', OrdField.left_distrib,
        OrdField.left_distrib, OrdField.left_distrib, OrdField.left_distrib, OrdField.left_distrib]
    have hmid : w i * ((f i - g i) * (g i - m)) + w i * ((g i - m) * (f i - g i)) =
        (one + one) * (w i * (f i - g i) * (g i - m)) := by
      rw [two_mul_eq_add, OrdField.mul_comm (g i - m) (f i - g i), OrdField.mul_assoc (w i)]
    rw [OrdField.add_assoc (w i * ((f i - g i) * (f i - g i))),
        ← OrdField.add_assoc (w i * ((f i - g i) * (g i - m))) (w i * ((g i - m) * (f i - g i))),
        ← OrdField.add_assoc (w i * ((f i - g i) * (f i - g i))) _ (w i * ((g i - m) * (g i - m))),
        hmid, OrdField.mul_assoc (w i) (g i - m) (g i - m)]
  rw [finSum_congr hterm, finSum_add, finSum_add, finSum_const_mul]
  have horth' : finSum n (fun i => w i * (f i - g i) * (g i - m)) = zero := horth
  rw [horth', mul_zero', add_zero']

/-- Theorem 7: Self-adjointness of any reversible finite Markov operator in L^2(pi). -/
theorem reversible_self_adjoint {n : Nat} (π : Fin n → K) (P : Fin n → Fin n → K)
    (f g : Fin n → K)
    (hrev : ∀ i j, π i * P i j = π j * P j i) :
    wInner π f (matVec P g) = wInner π (matVec P f) g := by
  unfold wInner matVec
  have hlhs : finSum n (fun i => π i * f i * finSum n (fun j => P i j * g j)) =
      finSum n (fun i => finSum n (fun j => π i * P i j * f i * g j)) := by
    apply finSum_congr; intro i
    rw [← finSum_const_mul]
    apply finSum_congr; intro j
    calc π i * f i * (P i j * g j)
        = (π i * f i * P i j) * g j := (OrdField.mul_assoc _ _ _).symm
      _ = (π i * P i j * f i) * g j := by
          rw [OrdField.mul_assoc (π i) (f i) (P i j), OrdField.mul_comm (f i) (P i j),
              ← OrdField.mul_assoc]
  have hrhs : finSum n (fun i => π i * finSum n (fun j => P i j * f j) * g i) =
      finSum n (fun i => finSum n (fun j => π i * P i j * f j * g i)) := by
    apply finSum_congr; intro i
    rw [OrdField.mul_assoc (π i), OrdField.mul_comm (finSum n (fun j => P i j * f j)) (g i),
        ← OrdField.mul_assoc, ← finSum_const_mul]
    apply finSum_congr; intro j
    rw [OrdField.mul_assoc (π i) (g i), ← OrdField.mul_assoc (g i) (P i j) (f j),
        OrdField.mul_comm (g i) (P i j), OrdField.mul_assoc (P i j) (g i) (f j),
        OrdField.mul_comm (g i) (f j), ← OrdField.mul_assoc (P i j) (f j) (g i),
        ← OrdField.mul_assoc (π i) (P i j * f j) (g i), ← OrdField.mul_assoc (π i) (P i j) (f j)]
  rw [hlhs, hrhs, finSum_swap]
  apply finSum_congr; intro j
  apply finSum_congr; intro i
  rw [hrev i j]

/-- Theorem 8: Nonnegativity of the discrete Dirichlet energy for any nonnegative kernel. -/
theorem reversible_dirichlet_nonneg {n : Nat} (π : Fin n → K) (P : Fin n → Fin n → K)
    (f : Fin n → K) (hπ : ∀ i, zero ≤ π i) (hP : ∀ i j, zero ≤ P i j) :
    zero ≤ dirichlet π P f := by
  unfold dirichlet dirichletBilin
  apply OrdField.mul_nonneg
  · exact le_of_lt' (inv_pos' two_pos')
  · apply finSum_nonneg; intro i
    apply finSum_nonneg; intro j
    rw [OrdField.mul_assoc (π i * P i j)]
    exact OrdField.mul_nonneg _ _ (OrdField.mul_nonneg _ _ (hπ i) (hP i j)) (sq_nonneg' _)

/-- Theorem 9: Exact Dirichlet-Laplacian inner-product identity E_P(f, f) = <f, (I - P)f>_pi. -/
theorem reversible_dirichlet_inner_identity {n : Nat} (π : Fin n → K) (P : Fin n → Fin n → K)
    (f : Fin n → K)
    (hstoch : ∀ i, finSum n (fun j => P i j) = one)
    (hrev : ∀ i j, π i * P i j = π j * P j i) :
    dirichlet π P f = wInner π f (fun i => f i - matVec P f i) := by
  unfold dirichlet dirichletBilin
  have hexp : ∀ i j : Fin n,
      π i * P i j * (f i - f j) * (f i - f j) =
      π i * P i j * (f i * f i) + π i * P i j * (f j * f j) -
      (one + one) * (π i * P i j * f i * f j) := by
    intro i j
    rw [OrdField.mul_assoc (π i * P i j), OrdField.sub_eq_add_neg, right_distrib',
        OrdField.left_distrib, OrdField.left_distrib, OrdField.left_distrib,
        OrdField.left_distrib, OrdField.left_distrib, mul_neg', neg_mul', neg_mul_neg',
        mul_neg', mul_neg']
    have hmid : -(π i * P i j * (f i * f j)) + -(π i * P i j * (f j * f i)) =
        -((one + one) * (π i * P i j * f i * f j)) := by
      rw [two_mul_eq_add, neg_add', OrdField.mul_comm (f j) (f i),
          ← OrdField.mul_assoc (π i * P i j) (f i) (f j)]
    rw [OrdField.add_assoc (π i * P i j * (f i * f i)),
        ← OrdField.add_assoc (-(π i * P i j * (f i * f j))) (-(π i * P i j * (f j * f i))),
        OrdField.add_comm (-(π i * P i j * (f i * f j)) + -(π i * P i j * (f j * f i)))
          (π i * P i j * (f j * f j)),
        ← OrdField.add_assoc (π i * P i j * (f i * f i)) (π i * P i j * (f j * f j)),
        hmid, ← OrdField.sub_eq_add_neg]
  have hsum : finSum n (fun i => finSum n (fun j => π i * P i j * (f i - f j) * (f i - f j))) =
      (one + one) * wInner π f (fun i => f i - matVec P f i) := by
    have hstep1 : finSum n (fun i => finSum n (fun j => π i * P i j * (f i - f j) * (f i - f j))) =
        finSum n (fun i => finSum n (fun j => π i * P i j * (f i * f i))) +
        finSum n (fun i => finSum n (fun j => π i * P i j * (f j * f j))) -
        (one + one) * finSum n (fun i => finSum n (fun j => π i * P i j * f i * f j)) := by
      have hcongr := finSum_congr (fun i => finSum_congr (fun j => hexp i j))
      rw [hcongr]
      have hsub1 : ∀ i, finSum n (fun j =>
            π i * P i j * (f i * f i) + π i * P i j * (f j * f j) -
            (one + one) * (π i * P i j * f i * f j)) =
          finSum n (fun j => π i * P i j * (f i * f i)) +
          finSum n (fun j => π i * P i j * (f j * f j)) -
          (one + one) * finSum n (fun j => π i * P i j * f i * f j) := by
        intro i
        rw [finSum_sub, finSum_add, finSum_const_mul]
      rw [finSum_congr hsub1, finSum_sub, finSum_add, finSum_const_mul]
    rw [hstep1]
    have hA : finSum n (fun i => finSum n (fun j => π i * P i j * (f i * f i))) =
        wInner π f f := by
      unfold wInner
      apply finSum_congr; intro i
      have hi : finSum n (fun j => π i * P i j * (f i * f i)) =
          (π i * (f i * f i)) * finSum n (fun j => P i j) := by
        rw [← finSum_const_mul]
        apply finSum_congr; intro j
        calc π i * P i j * (f i * f i)
            = π i * (P i j * (f i * f i)) := OrdField.mul_assoc _ _ _
          _ = π i * ((f i * f i) * P i j) := by rw [OrdField.mul_comm (P i j)]
          _ = π i * (f i * f i) * P i j := (OrdField.mul_assoc _ _ _).symm
      rw [hi, hstoch i, mul_one', OrdField.mul_assoc]
    have hB : finSum n (fun i => finSum n (fun j => π i * P i j * (f j * f j))) =
        wInner π f f := by
      rw [finSum_swap]
      have hrew : ∀ j i, π i * P i j * (f j * f j) = π j * P j i * (f j * f j) :=
        fun j i => by rw [hrev i j]
      rw [finSum_congr (fun j => finSum_congr (fun i => hrew j i))]
      exact hA
    have hC : finSum n (fun i => finSum n (fun j => π i * P i j * f i * f j)) =
        wInner π f (matVec P f) := by
      unfold wInner matVec
      apply finSum_congr; intro i
      rw [← finSum_const_mul]
      apply finSum_congr; intro j
      rw [OrdField.mul_assoc (π i) (P i j) (f i), OrdField.mul_comm (P i j) (f i),
          ← OrdField.mul_assoc (π i) (f i) (P i j), OrdField.mul_assoc (π i * f i) (P i j) (f j)]
    have hR : wInner π f (fun i => f i - matVec P f i) =
        wInner π f f - wInner π f (matVec P f) := by
      unfold wInner
      rw [← finSum_sub]
      apply finSum_congr; intro i
      dsimp only
      rw [OrdField.sub_eq_add_neg, OrdField.left_distrib, mul_neg', ← OrdField.sub_eq_add_neg]
    rw [hA, hB, hC, hR, ← two_mul_eq_add, OrdField.sub_eq_add_neg, OrdField.sub_eq_add_neg,
        OrdField.left_distrib, mul_neg']
  rw [hsum, ← OrdField.mul_assoc, OrdField.mul_comm (one / (one + one)) (one + one),
      OrdField.mul_inv_cancel (one + one) (ne_of_gt' two_pos'), OrdField.one_mul]

/-- Theorem 10: Bernoulli's inequality in any ordered field: (1 + x)^k >= 1 + k*x for x >= 0. -/
theorem bernoulli_pow_lower_bound {x : K} (hx : zero ≤ x) :
    ∀ k : Nat, one + OrdField.ofNat k * x ≤ fpow (one + x) k
  | 0 => by
    rw [OrdField.ofNat_zero, zero_mul', add_zero', fpow_zero]
    exact OrdField.le_refl one
  | k + 1 => by
    have ih := bernoulli_pow_lower_bound hx k
    have h1x : zero ≤ one + x := by
      have := add_le_add' (le_of_lt' OrdField.zero_lt_one) hx
      rw [OrdField.zero_add] at this
      exact this
    have hmul := mul_le_mul_of_nonneg_right' ih h1x
    rw [fpow_succ]
    have hofNat_nonneg : ∀ m : Nat, zero ≤ (OrdField.ofNat m : K) := by
      intro m
      induction m with
      | zero => rw [OrdField.ofNat_zero]; exact OrdField.le_refl zero
      | succ m ihm =>
        rw [OrdField.ofNat_succ]
        have := add_le_add' ihm (le_of_lt' OrdField.zero_lt_one)
        rw [OrdField.zero_add] at this
        exact this
    have hexp : (one + OrdField.ofNat k * x) * (one + x) =
        (one + OrdField.ofNat (k + 1) * x) + OrdField.ofNat k * (x * x) := by
      rw [OrdField.ofNat_succ, right_distrib' one (OrdField.ofNat k * x) (one + x),
          OrdField.one_mul, OrdField.left_distrib (OrdField.ofNat k * x) one x,
          mul_one', right_distrib' (OrdField.ofNat k) one x, OrdField.one_mul,
          OrdField.mul_assoc (OrdField.ofNat k) x x,
          OrdField.add_assoc one x (OrdField.ofNat k * x + OrdField.ofNat k * (x * x)),
          ← OrdField.add_assoc x (OrdField.ofNat k * x),
          OrdField.add_comm x (OrdField.ofNat k * x),
          ← OrdField.add_assoc one (OrdField.ofNat k * x + x)]
    have hkx2 : zero ≤ OrdField.ofNat k * (x * x) :=
      OrdField.mul_nonneg _ _ (hofNat_nonneg k) (sq_nonneg' x)
    have hle1 : one + OrdField.ofNat (k + 1) * x ≤
        (one + OrdField.ofNat (k + 1) * x) + OrdField.ofNat k * (x * x) := by
      have := OrdField.add_le_add_left zero (OrdField.ofNat k * (x * x))
        (one + OrdField.ofNat (k + 1) * x) hkx2
      rw [add_zero'] at this
      exact this
    rw [← hexp] at hle1
    exact OrdField.le_trans _ _ _ hle1 hmul

end BasicOrdField

/-- Concrete Archimedean `OrdField` instance for Lean 4's built-in exact rational numbers `Rat`. -/
instance instOrdFieldRat : OrdField Rat where
  zero := (0 : Rat)
  one := (1 : Rat)
  ofNat n := (n : Rat)
  add_comm := Rat.add_comm
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_neg_cancel := Rat.add_neg_cancel
  sub_eq_add_neg := Rat.sub_eq_add_neg
  mul_comm := Rat.mul_comm
  mul_assoc := Rat.mul_assoc
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  mul_inv_cancel := fun a ha => by
    have h1 : (1 : Rat) / a = a⁻¹ := by rw [Rat.div_def, Rat.one_mul]
    rw [h1, Rat.mul_inv_cancel a ha]
  div_eq_mul_inv := fun a b => by
    rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  le_refl := fun _ => Rat.le_refl
  le_trans := fun _ _ _ => Rat.le_trans
  le_antisymm := fun _ _ => Rat.le_antisymm
  le_total := fun _ _ => Rat.le_total
  lt_iff_le_not_le := fun a b => by
    constructor
    · intro h
      exact ⟨Rat.le_of_lt h, fun hba => Rat.not_lt.mpr hba h⟩
    · intro ⟨_, hnba⟩
      exact Rat.not_le.mp hnba
  add_le_add_left := fun a b c h => by
    have := Rat.add_le_add_right (c := c).mpr h
    rw [Rat.add_comm a c, Rat.add_comm b c] at this
    exact this
  mul_nonneg := fun _ _ => Rat.mul_nonneg
  zero_lt_one := by decide
  ofNat_zero := rfl
  ofNat_succ := fun n => by simp [Rat.natCast_add]
  archimedean := fun x => by
    refine ⟨x.num.natAbs, ?_⟩
    rw [← Rat.not_lt, Rat.lt_iff]
    have hden_ge1 : (1 : Int) ≤ (x.den : Int) := Int.ofNat_le.mpr x.den_pos
    have h1 : x.num ≤ (x.num.natAbs : Int) := Int.le_natAbs
    have h2 : (x.num.natAbs : Int) ≤ (x.num.natAbs : Int) * (x.den : Int) := by
      have hm := Int.mul_le_mul_of_nonneg_left hden_ge1 (Int.natCast_nonneg x.num.natAbs)
      simpa using hm
    have h3 : x.num ≤ (x.num.natAbs : Int) * (x.den : Int) := Int.le_trans h1 h2
    have hnat_num : ((x.num.natAbs : Rat)).num = (x.num.natAbs : Int) := rfl
    have hnat_den : ((x.num.natAbs : Rat)).den = 1 := rfl
    rw [hnat_num, hnat_den]
    omega

end LSIDoobAssembly
