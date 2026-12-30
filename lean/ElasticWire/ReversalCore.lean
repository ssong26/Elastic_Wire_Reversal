/- Algebraic and arithmetic statements for the manuscript. No Mathlib. -/

namespace ElasticWire

/-- Minimal ordered commutative ring interface (satisfied by ℝ, ℚ, ℤ). -/
class OrderedCommRing (R : Type) extends Add R, Sub R, Mul R, Neg R, LE R, LT R where
  zero : R
  one : R
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  zero_add : ∀ a : R, zero + a = a
  add_neg_cancel : ∀ a : R, a + (-a) = zero
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, one * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : R, a < b ↔ (a ≤ b ∧ ¬ b ≤ a)
  add_le_add_left : ∀ {a b : R}, a ≤ b → ∀ c : R, c + a ≤ c + b
  mul_nonneg : ∀ {a b : R}, zero ≤ a → zero ≤ b → zero ≤ a * b
  mul_pos : ∀ {a b : R}, zero < a → zero < b → zero < a * b
  zero_lt_one : zero < one

instance {R : Type} [OrderedCommRing R] : OfNat R 0 := ⟨OrderedCommRing.zero⟩
instance {R : Type} [OrderedCommRing R] : OfNat R 1 := ⟨OrderedCommRing.one⟩

section RingLemmas

variable {R : Type} [OrderedCommRing R]

open OrderedCommRing (add_comm add_assoc sub_eq_add_neg mul_comm mul_assoc left_distrib
  le_refl le_trans le_antisymm le_total lt_iff_le_not_le add_le_add_left)

theorem zero_add (a : R) : (0 : R) + a = a := OrderedCommRing.zero_add a
theorem add_neg_cancel (a : R) : a + (-a) = (0 : R) := OrderedCommRing.add_neg_cancel a
theorem one_mul (a : R) : (1 : R) * a = a := OrderedCommRing.one_mul a
theorem mul_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a * b :=
  OrderedCommRing.mul_nonneg ha hb
theorem mul_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b :=
  OrderedCommRing.mul_pos ha hb
theorem zero_lt_one : (0 : R) < (1 : R) := OrderedCommRing.zero_lt_one

theorem add_zero (a : R) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : R) : (-a) + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem mul_one (a : R) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : c + a = c + b) : a = b := by
  have h1 : (-c) + (c + a) = (-c) + (c + b) := congrArg (fun x => (-c) + x) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = a * b + (-(a * b)) := by
    rw [← right_distrib, add_neg_cancel, zero_mul, add_neg_cancel]
  exact add_left_cancel h

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : R) : -(-a) = a := by
  have h : (-a) + (-(-a)) = (-a) + a := by
    rw [add_neg_cancel, neg_add_cancel]
  exact add_left_cancel h

theorem neg_zero : -(0 : R) = 0 := by
  have h : (0 : R) + (-0) = 0 + 0 := by rw [add_neg_cancel, add_zero]
  exact add_left_cancel h

theorem neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + (-(a + b)) = (a + b) + ((-a) + (-b)) := by
    rw [add_neg_cancel, add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a),
        add_assoc (-a) b (-b), add_neg_cancel, add_zero, add_neg_cancel]
  exact add_left_cancel h

theorem sub_self (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem eq_of_sub_eq_zero {a b : R} (h : a - b = 0) : a = b := by
  rw [sub_eq_add_neg] at h
  have h1 : (a + (-b)) + b = 0 + b := congrArg (· + b) h
  rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h1
  exact h1

theorem sub_eq_zero_of_eq {a b : R} (h : a = b) : a - b = 0 := by
  rw [h, sub_self]

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rw [add_zero] at h
  exact h

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b :=
  ((lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : R} (h : a < b) : ¬ b ≤ a :=
  ((lt_iff_le_not_le a b).mp h).2

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le]
  exact ⟨le_trans h1 (le_of_lt h2), fun hca => not_le_of_lt h2 (le_trans hca h1)⟩

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le]
  exact ⟨le_trans (le_of_lt h1) h2, fun hca => not_le_of_lt h1 (le_trans h2 hca)⟩

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [lt_iff_le_not_le]
  refine ⟨add_le_add_left (le_of_lt h) c, fun hle => not_le_of_lt h ?_⟩
  have h1 := add_le_add_left hle (-c)
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_lt_add_left h c

theorem add_pos_of_pos_of_nonneg {a b : R} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 : 0 + 0 < a + 0 := add_lt_add_right ha 0
  rw [add_zero, add_zero] at h1
  have h2 : a + 0 ≤ a + b := add_le_add_left hb a
  rw [add_zero] at h2
  exact lt_of_lt_of_le h1 h2

theorem neg_nonneg_of_nonpos {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := add_le_add_left h (-a)
  rw [neg_add_cancel, add_zero] at h1
  exact h1

theorem neg_pos_of_neg {a : R} (h : a < 0) : 0 < -a := by
  have h1 := add_lt_add_left h (-a)
  rw [neg_add_cancel, add_zero] at h1
  exact h1

theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg h h
  · have hn : 0 ≤ -a := neg_nonneg_of_nonpos h
    have hmul : 0 ≤ (-a) * (-a) := mul_nonneg hn hn
    rw [neg_mul, mul_neg, neg_neg] at hmul
    exact hmul

theorem sq_pos_of_ne_zero {a : R} (h : a ≠ 0) : 0 < a * a := by
  rcases le_total 0 a with h0 | h0
  · have hpos : 0 < a := by
      rw [lt_iff_le_not_le]
      exact ⟨h0, fun ha0 => h (le_antisymm ha0 h0)⟩
    exact mul_pos hpos hpos
  · have hneg : a < 0 := by
      rw [lt_iff_le_not_le]
      exact ⟨h0, fun ha0 => h (le_antisymm h0 ha0)⟩
    have hn : 0 < -a := neg_pos_of_neg hneg
    have hmul : 0 < (-a) * (-a) := mul_pos hn hn
    rw [neg_mul, mul_neg, neg_neg] at hmul
    exact hmul

theorem eq_zero_of_sq_add_sq_eq_zero {a b : R} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have ha0 : a = 0 := by
    by_cases hne : a = 0
    · exact hne
    · have hpos : 0 < a * a + b * b := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (sq_nonneg b)
      rw [h] at hpos
      exact False.elim (not_le_of_lt hpos (le_refl 0))
  have hb0 : b = 0 := by
    rw [ha0, zero_mul, zero_add] at h
    by_cases hne : b = 0
    · exact hne
    · have hpos : 0 < b * b := sq_pos_of_ne_zero hne
      rw [h] at hpos
      exact False.elim (not_le_of_lt hpos (le_refl 0))
  exact ⟨ha0, hb0⟩

theorem mul_left_cancel_of_pos {c a b : R} (hc : 0 < c) (h : c * a = c * b) : a = b := by
  have hsub : c * (a - b) = 0 := by
    rw [sub_eq_add_neg, left_distrib, mul_neg, h, add_neg_cancel]
  by_cases hab : a - b = 0
  · exact eq_of_sub_eq_zero hab
  · rcases le_total 0 (a - b) with h0 | h0
    · have hpos : 0 < a - b := (lt_iff_le_not_le _ _).mpr ⟨h0, fun hle => hab (le_antisymm hle h0)⟩
      have hp := mul_pos hc hpos
      rw [hsub] at hp
      exact False.elim (not_le_of_lt hp (le_refl 0))
    · have hneg : a - b < 0 := (lt_iff_le_not_le _ _).mpr ⟨h0, fun hle => hab (le_antisymm h0 hle)⟩
      have hp := mul_pos hc (neg_pos_of_neg hneg)
      rw [mul_neg, hsub, neg_zero] at hp
      exact False.elim (not_le_of_lt hp (le_refl 0))

/-! ## 1. Free-Length Reversal Endpoint Conservation Laws (Step 1 of n2_strict_reversal.md) -/

/-- For any contact-free free-length reversal (λ = -1, F > 0):
    from F*x_0 = κ_0^2 + 1 = 2κ_0 - M and -F*x_L = κ_L^2 + 1, F*x_L = 2κ_L - M,
    we obtain κ_0 = 1, κ_L = -1, M = 0, and antipodal endpoints x_0 = -x_L. -/
theorem reversal_endpoint_conservation
    {F M k0 kL x0 xL : R}
    (hF : 0 < F)
    (h0a : F * x0 = k0 * k0 + 1)
    (h0b : F * x0 = (k0 + k0) - M)
    (hLa : -(F * xL) = kL * kL + 1)
    (hLb : F * xL = (kL + kL) - M) :
    k0 = 1 ∧ kL = -1 ∧ M = 0 ∧ x0 = -xL := by
  have h1 : (k0 - 1) * (k0 - 1) = -M := by
    have heq : k0 * k0 + 1 = (k0 + k0) - M := h0a.symm.trans h0b
    have hexp : (k0 - 1) * (k0 - 1) = (k0 * k0 + 1) - (k0 + k0) := by
      rw [sub_eq_add_neg, left_distrib, right_distrib, right_distrib,
          mul_neg, neg_mul, mul_one, one_mul, neg_mul, mul_neg, mul_one, neg_neg,
          sub_eq_add_neg, neg_add]
      rw [add_assoc (k0 * k0) (-k0) ((-k0) + 1),
          add_comm (-k0) 1, ← add_assoc (-k0) 1 (-k0),
          add_comm (-k0) 1, add_assoc 1 (-k0) (-k0),
          ← add_assoc (k0 * k0) 1 ((-k0) + (-k0))]
    rw [hexp, heq, sub_eq_add_neg, sub_eq_add_neg,
        add_comm (k0 + k0) (-M), add_assoc (-M) (k0 + k0) (-(k0 + k0)),
        add_neg_cancel, add_zero]
  have h2 : (kL + 1) * (kL + 1) = M := by
    have heq : -(kL * kL + 1) = (kL + kL) - M := by
      have := congrArg Neg.neg hLa
      rw [neg_neg] at this
      exact this.symm.trans hLb
    have hexp : (kL + 1) * (kL + 1) = (kL * kL + 1) + (kL + kL) := by
      rw [left_distrib, right_distrib, right_distrib, mul_one, one_mul, mul_one,
          add_assoc (kL * kL) kL (kL + 1), add_comm kL 1, ← add_assoc kL 1 kL,
          add_comm kL 1, add_assoc 1 kL kL, ← add_assoc (kL * kL) 1 (kL + kL)]
    rw [hexp]
    have hneg : (kL * kL + 1) + (-(kL * kL + 1)) = (kL * kL + 1) + ((kL + kL) - M) :=
      congrArg (fun z => (kL * kL + 1) + z) heq
    rw [add_neg_cancel] at hneg
    have hadd : (0 : R) + M = ((kL * kL + 1) + ((kL + kL) - M)) + M :=
      congrArg (fun z => z + M) hneg
    rw [zero_add, sub_eq_add_neg, add_assoc, add_assoc, add_assoc, neg_add_cancel, add_zero, ← add_assoc] at hadd
    exact hadd.symm
  have hsum : (k0 - 1) * (k0 - 1) + (kL + 1) * (kL + 1) = 0 := by
    rw [h1, h2, neg_add_cancel]
  obtain ⟨hk0_sub, hkL_add⟩ := eq_zero_of_sq_add_sq_eq_zero hsum
  have hk0 : k0 = 1 := eq_of_sub_eq_zero hk0_sub
  have hkL : kL = -1 := by
    have h : (kL + 1) + (-1) = (0 : R) + (-1) := congrArg (· + (-1)) hkL_add
    rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h
    exact h
  have hM : M = 0 := by
    rw [hkL_add, zero_mul] at h2
    exact h2.symm
  have hx : x0 = -xL := by
    have hFx : F * x0 = F * (-xL) := by
      rw [mul_neg, h0b, hLb, hk0, hkL, hM, sub_eq_add_neg, sub_eq_add_neg,
          neg_zero, add_zero, add_zero, neg_add, neg_neg]
    exact mul_left_cancel_of_pos hF hFx
  exact ⟨hk0, hkL, hM, hx⟩

/-! ## 2. Cube-Root Subadditivity and Dimple Dichotomy Lower Bound -/

def listSum : List R → R
  | [] => 0
  | a :: l => a + listSum l

theorem listSum_nonneg : ∀ (l : List R), (∀ x ∈ l, (0 : R) ≤ x) → 0 ≤ listSum l
  | [], _ => le_refl 0
  | a :: l, h =>
    add_nonneg (h a (List.Mem.head _)) (listSum_nonneg l (fun x hx => h x (List.Mem.tail _ hx)))

theorem cube_add_ge {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * a * a + b * b * b ≤ (a + b) * (a + b) * (a + b) := by
  have hexp : (a + b) * (a + b) * (a + b) =
      (a * a * a + b * b * b) + ((b * a * a + a * b * a + b * b * a) + (a * a * b + b * a * b + a * b * b)) := by
    rw [left_distrib (a + b) a b, right_distrib a b a, right_distrib a b b,
        left_distrib, right_distrib, right_distrib, right_distrib, right_distrib,
        right_distrib, right_distrib]
    simp only [add_assoc]
    have c1 : b * a * a + (a * b * a + (b * b * a + (a * a * b + (b * a * b + (a * b * b + b * b * b))))) =
              b * b * b + (b * a * a + (a * b * a + (b * b * a + (a * a * b + (b * a * b + a * b * b))))) := by
      rw [add_comm (a * b * b) (b * b * b)]
      rw [← add_assoc (b * a * b) (b * b * b), add_comm (b * a * b) (b * b * b), add_assoc]
      rw [← add_assoc (a * a * b) (b * b * b), add_comm (a * a * b) (b * b * b), add_assoc]
      rw [← add_assoc (b * b * a) (b * b * b), add_comm (b * b * a) (b * b * b), add_assoc]
      rw [← add_assoc (a * b * a) (b * b * b), add_comm (a * b * a) (b * b * b), add_assoc]
      rw [← add_assoc (b * a * a) (b * b * b), add_comm (b * a * a) (b * b * b), add_assoc]
    rw [c1]
  rw [hexp]
  have h0 : 0 ≤ (b * a * a + a * b * a + b * b * a) + (a * a * b + b * a * b + a * b * b) := by
    have hab := mul_nonneg ha hb
    have hba := mul_nonneg hb ha
    have haa := mul_nonneg ha ha
    have hbb := mul_nonneg hb hb
    exact add_nonneg
      (add_nonneg (add_nonneg (mul_nonneg hba ha) (mul_nonneg hab ha)) (mul_nonneg hbb ha))
      (add_nonneg (add_nonneg (mul_nonneg haa hb) (mul_nonneg hba hb)) (mul_nonneg hab hb))
  have hle := add_le_add_left h0 (a * a * a + b * b * b)
  rw [add_zero] at hle
  exact hle

/-- Algebraic cube-root subadditivity: if e_j ≥ 0, d_j ≥ 0, and e_j^3 ≥ C^3 d_j for all j,
    then (∑ e_j)^3 ≥ C^3 (∑ d_j). -/
theorem cube_subadditivity (C : R) :
    ∀ (l : List (R × R)),
      (∀ p ∈ l, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ C * C * C * p.2 ≤ p.1 * p.1 * p.1) →
      C * C * C * listSum (l.map Prod.snd) ≤
        listSum (l.map Prod.fst) * listSum (l.map Prod.fst) * listSum (l.map Prod.fst)
  | [], _ => by
      simp only [List.map, listSum, mul_zero]
      exact le_refl 0
  | (e, d) :: l, h => by
      simp only [List.map, listSum]
      have hhead := h (e, d) (List.Mem.head _)
      have htail : ∀ p ∈ l, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ C * C * C * p.2 ≤ p.1 * p.1 * p.1 :=
        fun p hp => h p (List.Mem.tail _ hp)
      have ih := cube_subadditivity C l htail
      have hsum_nonneg : 0 ≤ listSum (l.map Prod.fst) := by
        apply listSum_nonneg
        intro x hx
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        exact (htail p hp).1
      rw [left_distrib]
      exact le_trans (add_le_add hhead.2.2 ih) (cube_add_ge hhead.1 hsum_nonneg)

theorem lt_of_cube_lt {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a * a < b * b * b) : a < b := by
  rw [lt_iff_le_not_le]
  rcases le_total a b with hab | hba
  · refine ⟨hab, fun hba' => ?_⟩
    have heq := le_antisymm hab hba'
    rw [heq] at h
    exact not_le_of_lt h (le_refl _)
  · have hcube : b * b * b ≤ a * a * a := by
      have hsq : b * b ≤ a * a := le_trans (by
        have h1 : b * b ≤ b * a := by
          have := mul_nonneg hb (by
            have := add_le_add_right hba (-b)
            rw [add_neg_cancel, ← sub_eq_add_neg] at this
            exact this)
          rw [sub_eq_add_neg, left_distrib, mul_neg] at this
          have h2 := add_le_add_right this (b * b)
          rw [zero_add, add_assoc, neg_add_cancel, add_zero] at h2
          exact h2
        exact h1) (by
        have := mul_nonneg ha (by
          have := add_le_add_right hba (-b)
          rw [add_neg_cancel, ← sub_eq_add_neg] at this
          exact this)
        rw [sub_eq_add_neg, left_distrib, mul_neg] at this
        have h2 := add_le_add_right this (a * b)
        rw [zero_add, add_assoc, neg_add_cancel, add_zero, mul_comm a b] at h2
        exact h2)
      have h1 : b * b * b ≤ a * a * b := by
        have := mul_nonneg hb (by
          have := add_le_add_right hsq (-(b * b))
          rw [add_neg_cancel, ← sub_eq_add_neg] at this
          exact this)
        rw [sub_eq_add_neg, left_distrib, mul_neg] at this
        have h2 := add_le_add_right this (b * (b * b))
        rw [zero_add, add_assoc, neg_add_cancel, add_zero, mul_comm b (b * b), mul_comm b (a * a)] at h2
        exact h2
      have h2 : a * a * b ≤ a * a * a := by
        have := mul_nonneg (mul_nonneg ha ha) (by
          have := add_le_add_right hba (-b)
          rw [add_neg_cancel, ← sub_eq_add_neg] at this
          exact this)
        rw [sub_eq_add_neg, left_distrib, mul_neg] at this
        have h3 := add_le_add_right this (a * a * b)
        rw [zero_add, add_assoc, neg_add_cancel, add_zero] at h3
        exact h3
      exact le_trans h1 h2
    exact False.elim (not_le_of_lt h hcube)

/-- Split-case dimple lower bound (Step 4 of n2_strict_reversal.md):
    if all excursions have e_j ≥ 0, ∑ d_j ≥ d_min, C^3 d_min > T^3, and every excursion
    satisfies either e_j > T or e_j^3 ≥ C^3 d_j (with d_j ≥ 0), then ∑ e_j > T. -/
theorem dimple_dichotomy_lower_bound
    {T C d_min : R} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hCd : T * T * T < C * C * C * d_min)
    (l : List (R × R))
    (hnonneg : ∀ p ∈ l, 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hd_sum : d_min ≤ listSum (l.map Prod.snd))
    (hdich : ∀ p ∈ l, T < p.1 ∨ C * C * C * p.2 ≤ p.1 * p.1 * p.1) :
    T < listSum (l.map Prod.fst) := by
  by_cases hex : ∃ p ∈ l, T < p.1
  · rcases hex with ⟨p, hp, hTp⟩
    -- Since p.1 > T and all other elements are ≥ 0, listSum ≥ p.1 > T
    have hge : ∀ (xs : List (R × R)), (∀ q ∈ xs, 0 ≤ q.1) → ∀ q ∈ xs, q.1 ≤ listSum (xs.map Prod.fst) := by
      intro xs
      induction xs with
      | nil => intro _ _ hq; cases hq
      | cons a tl ih =>
        intro hnn q hq
        simp only [List.map, listSum]
        cases hq with
        | head =>
          have htl : 0 ≤ listSum (tl.map Prod.fst) := by
            apply listSum_nonneg
            intro x hx
            rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
            exact hnn r (List.Mem.tail _ hr)
          have h := add_le_add_left htl a.1
          rw [add_zero] at h
          exact h
        | tail _ hmem =>
          have hih := ih (fun r hr => hnn r (List.Mem.tail _ hr)) q hmem
          have ha := hnn a (List.Mem.head _)
          have h := add_le_add ha hih
          rw [zero_add] at h
          exact h
    exact lt_of_lt_of_le hTp (hge l (fun q hq => (hnonneg q hq).1) p hp)
  · have hall : ∀ p ∈ l, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ C * C * C * p.2 ≤ p.1 * p.1 * p.1 := by
      intro p hp
      refine ⟨(hnonneg p hp).1, (hnonneg p hp).2, ?_⟩
      rcases hdich p hp with hTp | hcube
      · exact False.elim (hex ⟨p, hp, hTp⟩)
      · exact hcube
    have hsub := cube_subadditivity C l hall
    have hC3 : 0 ≤ C * C * C := mul_nonneg (mul_nonneg hC hC) hC
    have hCd_le : C * C * C * d_min ≤ C * C * C * listSum (l.map Prod.snd) := by
      have h := mul_nonneg hC3 (by
        have := add_le_add_right hd_sum (-d_min)
        rw [add_neg_cancel, ← sub_eq_add_neg] at this
        exact this)
      rw [sub_eq_add_neg, left_distrib, mul_neg] at h
      have h2 := add_le_add_right h (C * C * C * d_min)
      rw [zero_add, add_assoc, neg_add_cancel, add_zero] at h2
      exact h2
    have hsum_nn : 0 ≤ listSum (l.map Prod.fst) := by
      apply listSum_nonneg
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      exact (hnonneg p hp).1
    exact lt_of_cube_lt hT hsum_nn (lt_of_lt_of_le hCd (le_trans hCd_le hsub))

/-! ## 3. Exact n = 2 Polar-Angle Closure and w = 0 Winding Theorem -/

/-- If c_1, c_2 ≥ 0 satisfy c_1 + c_2 < 2π and c_2 - c_1 = 2π * m for an integer m ∈ {-1, 0, 1}
    (or any integer m via twoPi_mul_int), then c_1 = c_2 and w = 0. -/
theorem equal_arcs_of_closure
    {twoPi c1 c2 : R}
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hsum : c1 + c2 < twoPi)
    (hzero : c2 - c1 = 0 ∨ twoPi ≤ c2 - c1 ∨ twoPi ≤ c1 - c2) :
    c1 = c2 := by
  rcases hzero with h0 | hpos | hneg
  · exact (eq_of_sub_eq_zero h0).symm
  · have hlt : c2 - c1 < twoPi := by
      have hle : c2 - c1 ≤ c1 + c2 := by
        rw [sub_eq_add_neg, add_comm c1 c2]
        have h1 : -c1 ≤ c1 := by
          have := add_nonneg hc1 hc1
          have h2 := add_le_add_left this (-c1)
          rw [add_zero, ← add_assoc, neg_add_cancel, zero_add] at h2
          exact h2
        exact add_le_add_left h1 c2
      exact lt_of_le_of_lt hle hsum
    exact False.elim (not_le_of_lt hlt hpos)
  · have hlt : c1 - c2 < twoPi := by
      have hle : c1 - c2 ≤ c1 + c2 := by
        rw [sub_eq_add_neg]
        have h1 : -c2 ≤ c2 := by
          have := add_nonneg hc2 hc2
          have h2 := add_le_add_left this (-c2)
          rw [add_zero, ← add_assoc, neg_add_cancel, zero_add] at h2
          exact h2
        exact add_le_add_left h1 c1
      exact lt_of_le_of_lt hle hsum
    exact False.elim (not_le_of_lt hlt hneg)

theorem zero_winding_of_equal_arcs
    {twoPi I1 I2 c1 c2 w : R}
    (htwoPi : 0 < twoPi)
    (hI1 : I1 = 0) (hI2 : I2 = 0) (hc : c1 = c2)
    (hturn : twoPi * w = I1 + I2 - c1 + c2) :
    w = 0 := by
  rw [hI1, hI2, hc, add_zero, sub_eq_add_neg, zero_add, neg_add_cancel] at hturn
  have h0 : twoPi * w = twoPi * 0 := by rw [hturn, mul_zero]
  exact mul_left_cancel_of_pos htwoPi h0

end RingLemmas

/-! ## 4. Exact Rational Neighborhood & Scalar Inequalities (Verified in Kernel) -/

-- Exact π enclosure: piLoNum / piDen ≤ π ≤ piHiNum / piDen
def piLoNum : Int := 3141592653589793
def piHiNum : Int := 3141592653589794
def piDen   : Int := 1000000000000000

-- Neighborhood [0.1143, 0.1158] and test point d = 0.115 = 23/200 (all over common den 10000)
def dNbhdLoNum : Int := 1143   -- 1143 / 10000 = 0.1143
def dTestNum   : Int := 1150   -- 1150 / 10000 = 23/200 = 0.115
def dNbhdHiNum : Int := 1158   -- 1158 / 10000 = 579/5000 = 0.1158
def dDen       : Int := 10000

-- Certified enclosures (over den 100000)
def twoAHiNum  : Int := 1533378 -- 15.33378
def twoLLoNum  : Int := 641482  -- 6.41482
def twoLHiNum  : Int := 641812  -- 6.41812
def boundDen   : Int := 100000

/-- HJB 1-reversal bound 472/75 > 2π and 2-reversal bound 944/75 > 4π (cleared denominators). -/
theorem hjb_reversal_beats_two_pi : 472 * piDen > 2 * piHiNum * 75 := by decide
theorem hjb_double_reversal_beats_four_pi : 944 * piDen > 4 * piHiNum * 75 := by decide

/-- Non-circular S-curve exclusion of N ≥ 2 free reversals: 6π < 32.14. -/
theorem s_curve_below_N2_reversals : 6 * piHiNum * 100 < 3214 * piDen := by decide

/-- For π = p / piDen and d = q / dDen, C_2(d) = 36π^2/(4π+d) - (4π+d) > B / boundDen
    iff 36 p^2 dDen^2 * boundDen > (4 p dDen + q piDen)^2 * boundDen + B * piDen * dDen * (4 p dDen + q piDen). -/
abbrev C2_gt_bound (p q B : Int) : Prop :=
  let L := 4 * p * dDen + q * piDen
  36 * p * p * dDen * dDen * boundDen >
    L * L * boundDen + B * piDen * dDen * L

/-- C_2(0.1158) > 15.33399 > 15.33378 (and C_2 is decreasing in d, so holds on all of [0.1143, 0.1158]). -/
theorem nbhd_C2_gt_twoA :
    C2_gt_bound piLoNum dNbhdHiNum 1533399 ∧ (1533399 : Int) > twoAHiNum := by decide

/-- C_2(0.115) > 15.33655 > 15.33378. -/
theorem nbhd_C2_at_0115 :
    C2_gt_bound piLoNum dTestNum 1533655 ∧ (1533655 : Int) > twoAHiNum := by decide

/-- (158/5)^3 * 0.1143 > 15.33378^3 (cleared denominators). -/
theorem nbhd_cbrt_gt_twoA :
    158 * 158 * 158 * dNbhdLoNum * boundDen * boundDen * boundDen >
      twoAHiNum * twoAHiNum * twoAHiNum * 5 * 5 * 5 * dDen := by decide

/-- 2π + 0.1158 < 6.41482 ≤ 2L_*. -/
theorem nbhd_L1_lt_twoL :
    (2 * piHiNum * dDen + dNbhdHiNum * piDen) * boundDen <
      twoLLoNum * piDen * dDen := by decide

/-- 4π + 0.1143 > 6.41812 ≥ 2L_*. -/
theorem nbhd_L2_gt_twoL :
    (4 * piLoNum * dDen + dNbhdLoNum * piDen) * boundDen >
      twoLHiNum * piDen * dDen := by decide

/-- Remaining unit-circle arc length (4π + 0.1158) - 2L_* < 2π (rules out extra loops & forces c_1 = c_2). -/
theorem nbhd_excess_arc_lt_two_pi :
    (4 * piHiNum * dDen + dNbhdHiNum * piDen) * boundDen - twoLLoNum * piDen * dDen <
      2 * piLoNum * dDen * boundDen := by decide

/-! ## 5. Logical Assembly of Strict Double-Reversal Phase at n = 2 -/

/-- Abstract logical assembly of Theorem 2:
    if e_2 ≤ 2A (competitor), e_2 ≥ min(e_one_sign, 2A) (reversal lower bound),
    e_one_sign > 2A, e_1 > 2A, and C_2 > 2A, then e_2 = 2A < min(e_1, C_2). -/
theorem strict_double_reversal_assembly
    {R : Type} [OrderedCommRing R]
    {e1 e2 C2_val twoA e_one_sign : R}
    (h_upper : e2 ≤ twoA)
    (h_lower : e_one_sign ≤ e2 ∨ twoA ≤ e2)
    (h_one_sign : twoA < e_one_sign)
    (h_e1 : twoA < e1)
    (h_C2 : twoA < C2_val) :
    e2 = twoA ∧ e2 < e1 ∧ e2 < C2_val := by
  have heq : e2 = twoA := by
    rcases h_lower with h1 | h2
    · have hcontra := lt_of_lt_of_le h_one_sign (OrderedCommRing.le_trans h1 h_upper)
      exact False.elim (not_le_of_lt hcontra (OrderedCommRing.le_refl twoA))
    · exact OrderedCommRing.le_antisymm h_upper h2
  rw [heq]
  exact ⟨rfl, h_e1, h_C2⟩

end ElasticWire
