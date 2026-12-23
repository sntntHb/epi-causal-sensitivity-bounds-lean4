namespace CausalSensitivityBounds

/-! ## Section 1: Core Ordered Field, Exact Rationals `RatQ`, `finSum`, and `normPoly` -/

class OrderedField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  lt : K → K → Prop
  le : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a : K, ¬ lt a a
  lt_trans : ∀ a b c : K, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : K, lt a b ∨ a = b ∨ lt b a
  le_iff_lt_or_eq : ∀ a b : K, le a b ↔ lt a b ∨ a = b
  add_lt_add_left : ∀ a b c : K, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : K, lt zero a → lt zero b → lt zero (mul a b)

section OrderedFieldAlgebra

variable {K : Type u} [OrderedField K]

instance : Zero K := ⟨OrderedField.zero⟩
instance : One K := ⟨OrderedField.one⟩
instance : Add K := ⟨OrderedField.add⟩
instance : Neg K := ⟨OrderedField.neg⟩
instance : Mul K := ⟨OrderedField.mul⟩
instance : Sub K := ⟨fun a b => OrderedField.add a (OrderedField.neg b)⟩
instance : Div K := ⟨fun a b => OrderedField.mul a (OrderedField.inv b)⟩
instance : LT K := ⟨OrderedField.lt⟩
instance : LE K := ⟨OrderedField.le⟩

def ofNatK : Nat → K
  | 0 => 0
  | n + 1 => ofNatK n + 1

def ofIntK : Int → K
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => -(ofNatK (n + 1))

def powK (a : K) : Nat → K
  | 0 => 1
  | n + 1 => powK a n * a

theorem add_assoc' (a b c : K) : (a + b) + c = a + (b + c) := OrderedField.add_assoc a b c
theorem add_comm' (a b : K) : a + b = b + a := OrderedField.add_comm a b
theorem zero_add' (a : K) : 0 + a = a := OrderedField.zero_add a
theorem add_zero' (a : K) : a + 0 = a := by rw [add_comm', zero_add']
theorem neg_add_cancel' (a : K) : -a + a = 0 := OrderedField.add_left_neg a
theorem add_neg_cancel' (a : K) : a + -a = 0 := by rw [add_comm', neg_add_cancel']
theorem sub_eq_add_neg (a b : K) : a - b = a + -b := rfl
theorem sub_self' (a : K) : a - a = 0 := add_neg_cancel' a
theorem mul_assoc' (a b c : K) : (a * b) * c = a * (b * c) := OrderedField.mul_assoc a b c
theorem mul_comm' (a b : K) : a * b = b * a := OrderedField.mul_comm a b
theorem one_mul' (a : K) : 1 * a = a := OrderedField.one_mul a
theorem mul_one' (a : K) : a * 1 = a := by rw [mul_comm', one_mul']
theorem left_distrib' (a b c : K) : a * (b + c) = a * b + a * c := OrderedField.left_distrib a b c
theorem right_distrib' (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

theorem add_left_cancel' {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← add_assoc', ← add_assoc', neg_add_cancel', zero_add', zero_add'] at h1
  exact h1

theorem add_right_cancel' {a b c : K} (h : a + c = b + c) : a = b := by
  apply add_left_cancel' (a := c)
  rw [add_comm' c a, add_comm' c b]
  exact h

theorem zero_mul' (a : K) : (0 : K) * a = 0 := by
  have h : (0 : K) * a + 0 * a = 0 * a + 0 := by rw [← right_distrib', zero_add', add_zero']
  exact add_left_cancel' h

theorem mul_zero' (a : K) : a * (0 : K) = 0 := by rw [mul_comm', zero_mul']

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel' (a := a); rw [add_neg_cancel', h]

theorem neg_zero' : -(0 : K) = 0 := neg_eq_of_add_eq_zero (zero_add' 0)
theorem neg_neg' (a : K) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add_cancel' a)

theorem neg_add' (a b : K) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  have h1 : (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
    rw [add_assoc', ← add_assoc' b (-a) (-b), add_comm' b (-a), add_assoc' (-a) b (-b), ← add_assoc']
  rw [h1, add_neg_cancel', add_neg_cancel', zero_add']

theorem neg_mul' (a b : K) : (-a) * b = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← right_distrib', add_neg_cancel', zero_mul']

theorem mul_neg' (a b : K) : a * (-b) = -(a * b) := by rw [mul_comm', neg_mul', mul_comm']
theorem neg_mul_neg' (a b : K) : (-a) * (-b) = a * b := by rw [neg_mul', mul_neg', neg_neg']
theorem mul_sub' (a b c : K) : a * (b - c) = a * b - a * c := by rw [sub_eq_add_neg, left_distrib', mul_neg', sub_eq_add_neg]
theorem sub_mul' (a b c : K) : (a - b) * c = a * c - b * c := by rw [sub_eq_add_neg, right_distrib', neg_mul', sub_eq_add_neg]

theorem mul_inv_cancel' {a : K} (ha : a ≠ 0) : a * OrderedField.inv a = 1 := OrderedField.mul_inv_cancel a ha
theorem inv_mul_cancel' {a : K} (ha : a ≠ 0) : OrderedField.inv a * a = 1 := by rw [mul_comm', mul_inv_cancel' ha]
theorem div_mul_cancel' (a : K) {b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * OrderedField.inv b) * b = a; rw [mul_assoc', inv_mul_cancel' hb, mul_one']
theorem mul_div_cancel' {b : K} (a : K) (hb : b ≠ 0) : b * (a / b) = a := by rw [mul_comm', div_mul_cancel' a hb]
theorem mul_div_cancel_right' (a : K) {b : K} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * OrderedField.inv b = a; rw [mul_assoc', mul_inv_cancel' hb, mul_one']

theorem mul_left_cancel' {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : OrderedField.inv a * (a * b) = OrderedField.inv a * (a * c) := congrArg (fun x => OrderedField.inv a * x) h
  rw [← mul_assoc', ← mul_assoc', inv_mul_cancel' ha, one_mul', one_mul'] at h1
  exact h1

theorem le_refl' (a : K) : a ≤ a := (OrderedField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt' {a b : K} (h : a < b) : a ≤ b := (OrderedField.le_iff_lt_or_eq a b).mpr (Or.inl h)
theorem lt_asymm' {a b : K} (h : a < b) : ¬ b < a := fun hba => OrderedField.lt_irrefl _ (OrderedField.lt_trans _ _ _ h hba)
theorem ne_of_lt' {a b : K} (h : a < b) : a ≠ b := fun heq => OrderedField.lt_irrefl _ (heq ▸ h)
theorem ne_of_gt' {a b : K} (h : b < a) : a ≠ b := fun heq => OrderedField.lt_irrefl _ (heq ▸ h)

theorem le_trans' {a b c : K} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (OrderedField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
    · exact le_of_lt' (OrderedField.lt_trans a b c h1 h2)
    · exact le_of_lt' h1
  · exact h2

theorem lt_of_lt_of_le' {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (OrderedField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
  · exact OrderedField.lt_trans a b c h1 h2
  · exact h1

theorem lt_of_le_of_lt' {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · exact OrderedField.lt_trans a b c h1 h2
  · exact h2

theorem add_lt_add_right' {a b : K} (c : K) (h : a < b) : a + c < b + c := by
  rw [add_comm' a c, add_comm' b c]; exact OrderedField.add_lt_add_left a b c h

theorem add_le_add_left' {a b : K} (c : K) (h : a ≤ b) : c + a ≤ c + b := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (OrderedField.add_lt_add_left a b c hlt)
  · exact le_refl' _

theorem add_le_add_right' {a b : K} (c : K) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm' a c, add_comm' b c]; exact add_le_add_left' c h

theorem add_le_add' {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans' (add_le_add_right' c h1) (add_le_add_left' b h2)

theorem add_lt_add' {a b c d : K} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  OrderedField.lt_trans _ _ _ (add_lt_add_right' c h1) (OrderedField.add_lt_add_left c d b h2)

theorem add_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add' ha hb; rw [zero_add'] at h; exact h

theorem add_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 := add_lt_add_right' b ha; rw [zero_add'] at h1; exact OrderedField.lt_trans 0 b (a + b) hb h1

theorem add_pos_of_pos_of_nonneg' {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 := add_le_add_left' a hb; rw [add_zero'] at h1; exact lt_of_lt_of_le' ha h1

theorem add_pos_of_nonneg_of_pos' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [add_comm']; exact add_pos_of_pos_of_nonneg' hb ha

theorem sub_pos_of_lt' {a b : K} (h : a < b) : 0 < b - a := by
  have h1 : -a + a < -a + b := OrderedField.add_lt_add_left a b (-a) h
  rw [neg_add_cancel', add_comm' (-a) b] at h1; exact h1

theorem sub_nonneg_of_le' {a b : K} (h : a ≤ b) : 0 ≤ b - a := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (sub_pos_of_lt' hlt)
  · rw [sub_self']; exact le_refl' 0

theorem lt_of_sub_pos' {a b : K} (h : 0 < b - a) : a < b := by
  have h1 : a + 0 < a + (b - a) := OrderedField.add_lt_add_left 0 (b - a) a h
  rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1; exact h1

theorem le_of_sub_nonneg' {a b : K} (h : 0 ≤ b - a) : a ≤ b := by
  rcases (OrderedField.le_iff_lt_or_eq 0 (b - a)).mp h with hlt | heq
  · exact le_of_lt' (lt_of_sub_pos' hlt)
  · have h1 : a + 0 = a + (b - a) := congrArg (fun x => a + x) heq
    rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1
    rw [h1]; exact le_refl' b

theorem neg_pos_of_neg' {a : K} (h : a < 0) : 0 < -a := by
  have h1 := sub_pos_of_lt' h; rw [sub_eq_add_neg, zero_add'] at h1; exact h1

theorem neg_neg_of_pos' {a : K} (h : 0 < a) : -a < 0 := by
  have h1 : -a + 0 < -a + a := OrderedField.add_lt_add_left 0 a (-a) h; rw [add_zero', neg_add_cancel'] at h1; exact h1

theorem mul_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OrderedField.mul_pos a b ha hb

theorem mul_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases (OrderedField.le_iff_lt_or_eq 0 a).mp ha with ha | rfl
  · rcases (OrderedField.le_iff_lt_or_eq 0 b).mp hb with hb | rfl
    · exact le_of_lt' (mul_pos' ha hb)
    · rw [mul_zero']; exact le_refl' 0
  · rw [zero_mul']; exact le_refl' 0

theorem sq_nonneg' (a : K) : 0 ≤ a * a := by
  rcases OrderedField.lt_trichotomy a 0 with hlt | rfl | hgt
  · rw [← neg_mul_neg']; exact le_of_lt' (mul_pos' (neg_pos_of_neg' hlt) (neg_pos_of_neg' hlt))
  · rw [zero_mul']; exact le_refl' 0
  · exact le_of_lt' (mul_pos' hgt hgt)

theorem zero_lt_one' : (0 : K) < 1 := by
  have h : (0 : K) ≤ 1 * 1 := sq_nonneg' 1
  rw [one_mul'] at h
  rcases (OrderedField.le_iff_lt_or_eq 0 1).mp h with hlt | heq
  · exact hlt
  · exact False.elim (OrderedField.zero_ne_one heq)

theorem ofNatK_nonneg (n : Nat) : (0 : K) ≤ ofNatK n := by
  induction n with
  | zero => exact le_refl' 0
  | succ k ih => exact add_nonneg' ih (le_of_lt' zero_lt_one')

theorem ofIntK_nonneg {c : Int} (hc : 0 ≤ c) : (0 : K) ≤ ofIntK c := by
  cases c with
  | ofNat n => exact ofNatK_nonneg n
  | negSucc _ => omega

theorem inv_pos' {a : K} (ha : 0 < a) : 0 < OrderedField.inv a := by
  rcases OrderedField.lt_trichotomy (OrderedField.inv a) 0 with hlt | heq | hgt
  · have hm : 0 < a * (-OrderedField.inv a) := mul_pos' ha (neg_pos_of_neg' hlt)
    rw [mul_neg', mul_inv_cancel' (ne_of_gt' ha)] at hm
    exact False.elim (lt_asymm' (neg_neg_of_pos' zero_lt_one') hm)
  · have h1 := mul_inv_cancel' (ne_of_gt' ha)
    rw [heq, mul_zero'] at h1; exact False.elim (OrderedField.zero_ne_one h1)
  · exact hgt

theorem div_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos' ha (inv_pos' hb)
theorem div_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := mul_nonneg' ha (le_of_lt' (inv_pos' hb))

theorem mul_le_mul_of_nonneg_left' {a b c : K} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  apply le_of_sub_nonneg'; rw [← mul_sub']; exact mul_nonneg' ha (sub_nonneg_of_le' hbc)

theorem mul_le_mul_of_nonneg_right' {a b c : K} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_le_mul_of_nonneg_left' hc hab

theorem mul_lt_mul_of_pos_left' {a b c : K} (ha : 0 < a) (hbc : b < c) : a * b < a * c := by
  apply lt_of_sub_pos'; rw [← mul_sub']; exact mul_pos' ha (sub_pos_of_lt' hbc)

theorem mul_lt_mul_of_pos_right' {a b c : K} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  rw [mul_comm' a c, mul_comm' b c]; exact mul_lt_mul_of_pos_left' hc hab

theorem div_le_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (mul_pos' hb hd)) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right' (le_of_lt' (inv_pos' (mul_pos' hb hd))) h
    have hinv : OrderedField.inv (b * d) = OrderedField.inv b * OrderedField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * OrderedField.inv b) * (d * OrderedField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (OrderedField.inv b * OrderedField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (OrderedField.inv b) d, mul_comm' (OrderedField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (OrderedField.inv b * OrderedField.inv d) = a / b := by
      change a * d * (OrderedField.inv b * OrderedField.inv d) = a * OrderedField.inv b
      rw [mul_comm' (OrderedField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (OrderedField.inv b * OrderedField.inv d) = c / d := by
      change c * b * (OrderedField.inv b * OrderedField.inv d) = c * OrderedField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_lt_div_iff' {a b c d : K} (hb : 0 < b) (hd : 0 < d) :
    a / b < c / d ↔ a * d < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (mul_pos' hb hd) h
    have hL : a / b * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a (ne_of_gt' hb)]
    have hR : c / d * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c (ne_of_gt' hd)]
    rw [hL, hR] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right' (inv_pos' (mul_pos' hb hd)) h
    have hinv : OrderedField.inv (b * d) = OrderedField.inv b * OrderedField.inv d := by
      apply mul_left_cancel' (a := b * d) (ne_of_gt' (mul_pos' hb hd))
      rw [mul_inv_cancel' (ne_of_gt' (mul_pos' hb hd))]
      calc (1 : K) = (b * OrderedField.inv b) * (d * OrderedField.inv d) := by
            rw [mul_inv_cancel' (ne_of_gt' hb), mul_inv_cancel' (ne_of_gt' hd), one_mul']
        _ = (b * d) * (OrderedField.inv b * OrderedField.inv d) := by
            rw [mul_assoc', ← mul_assoc' (OrderedField.inv b) d, mul_comm' (OrderedField.inv b) d,
                mul_assoc' d, ← mul_assoc']
    rw [hinv] at h1
    have hL : a * d * (OrderedField.inv b * OrderedField.inv d) = a / b := by
      change a * d * (OrderedField.inv b * OrderedField.inv d) = a * OrderedField.inv b
      rw [mul_comm' (OrderedField.inv b), ← mul_assoc', mul_assoc' a d, mul_inv_cancel' (ne_of_gt' hd), mul_one']
    have hR : c * b * (OrderedField.inv b * OrderedField.inv d) = c / d := by
      change c * b * (OrderedField.inv b * OrderedField.inv d) = c * OrderedField.inv d
      rw [← mul_assoc', mul_assoc' c b, mul_inv_cancel' (ne_of_gt' hb), mul_one']
    rw [hL, hR] at h1; exact h1

theorem div_div_div' {a b c d : K} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  have hbc : b * c ≠ 0 := fun h => by
    have h1 : OrderedField.inv b * (b * c) = OrderedField.inv b * 0 := congrArg (fun x => OrderedField.inv b * x) h
    rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h1; exact hc h1
  have hcd : c / d ≠ 0 := fun h => by
    have h1 : (c / d) * d = 0 * d := congrArg (fun x => x * d) h
    rw [div_mul_cancel' c hd, zero_mul'] at h1; exact hc h1
  apply mul_left_cancel' (a := (c / d) * (b * c)) (fun h => by
    have h1 : OrderedField.inv (c / d) * ((c / d) * (b * c)) = OrderedField.inv (c / d) * 0 :=
      congrArg (fun x => OrderedField.inv (c / d) * x) h
    rw [← mul_assoc', inv_mul_cancel' hcd, one_mul', mul_zero'] at h1; exact hbc h1)
  have hL : (c / d) * (b * c) * ((a / b) / (c / d)) = (a * c) * b / b := by
    rw [mul_comm' (c / d) (b * c), mul_assoc', mul_div_cancel' (a / b) hcd,
        mul_comm' b c, mul_assoc', mul_div_cancel' a hb, mul_div_cancel_right' _ hb, mul_comm' c a]
  have hR : (c / d) * (b * c) * ((a * d) / (b * c)) = a * c := by
    rw [mul_assoc', mul_div_cancel' (a * d) hbc, mul_comm' a d, ← mul_assoc',
        div_mul_cancel' c hd, mul_comm' c a]
  rw [hL, hR, mul_div_cancel_right' _ hb]

theorem powK_pos {a : K} (ha : 0 < a) : ∀ t : Nat, 0 < powK a t
  | 0 => zero_lt_one'
  | n + 1 => mul_pos' (powK_pos ha n) ha

theorem powK_lt_powK {a b : K} (ha : 0 < a) (hab : a < b) : ∀ t : Nat, 0 < t → powK a t < powK b t
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 1, _ => by simp only [powK, one_mul']; exact hab
  | n + 2, _ => by
    have ih := powK_lt_powK ha hab (n + 1) (Nat.succ_pos n)
    have hb : 0 < b := OrderedField.lt_trans 0 a b ha hab
    simp only [powK]
    exact OrderedField.lt_trans _ _ _
      (mul_lt_mul_of_pos_right' ha ih)
      (mul_lt_mul_of_pos_left' (powK_pos hb (n + 1)) hab)

theorem ofIntK_add (a b : Int) : (ofIntK (a + b) : K) = ofIntK a + ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, add_zero']
    | succ k ih => show ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1); rw [ih, add_assoc']
  have hsub : ∀ m n : Nat, (ofIntK (Int.subNatNat m n) : K) = ofNatK m - ofNatK n := by
    intro m n; unfold Int.subNatNat
    cases h : n - m with
    | zero =>
      have hmn : m - n + n = m := Nat.sub_add_cancel (Nat.le_of_sub_eq_zero h)
      change (ofNatK (m - n) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hnat, hmn, sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
    | succ k =>
      have hmn : m + (k + 1) = n := by omega
      change -(ofNatK (k + 1) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hmn, hnat m (k + 1), add_comm' (ofNatK m) (ofNatK (k + 1)), ← add_assoc',
          neg_add_cancel', zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n => exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      show (ofIntK (Int.subNatNat n (m + 1)) : K) = -(ofNatK (m + 1)) + ofNatK n
      rw [hsub n (m + 1), sub_eq_add_neg, add_comm']
    | negSucc n =>
      show -(ofNatK (m + n + 1 + 1) : K) = -(ofNatK (m + 1)) + -(ofNatK (n + 1))
      have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h1, hnat, neg_add']

theorem ofIntK_neg (a : Int) : (ofIntK (-a) : K) = -(ofIntK a) := by
  symm; apply neg_eq_of_add_eq_zero; rw [← ofIntK_add]; rw [Int.add_right_neg]; rfl

theorem ofIntK_mul (a b : Int) : (ofIntK (a * b) : K) = ofIntK a * ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m * n) : K) = ofNatK m * ofNatK n := by
    intro m n; induction n with
    | zero => simp [ofNatK, mul_zero']
    | succ k ih =>
      rw [Nat.mul_succ]
      have hadd : (ofNatK (m * k + m) : K) = ofNatK (m * k) + ofNatK m :=
        ofIntK_add (Int.ofNat (m * k)) (Int.ofNat m)
      rw [hadd, ih]; show ofNatK m * ofNatK k + ofNatK m = ofNatK m * (ofNatK k + 1)
      rw [left_distrib', mul_one']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        show Int.negOfNat (m * (n + 1)) = -(Int.ofNat (m * (n + 1))); cases m * (n + 1) <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK (m * (n + 1)) : K) = ofNatK m * -(ofNatK (n + 1))
      rw [hnat, mul_neg']
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        show Int.negOfNat ((m + 1) * n) = -(Int.ofNat ((m + 1) * n)); cases (m + 1) * n <;> rfl
      rw [h1, ofIntK_neg]; show -(ofNatK ((m + 1) * n) : K) = -(ofNatK (m + 1)) * ofNatK n
      rw [hnat, neg_mul']
    | negSucc n =>
      show (ofNatK ((m + 1) * (n + 1)) : K) = -(ofNatK (m + 1)) * -(ofNatK (n + 1))
      rw [hnat, neg_mul_neg']

/-! ### Exact Rational Field `RatQ` -/

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def ratEq (a b : RawQ) : Prop := a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

private theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := Int.natCast_pos.mpr h
private theorem int_natAbs_pos {x : Int} (h : x > 0) : Int.ofNat x.natAbs = x := Int.natAbs_of_nonneg (Int.le_of_lt h)
private theorem int_natAbs_neg {x : Int} (h : x < 0) : Int.ofNat x.natAbs = -x := by
  have h1 : Int.ofNat (-x).natAbs = -x := Int.natAbs_of_nonneg (by omega)
  rw [Int.natAbs_neg] at h1; exact h1

theorem ratEq_trans {a b c : RawQ} (h1 : ratEq a b) (h2 : ratEq b c) : ratEq a c := by
  unfold ratEq at *
  have hb : Int.ofNat b.den ≠ 0 := Int.ne_of_gt (int_ofNat_pos b.den_pos)
  have hmul : a.num * Int.ofNat c.den * Int.ofNat b.den = c.num * Int.ofNat a.den * Int.ofNat b.den := by
    calc a.num * Int.ofNat c.den * Int.ofNat b.den
        = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by ac_rfl
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [h1]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by ac_rfl
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [h2]
      _ = c.num * Int.ofNat a.den * Int.ofNat b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance ratSetoid : Setoid RawQ where
  r := ratEq
  iseqv := ⟨fun _ => rfl, fun h => h.symm, ratEq_trans⟩

def RatQ : Type := Quotient ratSetoid
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ := Quotient.mk ratSetoid ⟨n, d, hd⟩

def rawAdd (a b : RawQ) : RawQ := ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.den_pos⟩
def rawMul (a b : RawQ) : RawQ := ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
def rawInv (a : RawQ) : RawQ :=
  if h : a.num > 0 then ⟨Int.ofNat a.den, a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-Int.ofNat a.den, a.num.natAbs, by omega⟩
  else ⟨0, 1, by decide⟩
def rawLt (a b : RawQ) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den
def rawLe (a b : RawQ) : Prop := a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

private theorem ratAdd_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawAdd a₁ b₁) (rawAdd a₂ b₂) := by
  unfold ratEq rawAdd at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast, Int.add_mul, Int.add_mul]
  have t1 : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have t2 : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  rw [t1, t2]

private theorem ratNeg_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawNeg a₁) (rawNeg a₂) := by
  unfold ratEq rawNeg at *; dsimp only; rw [Int.neg_mul, Int.neg_mul, ha]

private theorem ratMul_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawMul a₁ b₁) (rawMul a₂ b₂) := by
  unfold ratEq rawMul at *; dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun _ _ => rfl
  rw [hcast, hcast]
  calc a₁.num * b₁.num * (Int.ofNat a₂.den * Int.ofNat b₂.den)
      = (a₁.num * Int.ofNat a₂.den) * (b₁.num * Int.ofNat b₂.den) := by ac_rfl
    _ = (a₂.num * Int.ofNat a₁.den) * (b₂.num * Int.ofNat b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl

private theorem ratInv_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) : ratEq (rawInv a₁) (rawInv a₂) := by
  unfold ratEq at ha
  have hd1 := int_ofNat_pos a₁.den_pos; have hd2 := int_ofNat_pos a₂.den_pos
  unfold rawInv ratEq
  by_cases h1 : a₁.num > 0
  · have h2 : a₂.num > 0 := by
      have hm := Int.mul_pos h1 hd2; rw [ha] at hm
      exact Classical.byContradiction fun hle => by
        have : a₂.num * Int.ofNat a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt hd1)
        omega
    simp only [h1, h2, ↓reduceDIte]
    rw [int_natAbs_pos h1, int_natAbs_pos h2, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
  · by_cases h1' : a₁.num < 0
    · have h2 : ¬ a₂.num > 0 := fun hp => by
        have := Int.mul_neg_of_neg_of_pos h1' hd2; have := Int.mul_pos hp hd1; omega
      have h2' : a₂.num < 0 := by
        have hm := Int.mul_neg_of_neg_of_pos h1' hd2; rw [ha] at hm
        exact Classical.byContradiction fun hge => by
          have : 0 ≤ a₂.num * Int.ofNat a₁.den := Int.mul_nonneg (by omega) (Int.le_of_lt hd1)
          omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]
      rw [int_natAbs_neg h1', int_natAbs_neg h2', Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
          Int.neg_neg, Int.neg_neg, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
    · have hz1 : a₁.num = 0 := by omega
      have hz2 : a₂.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        exact (Int.mul_eq_zero.mp ha.symm).resolve_right (Int.ne_of_gt hd1)
      have h2 : ¬ a₂.num > 0 := by omega
      have h2' : ¬ a₂.num < 0 := by omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]

private theorem ratLt_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLt a₁ b₁ = rawLt a₂ b₂ := by
  unfold ratEq rawLt at *; apply propext
  have h12 := Int.mul_pos (int_ofNat_pos a₂.den_pos) (int_ofNat_pos b₂.den_pos)
  have h21 := Int.mul_pos (int_ofNat_pos a₁.den_pos) (int_ofNat_pos b₁.den_pos)
  have hL : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have hR : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  constructor
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h12; rw [hL, hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h21)
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h h21; rw [← hL, ← hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h12)

private theorem ratLe_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLe a₁ b₁ = rawLe a₂ b₂ := by
  have hlt := ratLt_resp a₁ a₂ b₁ b₂ ha hb
  have heq : ratEq a₁ b₁ = ratEq a₂ b₂ := propext ⟨
    fun h => ratEq_trans ha.symm (ratEq_trans h hb),
    fun h => ratEq_trans ha (ratEq_trans h hb.symm)⟩
  have h1 : rawLe a₁ b₁ ↔ rawLt a₁ b₁ ∨ ratEq a₁ b₁ := by unfold rawLe rawLt ratEq; omega
  have h2 : rawLe a₂ b₂ ↔ rawLt a₂ b₂ ∨ ratEq a₂ b₂ := by unfold rawLe rawLt ratEq; omega
  exact propext (by rw [h1, h2, hlt, heq])

instance : OrderedField RatQ where
  zero := mkQ 0 1
  one := mkQ 1 1
  add := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawAdd a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratAdd_resp _ _ _ _ ha hb))
  neg := Quotient.lift (fun a => Quotient.mk ratSetoid (rawNeg a)) (fun _ _ ha => Quotient.sound (ratNeg_resp _ _ ha))
  mul := Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawMul a b)) (fun _ _ _ _ ha hb => Quotient.sound (ratMul_resp _ _ _ _ ha hb))
  inv := Quotient.lift (fun a => Quotient.mk ratSetoid (rawInv a)) (fun _ _ ha => Quotient.sound (ratInv_resp _ _ ha))
  lt := Quotient.lift₂ rawLt (fun _ _ _ _ ha hb => ratLt_resp _ _ _ _ ha hb)
  le := Quotient.lift₂ rawLe (fun _ _ _ _ ha hb => ratLe_resp _ _ _ _ ha hb)
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              x.num * (Int.ofNat y.den * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              y.num * Int.ofNat z.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t3 : z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              z.num * Int.ofNat y.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    rw [t1, t2, t3, Int.add_assoc]
  add_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat x.den) =
              x.num * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    rw [t1, t2, Int.add_comm]
  zero_add a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd; dsimp only
    rw [Int.zero_mul, Int.zero_add, Nat.one_mul]; change x.num * 1 * Int.ofNat x.den = x.num * Int.ofNat x.den; rw [Int.mul_one]
  add_left_neg a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawNeg; dsimp only
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  one_mul a := Quotient.inductionOn a fun x => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul; dsimp only; simp only [Int.one_mul, Nat.one_mul]
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawAdd rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul, Int.mul_add]
    have t1 : x.num * (y.num * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * y.num * (Int.ofNat x.den * Int.ofNat z.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    have t2 : x.num * (z.num * Int.ofNat y.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    rw [t1, t2]
  zero_ne_one := fun h => by
    have he : (0 : Int) * 1 = 1 * 1 := Quotient.exact h
    omega
  mul_inv_cancel a ha := Quotient.inductionOn a (fun x hx => by
    have hnz : x.num ≠ 0 := fun hz => hx (Quotient.sound (by change ratEq _ _; unfold ratEq; dsimp only; rw [hz, Int.zero_mul, Int.zero_mul]))
    apply Quotient.sound; change ratEq _ _; unfold ratEq rawMul rawInv
    by_cases hp : x.num > 0
    · simp only [hp, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_pos hp, Int.one_mul]; change x.num * Int.ofNat x.den * 1 = Int.ofNat x.den * x.num
      rw [Int.mul_one, Int.mul_comm]
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte]
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, int_natAbs_neg hn, Int.one_mul]; change x.num * (-Int.ofNat x.den) * 1 = Int.ofNat x.den * (-x.num)
      rw [Int.mul_one, Int.mul_neg, Int.mul_neg, Int.mul_comm]) ha
  lt_irrefl a := Quotient.inductionOn a fun x => by show ¬ rawLt x x; unfold rawLt; omega
  lt_trans a b c := Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    change rawLt x y at h1; change rawLt y z at h2; change rawLt x z; unfold rawLt at *
    have hdx := int_ofNat_pos x.den_pos; have hdy := int_ofNat_pos y.den_pos; have hdz := int_ofNat_pos z.den_pos
    have m1 := Int.mul_lt_mul_of_pos_right h1 hdz
    have m2 := Int.mul_lt_mul_of_pos_right h2 hdx
    have hmid : y.num * Int.ofNat x.den * Int.ofNat z.den = y.num * Int.ofNat z.den * Int.ofNat x.den := by ac_rfl
    rw [hmid] at m1; have m3 := Int.lt_trans m1 m2
    have hL : x.num * Int.ofNat y.den * Int.ofNat z.den = x.num * Int.ofNat z.den * Int.ofNat y.den := by ac_rfl
    have hR : z.num * Int.ofNat y.den * Int.ofNat x.den = z.num * Int.ofNat x.den * Int.ofNat y.den := by ac_rfl
    rw [hL, hR] at m3; exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hdy)
  lt_trichotomy a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y ∨ rawLt y x; unfold rawLt
    rcases Int.lt_trichotomy (x.num * Int.ofNat y.den) (y.num * Int.ofNat x.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)
  le_iff_lt_or_eq a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLe x y ↔ rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y
    constructor
    · intro h; unfold rawLe at h
      rcases Int.lt_or_eq_of_le h with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Quotient.sound heq)
    · intro h; unfold rawLe
      rcases h with hlt | heq
      · exact Int.le_of_lt hlt
      · exact Int.le_of_eq (Quotient.exact heq)
  add_lt_add_left a b c := Quotient.inductionOn₃ a b c fun x y z h => by
    change rawLt x y at h; change rawLt (rawAdd z x) (rawAdd z y); unfold rawLt rawAdd at *; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have hdz := int_ofNat_pos z.den_pos
    have hm := Int.mul_lt_mul_of_pos_right h (Int.mul_pos hdz hdz)
    have h1 : z.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat y.den) =
              z.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat x.den) := by ac_rfl
    have h2 : x.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat y.den) =
              x.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    have h3 : y.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    rw [h1, h2, h3]; exact Int.add_lt_add_left hm _
  mul_pos a b := Quotient.inductionOn₂ a b fun x y hx hy => by
    change rawLt ⟨0, 1, by decide⟩ x at hx; change rawLt ⟨0, 1, by decide⟩ y at hy
    change rawLt ⟨0, 1, by decide⟩ (rawMul x y); unfold rawLt rawMul at *; dsimp only at *
    change 0 * Int.ofNat x.den < x.num * 1 at hx; change 0 * Int.ofNat y.den < y.num * 1 at hy
    change 0 * Int.ofNat (x.den * y.den) < x.num * y.num * 1
    rw [Int.zero_mul, Int.mul_one] at hx hy ⊢; exact Int.mul_pos hx hy

theorem mkQ_eq_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb = mkQ c d hd ↔ a * Int.ofNat d = c * Int.ofNat b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem mkQ_lt_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb < mkQ c d hd ↔ a * Int.ofNat d < c * Int.ofNat b := Iff.rfl

theorem mkQ_le_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb ≤ mkQ c d hd ↔ a * Int.ofNat d ≤ c * Int.ofNat b := Iff.rfl

theorem mkQ_add_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d + c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb + mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_sub_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d - c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb - mkQ c d hd = mkQ e f hf := by
  change mkQ (a * Int.ofNat d + (-c) * Int.ofNat b) (b * d) (Nat.mul_pos hb hd) = mkQ e f hf
  rw [mkQ_eq_iff, Int.neg_mul]; exact h

theorem mkQ_mul_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * c) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb * mkQ c d hd = mkQ e f hf := Quotient.sound h

theorem mkQ_div_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (hc : 0 < c) (h : (a * Int.ofNat d) * Int.ofNat f = e * (c * Int.ofNat b)) :
    mkQ a b hb / mkQ c d hd = mkQ e f hf := by
  have hne : mkQ c d hd ≠ 0 := ne_of_gt' ((mkQ_lt_iff 0 c 1 d (by decide) hd).mpr (by
    change (0 : Int) * Int.ofNat d < c * 1; rw [Int.zero_mul, Int.mul_one]; exact hc))
  apply mul_left_cancel' (a := mkQ c d hd) hne
  rw [mul_div_cancel' _ hne]
  exact (mkQ_mul_eq c e a d f b hd hf hb (by
    have : (c * e) * Int.ofNat b = e * (c * Int.ofNat b) := by ac_rfl
    have : a * Int.ofNat (d * f) = (a * Int.ofNat d) * Int.ofNat f := by
      change a * (Int.ofNat d * Int.ofNat f) = _; ac_rfl
    omega)).symm

/-! ### Finite Sums `finSum` and `fin2_forall` -/

def finSumAux {n : Nat} (f : Fin n → K) : (k : Nat) → k ≤ n → K
  | 0, _ => 0
  | k + 1, hk => finSumAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

def finSum {n : Nat} (f : Fin n → K) : K := finSumAux f n (Nat.le_refl n)

theorem finSumAux_add {n : Nat} (f g : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => f j + g j) k hk = finSumAux f k hk + finSumAux g k hk
  | 0, _ => (zero_add' 0).symm
  | k + 1, hk => by
    simp only [finSumAux]; rw [finSumAux_add f g k (Nat.le_of_succ_le hk)]
    rw [add_assoc', ← add_assoc' (finSumAux g k _), add_comm' (finSumAux g k _) (f ⟨k, hk⟩),
        add_assoc' (f ⟨k, hk⟩), ← add_assoc']

theorem finSum_add {n : Nat} (f g : Fin n → K) : finSum (fun j => f j + g j) = finSum f + finSum g :=
  finSumAux_add f g n (Nat.le_refl n)

theorem finSumAux_neg {n : Nat} (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => -f j) k hk = -(finSumAux f k hk)
  | 0, _ => neg_zero'.symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_neg f k (Nat.le_of_succ_le hk), neg_add']

theorem finSum_sub {n : Nat} (f g : Fin n → K) : finSum (fun j => f j - g j) = finSum f - finSum g := by
  simp only [sub_eq_add_neg]; rw [finSum_add]; unfold finSum; rw [finSumAux_neg g n (Nat.le_refl n)]

theorem finSumAux_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => c * f j) k hk = c * finSumAux f k hk
  | 0, _ => (mul_zero' c).symm
  | k + 1, hk => by simp only [finSumAux]; rw [finSumAux_mul_left c f k (Nat.le_of_succ_le hk), left_distrib']

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) : finSum (fun j => c * f j) = c * finSum f :=
  finSumAux_mul_left c f n (Nat.le_refl n)

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) : finSum (fun j => f j * c) = finSum f * c := by
  have h : (fun j => f j * c) = (fun j => c * f j) := funext fun j => mul_comm' (f j) c
  rw [h, finSum_mul_left, mul_comm']

theorem finSumAux_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux f k hk ≤ finSumAux g k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_le_add' (finSumAux_le h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_le {n : Nat} {f g : Fin n → K} (h : ∀ j, f j ≤ g j) : finSum f ≤ finSum g :=
  finSumAux_le h n (Nat.le_refl n)

theorem finSumAux_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 ≤ finSumAux f k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_nonneg' (finSumAux_nonneg h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ j, 0 ≤ f j) : 0 ≤ finSum f :=
  finSumAux_nonneg h n (Nat.le_refl n)

theorem finSumAux_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hg : ∀ j, 0 < g j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 < finSumAux w k hk → 0 < finSumAux (fun j => w j * g j) k hk
  | 0, _, hpos => False.elim (OrderedField.lt_irrefl 0 hpos)
  | k + 1, hk, hpos => by
    simp only [finSumAux] at hpos ⊢
    rcases (OrderedField.le_iff_lt_or_eq 0 (finSumAux w k (Nat.le_of_succ_le hk))).mp
        (finSumAux_nonneg hw k (Nat.le_of_succ_le hk)) with hlt | heq
    · exact add_pos_of_pos_of_nonneg'
        (finSumAux_pos_of_pos_weights hw hg k (Nat.le_of_succ_le hk) hlt)
        (mul_nonneg' (hw ⟨k, hk⟩) (le_of_lt' (hg ⟨k, hk⟩)))
    · rw [← heq, zero_add'] at hpos
      exact add_pos_of_nonneg_of_pos'
        (finSumAux_nonneg (fun j => mul_nonneg' (hw j) (le_of_lt' (hg j))) k (Nat.le_of_succ_le hk))
        (mul_pos' hpos (hg ⟨k, hk⟩))

theorem finSum_pos_of_pos_weights {n : Nat} {w g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hg : ∀ j, 0 < g j) :
    0 < finSum (fun j => w j * g j) :=
  finSumAux_pos_of_pos_weights hw hg n (Nat.le_refl n) hw_pos

theorem finSum_lt_of_lt_weights {n : Nat} {w f g : Fin n → K}
    (hw : ∀ j, 0 ≤ w j) (hw_pos : 0 < finSum w) (hfg : ∀ j, f j < g j) :
    finSum (fun j => w j * f j) < finSum (fun j => w j * g j) := by
  apply lt_of_sub_pos'
  rw [← finSum_sub]
  have heq : (fun j => w j * g j - w j * f j) = (fun j => w j * (g j - f j)) :=
    funext fun j => (mul_sub' (w j) (g j) (f j)).symm
  rw [heq]
  exact finSum_pos_of_pos_weights hw hw_pos (fun j => sub_pos_of_lt' (hfg j))

theorem finSum_two (f : Fin 2 → K) : finSum f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  change (0 : K) + f ⟨0, by decide⟩ + f ⟨1, by decide⟩ = _
  rw [zero_add']

theorem fin2_forall (P : Fin 2 → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ j : Fin 2, P j := by
  intro ⟨j, hj⟩; match j, hj with | 0, _ => exact h0 | 1, _ => exact h1

/-! ### Verified Structural Multivariate Polynomial Normalizer (`PExpr`, `normPoly`) -/

inductive PExpr where
  | const : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

abbrev Monom := List Nat
abbrev Poly := List (Monom × Int)

def isZeroInt : Int → Bool | .ofNat 0 => true | _ => false
def isNonnegInt : Int → Bool | .ofNat _ => true | .negSucc _ => false

theorem isZeroInt_eq_true {c : Int} (h : isZeroInt c = true) : c = 0 := by
  cases c with
  | ofNat n => cases n with | zero => rfl | succ _ => cases h
  | negSucc _ => cases h

theorem isNonnegInt_eq_true {c : Int} (h : isNonnegInt c = true) : 0 ≤ c := by
  cases c with | ofNat n => exact Int.natCast_nonneg n | negSucc _ => cases h

def evalPExpr (env : Nat → K) : PExpr → K
  | .const c => ofIntK c
  | .var i => env i
  | .add a b => evalPExpr env a + evalPExpr env b
  | .sub a b => evalPExpr env a - evalPExpr env b
  | .neg a => -(evalPExpr env a)
  | .mul a b => evalPExpr env a * evalPExpr env b

def evalMonom (env : Nat → K) : Monom → K
  | [] => 1
  | i :: is => env i * evalMonom env is

def evalPoly (env : Nat → K) : Poly → K
  | [] => 0
  | (m, c) :: rest => ofIntK c * evalMonom env m + evalPoly env rest

def monomCmp : Monom → Monom → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | a :: as, b :: bs => if Nat.blt a b then .lt else if Nat.beq a b then monomCmp as bs else .gt

def insertMonom (x : Nat) : Monom → Monom
  | [] => [x] | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertMonom x ys

def mergeMonom : Monom → Monom → Monom
  | [], ys => ys | x :: xs, ys => insertMonom x (mergeMonom xs ys)

def insertTerm (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => if isZeroInt c1 then [] else [(m1, c1)]
  | (m2, c2) :: q => match monomCmp m1 m2 with
    | .lt => if isZeroInt c1 then (m2, c2) :: q else (m1, c1) :: (m2, c2) :: q
    | .gt => (m2, c2) :: insertTerm m1 c1 q
    | .eq => let s := Int.add c1 c2; if isZeroInt s then q else (m1, s) :: q

def addPoly : Poly → Poly → Poly
  | [], q => q | (m1, c1) :: p, q => insertTerm m1 c1 (addPoly p q)

def negPoly : Poly → Poly
  | [] => [] | (m, c) :: p => (m, Int.neg c) :: negPoly p

def mulTermPoly (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => [] | (m2, c2) :: q =>
    let c := Int.mul c1 c2
    if isZeroInt c then mulTermPoly m1 c1 q
    else insertTerm (mergeMonom m1 m2) c (mulTermPoly m1 c1 q)

def mulPoly : Poly → Poly → Poly
  | [], _ => [] | (m1, c1) :: p, q => addPoly (mulTermPoly m1 c1 q) (mulPoly p q)

def normPoly : PExpr → Poly
  | .const c => if isZeroInt c then [] else [([], c)]
  | .var i => [([i], 1)]
  | .add a b => addPoly (normPoly a) (normPoly b)
  | .sub a b => addPoly (normPoly a) (negPoly (normPoly b))
  | .neg a => negPoly (normPoly a)
  | .mul a b => mulPoly (normPoly a) (normPoly b)

theorem monomCmp_eq {m1 m2 : Monom} (h : monomCmp m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil => cases m2 with | nil => rfl | cons _ _ => simp [monomCmp] at h
  | cons a as ih =>
    cases m2 with
    | nil => simp [monomCmp] at h
    | cons b bs =>
      unfold monomCmp at h
      split at h
      · cases h
      · split at h
        · rename_i heq; rw [Nat.eq_of_beq_eq_true heq, ih h]
        · cases h

theorem evalMonom_insert (env : Nat → K) (x : Nat) (ys : Monom) :
    evalMonom env (insertMonom x ys) = env x * evalMonom env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertMonom; split
    · rfl
    · simp only [evalMonom]; rw [ih, ← mul_assoc', mul_comm' (env y) (env x), mul_assoc']

theorem evalMonom_merge (env : Nat → K) (m1 m2 : Monom) :
    evalMonom env (mergeMonom m1 m2) = evalMonom env m1 * evalMonom env m2 := by
  induction m1 with
  | nil => simp [mergeMonom, evalMonom, one_mul']
  | cons x xs ih => simp only [mergeMonom, evalMonom]; rw [evalMonom_insert, ih, mul_assoc']

theorem evalPoly_insertTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (insertTerm m1 c1 q) = ofIntK c1 * evalMonom env m1 + evalPoly env q := by
  induction q with
  | nil =>
    unfold insertTerm; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; simp [evalPoly, ofIntK, ofNatK, zero_mul', zero_add']
    · rfl
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩
    unfold insertTerm
    cases hc : monomCmp m1 m2 with
    | lt =>
      dsimp only; split
      · rename_i hz; rw [isZeroInt_eq_true hz]; simp [ofIntK, ofNatK, zero_mul', zero_add']
      · rfl
    | gt =>
      dsimp only; simp only [evalPoly]; rw [ih, ← add_assoc', add_comm' (ofIntK c2 * evalMonom env m2), add_assoc']
    | eq =>
      have hm := monomCmp_eq hc; subst hm; dsimp only; split
      · rename_i hz
        have h0 : c1 + c2 = 0 := isZeroInt_eq_true hz
        simp only [evalPoly]; rw [← add_assoc', ← right_distrib', ← ofIntK_add, h0]
        change evalPoly env q = 0 * evalMonom env m1 + evalPoly env q; rw [zero_mul', zero_add']
      · simp only [evalPoly]; change ofIntK (c1 + c2) * evalMonom env m1 + evalPoly env q = _
        rw [ofIntK_add, right_distrib', add_assoc']

theorem evalPoly_add (env : Nat → K) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly, zero_add']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [addPoly, evalPoly]; rw [evalPoly_insertTerm, ih, add_assoc']

theorem evalPoly_neg (env : Nat → K) (p : Poly) : evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly, neg_zero']
  | cons t p ih =>
    rcases t with ⟨m, c⟩; simp only [negPoly, evalPoly]
    change ofIntK (-c) * evalMonom env m + evalPoly env (negPoly p) = _
    rw [ih, ofIntK_neg, neg_mul', neg_add']

theorem evalPoly_mulTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (mulTermPoly m1 c1 q) = (ofIntK c1 * evalMonom env m1) * evalPoly env q := by
  induction q with
  | nil => simp [mulTermPoly, evalPoly, mul_zero']
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩; unfold mulTermPoly; dsimp only; split
    · rename_i hz
      have h0 : c1 * c2 = 0 := isZeroInt_eq_true hz
      rw [ih]; simp only [evalPoly]; rw [left_distrib']
      have ht : (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2) = 0 := by
        calc (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2)
            = (ofIntK c1 * ofIntK c2) * (evalMonom env m1 * evalMonom env m2) := by
              rw [mul_assoc', ← mul_assoc' (evalMonom env m1), mul_comm' (evalMonom env m1), mul_assoc' (ofIntK c2), ← mul_assoc']
          _ = ofIntK (c1 * c2) * (evalMonom env m1 * evalMonom env m2) := by rw [ofIntK_mul]
          _ = 0 := by rw [h0]; exact zero_mul' _
      rw [ht, zero_add']
    · rw [evalPoly_insertTerm, ih]; simp only [evalPoly]
      change ofIntK (c1 * c2) * evalMonom env (mergeMonom m1 m2) + _ = _
      rw [evalMonom_merge, ofIntK_mul, left_distrib']
      have ht : ofIntK c1 * ofIntK c2 * (evalMonom env m1 * evalMonom env m2) =
                ofIntK c1 * evalMonom env m1 * (ofIntK c2 * evalMonom env m2) := by
        rw [mul_assoc', ← mul_assoc' (ofIntK c2), mul_comm' (ofIntK c2), mul_assoc' (evalMonom env m1), ← mul_assoc']
      rw [ht]

theorem evalPoly_mul (env : Nat → K) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly, zero_mul']
  | cons t1 p ih => rcases t1 with ⟨m1, c1⟩; simp only [mulPoly, evalPoly]; rw [evalPoly_add, evalPoly_mulTerm, ih, right_distrib']

theorem eval_normPoly (env : Nat → K) (e : PExpr) : evalPExpr env e = evalPoly env (normPoly e) := by
  induction e with
  | const c =>
    unfold normPoly; split
    · rename_i hz; rw [isZeroInt_eq_true hz]; rfl
    · simp [evalPExpr, evalPoly, evalMonom, mul_one', add_zero']
  | var i =>
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simp only [normPoly, evalPExpr, evalPoly, evalMonom, h1, one_mul', mul_one', add_zero']
  | add a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, iha, ihb]
  | sub a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_add, evalPoly_neg, iha, ihb, sub_eq_add_neg]
  | neg a iha => simp only [evalPExpr, normPoly]; rw [evalPoly_neg, iha]
  | mul a b iha ihb => simp only [evalPExpr, normPoly]; rw [evalPoly_mul, iha, ihb]

theorem poly_eq_of_norm (env : Nat → K) (lhs rhs : PExpr) (h : normPoly (PExpr.sub lhs rhs) = []) :
    evalPExpr env lhs = evalPExpr env rhs := by
  have hev : evalPExpr env (PExpr.sub lhs rhs) = 0 := by rw [eval_normPoly, h]; rfl
  simp only [evalPExpr] at hev
  apply add_right_cancel' (c := -(evalPExpr env rhs))
  rw [← sub_eq_add_neg, hev, add_neg_cancel']

theorem evalMonom_nonneg (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (m : Monom) : 0 ≤ evalMonom env m := by
  induction m with
  | nil => exact le_of_lt' zero_lt_one'
  | cons i is ih => exact mul_nonneg' (henv i) ih

theorem poly_nonneg_of_norm (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (e : PExpr)
    (hall : (normPoly e).all (fun tc => isNonnegInt tc.2) = true) :
    0 ≤ evalPExpr env e := by
  rw [eval_normPoly]
  generalize normPoly e = p at hall ⊢
  induction p with
  | nil => exact le_refl' 0
  | cons t rest ih =>
    rcases t with ⟨m, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [evalPoly]
    exact add_nonneg' (mul_nonneg' (ofIntK_nonneg (isNonnegInt_eq_true hall.1)) (evalMonom_nonneg env henv m)) (ih hall.2)

infixl:65 " +p " => PExpr.add
infixl:65 " -p " => PExpr.sub
infixl:70 " *p " => PExpr.mul
prefix:100 "-p " => PExpr.neg

/-! ### Classical Order Helpers (`sub_zero'`, `max0K`, `absK`, `ofNatK_pos`) -/

theorem sub_zero' (a : K) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero', add_zero']

theorem lt_of_not_le' {a b : K} (h : ¬ a ≤ b) : b < a := by
  rcases OrderedField.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (h (le_of_lt' hlt))
  · exact False.elim (h (heq ▸ le_refl' a))
  · exact hgt

theorem le_of_not_lt' {a b : K} (h : ¬ a < b) : b ≤ a := by
  rcases OrderedField.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (h hlt)
  · exact heq ▸ le_refl' a
  · exact le_of_lt' hgt

theorem not_le_of_gt' {a b : K} (h : b < a) : ¬ a ≤ b := fun hle =>
  OrderedField.lt_irrefl a (lt_of_le_of_lt' hle h)

theorem ofNatK_pos {n : Nat} (hn : 0 < n) : (0 : K) < ofNatK n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k => exact add_pos_of_nonneg_of_pos' (ofNatK_nonneg k) zero_lt_one'

theorem ofNatK_add (m n : Nat) : (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
  induction n with
  | zero => change ofNatK m = ofNatK m + 0; rw [add_zero']
  | succ k ih =>
    change ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1)
    rw [ih, add_assoc']

noncomputable def max0K (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x 0

noncomputable def absK (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x (-x)

theorem max0K_of_nonneg {x : K} (hx : 0 ≤ x) : max0K x = x := by
  unfold max0K; exact ite_eq_left hx

theorem max0K_of_le_zero {x : K} (hx : x ≤ 0) : max0K x = 0 := by
  unfold max0K
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h]
    rcases (OrderedField.le_iff_lt_or_eq 0 x).mp h with hlt | heq
    · exact False.elim (not_le_of_gt' hlt hx)
    · exact heq.symm
  · exact ite_eq_right h

theorem absK_of_nonneg {x : K} (hx : 0 ≤ x) : absK x = x := by
  unfold absK; exact ite_eq_left hx

theorem absK_of_le_zero {x : K} (hx : x ≤ 0) : absK x = -x := by
  unfold absK
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h]
    rcases (OrderedField.le_iff_lt_or_eq 0 x).mp h with hlt | heq
    · exact False.elim (not_le_of_gt' hlt hx)
    · rw [← heq, neg_zero']
  · exact ite_eq_right h

theorem absK_le_iff {x b : K} : absK x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    by_cases hx : 0 ≤ x
    · rw [absK_of_nonneg hx] at h
      refine ⟨?_, h⟩
      have hb : 0 ≤ b := le_trans' hx h
      have hnb : -b ≤ 0 := by
        have h1 : -b + 0 ≤ -b + b := add_le_add_left' (-b) hb
        rw [add_zero', neg_add_cancel'] at h1; exact h1
      exact le_trans' hnb hx
    · have hlt := lt_of_not_le' hx
      rw [absK_of_le_zero (le_of_lt' hlt)] at h
      refine ⟨?_, le_trans' (le_of_lt' hlt) (le_trans' (le_of_lt' (neg_pos_of_neg' hlt)) h)⟩
      have hstep := add_le_add_left' (-b) (add_le_add_right' x h)
      have hL2 : -b + (-x + x) = -b := by rw [neg_add_cancel', add_zero']
      have hR2 : -b + (b + x) = x := by rw [← add_assoc', neg_add_cancel', zero_add']
      rw [hL2, hR2] at hstep; exact hstep
  · intro ⟨hlo, hhi⟩
    by_cases hx : 0 ≤ x
    · rw [absK_of_nonneg hx]; exact hhi
    · rw [absK_of_le_zero (le_of_lt' (lt_of_not_le' hx))]
      have h1 := add_le_add_right' (-x) (add_le_add_left' b hlo)
      have hL : b + -b + -x = -x := by rw [add_neg_cancel', zero_add']
      have hR : b + x + -x = b := by rw [add_assoc', add_neg_cancel', add_zero']
      rw [hL, hR] at h1; exact h1
/-! ## Section 2: Fraction & Order Auxiliary Lemmas -/

theorem div_one' (a : K) : a / 1 = a := by
  have hinv1 : OrderedField.inv (1 : K) = 1 := by
    have h : (1 : K) * OrderedField.inv 1 = 1 :=
      OrderedField.mul_inv_cancel (1 : K) (ne_of_gt' zero_lt_one')
    rw [one_mul'] at h; exact h
  change a * OrderedField.inv 1 = a
  rw [hinv1, mul_one']

theorem div_lt_iff_of_pos' {a b c : K} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  have h := div_lt_div_iff' (a := a) (b := b) (c := c) (d := 1) hb zero_lt_one'
  rw [div_one', mul_one'] at h; exact h

theorem lt_div_iff_of_pos' {a b c : K} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  have h := div_lt_div_iff' (a := a) (b := 1) (c := b) (d := c) zero_lt_one' hc
  rw [div_one', mul_one'] at h; exact h

theorem le_div_iff_of_pos' {a b c : K} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have h := div_le_div_iff' (a := a) (b := 1) (c := b) (d := c) zero_lt_one' hc
  rw [div_one', mul_one'] at h; exact h

theorem div_eq_div_iff' {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x * (b * d)) h
    have hL : (a / b) * (b * d) = a * d := by rw [← mul_assoc', div_mul_cancel' a hb]
    have hR : (c / d) * (b * d) = c * b := by rw [mul_comm' b d, ← mul_assoc', div_mul_cancel' c hd]
    rw [hL, hR] at h1; exact h1
  · intro h
    have hbd : b * d ≠ 0 := fun h0 => by
      have h2 : d = 0 := by
        have h3 := congrArg (fun x => OrderedField.inv b * x) h0
        rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h3; exact h3
      exact hd h2
    apply mul_left_cancel' (a := b * d) hbd
    have hL : (b * d) * (a / b) = a * d := by rw [mul_comm' (b * d) (a / b), ← mul_assoc', div_mul_cancel' a hb]
    have hR : (b * d) * (c / d) = c * b := by rw [mul_comm' (b * d) (c / d), mul_comm' b d, ← mul_assoc', div_mul_cancel' c hd]
    rw [hL, hR]; exact h

theorem div_eq_iff_of_ne_zero' {a b c : K} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  have h := div_eq_div_iff' (a := a) (b := b) (c := c) (d := 1) hb (ne_of_gt' zero_lt_one')
  rw [div_one', mul_one'] at h; exact h

theorem div_sub_div' {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := fun h0 => by
    have h3 := congrArg (fun x => OrderedField.inv b * x) h0
    rw [← mul_assoc', inv_mul_cancel' hb, one_mul', mul_zero'] at h3
    exact hd h3
  apply mul_left_cancel' (a := b * d) hbd
  rw [mul_sub', mul_div_cancel' (a * d - c * b) hbd]
  have hL : (b * d) * (a / b) = a * d := by rw [mul_comm' (b * d) (a / b), ← mul_assoc', div_mul_cancel' a hb]
  have hR : (b * d) * (c / d) = c * b := by rw [mul_comm' (b * d) (c / d), mul_comm' b d, ← mul_assoc', div_mul_cancel' c hd]
  rw [hL, hR]

theorem mul_eq_zero_iff' {a b : K} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 := congrArg (fun x => OrderedField.inv a * x) h
      rw [← mul_assoc', inv_mul_cancel' ha, one_mul', mul_zero'] at h1; exact h1
  · intro h
    rcases h with rfl | rfl
    · exact zero_mul' b
    · exact mul_zero' a

theorem lt_of_sq_lt_sq' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  by_cases hle : b ≤ a
  · have h1 := mul_le_mul_of_nonneg_left' hb hle
    have h2 := mul_le_mul_of_nonneg_right' ha hle
    exact False.elim (not_le_of_gt' h (le_trans' h1 h2))
  · exact lt_of_not_le' hle

theorem ofIntK_two : (ofIntK 2 : K) = 1 + 1 := by
  change (0 : K) + 1 + 1 = 1 + 1; rw [zero_add']

theorem ofIntK_four : (ofIntK 4 : K) = (1 + 1) + (1 + 1) := by
  change (0 : K) + 1 + 1 + 1 + 1 = (1 + 1) + (1 + 1)
  rw [zero_add', add_assoc']

/-! ## Section 3: Custom Epidemiologic & Causal-Inference Definitions -/

/-- Exact confounding risk-ratio bias factor for a binary unmeasured confounder `U`
    with prevalences `p1 = P(U=1|E=1)`, `p0 = P(U=1|E=0)` and confounder–outcome risk ratio `r`. -/
def confoundingBias (p0 p1 r : K) : K :=
  (1 + (r - 1) * p1) / (1 + (r - 1) * p0)

/-- Ding & VanderWeele (2016) universal bounding factor `B(RR_EU, RR_UD) = xy / (x + y - 1)`. -/
def dingVanderWeeleBound (rrEU rrUD : K) : K :=
  (rrEU * rrUD) / (rrEU + rrUD - 1)

/-- Characteristic quadratic polynomial of the VanderWeele–Ding (2017) E-value: `E^2 - 2·RR·E + RR`. -/
def eValuePoly (rr E : K) : K :=
  E * E - (1 + 1) * rr * E + rr

/-- Exact algebraic E-value predicate over an arbitrary ordered field (requiring no square-root axiom). -/
def isEValue (rr E : K) : Prop :=
  1 < E ∧ eValuePoly rr E = 0

/-- Two-stratum pooled incidence/risk. -/
def pooledRate (n1 n2 r1 r2 : K) : K :=
  (n1 * r1 + n2 * r2) / (n1 + n2)

/-- Observed exposure prevalence under non-differential misclassification (`Se`, `Sp`). -/
def observedPrevalence (pi se sp : K) : K :=
  pi * se + (1 - pi) * (1 - sp)

/-- Youden's J statistic `Se + Sp - 1`. -/
def youdenIndex (se sp : K) : K :=
  se + sp - 1

/-- Exact Bross–Copeland risk-difference attenuation factor under non-differential misclassification. -/
def misclassificationAttenuationFactor (pi se sp : K) : K :=
  (pi * (1 - pi) * youdenIndex se sp) /
    (observedPrevalence pi se sp * (1 - observedPrevalence pi se sp))

/-- Observed outcome risk among apparently exposed (`E* = 1`) via Bayes' rule. -/
def obsExposedRisk (pi se sp r1 r0 : K) : K :=
  (pi * se * r1 + (1 - pi) * (1 - sp) * r0) / observedPrevalence pi se sp

/-- Observed outcome risk among apparently unexposed (`E* = 0`) via Bayes' rule. -/
def obsUnexposedRisk (pi se sp r1 r0 : K) : K :=
  (pi * (1 - se) * r1 + (1 - pi) * sp * r0) / (1 - observedPrevalence pi se sp)

/-- Manski (1990) sharp nonparametric worst-case lower bound on ATE under missing outcomes (`Y ∈ [0, 1]`). -/
def manskiLower (p1 mu1 p0 mu0 : K) : K :=
  p1 * mu1 - (p0 * mu0 + (1 - p0))

/-- Manski (1990) sharp nonparametric worst-case upper bound on ATE under missing outcomes (`Y ∈ [0, 1]`). -/
def manskiUpper (p1 mu1 p0 mu0 : K) : K :=
  (p1 * mu1 + (1 - p1)) - p0 * mu0

/-- True ATE expressed in terms of observed means (`mu1`, `mu0`) and unobserved missing-stratum means (`m1`, `m0`). -/
def trueATEUnderMissingness (p1 mu1 m1 p0 mu0 m0 : K) : K :=
  (p1 * mu1 + (1 - p1) * m1) - (p0 * mu0 + (1 - p0) * m0)

/-- Horvitz–Thompson inverse-propensity-weighting (IPW) variance inflation factor `1/e + 1/(1-e)`. -/
def ipwVarianceFactor (e : K) : K :=
  1 / e + 1 / (1 - e)

/-! ## Section 4: Part A — Cornfield (1959) & Ding–VanderWeele (2016, 2017) E-Value Theorems -/

/-- Exact denominator-cleared algebraic gap between the Ding–VanderWeele bound and the true bias ratio. -/
theorem ding_vanderweele_gap_identity (p0 rrEU r : K) :
    rrEU * r * (1 + (r - 1) * p0) - (rrEU + r - 1) * (1 + (r - 1) * (rrEU * p0)) =
      (rrEU - 1) * (r - 1) * (1 - rrEU * p0) := by
  have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
  let ev : Nat → K := fun | 0 => p0 | 1 => rrEU | 2 => r | _ => 0
  have h := poly_eq_of_norm ev
    (PExpr.var 1 *p PExpr.var 2 *p (PExpr.const 1 +p (PExpr.var 2 -p PExpr.const 1) *p PExpr.var 0) -p
     (PExpr.var 1 +p PExpr.var 2 -p PExpr.const 1) *p
       (PExpr.const 1 +p (PExpr.var 2 -p PExpr.const 1) *p (PExpr.var 1 *p PExpr.var 0)))
    ((PExpr.var 1 -p PExpr.const 1) *p (PExpr.var 2 -p PExpr.const 1) *p
       (PExpr.const 1 -p PExpr.var 1 *p PExpr.var 0)) rfl
  simpa [evalPExpr, ev, h1'] using h

/-- Ding & VanderWeele (2016) Sharp Upper Bound: for `0 < p0 ≤ p1 ≤ 1` and `1 ≤ r`,
    `confoundingBias p0 p1 r ≤ dingVanderWeeleBound (p1 / p0) r`. -/
theorem ding_vanderweele_sharp_upper_bound (p0 p1 r : K)
    (hp0 : 0 < p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1) (hr : 1 ≤ r) :
    confoundingBias p0 p1 r ≤ dingVanderWeeleBound (p1 / p0) r := by
  unfold confoundingBias dingVanderWeeleBound
  have hp0ne : p0 ≠ 0 := ne_of_gt' hp0
  have hrrEU : 1 ≤ p1 / p0 := by
    have h1 : (1 : K) = p0 / p0 := by
      symm; apply mul_left_cancel' (a := p0) hp0ne; rw [mul_one', mul_div_cancel' p0 hp0ne]
    rw [h1]; exact (div_le_div_iff' hp0 hp0).mpr (mul_le_mul_of_nonneg_right' (le_of_lt' hp0) hp01)
  have hd1 : 0 < 1 + (r - 1) * p0 :=
    add_pos_of_pos_of_nonneg' zero_lt_one' (mul_nonneg' (sub_nonneg_of_le' hr) (le_of_lt' hp0))
  have hd2 : 0 < p1 / p0 + r - 1 := by
    have hsum : 1 ≤ p1 / p0 + (r - 1) := by
      have := add_le_add' hrrEU (sub_nonneg_of_le' hr); rw [add_zero'] at this; exact this
    have heq : p1 / p0 + r - 1 = p1 / p0 + (r - 1) := by
      let ev : Nat → K := fun | 0 => p1 / p0 | 1 => r | _ => 0
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      have h := poly_eq_of_norm ev
        (PExpr.var 0 +p PExpr.var 1 -p PExpr.const 1)
        (PExpr.var 0 +p (PExpr.var 1 -p PExpr.const 1)) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [heq]; exact lt_of_lt_of_le' zero_lt_one' hsum
  rw [div_le_div_iff' hd1 hd2]
  have hp1_eq : (p1 / p0) * p0 = p1 := div_mul_cancel' p1 hp0ne
  have hgap := ding_vanderweele_gap_identity p0 (p1 / p0) r
  rw [hp1_eq] at hgap
  apply le_of_sub_nonneg'
  have hcomm : (p1 / p0) * r * (1 + (r - 1) * p0) - (1 + (r - 1) * p1) * (p1 / p0 + r - 1) =
               (p1 / p0) * r * (1 + (r - 1) * p0) - (p1 / p0 + r - 1) * (1 + (r - 1) * p1) := by
    rw [mul_comm' (1 + (r - 1) * p1) (p1 / p0 + r - 1)]
  rw [hcomm, hgap]
  exact mul_nonneg' (mul_nonneg' (sub_nonneg_of_le' hrrEU) (sub_nonneg_of_le' hr)) (sub_nonneg_of_le' hp1)

/-- Sharpness characterization: under strict `0 < p0 < p1 ≤ 1` and `1 < r`,
    the Ding–VanderWeele bound is attained if and only if `p1 = 1`. -/
theorem ding_vanderweele_equality_iff (p0 p1 r : K)
    (hp0 : 0 < p0) (hp01 : p0 < p1) (_hp1 : p1 ≤ 1) (hr : 1 < r) :
    confoundingBias p0 p1 r = dingVanderWeeleBound (p1 / p0) r ↔ p1 = 1 := by
  unfold confoundingBias dingVanderWeeleBound
  have hp0ne : p0 ≠ 0 := ne_of_gt' hp0
  have hrrEU : 1 < p1 / p0 := by
    have h1 : (1 : K) = p0 / p0 := by
      symm; apply mul_left_cancel' (a := p0) hp0ne; rw [mul_one', mul_div_cancel' p0 hp0ne]
    rw [h1]; exact (div_lt_div_iff' hp0 hp0).mpr (mul_lt_mul_of_pos_right' hp0 hp01)
  have hd1 : 0 < 1 + (r - 1) * p0 :=
    add_pos_of_pos_of_nonneg' zero_lt_one' (mul_nonneg' (le_of_lt' (sub_pos_of_lt' hr)) (le_of_lt' hp0))
  have hd2 : 0 < p1 / p0 + r - 1 := by
    have hsum : 1 < p1 / p0 + (r - 1) := by
      have := add_lt_add' hrrEU (sub_pos_of_lt' hr); rw [add_zero'] at this; exact this
    have heq : p1 / p0 + r - 1 = p1 / p0 + (r - 1) := by
      let ev : Nat → K := fun | 0 => p1 / p0 | 1 => r | _ => 0
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      have h := poly_eq_of_norm ev
        (PExpr.var 0 +p PExpr.var 1 -p PExpr.const 1)
        (PExpr.var 0 +p (PExpr.var 1 -p PExpr.const 1)) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [heq]; exact OrderedField.lt_trans 0 1 _ zero_lt_one' hsum
  rw [div_eq_div_iff' (ne_of_gt' hd1) (ne_of_gt' hd2)]
  have hp1_eq : (p1 / p0) * p0 = p1 := div_mul_cancel' p1 hp0ne
  have hgap := ding_vanderweele_gap_identity p0 (p1 / p0) r
  rw [hp1_eq] at hgap
  have hsub_iff : (1 + (r - 1) * p1) * (p1 / p0 + r - 1) = (p1 / p0) * r * (1 + (r - 1) * p0) ↔
      (p1 / p0) * r * (1 + (r - 1) * p0) - (p1 / p0 + r - 1) * (1 + (r - 1) * p1) = 0 := by
    constructor
    · intro h; rw [mul_comm' (p1 / p0 + r - 1), h, sub_self']
    · intro h
      have h2 : (p1 / p0) * r * (1 + (r - 1) * p0) = (p1 / p0 + r - 1) * (1 + (r - 1) * p1) := by
        have h3 := congrArg (fun x => x + (p1 / p0 + r - 1) * (1 + (r - 1) * p1)) h
        rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h3
        exact h3
      rw [mul_comm' (1 + (r - 1) * p1), ← h2]
  rw [hsub_iff, hgap]
  have hpos : 0 < (p1 / p0 - 1) * (r - 1) := mul_pos' (sub_pos_of_lt' hrrEU) (sub_pos_of_lt' hr)
  constructor
  · intro h
    rcases mul_eq_zero_iff'.mp h with h0 | h1p
    · exact False.elim (ne_of_gt' hpos h0)
    · have h2 := congrArg (fun x => x + p1) h1p
      rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h2
      exact h2.symm
  · intro hp1eq
    rw [hp1eq, sub_self', mul_zero']

/-- Symmetry of the Ding–VanderWeele bounding factor. -/
theorem ding_vanderweele_symmetry (x y : K) :
    dingVanderWeeleBound x y = dingVanderWeeleBound y x := by
  unfold dingVanderWeeleBound
  rw [mul_comm' x y, add_comm' x y]

/-- Exact partial difference of the Ding–VanderWeele bounding factor in its first argument. -/
theorem ding_vanderweele_diff_left (x1 x2 y : K)
    (hd1 : x1 + y - 1 ≠ 0) (hd2 : x2 + y - 1 ≠ 0) :
    dingVanderWeeleBound x2 y - dingVanderWeeleBound x1 y =
      (y * (y - 1) * (x2 - x1)) / ((x2 + y - 1) * (x1 + y - 1)) := by
  unfold dingVanderWeeleBound
  rw [div_sub_div' hd2 hd1]
  have hnum : x2 * y * (x1 + y - 1) - x1 * y * (x2 + y - 1) = y * (y - 1) * (x2 - x1) := by
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    let ev : Nat → K := fun | 0 => x1 | 1 => x2 | 2 => y | _ => 0
    have h := poly_eq_of_norm ev
      (PExpr.var 1 *p PExpr.var 2 *p (PExpr.var 0 +p PExpr.var 2 -p PExpr.const 1) -p
       PExpr.var 0 *p PExpr.var 2 *p (PExpr.var 1 +p PExpr.var 2 -p PExpr.const 1))
      (PExpr.var 2 *p (PExpr.var 2 -p PExpr.const 1) *p (PExpr.var 1 -p PExpr.var 0)) rfl
    simpa [evalPExpr, ev, h1'] using h
  rw [hnum]

/-- Strict monotonicity of `dingVanderWeeleBound` in its first argument on `[1, ∞) × (1, ∞)`. -/
theorem ding_vanderweele_strict_mono_left (x1 x2 y : K)
    (hx1 : 1 ≤ x1) (hx12 : x1 < x2) (hy : 1 < y) :
    dingVanderWeeleBound x1 y < dingVanderWeeleBound x2 y := by
  have hd1 : 0 < x1 + y - 1 := by
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    have heq : x1 + y - 1 = (x1 - 1) + y := by
      let ev : Nat → K := fun | 0 => x1 | 1 => y | _ => 0
      have h := poly_eq_of_norm ev
        (PExpr.var 0 +p PExpr.var 1 -p PExpr.const 1)
        ((PExpr.var 0 -p PExpr.const 1) +p PExpr.var 1) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [heq]; exact add_pos_of_nonneg_of_pos' (sub_nonneg_of_le' hx1) (OrderedField.lt_trans 0 1 y zero_lt_one' hy)
  have hd2 : 0 < x2 + y - 1 := by
    have hx2 : 1 ≤ x2 := le_of_lt' (lt_of_le_of_lt' hx1 hx12)
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    have heq : x2 + y - 1 = (x2 - 1) + y := by
      let ev : Nat → K := fun | 0 => x2 | 1 => y | _ => 0
      have h := poly_eq_of_norm ev
        (PExpr.var 0 +p PExpr.var 1 -p PExpr.const 1)
        ((PExpr.var 0 -p PExpr.const 1) +p PExpr.var 1) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [heq]; exact add_pos_of_nonneg_of_pos' (sub_nonneg_of_le' hx2) (OrderedField.lt_trans 0 1 y zero_lt_one' hy)
  apply lt_of_sub_pos'
  rw [ding_vanderweele_diff_left x1 x2 y (ne_of_gt' hd1) (ne_of_gt' hd2)]
  exact div_pos'
    (mul_pos' (mul_pos' (OrderedField.lt_trans 0 1 y zero_lt_one' hy) (sub_pos_of_lt' hy)) (sub_pos_of_lt' hx12))
    (mul_pos' hd2 hd1)

/-- Strict monotonicity of `dingVanderWeeleBound` in its second argument on `(1, ∞) × [1, ∞)`. -/
theorem ding_vanderweele_strict_mono_right (x y1 y2 : K)
    (hx : 1 < x) (hy1 : 1 ≤ y1) (hy12 : y1 < y2) :
    dingVanderWeeleBound x y1 < dingVanderWeeleBound x y2 := by
  rw [ding_vanderweele_symmetry x y1, ding_vanderweele_symmetry x y2]
  exact ding_vanderweele_strict_mono_left y1 y2 x hy1 hy12 hx

/-- Cornfield (1959) Strict Upper Bound: `B(x, y) < min(x, y)` for all `x > 1, y > 1`. -/
theorem cornfield_strict_upper_bound (x y : K) (hx : 1 < x) (hy : 1 < y) :
    dingVanderWeeleBound x y < x ∧ dingVanderWeeleBound x y < y := by
  have hd : 0 < x + y - 1 := by
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    have heq : x + y - 1 = (x - 1) + y := by
      let ev : Nat → K := fun | 0 => x | 1 => y | _ => 0
      have h := poly_eq_of_norm ev
        (PExpr.var 0 +p PExpr.var 1 -p PExpr.const 1)
        ((PExpr.var 0 -p PExpr.const 1) +p PExpr.var 1) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [heq]; exact add_pos' (sub_pos_of_lt' hx) (OrderedField.lt_trans 0 1 y zero_lt_one' hy)
  have hxpos : 0 < x := OrderedField.lt_trans 0 1 x zero_lt_one' hx
  have hypos : 0 < y := OrderedField.lt_trans 0 1 y zero_lt_one' hy
  constructor
  · unfold dingVanderWeeleBound
    rw [div_lt_iff_of_pos' hd]
    apply lt_of_sub_pos'
    have hgap : x * (x + y - 1) - x * y = x * (x - 1) := by
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      let ev : Nat → K := fun | 0 => x | 1 => y | _ => 0
      have h := poly_eq_of_norm ev
        (PExpr.var 0 *p (PExpr.var 0 +p PExpr.var 1 -p PExpr.const 1) -p PExpr.var 0 *p PExpr.var 1)
        (PExpr.var 0 *p (PExpr.var 0 -p PExpr.const 1)) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [hgap]; exact mul_pos' hxpos (sub_pos_of_lt' hx)
  · unfold dingVanderWeeleBound
    rw [div_lt_iff_of_pos' hd]
    apply lt_of_sub_pos'
    have hgap : y * (x + y - 1) - x * y = y * (y - 1) := by
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      let ev : Nat → K := fun | 0 => x | 1 => y | _ => 0
      have h := poly_eq_of_norm ev
        (PExpr.var 1 *p (PExpr.var 0 +p PExpr.var 1 -p PExpr.const 1) -p PExpr.var 0 *p PExpr.var 1)
        (PExpr.var 1 *p (PExpr.var 1 -p PExpr.const 1)) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [hgap]; exact mul_pos' hypos (sub_pos_of_lt' hy)

/-- Cornfield (1959) Necessary Conditions: if an unmeasured confounder pair `(x, y)` explains away
    observed risk ratio `rr_obs`, then strictly `rr_obs < x` and `rr_obs < y`. -/
theorem cornfield_necessary_conditions (rr_obs x y : K)
    (hx : 1 < x) (hy : 1 < y) (h : rr_obs ≤ dingVanderWeeleBound x y) :
    rr_obs < x ∧ rr_obs < y := by
  have ⟨h1, h2⟩ := cornfield_strict_upper_bound x y hx hy
  exact ⟨lt_of_le_of_lt' h h1, lt_of_le_of_lt' h h2⟩

/-- Equivalence between `B(E, E) = RR` and the E-value quadratic equation `E^2 - 2·RR·E + RR = 0`. -/
theorem evalue_quad_iff_bounding_eq (rr E : K) (hE : 1 < E) :
    dingVanderWeeleBound E E = rr ↔ eValuePoly rr E = 0 := by
  unfold dingVanderWeeleBound eValuePoly
  have hd : 0 < E + E - 1 := by
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    have heq : E + E - 1 = (E - 1) + E := by
      let ev : Nat → K := fun | 0 => E | _ => 0
      have h := poly_eq_of_norm ev
        (PExpr.var 0 +p PExpr.var 0 -p PExpr.const 1)
        ((PExpr.var 0 -p PExpr.const 1) +p PExpr.var 0) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [heq]; exact add_pos' (sub_pos_of_lt' hE) (OrderedField.lt_trans 0 1 E zero_lt_one' hE)
  rw [div_eq_iff_of_ne_zero' (ne_of_gt' hd)]
  have hdiff : E * E - rr * (E + E - 1) = E * E - (1 + 1) * rr * E + rr := by
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    let ev : Nat → K := fun | 0 => rr | 1 => E | _ => 0
    have h := poly_eq_of_norm ev
      (PExpr.var 1 *p PExpr.var 1 -p PExpr.var 0 *p (PExpr.var 1 +p PExpr.var 1 -p PExpr.const 1))
      (PExpr.var 1 *p PExpr.var 1 -p (PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 *p PExpr.var 1 +p PExpr.var 0) rfl
    simpa [evalPExpr, ev, h1'] using h
  constructor
  · intro heq; rw [← hdiff, heq, sub_self']
  · intro h0
    rw [← hdiff] at h0
    have h2 := congrArg (fun x => x + rr * (E + E - 1)) h0
    rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h2
    exact h2

/-- Completing-the-square identity `E^2 - 2·RR·E + RR = (E - RR)^2 - RR(RR - 1)`. -/
theorem evalue_completed_square (rr E : K) :
    eValuePoly rr E = (E - rr) * (E - rr) - rr * (rr - 1) := by
  unfold eValuePoly
  have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
  let ev : Nat → K := fun | 0 => rr | 1 => E | _ => 0
  have h := poly_eq_of_norm ev
    (PExpr.var 1 *p PExpr.var 1 -p (PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 *p PExpr.var 1 +p PExpr.var 0)
    ((PExpr.var 1 -p PExpr.var 0) *p (PExpr.var 1 -p PExpr.var 0) -p PExpr.var 0 *p (PExpr.var 0 -p PExpr.const 1)) rfl
  simpa [evalPExpr, ev, h1'] using h

/-- Uniqueness of the E-value in any ordered field: at most one `E > 1` satisfies `eValuePoly rr E = 0` for `rr > 1`. -/
theorem evalue_unique (rr E1 E2 : K) (hrr : 1 < rr) (h1 : isEValue rr E1) (h2 : isEValue rr E2) :
    E1 = E2 := by
  by_cases heq : E1 = E2
  · exact heq
  · have hdiff : (E1 - E2) * (E1 + E2 - (1 + 1) * rr) = eValuePoly rr E1 - eValuePoly rr E2 := by
      unfold eValuePoly
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      let ev : Nat → K := fun | 0 => rr | 1 => E1 | 2 => E2 | _ => 0
      have h := poly_eq_of_norm ev
        ((PExpr.var 1 -p PExpr.var 2) *p (PExpr.var 1 +p PExpr.var 2 -p (PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0))
        ((PExpr.var 1 *p PExpr.var 1 -p (PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 *p PExpr.var 1 +p PExpr.var 0) -p
         (PExpr.var 2 *p PExpr.var 2 -p (PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 *p PExpr.var 2 +p PExpr.var 0)) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [h1.2, h2.2, sub_self'] at hdiff
    have hne : E1 - E2 ≠ 0 := fun h0 => by
      have h3 := congrArg (fun x => x + E2) h0
      rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h3
      exact heq h3
    rcases mul_eq_zero_iff'.mp hdiff with h0 | hsum0
    · exact False.elim (hne h0)
    · have hsum : E1 + E2 = (1 + 1) * rr := by
        have h3 := congrArg (fun x => x + (1 + 1) * rr) hsum0
        rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h3
        exact h3
      -- From E1^2 - 2*rr*E1 + rr = 0 and E1 + E2 = 2*rr, we get E1 * E2 = rr
      have hprod : E1 * E2 = rr := by
        have hq := h1.2
        unfold eValuePoly at hq
        have hsub : E1 * E1 - (E1 + E2) * E1 + rr = rr - E1 * E2 := by
          let ev : Nat → K := fun | 0 => rr | 1 => E1 | 2 => E2 | _ => 0
          exact poly_eq_of_norm ev
            (PExpr.var 1 *p PExpr.var 1 -p (PExpr.var 1 +p PExpr.var 2) *p PExpr.var 1 +p PExpr.var 0)
            (PExpr.var 0 -p PExpr.var 1 *p PExpr.var 2) rfl
        rw [← hsum] at hq
        rw [hsub] at hq
        have h3 := congrArg (fun x => x + E1 * E2) hq
        rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h3
        exact h3.symm
      -- Contradiction: (E1 - 1)(E2 - 1) > 0, yet (E1 - 1)(E2 - 1) = E1*E2 - (E1 + E2) + 1 = 1 - rr < 0
      have hpos : 0 < (E1 - 1) * (E2 - 1) := mul_pos' (sub_pos_of_lt' h1.1) (sub_pos_of_lt' h2.1)
      have hexp : (E1 - 1) * (E2 - 1) = E1 * E2 - (E1 + E2) + 1 := by
        have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
        let ev : Nat → K := fun | 0 => E1 | 1 => E2 | _ => 0
        have h := poly_eq_of_norm ev
          ((PExpr.var 0 -p PExpr.const 1) *p (PExpr.var 1 -p PExpr.const 1))
          (PExpr.var 0 *p PExpr.var 1 -p (PExpr.var 0 +p PExpr.var 1) +p PExpr.const 1) rfl
        simpa [evalPExpr, ev, h1'] using h
      rw [hexp, hprod, hsum] at hpos
      have hneg : rr - (1 + 1) * rr + 1 = -(rr - 1) := by
        have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
        let ev : Nat → K := fun | 0 => rr | _ => 0
        have h := poly_eq_of_norm ev
          (PExpr.var 0 -p (PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 +p PExpr.const 1)
          (PExpr.neg (PExpr.var 0 -p PExpr.const 1)) rfl
        simpa [evalPExpr, ev, h1'] using h
      rw [hneg] at hpos
      exact False.elim (lt_asymm' (neg_neg_of_pos' (sub_pos_of_lt' hrr)) hpos)

/-- Sharp universal linear sandwich for the E-value: `2·RR - 1 < E < 2·RR` for all `RR > 1`. -/
theorem evalue_linear_sandwich (rr E : K) (hrr : 1 < rr) (hE : isEValue rr E) :
    (1 + 1) * rr - 1 < E ∧ E < (1 + 1) * rr := by
  have hrrpos : 0 < rr := OrderedField.lt_trans 0 1 rr zero_lt_one' hrr
  have hEq : E * E - (1 + 1) * rr * E + rr = 0 := hE.2
  have hUpper : E < (1 + 1) * rr := by
    have hmul : E * ((1 + 1) * rr - E) = rr := by
      have hid : E * ((1 + 1) * rr - E) = -(E * E - (1 + 1) * rr * E + rr) + rr := by
        let ev : Nat → K := fun | 0 => rr | 1 => E | _ => 0
        have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
        have h := poly_eq_of_norm ev
          (PExpr.var 1 *p ((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 -p PExpr.var 1))
          (PExpr.neg (PExpr.var 1 *p PExpr.var 1 -p (PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 *p PExpr.var 1 +p PExpr.var 0) +p PExpr.var 0) rfl
        simpa [evalPExpr, ev, h1'] using h
      rw [hid, hEq, neg_zero', zero_add']
    have hEpos : 0 < E := OrderedField.lt_trans 0 1 E zero_lt_one' hE.1
    apply lt_of_sub_pos'
    by_cases hle : (1 + 1) * rr - E ≤ 0
    · have h0 := mul_le_mul_of_nonneg_left' (le_of_lt' hEpos) hle
      rw [mul_zero', hmul] at h0
      exact False.elim (not_le_of_gt' hrrpos h0)
    · exact lt_of_not_le' hle
  have hLower : (1 + 1) * rr - 1 < E := by
    -- E - ((2*rr - 1)) > 0 follows from (E - 1)(E - (2*rr - 1)) = (E^2 - 2*rr*E + rr) + (rr - 1) = rr - 1 > 0
    have hfac : (E - 1) * (E - ((1 + 1) * rr - 1)) = (E * E - (1 + 1) * rr * E + rr) + (rr - 1) := by
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      let ev : Nat → K := fun | 0 => rr | 1 => E | _ => 0
      have h := poly_eq_of_norm ev
        ((PExpr.var 1 -p PExpr.const 1) *p (PExpr.var 1 -p ((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 -p PExpr.const 1)))
        ((PExpr.var 1 *p PExpr.var 1 -p (PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 *p PExpr.var 1 +p PExpr.var 0) +p
         (PExpr.var 0 -p PExpr.const 1)) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [hEq, zero_add'] at hfac
    have hE1 : 0 < E - 1 := sub_pos_of_lt' hE.1
    have hrr1 : 0 < rr - 1 := sub_pos_of_lt' hrr
    apply lt_of_sub_pos'
    by_cases hle : E - ((1 + 1) * rr - 1) ≤ 0
    · have h0 := mul_le_mul_of_nonneg_left' (le_of_lt' hE1) hle
      rw [mul_zero', hfac] at h0
      exact False.elim (not_le_of_gt' hrr1 h0)
    · exact lt_of_not_le' hle
  exact ⟨hLower, hUpper⟩

/-- VanderWeele & Ding (2017) E-Value Min-Max Optimality Theorem:
    if `E` is the E-value for `RR > 1`, then NO pair `(x, y)` with `1 ≤ x < E` and `1 ≤ y < E`
    can attain `B(x, y) ≥ RR`; equivalently, `B(x, y) ≥ RR → max(x, y) ≥ E`. -/
theorem evalue_minmax_optimality (rr E x y : K)
    (_hrr : 1 < rr) (hE : isEValue rr E) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hB : rr ≤ dingVanderWeeleBound x y) :
    E ≤ x ∨ E ≤ y := by
  by_cases hxE : E ≤ x
  · exact Or.inl hxE
  · by_cases hyE : E ≤ y
    · exact Or.inr hyE
    · have hxl : x < E := lt_of_not_le' hxE
      have hyl : y < E := lt_of_not_le' hyE
      have hEE : dingVanderWeeleBound E E = rr := (evalue_quad_iff_bounding_eq rr E hE.1).mpr hE.2
      have hstep1 : dingVanderWeeleBound x y ≤ dingVanderWeeleBound x E := by
        rcases (OrderedField.le_iff_lt_or_eq 1 x).mp hx with hxgt | hxeq
        · exact le_of_lt' (ding_vanderweele_strict_mono_right x y E hxgt hy hyl)
        · rw [← hxeq]
          unfold dingVanderWeeleBound
          have hyne : 1 + y - 1 ≠ 0 := by
            have heq : (1 : K) + y - 1 = y := by
              rw [add_comm' 1 y, sub_eq_add_neg, add_assoc', add_neg_cancel', add_zero']
            rw [heq]; exact ne_of_gt' (lt_of_lt_of_le' zero_lt_one' hy)
          have hEne : 1 + E - 1 ≠ 0 := by
            have heq : (1 : K) + E - 1 = E := by
              rw [add_comm' 1 E, sub_eq_add_neg, add_assoc', add_neg_cancel', add_zero']
            rw [heq]; exact ne_of_gt' (OrderedField.lt_trans 0 1 E zero_lt_one' hE.1)
          have hL : (1 * y) / (1 + y - 1) = 1 := by
            have heq : (1 : K) + y - 1 = y := by
              rw [add_comm' 1 y, sub_eq_add_neg, add_assoc', add_neg_cancel', add_zero']
            rw [one_mul', heq]
            apply mul_left_cancel' (a := y) (ne_of_gt' (lt_of_lt_of_le' zero_lt_one' hy))
            rw [mul_div_cancel' y (ne_of_gt' (lt_of_lt_of_le' zero_lt_one' hy)), mul_one']
          have hR : (1 * E) / (1 + E - 1) = 1 := by
            have heq : (1 : K) + E - 1 = E := by
              rw [add_comm' 1 E, sub_eq_add_neg, add_assoc', add_neg_cancel', add_zero']
            rw [one_mul', heq]
            apply mul_left_cancel' (a := E) (ne_of_gt' (OrderedField.lt_trans 0 1 E zero_lt_one' hE.1))
            rw [mul_div_cancel' E (ne_of_gt' (OrderedField.lt_trans 0 1 E zero_lt_one' hE.1)), mul_one']
          rw [hL, hR]; exact le_refl' 1
      have hstep2 : dingVanderWeeleBound x E < dingVanderWeeleBound E E :=
        ding_vanderweele_strict_mono_left x E E hx hxl hE.1
      have hlt : dingVanderWeeleBound x y < rr := by
        rw [← hEE]; exact lt_of_le_of_lt' hstep1 hstep2
      exact False.elim (not_le_of_gt' hlt hB)

/-! ## Section 5: Part B — Simpson's Paradox (1951) Exact Algebraic Characterization -/

/-- Strict internality of a two-stratum pooled rate: `r1 < pooledRate n1 n2 r1 r2 < r2`. -/
theorem pooled_rate_strict_internality (n1 n2 r1 r2 : K)
    (hn1 : 0 < n1) (hn2 : 0 < n2) (hr : r1 < r2) :
    r1 < pooledRate n1 n2 r1 r2 ∧ pooledRate n1 n2 r1 r2 < r2 := by
  unfold pooledRate
  have hn : 0 < n1 + n2 := add_pos' hn1 hn2
  constructor
  · rw [lt_div_iff_of_pos' hn]
    apply lt_of_sub_pos'
    have hid : (n1 * r1 + n2 * r2) - r1 * (n1 + n2) = n2 * (r2 - r1) := by
      let ev : Nat → K := fun | 0 => n1 | 1 => n2 | 2 => r1 | 3 => r2 | _ => 0
      exact poly_eq_of_norm ev
        ((PExpr.var 0 *p PExpr.var 2 +p PExpr.var 1 *p PExpr.var 3) -p PExpr.var 2 *p (PExpr.var 0 +p PExpr.var 1))
        (PExpr.var 1 *p (PExpr.var 3 -p PExpr.var 2)) rfl
    rw [hid]; exact mul_pos' hn2 (sub_pos_of_lt' hr)
  · rw [div_lt_iff_of_pos' hn]
    apply lt_of_sub_pos'
    have hid : r2 * (n1 + n2) - (n1 * r1 + n2 * r2) = n1 * (r2 - r1) := by
      let ev : Nat → K := fun | 0 => n1 | 1 => n2 | 2 => r1 | 3 => r2 | _ => 0
      exact poly_eq_of_norm ev
        (PExpr.var 3 *p (PExpr.var 0 +p PExpr.var 1) -p (PExpr.var 0 *p PExpr.var 2 +p PExpr.var 1 *p PExpr.var 3))
        (PExpr.var 0 *p (PExpr.var 3 -p PExpr.var 2)) rfl
    rw [hid]; exact mul_pos' hn1 (sub_pos_of_lt' hr)

/-- Exact necessary and sufficient cross-product condition for Simpson's reversal across two strata. -/
theorem simpson_reversal_exact_iff (n11 n12 n01 n02 r11 r12 r01 r02 : K)
    (h1 : 0 < n11 + n12) (h0 : 0 < n01 + n02) :
    pooledRate n11 n12 r11 r12 < pooledRate n01 n02 r01 r02 ↔
      (n11 * r11 + n12 * r12) * (n01 + n02) < (n01 * r01 + n02 * r02) * (n11 + n12) := by
  unfold pooledRate
  exact div_lt_div_iff' h1 h0

/-- No-Simpson-Reversal Theorem under balanced stratum allocation:
    if `n11 / (n11 + n12) = n01 / (n01 + n02)` and treatment beats control in both strata,
    the pooled treated rate strictly exceeds the pooled control rate. -/
theorem simpson_no_reversal_equal_allocation (n11 n12 n01 n02 r11 r12 r01 r02 : K)
    (hn11 : 0 < n11) (hn12 : 0 < n12) (hn01 : 0 < n01) (hn02 : 0 < n02)
    (hbal : n11 * (n01 + n02) = n01 * (n11 + n12))
    (hr1 : r01 < r11) (hr2 : r02 < r12) :
    pooledRate n01 n02 r01 r02 < pooledRate n11 n12 r11 r12 := by
  have h1 : 0 < n11 + n12 := add_pos' hn11 hn12
  have h0 : 0 < n01 + n02 := add_pos' hn01 hn02
  unfold pooledRate
  rw [div_lt_div_iff' h0 h1]
  have hbal2 : n12 * (n01 + n02) = n02 * (n11 + n12) := by
    have hsum : (n11 + n12) * (n01 + n02) = (n01 + n02) * (n11 + n12) := mul_comm' _ _
    have hL : n11 * (n01 + n02) + n12 * (n01 + n02) = (n11 + n12) * (n01 + n02) := (right_distrib' _ _ _).symm
    have hR : n01 * (n11 + n12) + n02 * (n11 + n12) = (n01 + n02) * (n11 + n12) := (right_distrib' _ _ _).symm
    have hEq : n11 * (n01 + n02) + n12 * (n01 + n02) = n01 * (n11 + n12) + n02 * (n11 + n12) := by
      rw [hL, hR, hsum]
    rw [hbal] at hEq
    exact add_left_cancel' hEq
  have hdiff : (n11 * r11 + n12 * r12) * (n01 + n02) - (n01 * r01 + n02 * r02) * (n11 + n12) =
      (n11 * (n01 + n02)) * (r11 - r01) + (n12 * (n01 + n02)) * (r12 - r02) := by
    have hid : (n11 * r11 + n12 * r12) * (n01 + n02) - (n01 * r01 + n02 * r02) * (n11 + n12) =
        (n11 * (n01 + n02)) * r11 - (n01 * (n11 + n12)) * r01 +
        ((n12 * (n01 + n02)) * r12 - (n02 * (n11 + n12)) * r02) := by
      let ev : Nat → K := fun
        | 0 => n11 | 1 => n12 | 2 => n01 | 3 => n02
        | 4 => r11 | 5 => r12 | 6 => r01 | 7 => r02 | _ => 0
      exact poly_eq_of_norm ev
        ((PExpr.var 0 *p PExpr.var 4 +p PExpr.var 1 *p PExpr.var 5) *p (PExpr.var 2 +p PExpr.var 3) -p
         (PExpr.var 2 *p PExpr.var 6 +p PExpr.var 3 *p PExpr.var 7) *p (PExpr.var 0 +p PExpr.var 1))
        ((PExpr.var 0 *p (PExpr.var 2 +p PExpr.var 3) *p PExpr.var 4 -p PExpr.var 2 *p (PExpr.var 0 +p PExpr.var 1) *p PExpr.var 6) +p
         (PExpr.var 1 *p (PExpr.var 2 +p PExpr.var 3) *p PExpr.var 5 -p PExpr.var 3 *p (PExpr.var 0 +p PExpr.var 1) *p PExpr.var 7)) rfl
    rw [hid, ← hbal, ← hbal2, ← mul_sub', ← mul_sub']
  apply lt_of_sub_pos'
  rw [hdiff]
  exact add_pos'
    (mul_pos' (mul_pos' hn11 h0) (sub_pos_of_lt' hr1))
    (mul_pos' (mul_pos' hn12 h0) (sub_pos_of_lt' hr2))

/-! ## Section 6: Part C — Bross (1954) / Copeland et al. (1977) Misclassification Attenuation -/

/-- Exact Bayes Risk-Difference Factorization under non-differential exposure misclassification:
    `P(D=1|E*=1) - P(D=1|E*=0) = (r1 - r0) * misclassificationAttenuationFactor pi se sp`. -/
theorem nondiff_bayes_risk_diff_identity (pi se sp r1 r0 : K)
    (hq1 : observedPrevalence pi se sp ≠ 0)
    (hq0 : 1 - observedPrevalence pi se sp ≠ 0) :
    obsExposedRisk pi se sp r1 r0 - obsUnexposedRisk pi se sp r1 r0 =
      (r1 - r0) * misclassificationAttenuationFactor pi se sp := by
  unfold obsExposedRisk obsUnexposedRisk misclassificationAttenuationFactor youdenIndex observedPrevalence at *
  rw [div_sub_div' hq1 hq0]
  have hnum :
      (pi * se * r1 + (1 - pi) * (1 - sp) * r0) * (1 - (pi * se + (1 - pi) * (1 - sp))) -
      (pi * (1 - se) * r1 + (1 - pi) * sp * r0) * (pi * se + (1 - pi) * (1 - sp)) =
      (r1 - r0) * (pi * (1 - pi) * (se + sp - 1)) := by
    have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
    let ev : Nat → K := fun | 0 => pi | 1 => se | 2 => sp | 3 => r1 | 4 => r0 | _ => 0
    have h := poly_eq_of_norm ev
      ((PExpr.var 0 *p PExpr.var 1 *p PExpr.var 3 +p (PExpr.const 1 -p PExpr.var 0) *p (PExpr.const 1 -p PExpr.var 2) *p PExpr.var 4) *p
        (PExpr.const 1 -p (PExpr.var 0 *p PExpr.var 1 +p (PExpr.const 1 -p PExpr.var 0) *p (PExpr.const 1 -p PExpr.var 2))) -p
       (PExpr.var 0 *p (PExpr.const 1 -p PExpr.var 1) *p PExpr.var 3 +p (PExpr.const 1 -p PExpr.var 0) *p PExpr.var 2 *p PExpr.var 4) *p
        (PExpr.var 0 *p PExpr.var 1 +p (PExpr.const 1 -p PExpr.var 0) *p (PExpr.const 1 -p PExpr.var 2)))
      ((PExpr.var 3 -p PExpr.var 4) *p (PExpr.var 0 *p (PExpr.const 1 -p PExpr.var 0) *p (PExpr.var 1 +p PExpr.var 2 -p PExpr.const 1))) rfl
    simpa [evalPExpr, ev, h1'] using h
  rw [hnum]
  change ((r1 - r0) * (pi * (1 - pi) * (se + sp - 1))) * OrderedField.inv _ =
         (r1 - r0) * ((pi * (1 - pi) * (se + sp - 1)) * OrderedField.inv _)
  rw [mul_assoc']

/-- Exact positive-semidefinite algebraic decomposition of the attenuation denominator gap:
    `q(1-q) - pi(1-pi)(Se + Sp - 1) = pi^2 Se(1-Se) + (1-pi)^2 Sp(1-Sp) + 2 pi(1-pi)(1-Se)(1-Sp)`. -/
theorem attenuation_denominator_gap_identity (pi se sp : K) :
    observedPrevalence pi se sp * (1 - observedPrevalence pi se sp) -
      pi * (1 - pi) * youdenIndex se sp =
      pi * pi * se * (1 - se) +
      (1 - pi) * (1 - pi) * sp * (1 - sp) +
      (1 + 1) * pi * (1 - pi) * (1 - se) * (1 - sp) := by
  unfold observedPrevalence youdenIndex
  have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
  let ev : Nat → K := fun | 0 => pi | 1 => se | 2 => sp | _ => 0
  have h := poly_eq_of_norm ev
    ((PExpr.var 0 *p PExpr.var 1 +p (PExpr.const 1 -p PExpr.var 0) *p (PExpr.const 1 -p PExpr.var 2)) *p
      (PExpr.const 1 -p (PExpr.var 0 *p PExpr.var 1 +p (PExpr.const 1 -p PExpr.var 0) *p (PExpr.const 1 -p PExpr.var 2))) -p
     PExpr.var 0 *p (PExpr.const 1 -p PExpr.var 0) *p (PExpr.var 1 +p PExpr.var 2 -p PExpr.const 1))
    (PExpr.var 0 *p PExpr.var 0 *p PExpr.var 1 *p (PExpr.const 1 -p PExpr.var 1) +p
     (PExpr.const 1 -p PExpr.var 0) *p (PExpr.const 1 -p PExpr.var 0) *p PExpr.var 2 *p (PExpr.const 1 -p PExpr.var 2) +p
     (PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 *p (PExpr.const 1 -p PExpr.var 0) *p
       (PExpr.const 1 -p PExpr.var 1) *p (PExpr.const 1 -p PExpr.var 2)) rfl
  simpa [evalPExpr, ev, h1'] using h

/-- Helper: observed prevalence lies strictly inside `(0, 1)` when `0 < pi < 1`, `0 < se ≤ 1`, `0 < sp ≤ 1`. -/
theorem observed_prevalence_bounds (pi se sp : K)
    (hpi0 : 0 < pi) (hpi1 : pi < 1) (hse0 : 0 < se) (hse1 : se ≤ 1) (hsp0 : 0 < sp) (hsp1 : sp ≤ 1) :
    0 < observedPrevalence pi se sp ∧ observedPrevalence pi se sp < 1 := by
  unfold observedPrevalence
  have h1pi : 0 < 1 - pi := sub_pos_of_lt' hpi1
  constructor
  · exact add_pos_of_pos_of_nonneg' (mul_pos' hpi0 hse0) (mul_nonneg' (le_of_lt' h1pi) (sub_nonneg_of_le' hsp1))
  · apply lt_of_sub_pos'
    have hcomp : 1 - (pi * se + (1 - pi) * (1 - sp)) = pi * (1 - se) + (1 - pi) * sp := by
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      let ev : Nat → K := fun | 0 => pi | 1 => se | 2 => sp | _ => 0
      have h := poly_eq_of_norm ev
        (PExpr.const 1 -p (PExpr.var 0 *p PExpr.var 1 +p (PExpr.const 1 -p PExpr.var 0) *p (PExpr.const 1 -p PExpr.var 2)))
        (PExpr.var 0 *p (PExpr.const 1 -p PExpr.var 1) +p (PExpr.const 1 -p PExpr.var 0) *p PExpr.var 2) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [hcomp]
    exact add_pos_of_nonneg_of_pos' (mul_nonneg' (le_of_lt' hpi0) (sub_nonneg_of_le' hse1)) (mul_pos' h1pi hsp0)

/-- Bross–Copeland Strict Attenuation Theorem:
    for imperfect non-differential exposure classification (`Se + Sp > 1`, `Se < 1 ∨ Sp < 1`),
    the attenuation factor lies strictly in `(0, 1)`, so the observed risk difference is
    strictly attenuated toward the null (`0 < Δ_obs < r1 - r0`). -/
theorem nondiff_misclassification_strict_attenuation (pi se sp r1 r0 : K)
    (hpi0 : 0 < pi) (hpi1 : pi < 1)
    (hse0 : 0 < se) (hse1 : se ≤ 1) (hsp0 : 0 < sp) (hsp1 : sp ≤ 1)
    (hJ : 1 < se + sp) (himp : se < 1 ∨ sp < 1) (hr : r0 < r1) :
    (0 < misclassificationAttenuationFactor pi se sp ∧
     misclassificationAttenuationFactor pi se sp < 1) ∧
    (0 < obsExposedRisk pi se sp r1 r0 - obsUnexposedRisk pi se sp r1 r0 ∧
     obsExposedRisk pi se sp r1 r0 - obsUnexposedRisk pi se sp r1 r0 < r1 - r0) := by
  have ⟨hq0, hq1⟩ := observed_prevalence_bounds pi se sp hpi0 hpi1 hse0 hse1 hsp0 hsp1
  have h1q : 0 < 1 - observedPrevalence pi se sp := sub_pos_of_lt' hq1
  have hden : 0 < observedPrevalence pi se sp * (1 - observedPrevalence pi se sp) := mul_pos' hq0 h1q
  have h1pi : 0 < 1 - pi := sub_pos_of_lt' hpi1
  have hJpos : 0 < youdenIndex se sp := sub_pos_of_lt' hJ
  have hnum_pos : 0 < pi * (1 - pi) * youdenIndex se sp := mul_pos' (mul_pos' hpi0 h1pi) hJpos
  have hf_pos : 0 < misclassificationAttenuationFactor pi se sp := div_pos' hnum_pos hden
  have hgap_pos : 0 < observedPrevalence pi se sp * (1 - observedPrevalence pi se sp) -
      pi * (1 - pi) * youdenIndex se sp := by
    rw [attenuation_denominator_gap_identity]
    have t1_nn : 0 ≤ pi * pi * se * (1 - se) :=
      mul_nonneg' (mul_nonneg' (sq_nonneg' pi) (le_of_lt' hse0)) (sub_nonneg_of_le' hse1)
    have t2_nn : 0 ≤ (1 - pi) * (1 - pi) * sp * (1 - sp) :=
      mul_nonneg' (mul_nonneg' (sq_nonneg' (1 - pi)) (le_of_lt' hsp0)) (sub_nonneg_of_le' hsp1)
    have t3_nn : 0 ≤ (1 + 1) * pi * (1 - pi) * (1 - se) * (1 - sp) :=
      mul_nonneg'
        (mul_nonneg'
          (mul_nonneg' (mul_nonneg' (le_of_lt' (add_pos' zero_lt_one' zero_lt_one')) (le_of_lt' hpi0)) (le_of_lt' h1pi))
          (sub_nonneg_of_le' hse1))
        (sub_nonneg_of_le' hsp1)
    rcases himp with hse_lt | hsp_lt
    · have t1_pos : 0 < pi * pi * se * (1 - se) :=
        mul_pos' (mul_pos' (mul_pos' hpi0 hpi0) hse0) (sub_pos_of_lt' hse_lt)
      exact add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' t1_pos t2_nn) t3_nn
    · have t2_pos : 0 < (1 - pi) * (1 - pi) * sp * (1 - sp) :=
        mul_pos' (mul_pos' (mul_pos' h1pi h1pi) hsp0) (sub_pos_of_lt' hsp_lt)
      exact add_pos_of_pos_of_nonneg' (add_pos_of_nonneg_of_pos' t1_nn t2_pos) t3_nn
  have hf_lt1 : misclassificationAttenuationFactor pi se sp < 1 := by
    unfold misclassificationAttenuationFactor
    rw [div_lt_iff_of_pos' hden, one_mul']
    exact lt_of_sub_pos' hgap_pos
  have hobs_eq := nondiff_bayes_risk_diff_identity pi se sp r1 r0 (ne_of_gt' hq0) (ne_of_gt' h1q)
  have hdr : 0 < r1 - r0 := sub_pos_of_lt' hr
  refine ⟨⟨hf_pos, hf_lt1⟩, ?_, ?_⟩
  · rw [hobs_eq]; exact mul_pos' hdr hf_pos
  · rw [hobs_eq]
    have hmul := mul_lt_mul_of_pos_left' hdr hf_lt1
    rw [mul_one'] at hmul; exact hmul

/-- Sign Reversal Theorem under worse-than-chance non-differential classification (`Se + Sp < 1`):
    a positive true risk difference `r0 < r1` flips sign to `obsExposedRisk < obsUnexposedRisk`. -/
theorem nondiff_misclassification_sign_flip (pi se sp r1 r0 : K)
    (hpi0 : 0 < pi) (hpi1 : pi < 1)
    (hse0 : 0 < se) (hse1 : se ≤ 1) (hsp0 : 0 < sp) (hsp1 : sp ≤ 1)
    (hJneg : se + sp < 1) (hr : r0 < r1) :
    obsExposedRisk pi se sp r1 r0 < obsUnexposedRisk pi se sp r1 r0 := by
  have ⟨hq0, hq1⟩ := observed_prevalence_bounds pi se sp hpi0 hpi1 hse0 hse1 hsp0 hsp1
  have h1q : 0 < 1 - observedPrevalence pi se sp := sub_pos_of_lt' hq1
  have hden : 0 < observedPrevalence pi se sp * (1 - observedPrevalence pi se sp) := mul_pos' hq0 h1q
  have hobs_eq := nondiff_bayes_risk_diff_identity pi se sp r1 r0 (ne_of_gt' hq0) (ne_of_gt' h1q)
  apply lt_of_sub_pos'
  have hneg_eq : obsUnexposedRisk pi se sp r1 r0 - obsExposedRisk pi se sp r1 r0 =
      (r1 - r0) * ((pi * (1 - pi) * (1 - (se + sp))) /
        (observedPrevalence pi se sp * (1 - observedPrevalence pi se sp))) := by
    have h1 : obsUnexposedRisk pi se sp r1 r0 - obsExposedRisk pi se sp r1 r0 =
        -(obsExposedRisk pi se sp r1 r0 - obsUnexposedRisk pi se sp r1 r0) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add', neg_neg', add_comm']
    rw [h1, hobs_eq]
    unfold misclassificationAttenuationFactor youdenIndex
    have hflip : -(pi * (1 - pi) * (se + sp - 1)) = pi * (1 - pi) * (1 - (se + sp)) := by
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      let ev : Nat → K := fun | 0 => pi | 1 => se | 2 => sp | _ => 0
      have h := poly_eq_of_norm ev
        (PExpr.neg (PExpr.var 0 *p (PExpr.const 1 -p PExpr.var 0) *p (PExpr.var 1 +p PExpr.var 2 -p PExpr.const 1)))
        (PExpr.var 0 *p (PExpr.const 1 -p PExpr.var 0) *p (PExpr.const 1 -p (PExpr.var 1 +p PExpr.var 2))) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [← mul_neg']
    congr 1
    change -((pi * (1 - pi) * (se + sp - 1)) * OrderedField.inv _) = _
    rw [← neg_mul', hflip]; rfl
  rw [hneg_eq]
  exact mul_pos' (sub_pos_of_lt' hr)
    (div_pos' (mul_pos' (mul_pos' hpi0 (sub_pos_of_lt' hpi1)) (sub_pos_of_lt' hJneg)) hden)

/-! ## Section 7: Part D — Manski (1990) Partial Identification & Horvitz–Thompson IPW Positivity -/

/-- Manski (1990) Nonparametric Worst-Case Bounds on ATE under missing outcomes (`Y ∈ [0, 1]`). -/
theorem manski_sharp_ate_bounds (p1 mu1 m1 p0 mu0 m0 : K)
    (hp1 : p1 ≤ 1) (hp0 : p0 ≤ 1)
    (hm1_lo : 0 ≤ m1) (hm1_hi : m1 ≤ 1)
    (hm0_lo : 0 ≤ m0) (hm0_hi : m0 ≤ 1) :
    manskiLower p1 mu1 p0 mu0 ≤ trueATEUnderMissingness p1 mu1 m1 p0 mu0 m0 ∧
    trueATEUnderMissingness p1 mu1 m1 p0 mu0 m0 ≤ manskiUpper p1 mu1 p0 mu0 := by
  unfold manskiLower manskiUpper trueATEUnderMissingness
  have h1p1 : 0 ≤ 1 - p1 := sub_nonneg_of_le' hp1
  have h1p0 : 0 ≤ 1 - p0 := sub_nonneg_of_le' hp0
  constructor
  · apply le_of_sub_nonneg'
    have hid :
        ((p1 * mu1 + (1 - p1) * m1) - (p0 * mu0 + (1 - p0) * m0)) - (p1 * mu1 - (p0 * mu0 + (1 - p0))) =
        (1 - p1) * m1 + (1 - p0) * (1 - m0) := by
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      let ev : Nat → K := fun | 0 => p1 | 1 => mu1 | 2 => m1 | 3 => p0 | 4 => mu0 | 5 => m0 | _ => 0
      have h := poly_eq_of_norm ev
        (((PExpr.var 0 *p PExpr.var 1 +p (PExpr.const 1 -p PExpr.var 0) *p PExpr.var 2) -p
          (PExpr.var 3 *p PExpr.var 4 +p (PExpr.const 1 -p PExpr.var 3) *p PExpr.var 5)) -p
         (PExpr.var 0 *p PExpr.var 1 -p (PExpr.var 3 *p PExpr.var 4 +p (PExpr.const 1 -p PExpr.var 3))))
        ((PExpr.const 1 -p PExpr.var 0) *p PExpr.var 2 +p (PExpr.const 1 -p PExpr.var 3) *p (PExpr.const 1 -p PExpr.var 5)) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [hid]
    exact add_nonneg' (mul_nonneg' h1p1 hm1_lo) (mul_nonneg' h1p0 (sub_nonneg_of_le' hm0_hi))
  · apply le_of_sub_nonneg'
    have hid :
        ((p1 * mu1 + (1 - p1)) - p0 * mu0) - ((p1 * mu1 + (1 - p1) * m1) - (p0 * mu0 + (1 - p0) * m0)) =
        (1 - p1) * (1 - m1) + (1 - p0) * m0 := by
      have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
      let ev : Nat → K := fun | 0 => p1 | 1 => mu1 | 2 => m1 | 3 => p0 | 4 => mu0 | 5 => m0 | _ => 0
      have h := poly_eq_of_norm ev
        (((PExpr.var 0 *p PExpr.var 1 +p (PExpr.const 1 -p PExpr.var 0)) -p PExpr.var 3 *p PExpr.var 4) -p
         ((PExpr.var 0 *p PExpr.var 1 +p (PExpr.const 1 -p PExpr.var 0) *p PExpr.var 2) -p
          (PExpr.var 3 *p PExpr.var 4 +p (PExpr.const 1 -p PExpr.var 3) *p PExpr.var 5)))
        ((PExpr.const 1 -p PExpr.var 0) *p (PExpr.const 1 -p PExpr.var 2) +p (PExpr.const 1 -p PExpr.var 3) *p PExpr.var 5) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [hid]
    exact add_nonneg' (mul_nonneg' h1p1 (sub_nonneg_of_le' hm1_hi)) (mul_nonneg' h1p0 hm0_lo)

/-- Exact Manski identification-region width `(1 - p1) + (1 - p0)` (invariant to `mu1`, `mu0`)
    and exact necessary & sufficient condition for positive sign identification. -/
theorem manski_bound_width_and_sign_iff (p1 mu1 p0 mu0 : K) :
    manskiUpper p1 mu1 p0 mu0 - manskiLower p1 mu1 p0 mu0 = (1 - p1) + (1 - p0) ∧
    (0 < manskiLower p1 mu1 p0 mu0 ↔ 1 - p0 < p1 * mu1 - p0 * mu0) := by
  unfold manskiUpper manskiLower
  have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
  constructor
  · let ev : Nat → K := fun | 0 => p1 | 1 => mu1 | 2 => p0 | 3 => mu0 | _ => 0
    have h := poly_eq_of_norm ev
      (((PExpr.var 0 *p PExpr.var 1 +p (PExpr.const 1 -p PExpr.var 0)) -p PExpr.var 2 *p PExpr.var 3) -p
       (PExpr.var 0 *p PExpr.var 1 -p (PExpr.var 2 *p PExpr.var 3 +p (PExpr.const 1 -p PExpr.var 2))))
      ((PExpr.const 1 -p PExpr.var 0) +p (PExpr.const 1 -p PExpr.var 2)) rfl
    simpa [evalPExpr, ev, h1'] using h
  · have hre : p1 * mu1 - (p0 * mu0 + (1 - p0)) = (p1 * mu1 - p0 * mu0) - (1 - p0) := by
      let ev : Nat → K := fun | 0 => p1 | 1 => mu1 | 2 => p0 | 3 => mu0 | _ => 0
      have h := poly_eq_of_norm ev
        (PExpr.var 0 *p PExpr.var 1 -p (PExpr.var 2 *p PExpr.var 3 +p (PExpr.const 1 -p PExpr.var 2)))
        ((PExpr.var 0 *p PExpr.var 1 -p PExpr.var 2 *p PExpr.var 3) -p (PExpr.const 1 -p PExpr.var 2)) rfl
      simpa [evalPExpr, ev, h1'] using h
    rw [hre]
    exact ⟨lt_of_sub_pos', sub_pos_of_lt'⟩

/-- Horvitz–Thompson IPW Variance Floor Theorem:
    for any propensity score `e ∈ (0, 1)`, `1/e + 1/(1-e) = 1/(e(1-e)) ≥ 4`,
    with equality if and only if `e = 1/2`. -/
theorem ipw_variance_factor_lower_bound (e : K) (he0 : 0 < e) (he1 : e < 1) :
    ipwVarianceFactor e = 1 / (e * (1 - e)) ∧
    ofIntK 4 ≤ ipwVarianceFactor e ∧
    (ipwVarianceFactor e = ofIntK 4 ↔ (1 + 1) * e = 1) := by
  have h1e : 0 < 1 - e := sub_pos_of_lt' he1
  have hprod : 0 < e * (1 - e) := mul_pos' he0 h1e
  have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
  have h4' : (ofIntK 4 : K) = (1 + 1) + (1 + 1) := ofIntK_four
  have hcomb : ipwVarianceFactor e = 1 / (e * (1 - e)) := by
    unfold ipwVarianceFactor
    apply mul_left_cancel' (a := e * (1 - e)) (ne_of_gt' hprod)
    rw [left_distrib', mul_div_cancel' 1 (ne_of_gt' hprod)]
    have hL : (e * (1 - e)) * (1 / e) = 1 - e := by
      rw [mul_comm' e (1 - e), mul_assoc', mul_div_cancel' 1 (ne_of_gt' he0), mul_one']
    have hR : (e * (1 - e)) * (1 / (1 - e)) = e := by
      rw [mul_assoc', mul_div_cancel' 1 (ne_of_gt' h1e), mul_one']
    rw [hL, hR, sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
  have hgap : 1 - ofIntK 4 * (e * (1 - e)) = ((1 + 1) * e - 1) * ((1 + 1) * e - 1) := by
    rw [h4']
    let ev : Nat → K := fun | 0 => e | _ => 0
    have h := poly_eq_of_norm ev
      (PExpr.const 1 -p ((PExpr.const 1 +p PExpr.const 1) +p (PExpr.const 1 +p PExpr.const 1)) *p
        (PExpr.var 0 *p (PExpr.const 1 -p PExpr.var 0)))
      (((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 -p PExpr.const 1) *p
       ((PExpr.const 1 +p PExpr.const 1) *p PExpr.var 0 -p PExpr.const 1)) rfl
    simpa [evalPExpr, ev, h1'] using h
  refine ⟨hcomb, ?_, ?_⟩
  · rw [hcomb, le_div_iff_of_pos' hprod]
    apply le_of_sub_nonneg'
    rw [hgap]
    exact sq_nonneg' _
  · rw [hcomb, div_eq_iff_of_ne_zero' (ne_of_gt' hprod)]
    constructor
    · intro h
      have h0 : 1 - ofIntK 4 * (e * (1 - e)) = 0 := by
        rw [← h, sub_self']
      rw [hgap] at h0
      have hlin : (1 + 1) * e - 1 = 0 := by
        rcases mul_eq_zero_iff'.mp h0 with h' | h' <;> exact h'
      have h3 := congrArg (fun x => x + 1) hlin
      rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h3
      exact h3
    · intro h
      have hlin : (1 + 1) * e - 1 = 0 := by rw [h, sub_self']
      have h0 : 1 - ofIntK 4 * (e * (1 - e)) = 0 := by rw [hgap, hlin, mul_zero']
      have h3 := congrArg (fun x => x + ofIntK 4 * (e * (1 - e))) h0
      rw [zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero'] at h3
      exact h3

/-- Positivity-Violation Variance Blowup: whenever propensity score `e < 1 / M` (`M > 0`),
    the IPW variance inflation factor strictly exceeds `M`. -/
theorem ipw_positivity_blowup (M e : K) (_hM : 0 < M) (he0 : 0 < e) (he1 : e < 1) (hsmall : e * M < 1) :
    M < ipwVarianceFactor e := by
  have h1e : 0 < 1 - e := sub_pos_of_lt' he1
  have hinv_e : M < 1 / e := by
    rw [lt_div_iff_of_pos' he0, mul_comm' M e]
    exact hsmall
  have hpos2 : 0 < 1 / (1 - e) := div_pos' zero_lt_one' h1e
  unfold ipwVarianceFactor
  exact OrderedField.lt_trans M (1 / e) (1 / e + 1 / (1 - e)) hinv_e
    (by have h := add_lt_add_right' (1 / e) hpos2; rw [zero_add', add_comm'] at h; exact h)

end OrderedFieldAlgebra

/-! ## Section 8: Concrete Verified `RatQ` Witnesses -/

/-- Witness 1: Exact rational E-values `RR = 9/5 ↦ E = 3` and `RR = 4/3 ↦ E = 2`,
    with `B(3, 3) = 9/5` and `B(2, 2) = 4/3`. -/
theorem evalue_exact_rational_witness :
    isEValue (mkQ 9 5 (by decide)) (mkQ 3 1 (by decide)) ∧
    isEValue (mkQ 4 3 (by decide)) (mkQ 2 1 (by decide)) ∧
    dingVanderWeeleBound (mkQ 3 1 (by decide)) (mkQ 3 1 (by decide)) = mkQ 9 5 (by decide) := by
  unfold isEValue eValuePoly dingVanderWeeleBound
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · change rawLt _ _; unfold rawLt; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · change rawLt _ _; unfold rawLt; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide

/-- Witness 2: Cornfield (1959) smoking–lung cancer magnitude (`RR = 9`):
    a confounder with `RR_EU = RR_UD = 8` yields `B(8, 8) = 64/15 < 9` (cannot explain away `RR = 9`),
    whereas `RR_EU = RR_UD = 18` yields `B(18, 18) = 324/35 > 9`. -/
theorem cornfield_smoking_magnitude_witness :
    dingVanderWeeleBound (mkQ 8 1 (by decide)) (mkQ 8 1 (by decide)) = mkQ 64 15 (by decide) ∧
    dingVanderWeeleBound (mkQ 8 1 (by decide)) (mkQ 8 1 (by decide)) < mkQ 9 1 (by decide) ∧
    mkQ 9 1 (by decide) < dingVanderWeeleBound (mkQ 18 1 (by decide)) (mkQ 18 1 (by decide)) := by
  unfold dingVanderWeeleBound
  refine ⟨?_, ?_, ?_⟩
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · change rawLt _ _; unfold rawLt; decide
  · change rawLt _ _; unfold rawLt; decide

/-- Witness 3: Explicit Simpson's Paradox epidemiological cohort:
    treatment strictly outperforms control in both strata (`8/10 > 7/10` and `4/10 > 3/10`),
    yet the pooled treated rate (`44/100`) is strictly lower than pooled control (`62/100`). -/
theorem simpson_paradox_cohort_witness :
    let n11 : RatQ := mkQ 10 1 (by decide)
    let n12 : RatQ := mkQ 90 1 (by decide)
    let n01 : RatQ := mkQ 80 1 (by decide)
    let n02 : RatQ := mkQ 20 1 (by decide)
    let r11 : RatQ := mkQ 8 10 (by decide)
    let r12 : RatQ := mkQ 4 10 (by decide)
    let r01 : RatQ := mkQ 7 10 (by decide)
    let r02 : RatQ := mkQ 3 10 (by decide)
    r01 < r11 ∧ r02 < r12 ∧
    pooledRate n11 n12 r11 r12 = mkQ 44 100 (by decide) ∧
    pooledRate n01 n02 r01 r02 = mkQ 62 100 (by decide) ∧
    pooledRate n11 n12 r11 r12 < pooledRate n01 n02 r01 r02 := by
  dsimp only
  unfold pooledRate
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change rawLt _ _; unfold rawLt; decide
  · change rawLt _ _; unfold rawLt; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · change rawLt _ _; unfold rawLt; decide

/-- Witness 4: Non-differential misclassification attenuation (`pi = 1/2, Se = 4/5, Sp = 9/10`):
    exact attenuation factor equals `70/99 < 1`. -/
theorem misclassification_attenuation_witness :
    let pi : RatQ := mkQ 1 2 (by decide)
    let se : RatQ := mkQ 4 5 (by decide)
    let sp : RatQ := mkQ 9 10 (by decide)
    misclassificationAttenuationFactor pi se sp = mkQ 70 99 (by decide) ∧
    misclassificationAttenuationFactor pi se sp < mkQ 1 1 (by decide) := by
  dsimp only
  unfold misclassificationAttenuationFactor observedPrevalence youdenIndex
  constructor
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · change rawLt _ _; unfold rawLt; decide

/-- Witness 5: Manski partial-identification interval (`[1/5, 3/5]`, width `2/5`)
    and Horvitz–Thompson IPW variance factor (`4` at `e = 1/2`, `100/9 > 11` at `e = 1/10`). -/
theorem manski_and_ipw_witness :
    manskiLower (mkQ 4 5 (by decide)) (mkQ 3 4 (by decide)) (mkQ 4 5 (by decide)) (mkQ 1 4 (by decide)) = mkQ 1 5 (by decide) ∧
    manskiUpper (mkQ 4 5 (by decide)) (mkQ 3 4 (by decide)) (mkQ 4 5 (by decide)) (mkQ 1 4 (by decide)) = mkQ 3 5 (by decide) ∧
    ipwVarianceFactor (mkQ 1 2 (by decide)) = mkQ 4 1 (by decide) ∧
    ipwVarianceFactor (mkQ 1 10 (by decide)) = mkQ 100 9 (by decide) ∧
    mkQ 11 1 (by decide) < ipwVarianceFactor (mkQ 1 10 (by decide)) := by
  unfold manskiLower manskiUpper ipwVarianceFactor
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · apply Quotient.sound; change ratEq _ _; unfold ratEq; decide
  · change rawLt _ _; unfold rawLt; decide

end CausalSensitivityBounds
