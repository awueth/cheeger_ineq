import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.Parity
import Mathlib.Data.Real.Basic
import Aesop

theorem ite_or {α : Type u_1} [AddZeroClass α] (P Q : Prop) [Decidable P] [Decidable Q] (h : ¬(P ∧ Q)) (a : α) :
    (if P ∨ Q then a else 0) = (if P then a else 0) + if Q then a else 0 := by aesop

theorem calc_helper1 (a b c d : ℝ) : 2 * a ^ 2 * b / (2 * (a * c * d)) ≤ a * b / (c * d) := by
    sorry

theorem calc_helper2 (a b c d : ℝ) : (a * b * c) / (b * d) ≤ (a * c) / d := by
    sorry

theorem posPart_sub_sq_add_negPart_sub_sq (a b : ℝ) :
    (a⁺ - b⁺) ^ 2 + (a⁻ - b⁻) ^ 2 ≤ (a - b) ^ 2 := by
  simp_rw [posPart_eq_ite, negPart_eq_ite]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  · simp only [sub_neg_eq_add, add_le_iff_nonpos_right]
    have hu : a = 0 := by rw [← LE.le.ge_iff_eq]; assumption; assumption
    have hv : b = 0 := by rw [← LE.le.ge_iff_eq]; assumption; assumption
    simp only [hu, neg_zero, hv, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      le_refl]
  · simp only [sub_zero, even_two, Even.neg_pow, add_le_iff_nonpos_right]
    have hu : a = 0 := by rw [← LE.le.ge_iff_eq]; assumption; assumption
    simp only [hu, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, le_refl]
  · simp only [sub_neg_eq_add, zero_add, add_le_iff_nonpos_right]
    have hv : b = 0 := by rw [← LE.le.ge_iff_eq]; assumption; assumption
    simp only [hv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, le_refl]
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    le_refl]
  · simp only [sub_zero, sub_neg_eq_add]
    have hu : a = 0 := by rw [← LE.le.ge_iff_eq]; assumption; assumption
    simp only [hu, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_add,
      zero_sub, even_two, Even.neg_pow, le_refl]
  · push_neg at *
    apply lt_trans h7 at h2
    apply lt_irrefl at h2
    contradiction
  · simp only [sub_zero, sub_neg_eq_add, zero_add]
    push_neg at *
    rw [sub_sq', add_comm, le_sub_self_iff]
    apply mul_nonpos_of_nonneg_of_nonpos
    · apply mul_nonneg
      · apply Nat.ofNat_nonneg
      · assumption
    · assumption
  · simp only [sub_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero]
    push_neg at *
    apply lt_trans h8 at h2
    apply lt_irrefl at h2
    contradiction
  · simp only [zero_sub, even_two, Even.neg_pow, sub_neg_eq_add]
    push_neg at *
    have hv : b = 0 := by rw [← LE.le.ge_iff_eq]; assumption; assumption
    simp only [hv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, even_two,
      Even.neg_pow, zero_add, sub_zero, le_refl]
  · simp only [zero_sub, even_two, Even.neg_pow, sub_zero]
    push_neg at *
    rw [sub_sq', add_comm, le_sub_self_iff]
    apply mul_nonpos_of_nonpos_of_nonneg
    · apply mul_nonpos_of_nonneg_of_nonpos
      · apply Nat.ofNat_nonneg
      · assumption
    · assumption
  · simp only [zero_sub, even_two, Even.neg_pow, sub_neg_eq_add, zero_add]
    push_neg at *
    apply lt_trans h10 at h1
    apply lt_irrefl at h1
    contradiction
  · simp only [zero_sub, even_two, Even.neg_pow, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
    push_neg at *
    apply lt_trans h10 at h1
    apply lt_irrefl at h1
    contradiction
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_neg_eq_add,
    zero_add]
    rw [← sub_eq_neg_add, sq_le_sq, abs_sub_comm]
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    even_two, Even.neg_pow, zero_add]
    push_neg at *
    apply lt_trans h14 at h9
    apply lt_irrefl at h9
    contradiction
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_neg_eq_add,
    zero_add]
    push_neg at *
    apply lt_trans h13 at h1
    apply lt_irrefl at h1
    contradiction
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    push_neg at *
    apply lt_trans h15 at h9
    apply lt_irrefl at h9
    contradiction

theorem Set.not_mem_setOf_eq {α : Type u} {x : α} {p : α → Prop} : (x ∉ {y | p y}) = ¬p x := rfl

theorem Set.setOf_eq_empty_iff {α : Type u} {p : α → Prop} : {x | p x} = ∅ ↔ ∀ x, ¬p x := by
  rw [Set.eq_empty_iff_forall_not_mem]
  rfl

theorem sub_sq_le_sq_add_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a - b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  simp only [sub_sq', tsub_le_iff_right, le_add_iff_nonneg_right]
  positivity

theorem mediant_left {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : a / c ≤ b / d) :
    (a + b) / (c + d) ≤ b / d := by
  rw [div_le_div_iff (a := a + b) (b := c + d) (c := b) (d := d) (add_pos hc hd) hd]
  rw [add_mul, mul_add, add_le_add_iff_right]
  rw [div_le_div_iff hc hd] at h
  exact h

theorem mediant_right {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : a / c ≤ b / d) :
    a / c ≤ (a + b) / (c + d) := by
  rw [div_le_div_iff (a := a) (b := c) (c := a + b) (d := c + d) hc (add_pos hc hd)]
  rw [add_mul, mul_add, add_le_add_iff_left]
  rw [div_le_div_iff hc hd] at h
  exact h

theorem min_le_mediant {c d : ℝ} (a b : ℝ) (hc : 0 < c) (hd : 0 < d) :
    min (a / c) (b / d) ≤ (a + b) / (c + d) := by
  by_cases h : a / c ≤ b / d
  · rw [min_eq_left h]
    exact mediant_right hc hd h
  · push_neg at h
    apply le_of_lt at h
    rw [min_eq_right h]
    rw [add_comm a b, add_comm c d]
    apply mediant_right hd hc h

-- only c and d have to be nonnegative
theorem min_le_mediant' {a b c d : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    min (a / c) (b / d) ≤ (a + b) / (c + d) := by
  intro ha hb hc hd
  by_cases hc : c = 0
  · rw [hc, div_zero]
    have : min 0 (b / d) = 0 := by
      apply min_eq_left
      positivity
    rw [this]
    positivity
  · by_cases hd : d = 0
    · rw [hd, div_zero]
      have : min (a / c) 0 = 0 := by
        apply min_eq_right
        positivity
      rw [this]
      positivity
    · apply min_le_mediant
      · positivity
      · positivity
