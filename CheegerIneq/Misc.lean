import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Aesop

theorem ite_or_of_disjoint {α : Type u_1} [AddZeroClass α] {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬(P ∧ Q)) (a : α) :
    (if P ∨ Q then a else 0) = (if P then a else 0) + if Q then a else 0 := by aesop

-- This was formulated as `≤` but `=` is always true
theorem calc_helper1 (a b c d : ℝ) : 2 * a ^ 2 * b / (2 * (a * c * d)) = a * b / (c * d) := by
    rcases eq_or_ne a 0 with rfl | ha; · simp
    rcases eq_or_ne c 0 with rfl | hc; · simp
    rcases eq_or_ne d 0 with rfl | hd; · simp
    field_simp

-- This is false if `b = 0` unless we make a non-negativity assumption on `a, c, d`.
theorem calc_helper2 (a b c d : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      (a * b * c) / (b * d) ≤ (a * c) / d := by
    rcases eq_or_ne b 0 with rfl | hb
    · simp only [mul_zero, zero_mul, div_zero]
      positivity
    apply le_of_eq
    rcases eq_or_ne d 0 with rfl | hd; · simp
    field_simp

theorem posPart_sub_sq_add_negPart_sub_sq (a b : ℝ) :
    (a⁺ - b⁺) ^ 2 + (a⁻ - b⁻) ^ 2 ≤ (a - b) ^ 2 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [posPart_eq_zero.mpr ha, posPart_eq_zero.mpr hb,
      negPart_eq_neg.mpr ha, negPart_eq_neg.mpr hb]
    nlinarith
  · rw [posPart_eq_zero.mpr ha, negPart_eq_zero.mpr hb,
      negPart_eq_neg.mpr ha, posPart_eq_self.mpr hb]
    nlinarith
  · rw [posPart_eq_self.mpr ha, negPart_eq_neg.mpr hb,
      negPart_eq_zero.mpr ha, posPart_eq_zero.mpr hb]
    nlinarith
  · rw [posPart_eq_self.mpr ha, posPart_eq_self.mpr hb,
      negPart_eq_zero.mpr ha, negPart_eq_zero.mpr hb]
    nlinarith

theorem sub_sq_le_sq_add_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a - b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  simp only [sub_sq', tsub_le_iff_right, le_add_iff_nonneg_right]
  positivity

theorem mediant_left {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : a / c ≤ b / d) :
    (a + b) / (c + d) ≤ b / d := by
  rw [div_le_div_iff₀ (a := a + b) (b := c + d) (c := b) (d := d) (add_pos hc hd) hd]
  rw [add_mul, mul_add, add_le_add_iff_right]
  rw [div_le_div_iff₀ hc hd] at h
  exact h

theorem mediant_right {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : a / c ≤ b / d) :
    a / c ≤ (a + b) / (c + d) := by
  rw [div_le_div_iff₀ (a := a) (b := c) (c := a + b) (d := c + d) hc (add_pos hc hd)]
  rw [add_mul, mul_add, add_le_add_iff_left]
  rw [div_le_div_iff₀ hc hd] at h
  exact h

theorem min_le_mediant {c d : ℝ} (a b : ℝ) (hc : 0 < c) (hd : 0 < d) :
    min (a / c) (b / d) ≤ (a + b) / (c + d) := by
  by_cases h : a / c ≤ b / d
  · rw [min_eq_left h]
    exact mediant_right hc hd h
  · push Not at h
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

lemma pos_div_le_or_pos_div_le {a b c d t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < c + d) (h : (a + b) / (c + d) ≤ t) :
    (0 < c ∧ a / c ≤ t) ∨ (0 < d ∧ b / d ≤ t) := by
  rcases hc.eq_or_lt with rfl | hc <;> rcases hd.eq_or_lt with rfl | hd <;>
    simp_all [div_le_iff₀, mul_add] <;> grind
