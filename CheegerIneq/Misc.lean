import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Real.Basic
import Aesop

theorem ite_or {α : Type u_1} [AddZeroClass α] (P Q : Prop) [Decidable P] [Decidable Q] (h : ¬(P ∧ Q)) (a : α) :
    (if P ∨ Q then a else 0) = (if P then a else 0) + if Q then a else 0 := by aesop

theorem calc_helper1 (a b c d : ℝ) : 2 * a ^ 2 * b / (2 * (a * c * d)) ≤ a * b / (c * d) := by
    sorry

theorem calc_helper2 (a b c d : ℝ) : (a * b * c) / (b * d) ≤ (a * c) / d := by
    sorry
