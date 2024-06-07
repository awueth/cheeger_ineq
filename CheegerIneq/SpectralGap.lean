import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.PosDef -- To get the positivity tactic working in R_pos


open BigOperators Finset

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable section

abbrev R (f : V → ℝ) : ℝ := (∑ (u : V) (v : V) with G.Adj u v, (f u - f v) ^ 2) / (2 * ∑ v, f v^2 * G.degree v)

theorem R_le_two (f : V → ℝ) : R G f ≤ 2 := sorry

theorem R_pos (f : V → ℝ) : 0 ≤ R G f := by positivity

def gap : ℝ := ⨅ f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0}, R G f

theorem gap_le_two : gap G ≤ 2 := by
  unfold gap
  sorry

theorem gap_exists : ∃ f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0}, R G f = gap G := by
  unfold gap
  sorry

end section
