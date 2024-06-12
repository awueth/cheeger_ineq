import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.PosDef -- To get the positivity tactic working in R_pos, probably there is a better import


open BigOperators Finset -- Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable section

abbrev R (f : V → ℝ) : ℝ := (∑ (u : V) (v : V) with G.Adj u v, (f u - f v) ^ 2) / (2 * ∑ v, f v^2 * G.degree v)

-- theorem asdf (f : V → ℝ) : R G f = f ⬝ᵥ G.lapMatrix ℝ *ᵥ f / f ⬝ᵥ G.degMatrix ℝ *ᵥ f := sorry

-- rename to R_nonneg
theorem R_pos (f : V → ℝ) : 0 ≤ R G f := by positivity

theorem R_le_two (f : V → ℝ) : R G f ≤ 2 := sorry

def gap : ℝ := ⨅ f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0}, R G f

/- probably unnecessary
theorem gap_eq_zero_of_not_preconnected (h : ¬G.Preconnected) : gap G = 0 := by
  unfold gap
  by_cases he : Nonempty {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0}
  · apply ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (by exact fun f ↦ R_pos G f) ?_
    intro a ha
    --let s := Finset V
    --let f := fun v : V ↦ if v ∈ s then 1 / volume G s else -1 volume G sᶜ
    sorry
  · rw [@not_nonempty_iff] at he
    exact Real.iInf_of_isEmpty fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} ↦ R G f
-/

theorem gap_nonneg : 0 ≤ gap G :=
  Real.iInf_nonneg (fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} => R_pos G f)

theorem gap_le_two : gap G ≤ 2 := by
  unfold gap
  sorry

theorem gap_exists : ∃ f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0}, R G f = gap G := by
  unfold gap
  sorry

end section
