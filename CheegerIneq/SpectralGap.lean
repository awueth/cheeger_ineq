import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.PosDef -- To get the positivity tactic working in R_pos, probably there is a better import
import CheegerIneq.GraphMatrices

open BigOperators Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable section

abbrev R (f : V → ℝ) : ℝ := (∑ (u : V) (v : V) with G.Adj u v, (f u - f v) ^ 2) / (2 * ∑ v, f v ^ 2 * G.degree v)

theorem asdf (f : V → ℝ) : R G f = f ⬝ᵥ G.lapMatrix ℝ *ᵥ f / f ⬝ᵥ G.degMatrix ℝ *ᵥ f := by
  rw [R, dotProduct_mulVec_lapMatrix_new, dotProduct_mulVec_degMatrix_new, div_div]
  congr; ext; ring

-- rename to R_nonneg
theorem R_pos (f : V → ℝ) : 0 ≤ R G f := by positivity

theorem BddBelow_range_R (h : Nonempty { f : V → ℝ // ∑ v : V, f v * ↑(G.degree v) = 0 ∧ f ≠ 0 }) :
    BddBelow (Set.range fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} ↦ R G ↑f) := by
  apply BddBelow.range_mono (fun _ ↦ 0) (fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} => R_pos G ↑f)
  simp_rw [Set.range_const, bddBelow_singleton]

theorem D_nonneg (f : V → ℝ) : 0 ≤ f ⬝ᵥ (G.degMatrix ℝ) *ᵥ f := by
  rw [SimpleGraph.dotProduct_mulVec_degMatrix] -- maybe restate this theorem
  simp_rw [mul_assoc (G.degree ?i : ℝ) (f ?i) (f ?i), ← sq]
  positivity

theorem R_le_two (f : V → ℝ) : R G f ≤ 2 := by
  rw [asdf, SimpleGraph.lapMatrix]
  rcases eq_or_lt_of_le (D_nonneg G f) with h | h; simp [← h]
  rw [div_le_iff h, ← sub_nonneg, sub_mulVec, dotProduct_sub, ← sub_add]
  ring_nf
  rw [← dotProduct_add, ← add_mulVec, dotProduct_mulVec_degMatrix_add_adjMatrix]
  positivity

def gap : ℝ := ⨅ f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0}, R G f

theorem gap_nonneg : 0 ≤ gap G :=
  Real.iInf_nonneg (fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} => R_pos G f)

theorem gap_le_two : gap G ≤ 2 := by
  unfold gap
  by_cases h : Nonempty { f : V → ℝ // ∑ v : V, f v * ↑(G.degree v) = 0 ∧ f ≠ 0 }
  · let h' := h
    obtain ⟨f⟩ := h -- does h disappear after obtain?
    exact ciInf_le_of_le (α := ℝ) (BddBelow_range_R G h') f (R_le_two G f)
  · rw [not_nonempty_iff] at h
    simp [Real.iInf_of_isEmpty]

theorem gap_exists : ∃ f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0}, R G f = gap G := by
  unfold gap
  sorry

end section
