import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.PosDef -- To get the positivity tactic working in R_nonneg, probably there is a better import
import CheegerIneq.GraphMatrices

open BigOperators Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable section

abbrev R (f : V → ℝ) : ℝ := (∑ (u) (v) with G.Adj u v, (f u - f v) ^ 2) / (2 * ∑ v, f v ^ 2 * G.degree v)

theorem asdf (f : V → ℝ) : R G f = f ⬝ᵥ G.lapMatrix ℝ *ᵥ f / f ⬝ᵥ G.degMatrix ℝ *ᵥ f := by
  rw [R, Finset.sum_filter, Finset.sum_product, ← Matrix.toLinearMap₂'_apply',
    SimpleGraph.lapMatrix_toLinearMap₂', SimpleGraph.dotProduct_mulVec_degMatrix, div_div]
  simp_rw [mul_assoc (G.degree _ : ℝ), ← sq, mul_comm (G.degree _ : ℝ)]

-- rename to R_nonneg
theorem R_nonneg (f : V → ℝ) : 0 ≤ R G f := by positivity

theorem BddBelow_range_R (h : Nonempty { f : V → ℝ // ∑ v : V, f v * ↑(G.degree v) = 0 ∧ f ≠ 0 }) :
    BddBelow (Set.range fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} ↦ R G ↑f) := by
  apply BddBelow.range_mono (fun _ ↦ 0) (fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} => R_nonneg G ↑f)
  simp_rw [Set.range_const, bddBelow_singleton]

theorem D_nonneg (f : V → ℝ) : 0 ≤ f ⬝ᵥ (G.degMatrix ℝ) *ᵥ f := by
  have hD : PosSemidef (G.degMatrix ℝ) := .diagonal (fun _ ↦ Nat.cast_nonneg _)
  simpa only [star_trivial] using hD.dotProduct_mulVec_nonneg f

theorem R_le_two (f : V → ℝ) : R G f ≤ 2 := by
  rw [asdf, SimpleGraph.lapMatrix]
  rcases eq_or_lt_of_le (D_nonneg G f) with h | h; simp [← h]
  rw [div_le_iff₀ h, ← sub_nonneg, sub_mulVec, dotProduct_sub, ← sub_add]
  ring_nf
  rw [← dotProduct_add, ← add_mulVec, dotProduct_mulVec_degMatrix_add_adjMatrix]
  positivity

def gap : ℝ := ⨅ f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0}, R G f

theorem gap_nonneg : 0 ≤ gap G :=
  Real.iInf_nonneg (fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} => R_nonneg G f)

theorem gap_le_two : gap G ≤ 2 := by
  unfold gap
  rcases isEmpty_or_nonempty { f : V → ℝ // ∑ v : V, f v * ↑(G.degree v) = 0 ∧ f ≠ 0 } with h | h;
  · simp [Real.iInf_of_isEmpty]
  · let h' := h
    obtain ⟨f⟩ := h -- why does h disappear after obtain?
    exact ciInf_le_of_le (α := ℝ) (BddBelow_range_R G h') f (R_le_two G f)

end section
