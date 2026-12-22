import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.PosDef -- To get the positivity tactic working in R_nonneg, probably there is a better import
import CheegerIneq.GraphMatrices
import CheegerIneq.RayleighQuotient

open BigOperators Finset Matrix

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable section

abbrev R (f : V → ℝ) : ℝ := (∑ u ∼[G] v, (f u - f v) ^ 2) / (2 * ∑ v, f v ^ 2 * G.degree v)

theorem R_eq_lapMatrix_div_degMatrix [DecidableEq V] (f : V → ℝ) : R G f = f ⬝ᵥ G.lapMatrix ℝ *ᵥ f / f ⬝ᵥ G.degMatrix ℝ *ᵥ f := by
  rw [R, Finset.sum_filter, Finset.sum_product, ← Matrix.toLinearMap₂'_apply',
    SimpleGraph.lapMatrix_toLinearMap₂', SimpleGraph.dotProduct_mulVec_degMatrix, div_div]
  simp_rw [mul_assoc (G.degree _ : ℝ), ← sq, mul_comm (G.degree _ : ℝ)]

theorem R_eq_normalizedLapMatrix_rayleighQuotient [DecidableEq V] (f : V → ℝ) :
    R G f = G.normalizedLapMatrix.rayleighQuotient (fun v ↦ Real.sqrt (G.degree v : ℝ) * f v) := by
  symm
  rw [Matrix.rayleighQuotient_eq_dotProduct, R_eq_lapMatrix_div_degMatrix]
  unfold SimpleGraph.normalizedLapMatrix
  congr 1
  · rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      diagonal_transpose]
    simp_rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂']
    congr 1
    refine sum_congr rfl fun v _ ↦ sum_congr rfl fun u _ ↦ ?_
    by_cases h : G.Adj v u
    · have := h.degree_pos_left
      have := h.degree_pos_right
      simp (disch := positivity) [h, mulVec_diagonal, inv_mul_cancel_left₀]
    · simp [h]
  · rw [SimpleGraph.dotProduct_mulVec_degMatrix]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [← sq, mul_pow, Real.sq_sqrt (by positivity), sq, mul_assoc]

theorem R_nonneg (f : V → ℝ) : 0 ≤ R G f := by positivity

theorem BddBelow_range_R (h : Nonempty { f : V → ℝ // ∑ v : V, f v * ↑(G.degree v) = 0 ∧ f ≠ 0 }) :
    BddBelow (Set.range fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} ↦ R G ↑f) := by
  apply BddBelow.range_mono (fun _ ↦ 0) (fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} => R_nonneg G ↑f)
  simp_rw [Set.range_const, bddBelow_singleton]

theorem D_nonneg [DecidableEq V] (f : V → ℝ) : 0 ≤ f ⬝ᵥ (G.degMatrix ℝ) *ᵥ f :=
  PosSemidef.dotProduct_mulVec_nonneg (.diagonal fun _ ↦ Nat.cast_nonneg _) f

theorem R_le_two [DecidableEq V] (f : V → ℝ) : R G f ≤ 2 := by
  rw [R_eq_lapMatrix_div_degMatrix, SimpleGraph.lapMatrix]
  rcases eq_or_lt_of_le (D_nonneg G f) with h | h; simp [← h]
  rw [div_le_iff₀ h, ← sub_nonneg, sub_mulVec, dotProduct_sub, ← sub_add]
  ring_nf
  rw [← dotProduct_add, ← add_mulVec, dotProduct_mulVec_degMatrix_add_adjMatrix]
  positivity

def spectralGap : ℝ := ⨅ f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0}, R G f

theorem spectralGap_nonneg : 0 ≤ spectralGap G :=
  Real.iInf_nonneg (fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} => R_nonneg G f)

theorem spectralGap_le_two [DecidableEq V] : spectralGap G ≤ 2 := by
  unfold spectralGap
  rcases isEmpty_or_nonempty { f : V → ℝ // ∑ v : V, f v * ↑(G.degree v) = 0 ∧ f ≠ 0 } with h | h;
  · simp
  · let h' := h
    obtain ⟨f⟩ := h -- why does h disappear after obtain?
    exact ciInf_le_of_le (α := ℝ) (BddBelow_range_R G h') f (R_le_two G f)

end section
