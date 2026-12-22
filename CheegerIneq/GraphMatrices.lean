import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic.Ring

open Finset Matrix SimpleGraph

-- Sum over ordered adjacent pairs, counting each edge in both orientations.
macro "∑ " i:ident " ∼[" g:term "] " j:ident ", " body:term:67 : term =>
  `(∑ ($i:ident) ($j:ident) with ($g).Adj $i $j, $body)

variable {V α : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] [Fintype V]

theorem dotProduct_mulVec_degMatrix_add_adjMatrix [Field α] [CharZero α] (f : V → α) :
    f ⬝ᵥ (G.degMatrix α + G.adjMatrix α) *ᵥ f =
      (∑ u ∼[G] v, (f u + f v) ^ 2) / 2 := by
  have hD : G.degMatrix α = G.lapMatrix α + G.adjMatrix α := by
    rw [lapMatrix, sub_add_cancel]
  rw [hD, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
    ← toLinearMap₂'_apply', lapMatrix_toLinearMap₂', dotProduct_mulVec_adjMatrix,
    sum_filter, sum_product]
  simp_rw [sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> ring


noncomputable def SimpleGraph.normalizedLapMatrix : Matrix V V ℝ :=
  let S := diagonal fun v ↦ (Real.sqrt (G.degree v : ℝ))⁻¹
  S * G.lapMatrix ℝ * S
