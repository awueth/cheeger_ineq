import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.PosDef

open BigOperators Finset Matrix SimpleGraph

variable  {V α : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq V] [Fintype V] [NonAssocSemiring α]

theorem dotProduct_mulVec_adjMatrix_new (f : V → α) (g : V → α) :
    f ⬝ᵥ G.adjMatrix α *ᵥ g = ∑ (u : V) (v : V) with G.Adj u v, f u * g v := sorry

theorem dotProduct_mulVec_degMatrix_new (f : V → α) (g : V → α) :
    f ⬝ᵥ G.degMatrix α *ᵥ g = ∑ v, G.degree v * (f v * g v) := sorry

theorem dotProduct_mulVec_lapMatrix_new [Field α] [CharZero α] (f : V → α) :
    f ⬝ᵥ G.lapMatrix α *ᵥ f = (∑ (u : V) (v : V) with G.Adj u v, (f u - f v) ^ 2) / 2 := sorry

theorem dotProduct_mulVec_degMatrix_add_adjMatrix [Field α] [CharZero α] (f : V → α) :
    f ⬝ᵥ (G.degMatrix α + G.adjMatrix α) *ᵥ f = (∑ (u : V) (v : V) with G.Adj u v, (f u + f v) ^ 2) / 2 := by
  set D := G.degMatrix α
  set A := G.adjMatrix α
  calc
    _ = f ⬝ᵥ D *ᵥ f + f ⬝ᵥ A *ᵥ f := by rw [add_mulVec, dotProduct_add]
    _ = ∑ v, G.degree v * (f v) ^ 2 + ∑ (u : V) (v : V) with G.Adj u v, f u * f v := sorry
    _ = ∑ u, (∑ v with G.Adj u v, (f v) ^ 2) + ∑ (u : V) (v : V) with G.Adj u v, f u * f v := sorry
    _ = ∑ (u : V) (v : V) with G.Adj u v, (f v) ^ 2 + ∑ (u : V) (v : V) with G.Adj u v, f u * f v := sorry
    _ = ∑ (u : V) (v : V) with G.Adj u v, ((f v) ^ 2 + f u * f v) := by rw [← sum_add_distrib]
    _ = (∑ (u : V) (v : V) with G.Adj u v, ((f v) ^ 2 + f u * f v) + ∑ (u : V) (v : V) with G.Adj u v, ((f v) ^ 2 + f u * f v)) / 2 := by rw [add_self_div_two]
    _ = (∑ (u : V) (v : V) with G.Adj u v, ((f u) ^ 2 + f v * f u) + ∑ (u : V) (v : V) with G.Adj u v, ((f v) ^ 2 + f u * f v)) / 2 := sorry-- by conv_lhs => enter [1,1,1]; args; intro x; args; intro u v; rw [SimpleGraph.adj_comm];
    _ = (∑ (u : V) (v : V) with G.Adj u v, (f u + f v) ^ 2) / 2 := by rw [← sum_add_distrib]; congr; ext; ring

theorem posSemidef_degMatrix [CommRing α] [PartialOrder α] [StarRing α] [StarOrderedRing α] :
    PosSemidef (G.degMatrix α) := sorry

theorem posSemidef_degMatrix_add_adjMatrix [CommRing α] [PartialOrder α] [StarRing α] [StarOrderedRing α] :
    PosSemidef (G.degMatrix α) := sorry
