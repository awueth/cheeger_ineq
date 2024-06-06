import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import CheegerIneq.Misc

open BigOperators Finset Matrix

variable {V : Type*}  [DecidableEq V] [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def cut (s : Finset V) : ℕ := ((s ×ˢ sᶜ).filter (fun e : V × V ↦ G.Adj e.1 e.2)).card

theorem cut_alt (s : Finset V) :
    cut G s = (filter (fun e : V × V ↦ G.Adj e.1 e.2 ∧ e.2 ∈ s ∧ e.1 ∉ s) univ).card := by
  unfold cut
  apply Finset.card_bijective Prod.swap
  · exact Prod.swap_bijective
  · sorry --simp [G.adj_comm]

theorem cut_compl (s : Finset V) : cut G s = cut G sᶜ := by
  sorry
  --rw [cut, cut_alt]
  --simp_rw [mem_compl, Decidable.not_not, And.comm]
