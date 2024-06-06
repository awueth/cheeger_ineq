import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import CheegerIneq.Misc

open BigOperators Finset Matrix

variable {V : Type*}  [DecidableEq V] [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def cut (s : Finset V) : ℕ := (filter (fun e : V × V ↦ G.Adj e.1 e.2 ∧ e.1 ∈ s ∧ e.2 ∉ s) univ).card

theorem cut_alt (s : Finset V) :
    cut G s = (filter (fun e : V × V ↦ G.Adj e.1 e.2 ∧ e.2 ∈ s ∧ e.1 ∉ s) univ).card := by
  unfold cut
  apply Finset.card_bijective Prod.swap
  · exact Prod.swap_bijective
  · simp [G.adj_comm]

theorem cut_complement (s : Finset V) : cut G s = cut G sᶜ := by
  rw [cut, cut_alt]
  simp_rw [mem_compl, Decidable.not_not, And.comm]
