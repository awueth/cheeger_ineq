import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import CheegerIneq.Misc

open BigOperators Finset Matrix

variable {V : Type*}  [DecidableEq V] [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def cut (s : Finset V) : ℕ := ((s ×ˢ sᶜ).filter (fun e : V × V ↦ G.Adj e.1 e.2)).card

/-
theorem cut_alt (s : Finset V) :
    cut G s = (filter (fun e : V × V ↦ G.Adj e.1 e.2 ∧ e.2 ∈ s ∧ e.1 ∉ s) univ).card := by
  unfold cut
  apply Finset.card_bijective Prod.swap
  · exact Prod.swap_bijective
  · sorry --simp [G.adj_comm]
-/

theorem cut_alt (s : Finset V) :
    cut G s = ((sᶜ ×ˢ s).filter (fun e : V × V ↦ G.Adj e.1 e.2)).card := by
  unfold cut
  apply Finset.card_bijective Prod.swap
  · exact Prod.swap_bijective
  · simp_rw [mem_filter, mem_product, mem_compl, Prod.fst_swap, Prod.snd_swap, And.comm,
    G.adj_comm, implies_true]

theorem cut_compl (s : Finset V) : cut G s = cut G sᶜ := by
  rw [cut, cut_alt, compl_compl]
