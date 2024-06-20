import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Data.Set.Card
import CheegerIneq.Misc

open BigOperators Finset Matrix

variable {V : Type*}  [DecidableEq V] [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev cut (s : Finset V) : ℕ := (Rel.interedges G.Adj s sᶜ).card

theorem cut_compl (s : Finset V) : cut G s = cut G sᶜ := by
  simp [cut, Rel.card_interedges_comm (G.symm) s sᶜ]
