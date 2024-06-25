import Mathlib.Combinatorics.SimpleGraph.Density

variable {V : Type*}  [DecidableEq V] [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

-- abbrev cut (s : Finset V) : ℕ := (Rel.interedges G.Adj s sᶜ).card

-- how to get rid of ×
notation:max "|∂" G:100 "×" s:100 "|" => Finset.card (Rel.interedges (SimpleGraph.Adj G) s sᶜ)

variable (s : Finset V)

#check ↑|∂ G × s|

theorem cut_compl (s : Finset V) : |∂ G × s| = |∂ G × sᶜ| := by
  rw [Rel.card_interedges_comm (G.symm) s sᶜ, compl_compl s]
