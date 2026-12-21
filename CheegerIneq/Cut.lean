import Mathlib.Combinatorics.SimpleGraph.Density

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

notation:max "|∂" G:arg s:arg "|" => Finset.card (Rel.interedges (SimpleGraph.Adj G) s sᶜ)

theorem cut_compl (s : Finset V) : |∂ G s| = |∂ G sᶜ| := by
  let := G.symm
  rw [Rel.card_interedges_comm s sᶜ, compl_compl s]
