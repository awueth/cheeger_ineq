import Mathlib.Combinatorics.Simplegraph.Maps
import Mathlib.Combinatorics.Simplegraph.Finite

open SimpleGraph

variable {V W : Type*} (G : SimpleGraph V) (G' : SimpleGraph W)

variable [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel G'.Adj]

theorem asdf (f : G ≃g G') (v : V) : G.degree v = G'.degree (f v) := by
  unfold degree
  apply Finset.card_bijective f
  · exact RelIso.bijective f
  · intro w
    simp only [mem_neighborFinset, f.map_adj_iff]
