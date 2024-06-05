import CheegerIneq.Basic

open SimpleGraph

variable {V W : Type*} (G : SimpleGraph V) (G' : SimpleGraph W)

variable [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel G'.Adj]

theorem asdf (f : G ≃g G') (v : V) : G.degree v = G'.degree (f v) := by
  unfold degree
  apply Finset.card_bijective f
  · exact RelIso.bijective f
  · intro w
    simp_rw [mem_neighborFinset, f.map_adj_iff]

theorem asdf' (f : G ≃g G') : gap G = gap G' := by
  unfold gap
  refine Equiv.iInf_congr ?e ?_
  ·  exact {
    toFun := fun g => ⟨(fun v : W => g.1 (f.symm v)), by sorry⟩,
    invFun := fun g => ⟨(fun v : V => g.1 (f v)), by sorry⟩
    left_inv := by simp [Function.LeftInverse],
    right_inv := by simp [Function.RightInverse, Function.LeftInverse];
    }
  · intro g
    simp
    sorry

variable [DecidableEq V] [DecidableEq W]

theorem asdf'' (f : G ≃g G') : minConductance G = minConductance G' := by
  sorry

variable {n : ℕ} (hc : Fintype.card V = n)

#check G.overFinIso hc
