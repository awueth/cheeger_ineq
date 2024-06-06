import CheegerIneq.Conductance
import CheegerIneq.SpectralGap

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

variable [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel G'.Adj]

variable [DecidableEq V] [DecidableEq W]

theorem Iso.map_degree_eq_degree (f : G ≃g G') (v : V) : G'.degree (f v) = G.degree v := by
  rw [degree, eq_comm]
  apply Finset.card_bijective f
  · exact RelIso.bijective f
  · intro w
    simp_rw [mem_neighborFinset, f.map_adj_iff]

theorem Iso.map_volume_eq_volume (f : G ≃g G') (s : Finset V) : volume G' (s.map f) = volume G s := by
  simp [volume, Iso.map_degree_eq_degree]

theorem gap_equiv (f : G ≃g G') : gap G' = gap G := by
  unfold gap
  refine Equiv.iInf_congr ?e ?_
  · have h₁ {g : W → ℝ} (h : ∑ w : W, g w * G'.degree w = 0) :
        ∑ v : V, (fun v ↦ g (f v)) v * ↑(G.degree v) = 0 := by
      simp_rw [← Iso.map_degree_eq_degree f]
      rw [Fintype.sum_equiv (f : V ≃ W) (fun v => g (f v) * G'.degree (f v)) (fun w => g w * G'.degree w)]
      · exact h
      · simp
    have h₂ {g : V → ℝ} (h : ∑ v : V, g v * G.degree v = 0) :
        ∑ w : W, (fun v ↦ g (f.symm v)) w * ↑(G'.degree w) = 0 := by
      simp_rw [← Iso.map_degree_eq_degree f.symm]
      rw [Fintype.sum_equiv (f.symm : W ≃ V) (fun w => g (f.symm w) * G.degree (f.symm w)) (fun w => g w * G.degree w)]
      · exact h
      · simp
    exact {
    toFun := fun g => ⟨(fun v : V => g.1 (f v)), sorry⟩, -- h₁ g.2
    invFun := fun g => ⟨(fun w : W => g.1 (f.symm w)), sorry⟩ -- h₂ g.2
    left_inv := by simp [Function.LeftInverse],
    right_inv := by simp [Function.RightInverse, Function.LeftInverse];
    }
  · intro g
    simp_rw [R, Finset.univ_product_univ, Equiv.coe_fn_mk]
    congr
    · apply Finset.sum_bijective (f.prodCongr f)
      · exact Equiv.bijective (f.prodCongr _)
      · simp [f.map_adj_iff]
      · simp
    · apply Finset.sum_equiv f
      · simp
      · intro v _
        simp_rw [EquivLike.coe_coe, Iso.map_degree_eq_degree f v]

variable {α : Type*} [Fintype α] [DecidableEq α] {β : Type*} [Fintype β] [DecidableEq β]

theorem Finset.map_compl_eq_compl_map  (f : α ≃ β) (s : Finset α) :
    (s.map f)ᶜ = sᶜ.map f.toEmbedding := by
  apply Finset.coe_injective
  simp only [coe_compl, coe_map, Equiv.coe_toEmbedding]
  exact Eq.symm (Equiv.image_compl f ↑s)

theorem Finset.map_cut_eq_cut_map (f : G ≃g G') (s : Finset V) :
    cut G' (s.map f) = cut G s := by
  rw [eq_comm, cut, cut]
  apply Finset.card_bijective (f.prodCongr f)
  · exact Equiv.bijective (f.prodCongr _)
  · simp [f.map_adj_iff]

theorem Iso.map_conductance_eq_conductance (f : G ≃g G') (s : Finset V) :
    conductance G' (s.map f) = conductance G s := by
  unfold conductance
  congr
  · simp
  · sorry
  · exact Finset.map_cut_eq_cut_map f s
  · exact Iso.map_volume_eq_volume f s
  · rw [Finset.map_compl_eq_compl_map]
    exact Iso.map_volume_eq_volume f sᶜ

theorem minConductance_equiv (f : G ≃g G') : minConductance G' = minConductance G := by
  unfold minConductance
  have h : Finset.univ.powerset = Finset.map (f : V ≃ W).finsetCongr.toEmbedding Finset.univ.powerset := by
    simp_rw [Finset.powerset_univ, Finset.map_univ_equiv]
  simp_rw [h, Finset.inf'_map]
  congr
  funext s
  simp [Iso.map_conductance_eq_conductance f s]


variable {n : ℕ} (hc : Fintype.card V = n)

#check G.overFinIso hc
