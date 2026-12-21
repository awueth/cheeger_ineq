import CheegerIneq.Conductance
import CheegerIneq.SpectralGap
import Mathlib.Data.Finset.Image

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

variable [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel G'.Adj]

variable [DecidableEq V] [DecidableEq W]

theorem Iso.map_degree_eq_degree (f : G ≃g G') (v : V) : G'.degree (f v) = G.degree v := by
  rw [degree, eq_comm]
  apply Finset.card_bijective f (RelIso.bijective f)
  intro w
  simp_rw [mem_neighborFinset, f.map_adj_iff]

theorem Iso.map_vol_eq_vol (f : G ≃g G') (s : Finset V) : vol G' (s.map f) = vol G s := by
  unfold vol
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ ↦ Iso.map_degree_eq_degree f v

theorem sum_fun_mul_degree_map (e : G ≃g G') (g : W → ℝ) : ∑ w : W, g w * G'.degree w = ∑ v : V, g (e v) * G.degree v := by
  simp_rw [← Iso.map_degree_eq_degree e]
  rw [Fintype.sum_equiv (e : V ≃ W) (fun v => g (e v) * G'.degree (e v)) (fun w => g w * G'.degree w)]
  intro v
  rfl

theorem important (f : G ≃g G') : ⇑f ∘ ⇑f.symm = id := by
  funext w
  simp

theorem important' (f : G ≃g G') : ⇑f.symm ∘ ⇑f = id := by
  funext w
  simp

def myEquiv (e : G ≃g G') :
    { f : W → ℝ // ∑ v : W, f v * ↑(G'.degree v) = 0 ∧ f ≠ 0 } ≃ { f : V → ℝ // ∑ v : V, f v * ↑(G.degree v) = 0 ∧ f ≠ 0 } :=
  {
    toFun := fun g =>
      ⟨g.1 ∘ e.toEquiv, ⟨by simp [← sum_fun_mul_degree_map e g, g.2.1], by rw [ne_eq, ← e.eq_comp_symm g.1 (0 : V → ℝ), Pi.zero_comp]; exact g.2.2⟩⟩,
    invFun := fun g =>
      ⟨g.1 ∘ e.symm.toEquiv, ⟨by simp [← sum_fun_mul_degree_map e.symm g, g.2.1], by rw [ne_eq, ← e.symm.eq_comp_symm g.1 (0 : W → ℝ), Pi.zero_comp]; exact g.2.2⟩⟩
    left_inv := by simp [Function.LeftInverse, Function.comp_assoc],
    right_inv := by simp [Function.RightInverse, Function.LeftInverse, Function.comp_assoc]
  }
theorem extracted (f : G ≃g G') (x : { f : W → ℝ // ∑ v : W, f v * ↑(G'.degree v) = 0 ∧ f ≠ 0 }) :
    R G ((myEquiv f) x) = R G' x := by
  simp_rw [R, Finset.univ_product_univ]
  congr
  · apply Finset.sum_bijective (f.prodCongr f)
    · exact Equiv.bijective (f.prodCongr _)
    · simp [f.map_adj_iff]
    · simp [myEquiv]
  · apply Finset.sum_equiv f
    · simp
    · intro v _
      rw [← Iso.map_degree_eq_degree f v]
      rfl

theorem gap_equiv (f : G ≃g G') : gap G' = gap G := by
  unfold gap
  refine Equiv.iInf_congr (myEquiv f) ?_
  exact fun x ↦ extracted f x

variable {α : Type*} [Fintype α] [DecidableEq α] {β : Type*} [Fintype β] [DecidableEq β]

theorem Finset.map_compl_eq_compl_map  (f : α ≃ β) (s : Finset α) :
    (s.map f)ᶜ = sᶜ.map f.toEmbedding := by
  apply Finset.coe_injective
  simp only [coe_compl, coe_map, Equiv.coe_toEmbedding]
  exact Eq.symm (Equiv.image_compl f ↑s)

theorem Finset.map_cut_eq_cut_map (f : G ≃g G') (s : Finset V) :
    |∂ G' (s.map f)| = |∂ G s| := by
  rw [eq_comm]
  apply Finset.card_bijective (f.prodCongr f)
  · exact Equiv.bijective (f.prodCongr _)
  · simp [Rel.interedges, f.map_adj_iff]

theorem Iso.map_conductance_eq_conductance (f : G ≃g G') (s : Finset V) :
    conductance G' (s.map f) = conductance G s := by
  unfold conductance
  congr
  · simp
  · rw [eq_iff_iff, ← Finset.map_univ_equiv (f : V ≃ W)]
    exact s.map_ssubset_map (f := (f : V ↪ W)) (t := Finset.univ)
  · exact Finset.map_cut_eq_cut_map f s
  · exact Iso.map_vol_eq_vol f s
  · rw [Finset.map_compl_eq_compl_map]
    exact Iso.map_vol_eq_vol f sᶜ

theorem minConductance_equiv (f : G ≃g G') : minConductance G' = minConductance G := by
  unfold minConductance
  have h : Finset.univ.powerset = Finset.map (f : V ≃ W).finsetCongr.toEmbedding Finset.univ.powerset := by
    simp_rw [Finset.powerset_univ, Finset.map_univ_equiv]
  simp_rw [h, Finset.inf'_map]
  congr
  funext s
  simp [Iso.map_conductance_eq_conductance f s]
