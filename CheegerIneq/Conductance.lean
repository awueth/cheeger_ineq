import CheegerIneq.Cut
import CheegerIneq.Volume


variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable section

def conductance (s : Finset V) : NNReal :=
  if s.Nonempty ∧ s ⊂ Finset.univ then |∂ G s| / min (vol G s) (vol G sᶜ) else 1

theorem conductance_le_one (s : Finset V) : |∂ G s| / min (vol G s) (vol G sᶜ) ≤ (1 : ℝ) := by
  apply div_le_one_of_le₀ _ (by positivity)
  wlog h : vol G s ≤ vol G sᶜ
  · rw [cut_compl, min_comm]
    conv in vol G s => rw [← compl_compl s]
    conv at h in vol G s => rw [← compl_compl s]
    exact this G sᶜ (le_of_lt (not_le.mp h))
  · rw [Nat.cast_le, min_eq_left h]
    unfold Rel.interedges vol SimpleGraph.degree
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x ↦ x.1) (t := s)
      (fun _ hx ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1)]
    apply Finset.sum_le_sum
    intro v hv
    simp_rw [Finset.filter_filter]
    have h {v : V} {s : Finset V} (hv : v ∈ s) : Finset.filter (fun a ↦ G.Adj a.1 a.2 ∧ a.1 = v) (s ×ˢ sᶜ) = {v} ×ˢ Finset.filter (G.Adj v) sᶜ := by aesop
    rw [h hv, Finset.card_product, Finset.card_singleton, one_mul, SimpleGraph.neighborFinset_eq_filter]
    gcongr
    simp

def minConductance : NNReal :=
  (Finset.univ (α := V)).powerset.inf' (Finset.univ.powerset_nonempty) (conductance G)

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem minConductance_eq_zero_of_degree_zero {v : V} (hd : G.degree v = 0) (hc : 1 < Fintype.card V) :
    minConductance G = 0 := by
  unfold minConductance
  simp
  refine nonpos_iff_eq_zero.mp ?_
  refine Finset.inf'_le_of_le (conductance G) (Finset.mem_univ {v}) ?_
  have h : {v} ⊂ Finset.univ := by
    refine (Finset.ssubset_iff_of_subset (Finset.subset_univ {v})).mpr ?_
    simp_rw [Finset.mem_singleton, ← ne_eq, Finset.mem_univ, true_and]
    exact Fintype.exists_ne_of_one_lt_card hc v
  simp [conductance, vol, h]
  aesop

end section
