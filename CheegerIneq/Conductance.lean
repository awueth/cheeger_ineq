import CheegerIneq.Cut
import CheegerIneq.Volume


variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable section

def conductance (s : Finset V) : NNReal := if s.Nonempty ∧ s ⊂ Finset.univ then cut G s / min (volume G s) (volume G sᶜ) else 1

theorem asdf (s : Finset V) : cut G s / min (volume G s) (volume G sᶜ) ≤ 1 := by
  apply Nat.div_le_of_le_mul
  rw [mul_one] --, le_min_iff]
  wlog h : volume G s ≤ volume G sᶜ
  · rw [cut_compl, min_comm]
    conv_rhs => arg 2; rw [← compl_compl s]
    apply this G sᶜ
    push_neg at h
    apply le_of_lt at h
    simp [h]
  · rw [min_eq_left h]
    unfold cut
    /-
    have h (s' : Finset V) : (Finset.univ.filter (fun e : V × V ↦ G.Adj e.1 e.2 ∧ e.1 ∈ s ∧ e.2 ∉ s)).card ≤ (s.filter (fun v ↦ 1 ≤ G.degree v)).card := by
      apply Finset.card_le_card_of_inj_on (fun x ↦ x.1)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp, Prod.forall]
        intro u v ha hu _
        simp only [hu, true_and]
        apply Nat.succ_le_of_lt
        unfold SimpleGraph.degree
        apply Finset.card_pos.mpr
        unfold Finset.Nonempty
        use v
        simp [SimpleGraph.adj_comm, ha]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_imp]
        intro x _ _ _
        intro y _ _ _
      -/
    rw [Finset.card_eq_sum_ones]
    calc
      _ = ∑ (u ∈ s) (v ∈ sᶜ) with G.Adj u v, 1 := by simp
      _ ≤ ∑ v ∈ s with 1 ≤ G.degree v, G.degree v := by sorry
      _ ≤ ∑ v ∈ s, G.degree v := by sorry
      _ = volume G s := by rw [volume]

def minConductance : NNReal :=
  (Finset.powerset (Finset.univ : Finset V)).inf' (Finset.powerset_nonempty Finset.univ) (conductance G)

end section
