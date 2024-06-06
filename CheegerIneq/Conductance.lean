import CheegerIneq.Cut
import CheegerIneq.Volume


variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable section

def conductance (s : Finset V) : NNReal := if s.Nonempty ∧ s ⊂ Finset.univ then cut G s / min (volume G s) (volume G sᶜ) else 1

theorem conductance_le_one (s : Finset V) : cut G s / min (volume G s) (volume G sᶜ) ≤ (1 : ℝ) := by
  apply div_le_one_of_le _ (by positivity)
  wlog h : volume G s ≤ volume G sᶜ
  · rw [cut_compl, min_comm]
    conv_rhs => arg 1; arg 2; rw [← compl_compl s]
    apply this G sᶜ
    push_neg at h
    apply le_of_lt at h
    simp [h]
  · rw [Nat.cast_le, min_eq_left h]
    unfold cut
    rw [Finset.card_eq_sum_ones]
    calc
      _ = ∑ (u ∈ s) (v ∈ sᶜ) with G.Adj u v, 1 := by simp
      _ ≤ ∑ v ∈ s with 1 ≤ G.degree v, G.degree v := by sorry
      _ ≤ ∑ v ∈ s, G.degree v := by sorry
      _ = volume G s := by rw [volume]

def minConductance : NNReal :=
  (Finset.powerset (Finset.univ : Finset V)).inf' (Finset.powerset_nonempty Finset.univ) (conductance G)

end section
