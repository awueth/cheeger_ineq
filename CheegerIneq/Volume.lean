import Mathlib.Combinatorics.SimpleGraph.LapMatrix

open BigOperators Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]


def volume (s : Finset V) : ℕ := ∑ v in s, G.degree v

theorem volume_univ (s : Finset V) : volume G univ = volume G s + volume G sᶜ := by
  unfold volume
  rw [← sum_add_sum_compl s]

theorem volume_singleton (v : V) : volume G {v} = G.degree v := by
  simp [volume]

theorem volume_compl (s : Finset V) : volume G sᶜ = volume G univ - volume G s := by
  rw [volume_univ G s, add_tsub_cancel_left]

theorem volume_monotone {s t : Finset V} (h : s ⊆ t) : volume G s ≤ volume G t := by
  unfold volume
  exact sum_le_sum_of_subset h

theorem volume_univ_le_max (s : Finset V) : volume G univ ≤ 2 * max (volume G s) (volume G sᶜ) := by
    cases max_cases (volume G s) (volume G sᶜ) with
    | inl h₁ => rw [h₁.1, volume_univ G s, two_mul]; rel [h₁.2]
    | inr h₂ => rw [h₂.1, volume_univ G s, two_mul]; rel [h₂.2]

theorem volume_empty : volume G ∅ = 0 := by rw [volume, sum_empty]
