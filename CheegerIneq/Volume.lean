import Mathlib.Combinatorics.SimpleGraph.LapMatrix

open BigOperators Finset

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]


def vol (s : Finset V) : ℕ := ∑ v ∈ s, G.degree v

theorem vol_univ [DecidableEq V] (s : Finset V) : vol G univ = vol G s + vol G sᶜ := (sum_add_sum_compl s _).symm

theorem vol_singleton (v : V) : vol G {v} = G.degree v := sum_singleton _ v

theorem vol_compl [DecidableEq V] (s : Finset V) : vol G sᶜ = vol G univ - vol G s := by
  rw [vol_univ G s, add_tsub_cancel_left]

theorem vol_monotone {s t : Finset V} (h : s ⊆ t) : vol G s ≤ vol G t := sum_le_sum_of_subset h

theorem vol_univ_le_two_mul_max [DecidableEq V] (s : Finset V) : vol G univ ≤ 2 * max (vol G s) (vol G sᶜ) := by
  cases max_cases (vol G s) (vol G sᶜ) with
  | inl h₁ => rw [h₁.1, vol_univ G s, two_mul]; rel [h₁.2]
  | inr h₂ => rw [h₂.1, vol_univ G s, two_mul]; rel [h₂.2]

theorem vol_empty : vol G ∅ = 0 := sum_empty

lemma degree_le_vol_complement [DecidableEq V] (u : V) : G.degree u ≤ vol G {u}ᶜ := by
  calc
    _ = ∑ v ∈ G.neighborFinset u, 1 := by simp
    _ ≤ ∑ v ∈ G.neighborFinset u, G.degree v := by gcongr; rename_i h; rw [Nat.succ_le_iff, SimpleGraph.degree_pos_iff_exists_adj]; use u; rw [SimpleGraph.mem_neighborFinset] at h; exact G.adj_symm h
    _ ≤ ∑ v ∈ {u}ᶜ, G.degree v := by apply Finset.sum_le_sum_of_subset; simp
