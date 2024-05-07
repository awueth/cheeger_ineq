import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import CheegerIneq.Cut
import CheegerIneq.Volume

open BigOperators Finset Matrix

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (hV : 1 < Fintype.card V )
variable (G : SimpleGraph V) [DecidableRel G.Adj] (hd : ∀ v : V, 0 < G.degree v)


section preliminaries

noncomputable abbrev R (f : V → ℝ) : ℝ := (∑ (u : V) (v : V) with G.Adj u v, (f u - f v) ^ 2) / (2 * ∑ v, f v^2 * G.degree v)

theorem R_pos (f : V → ℝ) : 0 ≤ R G f := by positivity
  /-
  unfold R
  apply div_nonneg
  · apply sum_nonneg
    simp [sq_nonneg]
  · apply mul_nonneg (zero_le_two);
    apply sum_nonneg
    intro _ _
    apply mul_nonneg
    · apply sq_nonneg
    · apply Nat.cast_nonneg
  -/

noncomputable def gap : ℝ :=
  ⨅ f : {f : V → ℝ // ∑ v, f v * G.degree v = 0}, R G f

noncomputable def conductance (s : Finset V) : NNReal := cut G s / min (volume G s) (volume G sᶜ)

noncomputable def minConductance : NNReal := (Finset.powerset (Finset.univ : Finset V)).inf'
  (Finset.powerset_nonempty univ) (conductance G)

end preliminaries


noncomputable def gLow (s : Finset V) : V → ℝ :=
  (volume G univ : V → ℝ) * (Set.indicator s 1) - (volume G s : V → ℝ)

theorem sum_gLow_mul_degree (s : Finset V) : ∑ v : V, gLow G s v * G.degree v = 0 := by
  simp only [gLow, Pi.natCast_def, Pi.sub_apply, Pi.mul_apply, sub_mul, sum_sub_distrib]
  simp_rw [mul_assoc ((volume G univ) : ℝ) (s.toSet.indicator 1 ?x) ((G.degree ?x) : ℝ), ← mul_sum]
  apply sub_eq_zero.2
  simp only [Set.indicator_apply, mem_coe, Pi.one_apply, ite_mul, one_mul, zero_mul, sum_ite_mem,
    univ_inter, ← Nat.cast_sum]
  rw [← volume, ← volume, mul_comm]

theorem one (s : Finset V) :
    ∑ (u : V) (v : V) with G.Adj u v, (gLow G s u - gLow G s v) ^ 2 = 2 * (volume G univ : ℝ) ^ 2 * cut G s := by
  simp only [univ_product_univ, gLow, Pi.natCast_def, Pi.sub_apply, Pi.mul_apply,
    sub_sub_sub_cancel_right]
  conv_lhs => arg 2; intro x; rw [← mul_sub, mul_pow]
  rw [← mul_sum]
  simp [Set.indicator_apply]
  have h (u v : V) : ((if u ∈ s then (1 : ℝ) else 0) - if v ∈ s then 1 else 0) ^ 2
      = (if (u ∈ s ∧ v ∉ s) ∨ (v ∈ s ∧ u ∉ s) then 1 else 0) := by aesop
  conv_lhs => arg 2; arg 2; intro x; rw [h, ite_or]; rfl; tactic => aesop
  rw [sum_add_distrib]
  simp only [sum_boole, Finset.filter_filter]
  rw [← cut, ← cut_alt]
  ring

theorem two (s : Finset V) :
    ∑ v, (gLow G s v) ^ (2 : ℕ) * G.degree v = (volume G univ) * (volume G s) * (volume G sᶜ) := by
  simp only [gLow, Pi.natCast_def, Pi.sub_apply, Pi.mul_apply, Set.indicator_apply, mem_coe,
    Pi.one_apply, mul_ite, mul_one, mul_zero]
  simp only [sub_sq', ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_ite,
    mul_zero, ite_mul, zero_mul, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, sum_ite_mem,
    univ_inter, ← mul_sum]
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← volume, ← volume, volume_univ G s, Nat.cast_add]
  ring

theorem three (s : Finset V) : R G (gLow G s) ≤  2 * (conductance G s : ℝ) := by
  rw [R, one G s, two G s]
  calc
    2 * ↑(volume G univ) ^ 2 * ↑(cut G s) / (2 * (↑(volume G univ) * ↑(volume G s) * ↑(volume G sᶜ)))
      ≤ (volume G univ : ℝ) * ↑(cut G s) / (↑(volume G s) * ↑(volume G sᶜ)) := by apply calc_helper1
    _ = ↑(volume G univ) * ↑(cut G s) / (max (volume G s) (volume G sᶜ) * min (volume G s) (volume G sᶜ)) := by simp only [Nat.cast_max, Nat.cast_min, max_mul_min]
    _ ≤ ↑(2 * max (volume G s) (volume G sᶜ)) * ↑(cut G s) / (max (volume G s) (volume G sᶜ) * min (volume G s) (volume G sᶜ)) := by gcongr; exact volume_univ_le_max G s
    _ ≤ 2 * (cut G s) / min (volume G s) (volume G sᶜ) := by simp only [Nat.cast_mul, Nat.cast_ofNat, calc_helper2]
    _ = 2 * conductance G s := by rw [mul_div_assoc]; simp [conductance];

theorem four : gap G ≤ 2 * (minConductance G : ℝ) := by
  obtain ⟨s, _, h⟩ := Finset.exists_mem_eq_inf' (Finset.powerset_nonempty univ) (conductance G)

  have hBdd : BddBelow (Set.range fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0} ↦ R G ↑f) := by
    simp only [BddBelow, Set.nonempty_def]
    use 0;
    simp only [lowerBounds, Set.mem_range, Subtype.exists, exists_prop, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, Set.mem_setOf_eq]
    intro f _
    exact R_pos G f
  have hmem :
      R G (gLow G s) ∈ (Set.range fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0} ↦ R G ↑f) := by
    simp only [Set.mem_range, Subtype.exists, exists_prop]
    use gLow G s
    constructor
    · exact sum_gLow_mul_degree G s
    · rfl

  calc
    gap G ≤ R G (gLow G s) := by rw [gap]; apply csInf_le hBdd hmem;
    _ ≤ 2 * (conductance G s) := by simp_rw [three G s]
    _ = 2 * (minConductance G : ℝ) := by rw [minConductance, h]
