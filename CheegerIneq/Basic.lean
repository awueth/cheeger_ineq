import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import CheegerIneq.Cut
import CheegerIneq.Volume
import Mathlib.Data.FinEnum
import Mathlib.Data.Fin.Tuple.Sort

open BigOperators Finset Matrix

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable section

section preliminaries

abbrev R (f : V → ℝ) : ℝ := (∑ (u : V) (v : V) with G.Adj u v, (f u - f v) ^ 2) / (2 * ∑ v, f v^2 * G.degree v)

theorem R_pos (f : V → ℝ) : 0 ≤ R G f := by positivity

-- Forgot to impose f ≠ 0
def gap : ℝ := ⨅ f : {f : V → ℝ // ∑ v, f v * G.degree v = 0}, R G f

theorem gap_exists : ∃ f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0}, R G f = gap G := by
  unfold gap
  sorry

def conductance (s : Finset V) : NNReal := cut G s / min (volume G s) (volume G sᶜ)

def minConductance : NNReal :=
  (Finset.powerset (Finset.univ : Finset V)).inf' (Finset.powerset_nonempty univ) (conductance G)

end preliminaries


noncomputable section easy

def gLow (s : Finset V) : V → ℝ :=
  (volume G univ : V → ℝ) * (Set.indicator s 1) - (volume G s : V → ℝ)

theorem sum_gLow_mul_degree_eq_zero (s : Finset V) :
    ∑ v : V, gLow G s v * G.degree v = 0 := by
  simp only [gLow, Pi.natCast_def, Pi.sub_apply, Pi.mul_apply, sub_mul, sum_sub_distrib]
  simp_rw [mul_assoc ((volume G univ) : ℝ) (s.toSet.indicator 1 ?x) ((G.degree ?x) : ℝ), ← mul_sum]
  apply sub_eq_zero.2
  simp only [Set.indicator_apply, mem_coe, Pi.one_apply, ite_mul, one_mul, zero_mul, sum_ite_mem,
    univ_inter, ← Nat.cast_sum]
  rw [← volume, ← volume, mul_comm]

theorem R_numerator (s : Finset V) :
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

theorem R_denominator (s : Finset V) :
    ∑ v, (gLow G s v) ^ (2 : ℕ) * G.degree v = (volume G univ) * (volume G s) * (volume G sᶜ) := by
  simp only [gLow, Pi.natCast_def, Pi.sub_apply, Pi.mul_apply, Set.indicator_apply, mem_coe,
    Pi.one_apply, mul_ite, mul_one, mul_zero]
  simp only [sub_sq', ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_ite,
    mul_zero, ite_mul, zero_mul, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, sum_ite_mem,
    univ_inter, ← mul_sum]
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← volume, ← volume, volume_univ G s, Nat.cast_add]
  ring

theorem R_gLow_le_conductance (s : Finset V) : R G (gLow G s) ≤  2 * (conductance G s : ℝ) := by
  rw [R, R_numerator G s, R_denominator G s]
  calc
    2 * ↑(volume G univ) ^ 2 * ↑(cut G s) / (2 * (↑(volume G univ) * ↑(volume G s) * ↑(volume G sᶜ)))
      = (volume G univ : ℝ) * ↑(cut G s) / (↑(volume G s) * ↑(volume G sᶜ)) := calc_helper1 ..
    _ = ↑(volume G univ) * ↑(cut G s) / (max (volume G s) (volume G sᶜ) * min (volume G s) (volume G sᶜ)) := by simp_rw [Nat.cast_max, Nat.cast_min, max_mul_min]
    _ ≤ ↑(2 * max (volume G s) (volume G sᶜ)) * ↑(cut G s) / (max (volume G s) (volume G sᶜ) * min (volume G s) (volume G sᶜ)) := by
      gcongr
      exact volume_univ_le_max G s
    _ ≤ 2 * (cut G s) / min (volume G s) (volume G sᶜ) := by
      simp_rw [Nat.cast_mul, Nat.cast_ofNat]
      apply calc_helper2
      all_goals positivity
    _ = 2 * conductance G s := by simp [mul_div_assoc, conductance];

theorem cheegerEasy : gap G ≤ 2 * (minConductance G : ℝ) := by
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
    · exact sum_gLow_mul_degree_eq_zero G s
    · rfl

  calc
    gap G ≤ R G (gLow G s) := by rw [gap]; apply csInf_le hBdd hmem;
    _ ≤ 2 * (conductance G s) := by simp_rw [R_gLow_le_conductance G s]
    _ = 2 * (minConductance G : ℝ) := by rw [minConductance, h]

end easy


section hard

variable {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]

def sweep (i : Fin n) : Finset (Fin n) := {j | j ≤ i}.toFinset

theorem sweep_family_nonempty (hV : 0 < n) :
    {sweep i | i : Fin n}.toFinset.Nonempty := by
  rw [Set.toFinset_nonempty, ← Set.range, Set.range_nonempty_iff_nonempty, ← Fin.pos_iff_nonempty]
  exact hV

def minSweepConductance (hV : 0 < n) : NNReal :=
  {sweep i | i : Fin n}.toFinset.inf' (sweep_family_nonempty hV) (conductance F)

theorem minConductance_le_minSweepConductance :
    minConductance F ≤ (minSweepConductance F hV) := by
  simp_rw [minConductance.eq_1, powerset_univ, minSweepConductance, Set.mem_setOf_eq,
    le_inf'_iff, inf'_le_iff, mem_univ, true_and]
  intro s _
  use s

lemma nonempty_helper (f : Fin n → ℝ) (hV : 0 < n) :
    {i : Fin n | volume F (sweep i) ≤ (volume F univ) / 2}.toFinset.Nonempty := by
  simp_rw [Set.toFinset_nonempty, Set.nonempty_def, Set.mem_setOf_eq]
  use ⟨0, hV⟩
  /-
  have h : sweep f ⟨0, hV⟩ = ∅ := by simp_rw [sweep, Set.toFinset_eq_empty, Set.setOf_eq_empty_iff,
   not_exists, not_and, forall_apply_eq_imp_iff₂, imp_false, not_lt, Fin.le_iff_val_le_val, zero_le,
   implies_true]
  rw [h, volume_empty]
  apply zero_le
  -/
  sorry

def r (f : Fin n → ℝ) (hV : 0 < n) : Fin n :=
  {i : Fin n| volume F (sweep i) ≤ (volume F univ) / 2}.toFinset.max' (nonempty_helper F f hV)

def shift (f : Fin n → ℝ) (h : 0 < n) : Fin n → ℝ := fun i ↦ f i - f (r F f h)

theorem sum_sq_deg_le {f : Fin n → ℝ} (hf : ∑ v, f v * F.degree v = 0) :
    ∑ v : Fin n, f v ^ 2 * F.degree v ≤ ∑ v : Fin n, (shift F f hV v) ^ 2 * F.degree v := by
  simp only [shift, sub_sq', right_distrib, sub_mul, sum_add_distrib, sum_sub_distrib,
   add_sub_assoc, le_add_iff_nonneg_right, sub_nonneg]
  conv_lhs => arg 2; intro v; rw [mul_comm (2 * f v), mul_assoc, mul_assoc]
  rw [← mul_sum, ← mul_sum, hf, mul_zero, mul_zero]
  apply sum_nonneg
  intro v _
  apply mul_nonneg
  · apply sq_nonneg
  · apply Nat.cast_nonneg

theorem part1 {f : Fin n → ℝ} (hf : ∑ v, f v * F.degree v = 0) (_ : 0 < ∑ v : Fin n, f v ^ 2 * F.degree v) :
    min (R F (shift F f hV)⁺) (R F (shift F f hV)⁻) ≤ R F f := by
  set g := shift F f hV with hg

  have h1 (u v : Fin n) : (g⁺ u - g⁺ v) ^ 2 + (g⁻ u - g⁻ v) ^ 2 ≤ (f u - f v) ^ 2 := by
    calc
      _ ≤ (g u - g v) ^ 2 := by simp [posPart_sub_sq_add_negPart_sub_sq]
      _ = (f u - f v) ^ 2 := by simp_rw [hg, shift, sub_sub_sub_cancel_right]
  have h2 : ∑ v, f v ^ 2 * F.degree v ≤ ∑ v, (g⁺ v ^ 2 + g⁻ v ^ 2) * F.degree v := by
    calc
      _ ≤ ∑ v, g v ^ 2 * F.degree v := sum_sq_deg_le F hf
      _ = ∑ v, (g⁺ v - g⁻ v) ^ 2 * F.degree v := by simp_rw [Pi.posPart_apply, Pi.negPart_apply, posPart_sub_negPart]
      _ ≤ ∑ v, (g⁺ v ^ 2 + g⁻ v ^ 2) * F.degree v := by
       gcongr;
       rw [Pi.posPart_apply, Pi.negPart_apply];
       exact sub_sq_le_sq_add_sq (posPart_nonneg g _) (negPart_nonneg g _);

  calc
    _ ≤ (∑ (u : Fin n) (v : Fin n) with F.Adj u v, ((g⁺ u - g⁺ v) ^ 2) + ∑ (u : Fin n) (v : Fin n) with F.Adj u v, ((g⁻ u - g⁻ v) ^ 2)) / (2 * ∑ v, g⁺ v ^ 2 * F.degree v + 2 * ∑ v, g⁻ v ^ 2 * F.degree v) := by apply min_le_mediant'; repeat positivity;
    _ = (∑ (u : Fin n) (v : Fin n) with F.Adj u v, ((g⁺ u - g⁺ v) ^ 2 + (g⁻ u - g⁻ v) ^ 2)) / (2 * ∑ v, (g⁺ v ^ 2 + g⁻ v ^ 2) * F.degree v) := by simp_rw [← mul_add, ← sum_add_distrib, add_mul];
    _ ≤ (∑ (u : Fin n) (v : Fin n) with F.Adj u v, (f u - f v) ^ 2) / (2 * ∑ v, (g⁺ v ^ 2 + g⁻ v ^ 2) * F.degree v) := by gcongr; simp_rw [h1]
    _ ≤ (∑ (u : Fin n) (v : Fin n) with F.Adj u v, (f u - f v) ^ 2) / (2 * ∑ v, f v ^ 2 * F.degree v) := by gcongr;
    _ = R F f := rfl

variable {n : ℕ} (F : SimpleGraph (Fin (n+1))) [DecidableRel F.Adj]

lemma asdf1 (f : Fin (n+1) → ℝ) :
    ∑ i : Fin (n+1), (f i) ^ 2 * F.degree i =
    ∑ i ∈ range (n+1), (f i) ^ 2 * F.degree i := by
  rw [sum_range]
  congr
  ext i
  congr
  · simp
  · simp
  · simp

lemma about_volume (hm : m < n+1) : ∑ i ∈ range (m+1), (F.degree i : ℝ) = volume F (sweep ↑m) := by
  unfold volume sweep
  simp [sum_filter]
  have h : ∑ i ∈ range (m + 1), ↑(F.degree ↑i) = ∑ i ∈ range (n+1), if i ≤ m then (F.degree i : ℝ) else 0 := by
    sorry
  rw [h, sum_range]
  congr
  ext i
  by_cases h : i ≤ m <;> rw [Fin.cast_val_eq_self]
  · simp [h]
    rw [← val_le_iff_le_cast hm] at h
    simp [h]
  · simp [h]
    rw [← val_le_iff_le_cast hm] at h
    simp [h]

lemma asdf2 (f : Fin (n+1) → ℝ) :
    ∑ i ∈ range (n+1), (f i) ^ 2 • (F.degree i : ℝ) =
    ∑ i ∈ range n, ((f i) ^ 2 - (f i.succ) ^ 2) * volume F (sweep i) := by
  rw [sum_range_by_parts]
  simp
  have h : f (Fin.last n) = 0 := sorry
  simp [h]
  conv_lhs => arg 1; arg 2; intro x; arg 2; rw [about_volume F sorry]
  sorry


lemma denom2 (f : Fin (n+1) → ℝ) :
    (minSweepConductance F hV : ℝ) * ∑ i ∈ range (n+1), (f i) ^ 2 • (F.degree i : ℝ) ≤
    ∑ i ∈ range n, ((f i) ^ 2 - (f i.succ) ^ 2) * cut F (sweep i) := by
  sorry

/-
lemma part2 {f : Fin (n+1) → ℝ} (hf : R F f = gap F) : minSweepConductance F hV ^ 2 / 2 ≤ gap G := by
  set α := minSweepConductance F hV
  calc
    _ = (α ^ 2 / 2 : ℝ) * (∑ i ∈ range (n+1), (f i) ^ 2 • (F.degree i : ℝ)) ^ 2 / (∑ i ∈ range (n+1), (f i) ^ 2 • (F.degree i : ℝ)) ^ 2 := by sorry
    _ ≤ R G ((shift G f hV)⁺) := sorry
    _ ≤ R G f := sorry
    _ = gap G := hf

theorem cheegerIneq_hard (hV : 0 < FinEnum.card V) : (minConductance G : ℝ)^2 / 2 ≤ gap G := by
  obtain ⟨f, hf⟩ := gap_exists G
  calc
    _ ≤ minSweepConductance G f hV ^ 2 / (2 : ℝ) := by gcongr; exact minConductance_le_minSweepConductance G f;
    _ ≤ gap G := part2 G hf
-/


end hard
