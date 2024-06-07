import CheegerIneq.Maps
import Mathlib.Data.FinEnum
import Mathlib.Data.Fin.Tuple.Sort

open BigOperators Finset Matrix

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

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


noncomputable section hard

variable {n : ℕ} (hc : Fintype.card V = n+1) (G' : SimpleGraph (Fin (n+1))) [DecidableRel G'.Adj]

def sweep (i : Fin (n+1)) : Finset (Fin (n+1)) := {j | j ≤ i}.toFinset

theorem sweep_family_nonempty :
    {sweep i | i : Fin (n+1)}.toFinset.Nonempty := by
  rw [Set.toFinset_nonempty, ← Set.range, Set.range_nonempty_iff_nonempty, ← Fin.pos_iff_nonempty]
  positivity

def minSweepConductance : NNReal :=
  {sweep i | i : Fin (n+1)}.toFinset.inf' (sweep_family_nonempty) (conductance G')

theorem minConductance_le_minSweepConductance :
    minConductance G' ≤ minSweepConductance G' := by
  simp_rw [minConductance.eq_1, powerset_univ, minSweepConductance, Set.mem_setOf_eq,
    le_inf'_iff, inf'_le_iff, mem_univ, true_and]
  intro s _
  use s

lemma nonempty_helper :
    {i : Fin (n+1) | volume G' (sweep i) ≤ volume G' (sweep i)ᶜ}.toFinset.Nonempty := by
  simp_rw [Set.toFinset_nonempty, Set.nonempty_def, Set.mem_setOf_eq]
  use 0
  have h : sweep 0 = {0} := by
    unfold sweep
    apply eq_singleton_iff_unique_mem.mpr
    constructor
    · simp
    · simp
    · exact n
  rw [h, volume_singleton]
  apply degree_le_vol_complement

def r : Fin (n+1) :=
  {i : Fin (n+1) | volume G' (sweep i) ≤ volume G' (sweep i)ᶜ}.toFinset.max' (nonempty_helper G')

def shift (f : Fin (n+1) → ℝ) : Fin (n+1) → ℝ := fun i ↦ f i - f (r G')

theorem sum_sq_deg_le {f : Fin (n+1) → ℝ} (hf : ∑ i, f i * G'.degree i = 0) :
    ∑ i : Fin (n+1), f i ^ 2 * G'.degree i ≤ ∑ i : Fin (n+1), (shift G' f i) ^ 2 * G'.degree i := by
  simp only [shift, sub_sq', right_distrib, sub_mul, sum_add_distrib, sum_sub_distrib,
   add_sub_assoc, le_add_iff_nonneg_right, sub_nonneg]
  conv_lhs => arg 2; intro i; rw [mul_comm (2 * f i), mul_assoc, mul_assoc]
  rw [← mul_sum, ← mul_sum, hf, mul_zero, mul_zero]
  apply sum_nonneg
  intro v _
  apply mul_nonneg
  · apply sq_nonneg
  · apply Nat.cast_nonneg

theorem part1 {f : Fin (n+1) → ℝ} (hf : ∑ i, f i * G'.degree i = 0) (_ : 0 < ∑ i, f i ^ 2 * G'.degree i) :
    min (R G' (shift G' f)⁺) (R G' (shift G' f)⁻) ≤ R G' f := by
  set g := shift G' f with hg

  have h1 (i j : Fin (n+1)) : (g⁺ i - g⁺ j) ^ 2 + (g⁻ i - g⁻ j) ^ 2 ≤ (f i - f j) ^ 2 := by
    calc
      _ ≤ (g i - g j) ^ 2 := by simp [posPart_sub_sq_add_negPart_sub_sq]
      _ = (f i - f j) ^ 2 := by simp_rw [hg, shift, sub_sub_sub_cancel_right]
  have h2 : ∑ i, f i ^ 2 * G'.degree i ≤ ∑ i, (g⁺ i ^ 2 + g⁻ i ^ 2) * G'.degree i := by
    calc
      _ ≤ ∑ i, g i ^ 2 * G'.degree i := sum_sq_deg_le G' hf
      _ = ∑ i, (g⁺ i - g⁻ i) ^ 2 * G'.degree i := by simp_rw [Pi.posPart_apply, Pi.negPart_apply, posPart_sub_negPart]
      _ ≤ ∑ i, (g⁺ i ^ 2 + g⁻ i ^ 2) * G'.degree i := by
       gcongr;
       rw [Pi.posPart_apply, Pi.negPart_apply];
       exact sub_sq_le_sq_add_sq (posPart_nonneg g _) (negPart_nonneg g _);

  calc
    _ ≤ (∑ (i : Fin (n+1)) (j : Fin (n+1)) with G'.Adj i j, ((g⁺ i - g⁺ j) ^ 2) + ∑ (i : Fin (n+1)) (j : Fin (n+1)) with G'.Adj i j, ((g⁻ i - g⁻ j) ^ 2)) / (2 * ∑ i, g⁺ i ^ 2 * G'.degree i + 2 * ∑ i, g⁻ i ^ 2 * G'.degree i) := by apply min_le_mediant'; repeat positivity;
    _ = (∑ (i : Fin (n+1)) (j : Fin (n+1)) with G'.Adj i j, ((g⁺ i - g⁺ j) ^ 2 + (g⁻ i - g⁻ j) ^ 2)) / (2 * ∑ i, (g⁺ i ^ 2 + g⁻ i ^ 2) * G'.degree i) := by simp_rw [← mul_add, ← sum_add_distrib, add_mul];
    _ ≤ (∑ (i : Fin (n+1)) (j : Fin (n+1)) with G'.Adj i j, (f i - f j) ^ 2) / (2 * ∑ i, (g⁺ i ^ 2 + g⁻ i ^ 2) * G'.degree i) := by gcongr; simp_rw [h1]
    _ ≤ (∑ (i : Fin (n+1)) (j : Fin (n+1)) with G'.Adj i j, (f i - f j) ^ 2) / (2 * ∑ i, f i ^ 2 * G'.degree i) := by gcongr;
    _ = R G' f := rfl

lemma part2 {f : Fin (n+1) → ℝ} (hf : R G' f = gap G') (hf0 : ∑ i, f i * G'.degree i = 0) : minSweepConductance G' ^ 2 / 2 ≤ gap G' := by
  set α := minSweepConductance G'
  cases min_le_iff.1 (part1 G' hf0 sorry)
  · rename_i h
    calc
      _ ≤ R G' ((shift G' f)⁺) := sorry
      _ ≤ R G' f := h
      _ = gap G' := hf
  · rename_i h
    calc
      _ ≤ R G' ((shift G' f)⁻) := sorry
      _ ≤ R G' f := h
      _ = gap G' := hf

instance : DecidableRel (G.overFin hc).Adj := sorry

theorem cheegerIneq_hard_fin : (minConductance G' : ℝ)^2 / 2 ≤ gap G' := by
  obtain ⟨f, hf⟩ := gap_exists G'
  wlog h : Monotone f.1 with H
  · set s := Tuple.sort f.1
    let e := SimpleGraph.Iso.map s G'
    rw [← minConductance_equiv e, ← gap_equiv e]
    apply H G hc (SimpleGraph.map (Equiv.toEmbedding (Tuple.sort f.1)) G') ⟨f.1 ∘ s, sorry⟩
    · rw [gap_equiv e]
      sorry
    · exact Tuple.monotone_sort f.1
  · calc
        _ ≤ minSweepConductance G' ^ 2 / (2 : ℝ) := by gcongr; exact minConductance_le_minSweepConductance G';
        _ ≤ gap G' := part2 G' hf f.2.1

theorem cheegerIneq_hard : (minConductance G : ℝ)^2 / 2 ≤ gap G := by
  rw [← minConductance_equiv (G.overFinIso hc), ← gap_equiv (G.overFinIso hc)]
  exact cheegerIneq_hard_fin (G.overFin hc)


end hard
