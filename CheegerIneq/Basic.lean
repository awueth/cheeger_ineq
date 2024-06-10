import CheegerIneq.Maps
import Mathlib.Data.FinEnum
import Mathlib.Data.Fin.Tuple.Sort

open BigOperators Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable section easy

def gLow (s : Finset V) : V → ℝ :=
  (volume G univ : V → ℝ) * (Set.indicator s 1) - (volume G s : V → ℝ)

theorem gLow_ne_zero {s : Finset V} (h₁ : s.Nonempty) (h₂ : ∃ v ∉ s, 0 < G.degree v) : gLow G s ≠ 0 := by
  unfold gLow
  apply sub_ne_zero.mpr
  apply Function.ne_iff.mpr
  unfold Finset.Nonempty at h₁
  obtain ⟨v, hv⟩ := h₁
  use v
  simp only [Pi.natCast_def, Pi.mul_apply, mem_coe, hv, Set.indicator_of_mem, Pi.one_apply, mul_one,
    ne_eq, Nat.cast_inj]
  unfold volume
  apply sum_sdiff_ne_sum_sdiff_iff.mp
  simp only [sdiff_univ, sum_empty, ne_eq, sum_eq_zero_iff, mem_sdiff, mem_univ, true_and,
    not_forall, Classical.not_imp, exists_prop]
  obtain ⟨v, hv, hv'⟩ := h₂
  use v
  exact ⟨hv, Nat.not_eq_zero_of_lt hv'⟩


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
  have h (x : V × V) : ((if x.1 ∈ s then (1 : ℝ) else 0) - if x.2 ∈ s then 1 else 0) ^ 2
      = (if (x ∈ s ×ˢ sᶜ) ∨ (x ∈ sᶜ ×ˢ s) then 1 else 0) := by aesop
  conv in fun _ ↦ (_ - _) ^ 2 => intro x; rw [h, ite_or]; rfl; tactic => aesop
  simp_rw [sum_add_distrib, sum_boole]
  repeat rw [Finset.filter_comm, filter_univ_mem]
  conv in sᶜ ×ˢ s => arg 2; rw [← compl_compl s]
  rw [← cut, ← cut, ← cut_compl]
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
    _ ≤ 2 * conductance G s := by
      simp [mul_div_assoc, conductance];
      split_ifs
      · simp
      · rw [← Nat.cast_min]
        exact conductance_le_one G s

def fun_of_deg_zero {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} (h₀ : G.degree v₀ = 0) : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} := by
  fconstructor
  · use fun v ↦ if v = v₀ then 1 else 0
  · constructor
    · simp [h₀]
    · rw [Function.ne_iff]
      use v₀
      simp

theorem R_fun_of_deg_zero {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} (h₀ : G.degree v₀ = 0) : R G (fun_of_deg_zero h₀) = 0 := by
  unfold R
  rw [div_eq_zero_iff]
  apply Or.inl
  apply sum_eq_zero
  simp [fun_of_deg_zero]
  intro u v ha
  -- TODO : write the following without repetition
  have hu : u ≠ v₀ := by
    by_contra hc
    rw [hc] at ha
    have : G.degree v₀ ≠ 0 := by rw [← Nat.pos_iff_ne_zero, SimpleGraph.degree_pos_iff_exists_adj G v₀]; use v
    contradiction
  have hv : v ≠ v₀ := by
    by_contra hc
    rw [hc] at ha
    have : G.degree v₀ ≠ 0 := by rw [← Nat.pos_iff_ne_zero, SimpleGraph.degree_pos_iff_exists_adj G v₀]; use u; exact SimpleGraph.adj_symm G ha
    contradiction
  simp [hu, hv]

theorem cheegerEasy : gap G ≤ 2 * (minConductance G : ℝ) := by
  obtain ⟨s, _, h⟩ := Finset.exists_mem_eq_inf' (Finset.powerset_nonempty univ) (conductance G)
  rw [minConductance, h]

  by_cases hs : s.Nonempty ∧ s ⊂ Finset.univ
  · by_cases hd : ∃ v ∉ s, 0 < G.degree v
    · have hBdd : BddBelow (Set.range fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} ↦ R G ↑f) := by
        simp only [BddBelow, Set.nonempty_def]
        use 0;
        simp only [lowerBounds, ne_eq, Set.mem_range, Subtype.exists, exists_prop, forall_exists_index,
          and_imp, Set.mem_setOf_eq]
        intro a f _ _ ha
        rw [← ha]
        exact R_pos G f
      have hmem :
          R G (gLow G s) ∈ (Set.range fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} ↦ R G ↑f) := by
        simp only [Set.mem_range, Subtype.exists, exists_prop]
        use gLow G s
        refine ⟨⟨sum_gLow_mul_degree_eq_zero G s, gLow_ne_zero G hs.1 hd⟩, rfl⟩
      calc
        gap G ≤ R G (gLow G s) := by rw [gap]; apply csInf_le hBdd hmem;
        _ ≤ 2 * (conductance G s) := by simp_rw [R_gLow_le_conductance G s]
    · suffices h0 : gap G = 0 by rw [h0]; positivity
      push_neg at hd
      obtain ⟨v0, hv0⟩ := Finset.exists_not_mem_of_lt hs.2
      specialize hd v0 hv0
      simp at hd
      unfold gap
      by_cases he : Nonempty { f : V → ℝ // ∑ v : V, f v * ↑(G.degree v) = 0 ∧ f ≠ 0 }
      · refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun f ↦ R_pos G f) ?_
        intro a _
        use fun_of_deg_zero hd
        rw [R_fun_of_deg_zero]
        assumption
      · rw [not_nonempty_iff] at he
        apply Real.iInf_of_isEmpty
  · simp only [conductance, hs, false_and, ↓reduceIte, NNReal.coe_one, mul_one, gap_le_two]

end easy


noncomputable section hard

variable [FinEnum V]

def V' (f : V → ℝ) : Fin (FinEnum.card V) → V :=
  (@FinEnum.equiv V).invFun ∘ Tuple.sort (-f ∘ (@FinEnum.equiv V).invFun)

def sweep (f : V → ℝ) (i : Fin (FinEnum.card V)) : Finset V := {V' f j | j ≤ i}.toFinset

theorem sweep_family_nonempty (f : V → ℝ) (hV : 0 < FinEnum.card V) :
    {sweep f i | i : Fin (FinEnum.card V)}.toFinset.Nonempty := by
  rw [Set.toFinset_nonempty, ← Set.range, Set.range_nonempty_iff_nonempty, ← Fin.pos_iff_nonempty]
  exact hV

def minSweepConductance (f : V → ℝ) (hV : 0 < FinEnum.card V) : NNReal :=
  {sweep f i | i : Fin (FinEnum.card V)}.toFinset.inf' (sweep_family_nonempty f hV) (conductance G)

theorem minConductance_le_minSweepConductance (f : V → ℝ):
    minConductance G ≤ (minSweepConductance G f hV) := by
  simp_rw [minConductance.eq_1, powerset_univ, minSweepConductance, Set.mem_setOf_eq,
    le_inf'_iff, inf'_le_iff, mem_univ, true_and]
  intro s _
  use s

lemma degree_le_vol_complement (u : V) : G.degree u ≤ volume G {u}ᶜ := by
  calc
    _ = ∑ v ∈ G.neighborFinset u, 1 := by simp
    _ ≤ ∑ v ∈ G.neighborFinset u, G.degree v := by gcongr; rename_i h; rw [Nat.succ_le_iff, SimpleGraph.degree_pos_iff_exists_adj]; use u; rw [SimpleGraph.mem_neighborFinset] at h; exact G.adj_symm h
    _ ≤ ∑ v ∈ {u}ᶜ, G.degree v := by apply Finset.sum_le_sum_of_subset; simp

lemma nonempty_helper (f : V → ℝ) (hV : 0 < FinEnum.card V) :
    {i : Fin (FinEnum.card V) | volume G (sweep f i) ≤ volume G (sweep f i)ᶜ}.toFinset.Nonempty := by
  simp_rw [Set.toFinset_nonempty, Set.nonempty_def, Set.mem_setOf_eq]
  use ⟨0, hV⟩
  have h : sweep f ⟨0, hV⟩ = {V' f ⟨0, hV⟩} := by
    unfold sweep
    apply eq_singleton_iff_unique_mem.mpr
    constructor
    · simp
      use ⟨0, hV⟩
    · simp
      intro i hi
      congr
      rw [Fin.le_def] at hi
      simp at hi
      exact Fin.eq_mk_iff_val_eq.mpr hi
  rw [h, volume_singleton]
  apply degree_le_vol_complement

def r (f : V → ℝ) (hV : 0 < FinEnum.card V) : Fin (FinEnum.card V) :=
  {i : Fin (FinEnum.card V) | volume G (sweep f i) ≤ volume G (sweep f i)ᶜ}.toFinset.max' (nonempty_helper G f hV)

def vᵣ (f : V → ℝ) (hV : 0 < FinEnum.card V) : V := V' f (r G f hV)

def shift (f : V → ℝ) (h : 0 < FinEnum.card V) : V → ℝ := fun v ↦ f v - f (vᵣ G f h)

def shift' (f : V → ℝ) (h : 0 < FinEnum.card V) : ℕ → ℝ := fun i ↦ if hi : i < FinEnum.card V then shift G f h (V' f ⟨i, hi⟩) else 0

theorem sum_sq_deg_le {f : V → ℝ} (hf : ∑ v, f v * G.degree v = 0) :
    ∑ v : V, f v ^ 2 * G.degree v ≤ ∑ v : V, (shift G f hV v) ^ 2 * G.degree v := by
  simp only [shift, sub_sq', right_distrib, sub_mul, sum_add_distrib, sum_sub_distrib,
   add_sub_assoc, le_add_iff_nonneg_right, sub_nonneg]
  conv_lhs => arg 2; intro v; rw [mul_comm (2 * f v), mul_assoc, mul_assoc]
  rw [← mul_sum, ← mul_sum, hf, mul_zero, mul_zero]
  apply sum_nonneg
  intro v _
  apply mul_nonneg
  · apply sq_nonneg
  · apply Nat.cast_nonneg

theorem part1 {f : V → ℝ} (hV : 0 < FinEnum.card V) (hf : ∑ v, f v * G.degree v = 0) (_ : 0 < ∑ v : V, f v ^ 2 * G.degree v) :
    min (R G (shift G f hV)⁺) (R G (shift G f hV)⁻) ≤ R G f := by
  set g := shift G f hV with hg

  have h1 (u v : V) : (g⁺ u - g⁺ v) ^ 2 + (g⁻ u - g⁻ v) ^ 2 ≤ (f u - f v) ^ 2 := by
    calc
      _ ≤ (g u - g v) ^ 2 := by simp [posPart_sub_sq_add_negPart_sub_sq]
      _ = (f u - f v) ^ 2 := by simp_rw [hg, shift, sub_sub_sub_cancel_right]
  have h2 : ∑ v, f v ^ 2 * G.degree v ≤ ∑ v, (g⁺ v ^ 2 + g⁻ v ^ 2) * G.degree v := by
    calc
      _ ≤ ∑ v, g v ^ 2 * G.degree v := sum_sq_deg_le G hf
      _ = ∑ v, (g⁺ v - g⁻ v) ^ 2 * G.degree v := by simp_rw [Pi.posPart_apply, Pi.negPart_apply, posPart_sub_negPart]
      _ ≤ ∑ v, (g⁺ v ^ 2 + g⁻ v ^ 2) * G.degree v := by
       gcongr;
       rw [Pi.posPart_apply, Pi.negPart_apply];
       exact sub_sq_le_sq_add_sq (posPart_nonneg g _) (negPart_nonneg g _);

  calc
    _ ≤ (∑ (u : V) (v : V) with G.Adj u v, ((g⁺ u - g⁺ v) ^ 2) + ∑ (u : V) (v : V) with G.Adj u v, ((g⁻ u - g⁻ v) ^ 2)) / (2 * ∑ v, g⁺ v ^ 2 * G.degree v + 2 * ∑ v, g⁻ v ^ 2 * G.degree v) := by apply min_le_mediant'; repeat positivity;
    _ = (∑ (u : V) (v : V) with G.Adj u v, ((g⁺ u - g⁺ v) ^ 2 + (g⁻ u - g⁻ v) ^ 2)) / (2 * ∑ v, (g⁺ v ^ 2 + g⁻ v ^ 2) * G.degree v) := by simp_rw [← mul_add, ← sum_add_distrib, add_mul];
    _ ≤ (∑ (u : V) (v : V) with G.Adj u v, (f u - f v) ^ 2) / (2 * ∑ v, (g⁺ v ^ 2 + g⁻ v ^ 2) * G.degree v) := by gcongr; simp_rw [h1]
    _ ≤ (∑ (u : V) (v : V) with G.Adj u v, (f u - f v) ^ 2) / (2 * ∑ v, f v ^ 2 * G.degree v) := by gcongr;
    _ = R G f := rfl

lemma part2 {f : V → ℝ} (hf : R G f = gap G) (hf0 : ∑ v, f v * G.degree v = 0) : minSweepConductance G f hV ^ 2 / 2 ≤ gap G := by
  set α := minSweepConductance G f hV
  cases min_le_iff.1 (part1 G hV hf0 sorry)
  · rename_i h
    calc
      _ = (α ^ 2 / 2 : ℝ) * (∑ i ∈ range (FinEnum.card V), (shift' G f hV)⁺ i • (G.degree (V' f ⟨i, sorry⟩) : ℝ)) ^ 2 / (∑ i ∈ range (FinEnum.card V), (shift' G f hV)⁺ i • (G.degree (V' f ⟨i, sorry⟩) : ℝ)) ^ 2 := by sorry
      _ ≤ R G ((shift G f hV)⁺) := sorry
      _ ≤ R G f := h
      _ = gap G := hf
  · rename_i h
    sorry

theorem cheegerIneq_hard (hV : 0 < FinEnum.card V) : (minConductance G : ℝ)^2 / 2 ≤ gap G := by
  by_cases hG : G.Preconnected
  · obtain ⟨f, hf⟩ := gap_exists G
    calc
      _ ≤ minSweepConductance G f hV ^ 2 / (2 : ℝ) := by gcongr; exact minConductance_le_minSweepConductance G f;
      _ ≤ gap G := part2 G hf f.2.1
  · unfold SimpleGraph.Preconnected at hG
    push_neg at hG
    obtain ⟨u, v, h⟩ := hG
    sorry -- the cut of the connected component of u is zero. Prove this for disconnected graphs.


end hard
