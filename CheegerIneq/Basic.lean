import CheegerIneq.Maps
import CheegerIneq.Misc
import Mathlib.Data.FinEnum
import Mathlib.Data.Fin.Tuple.Sort

open BigOperators Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable section easy

def gLow (s : Finset V) : V → ℝ :=
  (volume G univ : V → ℝ) * (Set.indicator s 1) - (volume G s : V → ℝ)

-- here the graph could be infered implicitly
theorem gLow_ne_zero {s : Finset V} {u v : V} (h₁ : u ∈ s) (h₂ : v ∉ s) (h₃ : 0 < G.degree v) : gLow G s ≠ 0 := by
  simp_rw [gLow, volume, sub_ne_zero, Function.ne_iff]
  use u
  simp only [Pi.natCast_def, Pi.mul_apply, mem_coe, h₁, Set.indicator_of_mem, Pi.one_apply, mul_one,
    ne_eq, Nat.cast_inj]
  apply sum_sdiff_ne_sum_sdiff_iff.mp
  simp only [sdiff_univ, sum_empty, ne_eq, sum_eq_zero_iff, mem_sdiff, mem_univ, true_and,
    not_forall, Classical.not_imp, exists_prop]
  use v
  exact ⟨h₂, Nat.not_eq_zero_of_lt h₃⟩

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
  rw [← Rel.interedges, ← Rel.interedges, Rel.card_interedges_comm (G.symm) sᶜ s, ← cut]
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

def fun_of_deg_zero {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} (h₀ : G.degree v₀ = 0) : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} :=
  ⟨fun v ↦ if v = v₀ then 1 else 0, ⟨by simp [h₀], by rw [Function.ne_iff]; use v₀; simp⟩⟩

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

instance fNonempty [Nonempty V] : Nonempty { f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0 } := by
  by_cases h : 1 < Fintype.card V ∧ ∀ v, 0 < G.degree v
  · obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card h.1
    exact ⟨gLow G {u}, ⟨sum_gLow_mul_degree_eq_zero G {u},
      gLow_ne_zero G (mem_singleton_self u) (not_mem_singleton.mpr (Ne.symm huv)) (h.2 v)⟩⟩
  · simp_rw [not_and_or, not_forall, not_lt (a := 0), nonpos_iff_eq_zero] at h
    apply Or.imp_left (eq_of_le_of_not_lt (Nat.succ_le_of_lt (Fintype.card_pos (α := V)))) at h
    rw [Nat.succ_eq_add_one, zero_add, eq_comm] at h
    have h' (hc : Fintype.card V = 1) : ∃ x, G.degree x = 0 := by
      obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp hc
      use v
      rw [← nonpos_iff_eq_zero, ← not_lt, SimpleGraph.degree_pos_iff_exists_adj G v, not_exists]
      simp [hv]
    obtain ⟨v, hv⟩ := or_self_iff.mp (Or.imp_left h' h)
    exact ⟨fun_of_deg_zero hv⟩

theorem fBddBelow (hV : Nonempty V) :
    BddBelow (Set.range fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} ↦ R G ↑f) := by
  apply BddBelow.range_mono (fun _ ↦ 0) (fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} => R_pos G ↑f)
  simp_rw [Set.range_const, bddBelow_singleton]

theorem cheegerEasy : gap G ≤ 2 * (minConductance G : ℝ) := by
  obtain ⟨s, _, h⟩ := Finset.exists_mem_eq_inf' (Finset.powerset_nonempty univ) (conductance G)
  rw [minConductance, h]
  by_cases hs : s.Nonempty ∧ s ⊂ Finset.univ
  · by_cases hd : ∀ v, 0 < G.degree v
    · obtain ⟨u, hu⟩ := hs.1
      have hg : ∑ v : V, gLow G s v * ↑(G.degree v) = 0 ∧ gLow G s ≠ 0 := by
        obtain ⟨v, hv⟩ := Finset.exists_not_mem_of_lt hs.2
        specialize hd v
        exact ⟨sum_gLow_mul_degree_eq_zero G s, gLow_ne_zero G hu hv hd⟩
      calc
        gap G ≤ R G (gLow G s) := by rw [gap]; apply csInf_le (fBddBelow G (Nonempty.intro u)) (Set.mem_range_self ⟨gLow G s, hg⟩);
        _ ≤ 2 * (conductance G s) := by simp_rw [R_gLow_le_conductance G s]
    · suffices h0 : gap G = 0 by rw [h0]; positivity
      simp only [not_forall, not_lt, nonpos_iff_eq_zero] at hd
      obtain ⟨v0, hv0⟩ := hd
      unfold gap
      by_cases he : Nonempty { f : V → ℝ // ∑ v : V, f v * ↑(G.degree v) = 0 ∧ f ≠ 0 }
      · refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun f ↦ R_pos G f) ?_
        intro a _
        use fun_of_deg_zero hv0
        rw [R_fun_of_deg_zero]
        assumption
      · rw [not_nonempty_iff] at he
        apply Real.iInf_of_isEmpty
  · simp only [conductance, hs, false_and, ↓reduceIte, NNReal.coe_one, mul_one, gap_le_two]

end easy


noncomputable section hard

variable {n : ℕ} (hc : Fintype.card V = n+1)

section

variable (G' : SimpleGraph (Fin (n+1))) [DecidableRel G'.Adj]

def sweep (i : Fin (n+1)) : Finset (Fin (n+1)) := {j | j ≤ i}.toFinset

def minSweepConductance : NNReal :=
  let h : {sweep i | i : Fin (n+1)}.toFinset.Nonempty := by
    rw [Set.toFinset_nonempty, ← Set.range, Set.range_nonempty_iff_nonempty, ← Fin.pos_iff_nonempty]
    positivity
  {sweep i | i : Fin (n+1)}.toFinset.inf' h (conductance G')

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
  have h : sweep (0 : Fin (n+1)) = {0} := by
    apply eq_singleton_iff_unique_mem.mpr
    all_goals simp [sweep]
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

theorem min_pos_neg_le_gap {f : Fin (n+1) → ℝ} (hf : ∑ i, f i * G'.degree i = 0) (_ : 0 < ∑ i, f i ^ 2 * G'.degree i) :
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

lemma minSweepConductance_sq_div_two_le_gap {f : Fin (n+1) → ℝ}
  (h0 : ∑ i, f i * G'.degree i = 0) (hpos : 0 < ∑ i : Fin (n + 1), f i ^ 2 * ↑(G'.degree i)) :
    minSweepConductance G' ^ 2 / 2 ≤ R G' f := by
  set α := minSweepConductance G'
  rcases min_le_iff.1 (min_pos_neg_le_gap G' h0 hpos) with h | h
  · calc
      _ ≤ R G' ((shift G' f)⁺) := sorry
      _ ≤ R G' f := h
  · calc
      _ ≤ R G' ((shift G' f)⁻) := sorry
      _ ≤ R G' f := h

end

-- this instance shoul probably be in mathlib
instance instDecidableRelFinAdj : DecidableRel (G.overFin hc).Adj := by
  unfold SimpleGraph.overFin; infer_instance

-- If n = 0, then minConductance = 1 and gap = 0.
-- maybe replace hn by Nontrivial V
theorem cheegerIneq_hard (hn : 0 < n) : (minConductance G : ℝ)^2 / 2 ≤ gap G := by
  rw [← minConductance_equiv (G.overFinIso hc), ← gap_equiv (G.overFinIso hc)]
  /- instead of have ... exact, i'd like to use generalize: generalize (G.overFin hc) = G'
  this fails with
  tactic 'generalize' failed, result is not type correct
  ∀ (G' : SimpleGraph (Fin (n + 1))), ↑(minConductance G') ^ 2 / 2 ≤ gap G' -/
  suffices ∀ G' : SimpleGraph (Fin (n + 1)), ∀ _ : DecidableRel G'.Adj, (minConductance G' : ℝ)^2 / 2 ≤ gap G' from
    this (G.overFin hc) (instDecidableRelFinAdj G hc)
  intro G' _
  apply le_ciInf
  intro f
  wlog h : Monotone f.1 generalizing G' with H
  · let s := Tuple.sort f.1
    let e := SimpleGraph.Iso.map s.symm G'
    let I : DecidableRel (SimpleGraph.map (Equiv.symm s).toEmbedding G').Adj := by infer_instance
    rw [minConductance_equiv e.symm, ← extracted e.symm]
    apply H (G'.map s.symm.toEmbedding) I (myEquiv e.symm f)
    · simp [myEquiv, e]
      have hsymm : (SimpleGraph.Iso.map (Equiv.symm s) G').symm = ⇑s := by
        funext i
        simp
      rw [hsymm]
      exact Tuple.monotone_sort f.1
  · by_cases hd : ∀ v, 0 < G'.degree v
    · have hpos : 0 < ∑ i : Fin (n + 1), f.1 i ^ 2 * ↑(G'.degree i) := by
        apply sum_pos'
        · intros; positivity
        · simp only [mem_univ, ne_eq, gt_iff_lt, Nat.cast_pos, hd, mul_pos_iff_of_pos_right,
          true_and, sq_pos_iff]
          let hf0 := f.2.2
          simp_rw [@Function.ne_iff, Pi.zero_apply] at hf0
          exact hf0
      calc
        _ ≤ minSweepConductance G' ^ 2 / (2 : ℝ) := by gcongr; exact minConductance_le_minSweepConductance G';
        _ ≤ R G' f := minSweepConductance_sq_div_two_le_gap G' f.2.1 hpos
    · convert_to 0 ≤ R G' f
      · simp only [not_forall, not_lt, nonpos_iff_eq_zero] at hd
        obtain ⟨v0, hv0⟩ := hd
        simp only [div_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          pow_eq_zero_iff, NNReal.coe_eq_zero, or_false]
        apply minConductance_eq_zero_from_degree_zero hv0
        simp [hn]
      · exact R_pos G' ↑f

end hard
