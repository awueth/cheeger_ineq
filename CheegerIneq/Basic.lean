import CheegerIneq.Maps
import CheegerIneq.Misc
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.FinEnum
import Mathlib.Data.Fin.Tuple.Sort

open BigOperators Finset Matrix

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable section easy

variable [DecidableEq V]

def g (s : Finset V) : V → ℝ :=
  (vol G univ : V → ℝ) * (Set.indicator s 1) - (vol G s : V → ℝ)

theorem g_ne_zero {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V} {u v : V} (h₁ : u ∈ s) (h₂ : v ∉ s) (h₃ : 0 < G.degree v) :
      g G s ≠ 0 := by
  simp_rw [g, vol, sub_ne_zero, Function.ne_iff]
  use u
  simp only [Pi.natCast_def, Pi.mul_apply, mem_coe, h₁, Set.indicator_of_mem, Pi.one_apply, mul_one,
    ne_eq, Nat.cast_inj]
  apply sum_sdiff_ne_sum_sdiff_iff.mp
  have hs : s \ univ = ∅ := sdiff_top s
  simp only [hs, sum_empty, ne_eq, sum_eq_zero_iff, mem_sdiff, mem_univ, true_and,
    not_forall, exists_prop]
  use v
  exact ⟨h₂, Nat.ne_of_gt h₃⟩

theorem sum_g_mul_degree_eq_zero (s : Finset V) :
    ∑ v : V, g G s v * G.degree v = 0 := by
  simp_rw [g, Pi.natCast_def, Pi.sub_apply, Pi.mul_apply, sub_mul, sum_sub_distrib,
    mul_assoc ((vol G univ) : ℝ) ((s : Set V).indicator 1 ?x) ((G.degree ?x) : ℝ), ← mul_sum,
    sub_eq_zero, Set.indicator_apply, mem_coe, Pi.one_apply, ite_mul, one_mul, zero_mul,
    sum_ite_mem, univ_inter, ← Nat.cast_sum, vol, mul_comm]

theorem R_g (s : Finset V) : R G (g G s) = (vol G univ : ℝ) * ↑|∂ G s| / (↑(vol G s) * ↑(vol G sᶜ)) := by
  have h_num : ∑ (u : V) (v : V) with G.Adj u v, (g G s u - g G s v) ^ 2 = 2 * (vol G univ : ℝ) ^ 2 * |∂ G s| := by
    simp_rw [univ_product_univ, g, Pi.natCast_def, Pi.sub_apply, Pi.mul_apply, sub_sub_sub_cancel_right,
      ← mul_sub, mul_pow, ← mul_sum, Set.indicator_apply, mem_coe, Pi.one_apply]
    have h (x : V × V) : ((if x.1 ∈ s then (1 : ℝ) else 0) - if x.2 ∈ s then 1 else 0) ^ 2
        = (if (x ∈ s ×ˢ sᶜ) ∨ (x ∈ sᶜ ×ˢ s) then 1 else 0) := by aesop
    conv in fun _ ↦ (_ - _) ^ 2 => intro x; rw [h, ite_or_of_disjoint]; rfl; tactic => aesop
    simp_rw [sum_add_distrib, sum_boole]
    repeat rw [filter_comm, filter_univ_mem]
    let := G.symm
    rw [← Rel.interedges, ← Rel.interedges, Rel.card_interedges_comm sᶜ s]
    ring
  have h_denom : ∑ v, (g G s v) ^ (2 : ℕ) * G.degree v = (vol G univ) * (vol G s) * (vol G sᶜ) := by
    simp_rw [g, Pi.natCast_def, Pi.sub_apply, Pi.mul_apply, Set.indicator_apply,
      mem_coe, Pi.one_apply, mul_ite, mul_one, mul_zero, sub_sq', sub_mul,
      sum_sub_distrib, add_mul, sum_add_distrib, ite_pow, zero_pow two_ne_zero,
      mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum, ← Nat.cast_sum]
    rw [← vol, ← vol, vol_univ G s, Nat.cast_add]
    ring
  rw [R, h_num, h_denom]
  exact calc_helper1 ..


theorem R_g_le_two_mul_conductance (s : Finset V) : R G (g G s) ≤  2 * (conductance G s : ℝ) := by
  calc
    _ = (vol G univ : ℝ) * ↑|∂ G s| / (max (vol G s) (vol G sᶜ) * min (vol G s) (vol G sᶜ)) := by simp_rw [R_g, Nat.cast_max, Nat.cast_min, max_mul_min]
    _ ≤ ↑(2 * max (vol G s) (vol G sᶜ)) * ↑|∂ G s| / (max (vol G s) (vol G sᶜ) * min (vol G s) (vol G sᶜ)) := by
      gcongr
      exact vol_univ_le_two_mul_max G s
    _ ≤ 2 * |∂ G s| / min (vol G s) (vol G sᶜ) := by
      simp_rw [Nat.cast_mul, Nat.cast_ofNat]
      apply calc_helper2
      all_goals positivity
    _ ≤ 2 * conductance G s := by
      simp [mul_div_assoc, conductance];
      split_ifs
      · simp
      · rw [← Nat.cast_min]
        exact conductance_le_one G s

def fun_of_deg_zero {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} (h₀ : G.degree v₀ = 0) :
    {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} :=
  ⟨fun v ↦ if v = v₀ then 1 else 0, ⟨by simp [h₀], by rw [Function.ne_iff]; use v₀; simp⟩⟩

theorem R_fun_of_deg_zero {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} (h₀ : G.degree v₀ = 0) : R G (fun_of_deg_zero h₀) = 0 := by
  have h : G.degree v₀ = 0 → (∀ w, ¬ G.Adj v₀ w) := by
    contrapose
    simp_rw [not_forall, not_not]
    exact Nat.pos_iff_ne_zero.mp ∘ (G.degree_pos_iff_exists_adj v₀).mpr
  apply h at h₀
  rw [div_eq_zero_iff]
  apply Or.inl (sum_eq_zero _)
  simp_rw [univ_product_univ, mem_filter, mem_univ, true_and, fun_of_deg_zero, Prod.forall]
  intro u v ha
  suffices h : u ≠ v₀ ∧ v ≠ v₀ by simp [h]
  constructor
  · by_contra hc; aesop
  · by_contra hc; rw [G.adj_comm] at ha; aesop

instance fNonempty [Nonempty V] : Nonempty { f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0 } := by
  by_cases h : 1 < Fintype.card V ∧ ∀ v, 0 < G.degree v
  · obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card h.1
    exact ⟨g G {u}, ⟨sum_g_mul_degree_eq_zero G {u},
      g_ne_zero (mem_singleton_self u) (notMem_singleton.mpr (Ne.symm huv)) (h.2 v)⟩⟩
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
  apply BddBelow.range_mono (fun _ ↦ 0) (fun f : {f : V → ℝ // ∑ v, f v * G.degree v = 0 ∧ f ≠ 0} => R_nonneg G ↑f)
  simp_rw [Set.range_const, bddBelow_singleton]

theorem cheegerEasy : gap G ≤ 2 * (minConductance G : ℝ) := by
  obtain ⟨s, _, h⟩ := exists_mem_eq_inf' (univ.powerset_nonempty) (conductance G)
  rw [minConductance, h]
  by_cases hs : s.Nonempty ∧ s ⊂ univ; swap; simp [conductance, hs, gap_le_two]
  obtain ⟨u, hu⟩ := hs.1
  have hV : Nonempty V := Nonempty.intro u
  by_cases hd : ∀ v, 0 < G.degree v;
  · have hg : ∑ v, g G s v * G.degree v = 0 ∧ g G s ≠ 0 := by
      obtain ⟨v, _, hv⟩ := Finset.exists_of_ssubset hs.2
      exact ⟨sum_g_mul_degree_eq_zero G s, g_ne_zero hu hv (hd v)⟩
    calc
      gap G ≤ R G (g G s) := by rw [gap]; apply csInf_le (fBddBelow G hV) (Set.mem_range_self ⟨g G s, hg⟩);
      _ ≤ 2 * (conductance G s) := R_g_le_two_mul_conductance G s
  · suffices h0 : gap G = 0 by rw [h0]; positivity
    simp_rw [not_forall, not_lt, nonpos_iff_eq_zero] at hd
    obtain ⟨v0, hv0⟩ := hd
    refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun f ↦ R_nonneg G f) ?_
    intro a _
    use fun_of_deg_zero hv0
    rwa [R_fun_of_deg_zero]

end easy


noncomputable section hard

-- Sum over ordered adjacent pairs, counting each edge in both orientations.
local macro "∑ " i:ident " ∼[" g:term "] " j:ident ", " body:term:67 : term =>
  `(∑ ($i:ident) ($j:ident) with ($g).Adj $i $j, $body)

lemma sum_adj_comm (F : V → V → ℝ) : (∑ i ∼[G] j, F i j) = ∑ i ∼[G] j, F j i := by
  apply sum_nbij' Prod.swap Prod.swap <;> simp [G.adj_comm]

lemma sum_adj_add_sq_le (f : V → ℝ) : (∑ i ∼[G] j, (f i + f j) ^ 2) ≤ 4 * ∑ i, f i ^ 2 * G.degree i := by
  calc
    _ ≤ ∑ i ∼[G] j, 2 * (f i ^ 2 + f j ^ 2) := by
      exact sum_le_sum fun _ _ ↦ add_sq_le
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, sum_adj_comm G (fun _ j ↦ f j ^ 2), ← two_mul, ← mul_assoc,
        sum_filter, sum_product]
      norm_num [← sum_filter, ← G.neighborFinset_eq_filter, mul_comm]

lemma mul_cut_eq_sum_adj [DecidableEq V] (s : Finset V) (a : ℝ) :
    a * |∂ G s| = ∑ u ∼[G] v, if (u, v) ∈ s ×ˢ sᶜ then a else 0 := by
  rw [univ_product_univ, ← sum_filter, filter_comm, filter_univ_mem,
    sum_const, nsmul_eq_mul, mul_comm, Rel.interedges]

lemma sweep_div_le_of_le_four_mul {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ 4 * d) :
    a * b / (8 * d ^ 2) ≤ a * b / (2 * a * d) := by
  rcases ha.eq_or_lt with ha | ha
  · simp [← ha]
  have hd : 0 < d := by linarith
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

variable {n : ℕ} (hc : Fintype.card V = n+1)

section

variable (G' : SimpleGraph (Fin (n+1))) [DecidableRel G'.Adj]

def minSweepConductance : NNReal :=
  let h : {Finset.Iic i | i : Fin (n+1)}.toFinset.Nonempty := by
    rw [Set.toFinset_nonempty, ← Set.range, Set.range_nonempty_iff_nonempty, ← Fin.pos_iff_nonempty]
    positivity
  {Finset.Iic i | i : Fin (n+1)}.toFinset.inf' h (conductance G')

theorem minConductance_le_minSweepConductance :
    minConductance G' ≤ minSweepConductance G' := by
  simp_rw [minConductance.eq_1, powerset_univ, minSweepConductance,
    le_inf'_iff, inf'_le_iff, mem_univ, true_and]
  intro s _
  use s

lemma alpha_mul_min_vol_le_cut (i : Fin (n+1)) :
    (minSweepConductance G' : ℝ) * min (vol G' (Iic i)) (vol G' (Iic i)ᶜ) ≤ |∂ G' (Iic i)| := by
  by_cases hi : Iic i = univ
  · simp [hi, vol_empty]
  have hα : (minSweepConductance G' : ℝ) ≤ conductance G' (Iic i) := by
    apply NNReal.coe_le_coe.mpr
    apply inf'_le
    exact Set.mem_toFinset.mpr ⟨i, rfl⟩
  rw [conductance, ite_eq_left ⟨nonempty_Iic, ssubset_univ_iff.mpr hi⟩,
    NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast] at hα
  exact mul_le_of_le_div₀ (by positivity) (by positivity) hα

lemma nonempty_helper :
    {i : Fin (n+1) | vol G' (Finset.Iic i) ≤ vol G' (Finset.Iic i)ᶜ}.toFinset.Nonempty := by
  simp_rw [Set.toFinset_nonempty, Set.nonempty_def, Set.mem_ofPred_eq]
  use 0
  have h : Finset.Iic (0 : Fin (n+1)) = {0} := Finset.Iic_bot
  rw [h, vol_singleton]
  apply degree_le_vol_complement

def r : Fin (n+1) :=
  {i : Fin (n+1) | vol G' (Finset.Iic i) ≤ vol G' (Finset.Iic i)ᶜ}.toFinset.max' (nonempty_helper G')

def shift (f : Fin (n+1) → ℝ) : Fin (n+1) → ℝ := fun i ↦ f (r G') - f i

lemma shift_pos_sq_antitone {f : Fin (n+1) → ℝ} (hf : Monotone f) :
    Antitone (fun i ↦ (shift G' f)⁺ i ^ 2) := by
  intro i j hij
  apply pow_le_pow_left₀ (posPart_nonneg (shift G' f) _)
  simp only [Pi.posPart_apply, shift]
  exact posPart_mono (sub_le_sub_left (hf hij) _)

theorem shift_pos_n_eq_zero {f : Fin (n+1) → ℝ} (hf : Monotone f) :
    (shift G' f)⁺ (Fin.last n) = 0 := by
  rw [Pi.posPart_apply, posPart_eq_zero, shift, sub_nonpos]
  exact hf (Fin.le_last _)

theorem shift_neg_0_eq_zero {f : Fin (n+1) → ℝ} (hf : Monotone f) : (shift G' f)⁻ 0 = 0 := by
  rw [Pi.negPart_apply]
  apply negPart_eq_zero.mpr
  simp only [shift, sub_nonneg]
  exact hf (Fin.zero_le (r G'))

theorem sum_sq_deg_le {f : Fin (n+1) → ℝ} (hf : ∑ i, f i * G'.degree i = 0) :
    ∑ i : Fin (n+1), f i ^ 2 * G'.degree i ≤ ∑ i : Fin (n+1), (shift G' f i) ^ 2 * G'.degree i := by
  simp only [shift, sub_sq', right_distrib, sub_mul, sum_add_distrib, sum_sub_distrib,
   add_sub_assoc]
  conv_rhs => arg 2; arg 2; arg 2; intro i; rw [mul_assoc, mul_assoc]
  rw [← mul_sum, ← mul_sum, ← mul_sum, hf, mul_zero, mul_zero, sub_zero, le_add_iff_nonneg_left]
  positivity

theorem min_pos_neg_le_gap {f : Fin (n+1) → ℝ} (hf : ∑ i, f i * G'.degree i = 0) (_ : 0 < ∑ i, f i ^ 2 * G'.degree i) :
    min (R G' (shift G' f)⁺) (R G' (shift G' f)⁻) ≤ R G' f := by
  set g := shift G' f with hg

  have h1 (i j : Fin (n+1)) : (g⁺ i - g⁺ j) ^ 2 + (g⁻ i - g⁻ j) ^ 2 ≤ (f i - f j) ^ 2 := by
    calc
      _ ≤ (g i - g j) ^ 2 := by simp [posPart_sub_sq_add_negPart_sub_sq]
      _ = (f i - f j) ^ 2 := by simp_rw [hg, shift]; nlinarith
  have h2 : ∑ i, f i ^ 2 * G'.degree i ≤ ∑ i, (g⁺ i ^ 2 + g⁻ i ^ 2) * G'.degree i := by
    calc
      _ ≤ ∑ i, g i ^ 2 * G'.degree i := sum_sq_deg_le G' hf
      _ = ∑ i, (g⁺ i - g⁻ i) ^ 2 * G'.degree i := by simp_rw [Pi.posPart_apply, Pi.negPart_apply, posPart_sub_negPart]
      _ ≤ ∑ i, (g⁺ i ^ 2 + g⁻ i ^ 2) * G'.degree i := by
       gcongr;
       rw [Pi.posPart_apply, Pi.negPart_apply];
       exact sub_sq_le_sq_add_sq (posPart_nonneg g _) (negPart_nonneg g _);
  calc
    _ ≤ (∑ (i) (j) with G'.Adj i j, ((g⁺ i - g⁺ j) ^ 2) + ∑ (i) (j) with G'.Adj i j, ((g⁻ i - g⁻ j) ^ 2)) / (2 * ∑ i, g⁺ i ^ 2 * G'.degree i + 2 * ∑ i, g⁻ i ^ 2 * G'.degree i) := by
      apply min_le_mediant'; repeat positivity;
    _ = (∑ (i) (j) with G'.Adj i j, ((g⁺ i - g⁺ j) ^ 2 + (g⁻ i - g⁻ j) ^ 2)) / (2 * ∑ i, (g⁺ i ^ 2 + g⁻ i ^ 2) * G'.degree i) := by
      simp_rw [← mul_add, ← sum_add_distrib, add_mul];
    _ ≤ (∑ (i) (j) with G'.Adj i j, (f i - f j) ^ 2) / (2 * ∑ i, (g⁺ i ^ 2 + g⁻ i ^ 2) * G'.degree i) := by
      gcongr; simp_rw [h1]
    _ ≤ (∑ (i) (j) with G'.Adj i j, (f i - f j) ^ 2) / (2 * ∑ i, f i ^ 2 * G'.degree i) := by gcongr;
    _ = R G' f := rfl

lemma sum_mul_degree_eq_sum_sub_mul_vol_Iic {f : Fin (n+1) → ℝ} (h0 : f (Fin.last n) = 0) :
    ∑ i, f i * G'.degree i =
      ∑ i : Fin n, (f i.castSucc - f i.succ) * vol G' (Iic i.castSucc) := by
  have hdeg (i : Fin (n+1)) :
      (G'.degree i : ℝ) = (vol G' (Iic i) : ℝ) - vol G' (Iio i) := by
    rw [vol, ← insert_Iio, sum_insert (by simp), Nat.cast_add, vol, add_sub_cancel_right]
  have hIio (i : Fin n) : Iio i.succ = Iic i.castSucc := by
    ext j
    exact mem_Iio.trans (Fin.le_castSucc_iff.symm.trans mem_Iic.symm)
  simp_rw [hdeg, mul_sub, sum_sub_distrib]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i ↦ f i * (vol G' (Iio i) : ℝ))]
  simp [h0, hIio, show Iio (0 : Fin (n+1)) = ∅ from Iio_bot, vol_empty, sub_mul, sum_sub_distrib]

lemma sum_sweep_sub_eq_posPart {f : Fin (n+1) → ℝ} (hf : Antitone f) (u v : Fin (n+1)) :
    (∑ i : Fin n, if u ≤ i.castSucc ∧ i.castSucc < v then f i.castSucc - f i.succ else 0) =
      (f u - f v)⁺ := by
  let g (k : Fin (n+1)) := f (min (max k u) v)
  calc
    _ = ∑ i : Fin n, (g i.castSucc - g i.succ) := by
      refine sum_congr rfl fun i _ ↦ ?_
      grind
    _ = g 0 - g (Fin.last n) := by
      rw [sum_sub_distrib, sub_eq_sub_iff_add_eq_add, ← Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    _ = (f u - f v)⁺ := by
      simp [g, max_eq_left (Fin.le_last u), min_eq_right (Fin.le_last v)]
      rw [hf.map_inf, sup_sub, sub_self, posPart_def]

lemma sum_adj_abs_sub_eq_two_mul_sum_cut {f : Fin (n+1) → ℝ} (hf : Antitone f) :
    (∑ u ∼[G'] v, |f u - f v|) =
      2 * ∑ i : Fin n, (f i.castSucc - f i.succ) * |∂ G' (Iic i.castSucc)| := by
  simp_rw [mul_cut_eq_sum_adj, mem_product, mem_compl, mem_Iic, not_le]
  rw [sum_comm]
  simp_rw [sum_sweep_sub_eq_posPart hf, two_mul]
  nth_rw 2 [sum_adj_comm G' (fun u v ↦ (f u - f v)⁺)]
  simp only [← sum_add_distrib, ← posPart_neg, neg_sub, ← posPart_add_negPart]

lemma minSweepConductance_sq_div_two_le_R {f : Fin (n+1) → ℝ} (hf : Monotone f)
  (h0 : ∑ i, f i * G'.degree i = 0) (hpos : 0 < ∑ i : Fin (n + 1), f i ^ 2 * ↑(G'.degree i)) :
    minSweepConductance G' ^ 2 / 2 ≤ R G' f := by
  set α := minSweepConductance G'
  set f' := (shift G' f)⁺ with hf'
  rcases min_le_iff.1 (min_pos_neg_le_gap G' h0 hpos) with h | h
  · calc
      _ = α ^ 2 / 2 * ((∑ i : Fin (n + 1), f' i ^ 2 * G'.degree i) ^ 2 /
          (∑ i : Fin (n + 1), f' i ^ 2 * G'.degree i) ^ 2) := sorry
      _ = α ^ 2 / 2 * ((∑ i : Fin n, (f' i.castSucc ^ 2 - f' i.succ ^ 2) * vol G' (Iic i.castSucc)) ^ 2 /
          (∑ i : Fin (n + 1), f' i ^ 2 * G'.degree i) ^ 2) := by
        rw [sum_mul_degree_eq_sum_sub_mul_vol_Iic G' (f := fun i ↦ f' i ^ 2)]
        rw [hf', shift_pos_n_eq_zero G' hf, zero_pow two_ne_zero]
      _ = α ^ 2 / 2 * ((∑ i : Fin n, (f' i.castSucc ^ 2 - f' i.succ ^ 2) *
          min (vol G' (Iic i.castSucc)) (vol G' (Iic i.castSucc)ᶜ)) ^ 2 /
          (∑ i : Fin (n + 1), f' i ^ 2 * G'.degree i) ^ 2) := sorry
      _ = (∑ i : Fin n, (f' i.castSucc ^ 2 - f' i.succ ^ 2) *
          (α * min (vol G' (Iic i.castSucc)) (vol G' (Iic i.castSucc)ᶜ))) ^ 2 /
          (2 * (∑ i : Fin (n + 1), f' i ^ 2 * G'.degree i) ^ 2) := by
        rw [div_mul_div_comm, ← mul_pow, mul_sum]
        simp_rw [mul_left_comm (α : ℝ)]
      _ ≤ (∑ i : Fin n, (f' i.castSucc ^ 2 - f' i.succ ^ 2) * |∂ G' (Iic i.castSucc)|) ^ 2 /
          (2 * (∑ i : Fin (n + 1), f' i ^ 2 * G'.degree i) ^ 2) := by
        have hd (i : Fin n) : 0 ≤ f' i.castSucc ^ 2 - f' i.succ ^ 2 :=
          sub_nonneg.mpr (shift_pos_sq_antitone G' hf i.castSucc_lt_succ.le)
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply pow_le_pow_left₀ (sum_nonneg fun i _ ↦ mul_nonneg (hd i) (by positivity))
        exact sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (alpha_mul_min_vol_le_cut G' i.castSucc) (hd i)
      _ = (∑ (i : Fin (n + 1)) (j : Fin (n + 1)) with G'.Adj i j, |f' i ^ 2 - f' j ^ 2|) ^ 2 /
          (8 * (∑ i : Fin (n + 1), f' i ^ 2 * G'.degree i) ^ 2) := by
        rw [sum_adj_abs_sub_eq_two_mul_sum_cut G' (shift_pos_sq_antitone G' hf)]
        ring
      _ ≤ (∑ (i : Fin (n + 1)) (j : Fin (n + 1)) with G'.Adj i j, (f' i + f' j) ^ 2) *
          (∑ (i : Fin (n + 1)) (j : Fin (n + 1)) with G'.Adj i j, (f' i - f' j) ^ 2) /
          (8 * (∑ i : Fin (n + 1), f' i ^ 2 * G'.degree i) ^ 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa only [sum_filter, sum_product, sq_sub_sq, abs_mul, sq_abs] using
          sum_mul_sq_le_sq_mul_sq ((univ ×ˢ univ).filter fun p ↦ G'.Adj p.1 p.2)
            (fun p ↦ |f' p.1 + f' p.2|) (fun p ↦ |f' p.1 - f' p.2|)
      _ ≤ (∑ (i : Fin (n + 1)) (j : Fin (n + 1)) with G'.Adj i j, (f' i + f' j) ^ 2) *
          (∑ (i : Fin (n + 1)) (j : Fin (n + 1)) with G'.Adj i j, (f' i - f' j) ^ 2) /
          (2 * (∑ (i : Fin (n + 1)) (j : Fin (n + 1)) with G'.Adj i j, (f' i + f' j) ^ 2) *
            (∑ i : Fin (n + 1), f' i ^ 2 * G'.degree i)) :=
        sweep_div_le_of_le_four_mul (by positivity) (by positivity) (sum_adj_add_sq_le G' f')
      _ ≤ (∑ (i : Fin (n + 1)) (j : Fin (n + 1)) with G'.Adj i j, (f' i - f' j) ^ 2) /
          (2 * ∑ i : Fin (n + 1), f' i ^ 2 * G'.degree i) := by
        rw [mul_assoc (2 : ℝ), mul_left_comm (2 : ℝ)]
        exact mul_div_mul_left_le (by positivity)
      _ ≤ R G' f := h
  · calc
      _ ≤ R G' ((shift G' f)⁻) := sorry
      _ ≤ R G' f := h

end

-- Why can this not be infered without unfolding?
instance instDecidableRelFinAdj : DecidableRel (G.overFin hc).Adj := by
  unfold SimpleGraph.overFin; infer_instance

-- If n = 0, then minConductance = 1 and gap = 0.
-- maybe replace hn by Nontrivial V
include hc in
theorem cheegerIneq_hard [DecidableEq V] (hn : 0 < n) : (minConductance G : ℝ)^2 / 2 ≤ gap G := by
  suffices ∀ G' : SimpleGraph (Fin (n + 1)), ∀ _ : DecidableRel G'.Adj, (minConductance G' : ℝ)^2 / 2 ≤ gap G' by
    rw [← minConductance_equiv (G.overFinIso hc), ← gap_equiv (G.overFinIso hc)]
    exact this (G.overFin hc) (instDecidableRelFinAdj G hc)
  intro G' _
  apply le_ciInf
  intro f
  wlog h : Monotone f.1 generalizing G'
  · let s := Tuple.sort f.1
    let e := SimpleGraph.Iso.map s.symm G'
    rw [minConductance_equiv e.symm, ← extracted e.symm]
    apply this (G'.map s.symm.toEmbedding) _ (myEquiv e.symm f)
    simp_rw [myEquiv, RelIso.coe_fn_toEquiv, Equiv.coe_fn_mk, e]
    have hsymm : (SimpleGraph.Iso.map (Equiv.symm s) G').symm = ⇑s := by funext i; simp
    rw [hsymm]
    exact Tuple.monotone_sort f.1
  · by_cases hd : ∀ v, 0 < G'.degree v
    · have hpos : 0 < ∑ i : Fin (n + 1), f.1 i ^ 2 * ↑(G'.degree i) := by
        apply sum_pos' (by intros; positivity)
        simp only [mem_univ, ne_eq, Nat.cast_pos, hd, mul_pos_iff_of_pos_right,
        true_and, sq_pos_iff]
        let hf0 := f.2.2
        simp_rw [Function.ne_iff, Pi.zero_apply] at hf0
        exact hf0
      calc
        _ ≤ minSweepConductance G' ^ 2 / (2 : ℝ) := by gcongr; exact minConductance_le_minSweepConductance G';
        _ ≤ R G' f := minSweepConductance_sq_div_two_le_R G' h f.2.1 hpos
    · convert_to 0 ≤ R G' f
      · simp only [not_forall, not_lt, nonpos_iff_eq_zero] at hd
        obtain ⟨v0, hv0⟩ := hd
        simp only [div_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          pow_eq_zero_iff, NNReal.coe_eq_zero, or_false]
        apply minConductance_eq_zero_of_degree_zero hv0
        simp [hn]
      · exact R_nonneg G' ↑f

end hard
