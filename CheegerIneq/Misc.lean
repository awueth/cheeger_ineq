import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity
import Aesop

theorem ite_or {α : Type u_1} [AddZeroClass α] (P Q : Prop) [Decidable P] [Decidable Q] (h : ¬(P ∧ Q)) (a : α) :
    (if P ∨ Q then a else 0) = (if P then a else 0) + if Q then a else 0 := by aesop

-- This was formulated as `≤` but `=` is always true
theorem calc_helper1 (a b c d : ℝ) : 2 * a ^ 2 * b / (2 * (a * c * d)) = a * b / (c * d) := by
    rcases eq_or_ne a 0 with rfl | ha; · simp
    rcases eq_or_ne c 0 with rfl | hc; · simp
    rcases eq_or_ne d 0 with rfl | hd; · simp
    field_simp
    ring

-- This is false if `b = 0` unless we make a non-negativity assumption on `a, c, d`.
theorem calc_helper2 (a b c d : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      (a * b * c) / (b * d) ≤ (a * c) / d := by
    rcases eq_or_ne b 0 with rfl | hb
    · simp only [mul_zero, zero_mul, div_zero]
      positivity
    apply le_of_eq
    rcases eq_or_ne d 0 with rfl | hd; · simp
    field_simp
    ring

theorem posPart_sub_sq_add_negPart_sub_sq (a b : ℝ) :
    (a⁺ - b⁺) ^ 2 + (a⁻ - b⁻) ^ 2 ≤ (a - b) ^ 2 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [posPart_eq_zero.mpr ha, posPart_eq_zero.mpr hb,
      negPart_eq_neg.mpr ha, negPart_eq_neg.mpr hb]
    nlinarith
  · rw [posPart_eq_zero.mpr ha, negPart_eq_zero.mpr hb,
      negPart_eq_neg.mpr ha, posPart_eq_self.mpr hb]
    nlinarith
  · rw [posPart_eq_self.mpr ha, negPart_eq_neg.mpr hb,
      negPart_eq_zero.mpr ha, posPart_eq_zero.mpr hb]
    nlinarith
  · rw [posPart_eq_self.mpr ha, posPart_eq_self.mpr hb,
      negPart_eq_zero.mpr ha, negPart_eq_zero.mpr hb]
    nlinarith

theorem Set.not_mem_setOf_eq {α : Type u} {x : α} {p : α → Prop} : (x ∉ {y | p y}) = ¬p x := rfl

theorem Set.setOf_eq_empty_iff {α : Type u} {p : α → Prop} : {x | p x} = ∅ ↔ ∀ x, ¬p x := by
  rw [Set.eq_empty_iff_forall_not_mem]
  rfl

theorem sub_sq_le_sq_add_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a - b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  simp only [sub_sq', tsub_le_iff_right, le_add_iff_nonneg_right]
  positivity

theorem mediant_left {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : a / c ≤ b / d) :
    (a + b) / (c + d) ≤ b / d := by
  rw [div_le_div_iff (a := a + b) (b := c + d) (c := b) (d := d) (add_pos hc hd) hd]
  rw [add_mul, mul_add, add_le_add_iff_right]
  rw [div_le_div_iff hc hd] at h
  exact h

theorem mediant_right {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : a / c ≤ b / d) :
    a / c ≤ (a + b) / (c + d) := by
  rw [div_le_div_iff (a := a) (b := c) (c := a + b) (d := c + d) hc (add_pos hc hd)]
  rw [add_mul, mul_add, add_le_add_iff_left]
  rw [div_le_div_iff hc hd] at h
  exact h

theorem min_le_mediant {c d : ℝ} (a b : ℝ) (hc : 0 < c) (hd : 0 < d) :
    min (a / c) (b / d) ≤ (a + b) / (c + d) := by
  by_cases h : a / c ≤ b / d
  · rw [min_eq_left h]
    exact mediant_right hc hd h
  · push_neg at h
    apply le_of_lt at h
    rw [min_eq_right h]
    rw [add_comm a b, add_comm c d]
    apply mediant_right hd hc h

-- only c and d have to be nonnegative
theorem min_le_mediant' {a b c d : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
    min (a / c) (b / d) ≤ (a + b) / (c + d) := by
  intro ha hb hc hd
  by_cases hc : c = 0
  · rw [hc, div_zero]
    have : min 0 (b / d) = 0 := by
      apply min_eq_left
      positivity
    rw [this]
    positivity
  · by_cases hd : d = 0
    · rw [hd, div_zero]
      have : min (a / c) 0 = 0 := by
        apply min_eq_right
        positivity
      rw [this]
      positivity
    · apply min_le_mediant
      · positivity
      · positivity

theorem sdiff_univ {α : Type*} [Fintype α] [DecidableEq α] (s₁ : Finset α) : s₁ \ Finset.univ = ∅ := by
  simp only [Finset.sdiff_eq_empty_iff_subset, Finset.subset_univ]

-- TODO : make this proof nicer
theorem Set.exists_not_mem_of_lt {α : Type*} {s : Set α} (h : s ⊂ Set.univ) : ∃ v, v ∉ s := by
  by_contra hc
  push_neg at hc
  have : s = Set.univ := by
    exact Set.eq_univ_of_univ_subset fun ⦃a⦄ _ ↦ hc a
  apply Eq.not_lt at this
  contradiction

-- TODO : also make this nicer
theorem Finset.exists_not_mem_of_lt {α : Type*} [Fintype α] {s : Finset α} (h : s ⊂ Finset.univ) : ∃ v, v ∉ s := by
  refine Set.exists_not_mem_of_lt ?h
  exact gt_of_ge_of_gt (fun ⦃a⦄ _ ↦ trivial) h

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem degree_pos_of_connected_one_lt_card (hG : G.Connected) (hc : 1 < Fintype.card V) (v : V) : 0 < G.degree v := by
  rw [SimpleGraph.degree_pos_iff_exists_adj G v]
  obtain ⟨u, h⟩ := Fintype.exists_ne_of_one_lt_card hc v
  obtain ⟨w⟩ := SimpleGraph.Connected.set_univ_walk_nonempty hG u v

  have hw : 0 < w.length := by -- how to do this without tactics? is there a way to obtain the contrapositive of w.eq_of_length_eq_zero?
    by_contra h
    rw [not_lt, nonpos_iff_eq_zero] at h
    apply w.eq_of_length_eq_zero at h
    contradiction

  use w.getVert (w.length - 1)
  apply SimpleGraph.Adj.symm
  simp_rw [← SimpleGraph.Walk.getVert_length w]
  convert_to G.Adj (w.getVert (w.length - 1)) (w.getVert (w.length - 1 + 1)); congr; exact (Nat.sub_eq_iff_eq_add hw).mp rfl;
  apply SimpleGraph.Walk.adj_getVert_succ w (i := w.length-1)
  exact Nat.sub_one_lt_of_le hw (le_refl _)

/- unnecessary
theorem exists_not_mem_pos_degree {s : Finset V} (h₁ : s.Nonempty) (h₂ : s ⊂ Finset.univ) (hG : G.Connected) :
    ∃ v ∉ s, 0 < G.degree v := by
  have hc : 1 < Fintype.card V := sorry
  simp only [degree_pos_of_connected_one_lt_card hG hc, and_true]
  sorry
-/

theorem Nat.eq_one_or_one_lt_of_pos {n : ℕ} (h : 0 < n) : n = 1 ∨ 1 < n := LE.le.eq_or_gt h
