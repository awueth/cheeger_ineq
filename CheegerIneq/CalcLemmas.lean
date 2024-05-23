import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import CheegerIneq.Cut
import CheegerIneq.Volume
import Mathlib.Data.FinEnum
import Mathlib.Data.Fin.Tuple.Sort

open BigOperators Finset Matrix

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable [FinEnum V]


lemma calc35 {f : ℕ → ℝ} (d : ℕ → ℝ) (hf : f (FinEnum.card V - 1) = 0) :
    ∑ i ∈ range (FinEnum.card V), f i • d i =
    ∑ i ∈ range (FinEnum.card V - 1), (f i - f (i + 1)) • (∑ j ∈ range (i+1), d j) := by
  rw [Finset.sum_range_by_parts, hf, zero_smul, zero_sub, ← Finset.sum_neg_distrib]
  conv_lhs => arg 2; intro i; rw [← neg_smul, neg_sub]
