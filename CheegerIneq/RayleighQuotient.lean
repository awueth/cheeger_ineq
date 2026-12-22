module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# The Rayleigh quotient of a matrix

The Rayleigh quotient of a square matrix over an `RCLike` field is defined using
dot products and agrees with the Rayleigh quotient of its associated continuous
linear endomorphism of Euclidean space.
-/

@[expose] public section

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- The Rayleigh quotient of a matrix at a vector. -/
noncomputable def rayleighQuotient (A : Matrix n n 𝕜) (x : n → 𝕜) : ℝ :=
  RCLike.re (star x ⬝ᵥ A *ᵥ x) / RCLike.re (star x ⬝ᵥ x)

theorem rayleighQuotient_eq_toEuclideanCLM [DecidableEq n] (A : Matrix n n 𝕜) (x : n → 𝕜) :
    A.rayleighQuotient x =
      (toEuclideanCLM (n := n) (𝕜 := 𝕜) A).rayleighQuotient (WithLp.toLp 2 x) := by
  unfold rayleighQuotient ContinuousLinearMap.rayleighQuotient
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm, norm_sq_eq_re_inner (𝕜 := 𝕜)]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM]
  rw [dotProduct_comm (A *ᵥ x), dotProduct_comm x]

theorem rayleighQuotient_eq_dotProduct (A : Matrix n n ℝ) (x : n → ℝ) :
    A.rayleighQuotient x = (x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ x) := by
  simp [rayleighQuotient]

@[simp] theorem rayleighQuotient_apply_zero (A : Matrix n n 𝕜) :
    A.rayleighQuotient 0 = 0 := by
  simp [rayleighQuotient]

end Matrix
