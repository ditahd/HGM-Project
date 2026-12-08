import HGM.Core.FreeGroups.PingPong
import HGM.Core.FreeGroups.FiniteKernel
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The projective kernel of a bilinear-form isometry group

Every scalar isometry of a nonzero real bilinear form has square one.
Consequently a torsion-free group embedded in a real isometry group still
embeds in its actual projective image. This applies to the central extensions
in the manuscript without identifying the linear group with a free product.
-/

namespace HGM.Core.ProjectiveKernel

open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A scalar isometry of a nonzero bilinear form has square equal to one. -/
theorem scalar_isometry_square_one (Q : BilinForm ℝ V) (hQ : Q ≠ 0)
    (T : V ≃ₗ[ℝ] V) (hiso : ∀ x y, Q (T x) (T y) = Q x y)
    (r : ℝ) (hscalar : T.toLinearMap = r • LinearMap.id) : T ^ 2 = 1 := by
  have hT (x : V) : T x = r • x := by
    exact congrArg (fun f : V →ₗ[ℝ] V => f x) hscalar
  obtain ⟨x, y, hxy⟩ : ∃ x y, Q x y ≠ 0 := by
    by_contra! h
    apply hQ
    ext x y
    exact h x y
  have hpair : r * r * Q x y = Q x y := by
    simpa only [hT, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
      using hiso x y
  have hr : r * r = 1 := (mul_right_cancel₀ hxy) (by simpa using hpair)
  ext v
  change T (T v) = v
  simp only [hT, smul_smul, hr, one_smul]

/-- The actual projective kernel inside a group of isometries has exponent
at most two. No nondegeneracy or dimension hypothesis is needed. -/
theorem projective_kernel_square_one (Q : BilinForm ℝ V) (hQ : Q ≠ 0)
    (T : V ≃ₗ[ℝ] V) (hiso : ∀ x y, Q (T x) (T y) = Q x y)
    (hproj : HGM.PingPong.projectiveAction T = 1) : T ^ 2 = 1 := by
  obtain ⟨r, hr⟩ := HGM.PingPong.scalar_of_projectiveAction_eq_one T hproj
  exact scalar_isometry_square_one Q hQ T hiso r hr

/-- No ℤ² in the genuine projective image implies no ℤ² in the real linear
isometry group, including its possible central scalar extension. -/
theorem no_zTwo_of_projective_image (Q : BilinForm ℝ V) (hQ : Q ≠ 0)
    (Γ : Subgroup (V ≃ₗ[ℝ] V))
    (hΓ : ∀ g ∈ Γ, ∀ x y, Q (g x) (g y) = Q x y)
    (hproj : ∀ f : Multiplicative (ℤ × ℤ) →*
      (HGM.PingPong.projectiveAction.comp Γ.subtype).range,
      ¬ Function.Injective f) :
    ∀ f : Multiplicative (ℤ × ℤ) →* Γ, ¬ Function.Injective f := by
  let π := HGM.PingPong.projectiveAction.comp Γ.subtype
  apply HGM.Core.FiniteKernel.no_embedding_of_square_kernel π.rangeRestrict ?_ hproj
  intro g hg
  apply Subtype.ext
  apply projective_kernel_square_one Q hQ g.val (hΓ g.val g.property)
  exact congrArg Subtype.val hg

end HGM.Core.ProjectiveKernel
