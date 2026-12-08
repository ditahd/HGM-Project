import HGM.Extras.DworkGeometry.CohomologyTopology
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compactness of the actual projective Dwork fibers

The standard unit sphere surjects continuously onto projectivization.
Thus complex projective space, and the closed polynomial hypersurface
inside it, are compact in their actual quotient topologies.
-/

noncomputable section

namespace HGM.Extras.DworkGeometry

open HGM.Extras.DworkGeometry
open scoped LinearAlgebra.Projectivization

private theorem sphere_vector_ne_zero {N : ℕ}
    (x : Metric.sphere (0 : Fin N → ℂ) 1) : (x : Fin N → ℂ) ≠ 0 := by
  intro hx
  have hh := x.property
  change dist (x : Fin N → ℂ) 0 = 1 at hh
  rw [hx, dist_self] at hh
  exact zero_ne_one hh

/-- The standard quotient map restricted to the actual unit sphere. -/
def sphereProjection (N : ℕ) :
    Metric.sphere (0 : Fin N → ℂ) 1 → ℙ ℂ (Fin N → ℂ) :=
  fun x => Projectivization.mk ℂ x (sphere_vector_ne_zero x)

theorem continuous_sphereProjection (N : ℕ) : Continuous (sphereProjection N) := by
  exact (continuous_projective_mk N).comp
    (continuous_subtype_val.subtype_mk sphere_vector_ne_zero)

theorem sphereProjection_surjective (N : ℕ) : Function.Surjective (sphereProjection N) := by
  intro p
  induction p using Projectivization.ind with
  | h x hx =>
      let c : ℂ := (‖x‖ : ℂ)⁻¹
      let y : Fin N → ℂ := c • x
      have hy : y ∈ Metric.sphere (0 : Fin N → ℂ) 1 := by
        change dist y 0 = 1
        rw [dist_zero_right]
        simp only [y, c, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg x)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
      refine ⟨⟨y, hy⟩, ?_⟩
      change Projectivization.mk ℂ y _ = Projectivization.mk ℂ x hx
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      exact ⟨c, rfl⟩

/-- Compactness uses the genuine sphere quotient, including in dimension
zero; no finite-dimensionality assertion about cohomology is imposed. -/
instance projectiveCompactSpace (N : ℕ) : CompactSpace (ℙ ℂ (Fin N → ℂ)) := by
  constructor
  have hh := isCompact_univ.image (continuous_sphereProjection N)
  rw [Set.image_univ, Set.range_eq_univ.mpr (sphereProjection_surjective N)] at hh
  exact hh

instance fiberCompactSpace (N : ℕ) (ψ : ℂ) : CompactSpace (projectiveFiber N ψ) :=
  isCompact_iff_compactSpace.mp (projectiveFiber_isClosed N ψ).isCompact

end HGM.Extras.DworkGeometry
