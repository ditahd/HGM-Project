import HGM.Monoid.Products.ModelCancellation
import HGM.Monoid.Products.CrossCancellation

/-! # The observation half of the two canonical cancellations

The state space and observation kernel here are the actual paired canonical
models, and the common factor is the manuscript's `r₂₁ = gcd(q₁,p₂)`.
-/

noncomputable section
open Polynomial

namespace HGM.Triple

private theorem cross_denominator (T U : HGM.Triple) :
    T.rationalCoordinates.denominator =
      (U.p.gcd T.q).poly.comp (-X) * (T.crossReducedG U).comp (-X) :=
  (T.cross_comp_mul_reduced_g U).symm

private theorem cross_transfer_numerator (T U : HGM.Triple) :
    U.rationalCoordinates.transferNumerator =
      U.nu • ((U.p.gcd T.q).poly.comp (-X) * (T.crossReducedF U).comp (-X)) := by
  rw [U.rationalCoordinates_transferNumerator, T.cross_comp_mul_reduced_f,
    Polynomial.smul_eq_C_mul]

private theorem sign_ne_zero (T : HGM.Triple) : T.nu ≠ 0 := by
  unfold nu
  exact pow_ne_zero _ (by norm_num)

/-- The full rational generating-series formula of
`eq:paired-observation-series` on every canonical paired state. -/
theorem paired_observation_fraction (T U : HGM.Triple) (z : T.ModelSpace) (w : U.ModelSpace) :
    (Coupled.coupled T.system U.system).observationSeries (z,w) =
      ((C U.nu * U.f.comp (-X) * (T.modelNumeratorEquiv z : ℝ[X]) +
        T.delta * (U.modelNumeratorEquiv w : ℝ[X]) : ℝ[X]) : PowerSeries ℝ) *
      (((T.delta * U.delta : ℝ[X]) : PowerSeries ℝ))⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by
    rw [Polynomial.coe_mul, map_mul, T.delta_series_constantCoeff,
      U.delta_series_constantCoeff]
    norm_num)).mpr
  rw [mul_comm]
  simpa only [rationalCoordinates_denominator, rationalCoordinates_numerator,
    U.rationalCoordinates_transferNumerator] using
    CoupledCancellation.paired_numerator_identity T.rationalCoordinates U.rationalCoordinates z w

/-- The dimension of `N = ker σ` on the whole canonical pair space is exactly
`deg r₂₁`, as asserted by `eq:cancellation-dimensions`. -/
theorem paired_invisible_finrank (T U : HGM.Triple) :
    Module.finrank ℝ (Coupled.coupled T.system U.system).invisible =
      (U.p.gcd T.q).poly.natDegree := by
  exact CoupledCancellation.finrank_paired_invisible T.rationalCoordinates U.rationalCoordinates
    (cross_denominator T U) (cross_transfer_numerator T U)
    (T.cross_reduced_comp_coprime U) (T.cross_reduced_comp_f_ne_zero U)
    (T.cross_reduced_comp_g_ne_zero U) (sign_ne_zero U)
    _ (T.cross_reduced_comp_g_degree_add U).symm (T.cross_reduced_comp_f_degree_add U).symm

/-- The exact generating-polynomial parameterization of the actual pair-space
observation kernel (`eq:explicit-observation-kernel`). -/
theorem mem_paired_invisible_iff (T U : HGM.Triple) (z : T.ModelSpace) (w : U.ModelSpace) :
    (z,w) ∈ (Coupled.coupled T.system U.system).invisible ↔
      ∃ k : ℝ[X], k.degree < (U.p.gcd T.q).poly.natDegree ∧
        (T.modelNumeratorEquiv z : ℝ[X]) = (T.crossReducedG U).comp (-X) * k ∧
        (U.modelNumeratorEquiv w : ℝ[X]) = -U.nu • ((T.crossReducedF U).comp (-X) * k) := by
  exact CoupledCancellation.paired_invisible_parameter T.rationalCoordinates U.rationalCoordinates
    (cross_denominator T U) (cross_transfer_numerator T U)
    (T.cross_reduced_comp_coprime U) (T.cross_reduced_comp_f_ne_zero U)
    (T.cross_reduced_comp_g_ne_zero U) (sign_ne_zero U)
    _ (T.cross_reduced_comp_g_degree_add U).symm (T.cross_reduced_comp_f_degree_add U).symm z w

/-- Coprimality of the observation cross factors makes observation injective
on the entire pair space, including states that are not reachable. -/
theorem paired_observation_injective_of_coprime (T U : HGM.Triple)
    (hqp : IsCoprime U.p.poly T.q.poly) :
    Function.Injective (Coupled.coupled T.system U.system).observation := by
  apply LinearMap.ker_eq_bot.mp
  change (Coupled.coupled T.system U.system).invisible = ⊥
  apply Submodule.finrank_eq_zero.mp
  have hg : (U.p.gcd T.q).poly = 1 :=
    (U.p.gcd T.q).monic.eq_one_of_isUnit ((gcd_isUnit_iff _ _).mpr hqp)
  rw [T.paired_invisible_finrank, hg, natDegree_one]

/-- The reduced first-coordinate coefficient is exactly `g₁(-t)/r₂₁(-t)`. -/
theorem crossReducedG_comp_eq_div (T U : HGM.Triple) :
    (T.crossReducedG U).comp (-X) =
      T.g.comp (-X) / (U.p.gcd T.q).poly.comp (-X) := by
  apply mul_left_cancel₀ (T.cross_comp_gcd_ne_zero U)
  rw [T.cross_comp_mul_reduced_g]
  exact (EuclideanDomain.mul_div_cancel' (T.cross_comp_gcd_ne_zero U)
    ⟨(T.crossReducedG U).comp (-X), (T.cross_comp_mul_reduced_g U).symm⟩).symm

/-- The reduced second-coordinate coefficient is exactly `f₂(-t)/r₂₁(-t)`. -/
theorem crossReducedF_comp_eq_div (T U : HGM.Triple) :
    (T.crossReducedF U).comp (-X) =
      U.f.comp (-X) / (U.p.gcd T.q).poly.comp (-X) := by
  apply mul_left_cancel₀ (T.cross_comp_gcd_ne_zero U)
  rw [T.cross_comp_mul_reduced_f]
  exact (EuclideanDomain.mul_div_cancel' (T.cross_comp_gcd_ne_zero U)
    ⟨(T.crossReducedF U).comp (-X), (T.cross_comp_mul_reduced_f U).symm⟩).symm

/-- The manuscript's division notation for the explicit observation kernel. -/
theorem mem_paired_invisible_iff_div (T U : HGM.Triple) (z : T.ModelSpace) (w : U.ModelSpace) :
    (z,w) ∈ (Coupled.coupled T.system U.system).invisible ↔
      ∃ k : ℝ[X], k.degree < (U.p.gcd T.q).poly.natDegree ∧
        (T.modelNumeratorEquiv z : ℝ[X]) =
          (T.g.comp (-X) / (U.p.gcd T.q).poly.comp (-X)) * k ∧
        (U.modelNumeratorEquiv w : ℝ[X]) =
          -U.nu • ((U.f.comp (-X) / (U.p.gcd T.q).poly.comp (-X)) * k) := by
  rw [mem_paired_invisible_iff, crossReducedG_comp_eq_div, crossReducedF_comp_eq_div]

end HGM.Triple
