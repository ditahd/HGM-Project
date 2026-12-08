import HGM.Core.Model.Response
import HGM.Monoid.Products.CoupledCancellation

/-! The canonical sequence models have the exact rational coordinates used in
the general cancellation-kernel theorem. -/

noncomputable section
open Polynomial

namespace HGM.Triple

/-- Fixed-denominator numerator coordinates of the actual triple model. -/
def rationalCoordinates (T : HGM.Triple) :
    CoupledCancellation.RationalCoordinates T.system T.d where
  denominator := T.delta
  denominator_ne_zero := by
    simpa only [delta, ne_eq, Polynomial.comp_neg_X_eq_zero_iff] using T.g_ne_zero
  numerator := T.modelNumeratorEquiv
  series_spec a := by
    rw [T.system_observationSeries,
      Sequence.polynomial_mul_positivePart T.delta T.d (by rw [T.delta_natDegree]) a,
      T.modelNumeratorEquiv_apply]

@[simp] theorem rationalCoordinates_denominator (T : HGM.Triple) :
    T.rationalCoordinates.denominator = T.delta := rfl

@[simp] theorem rationalCoordinates_numerator (T : HGM.Triple) :
    T.rationalCoordinates.numerator = T.modelNumeratorEquiv := rfl

/-- The transfer numerator is precisely `ν f(-t)`, with the manuscript's fixed
spectral denominator; common factors are not cancelled. -/
theorem rationalCoordinates_transferNumerator (T : HGM.Triple) :
    T.rationalCoordinates.transferNumerator = Polynomial.C T.nu * T.f.comp (-Polynomial.X) := by
  change (1 + Polynomial.X) *
    ((T.modelNumeratorEquiv T.system.e : Polynomial.degreeLT ℝ T.d) : ℝ[X]) = _
  rw [T.system_e, T.modelNumeratorEquiv_apply, T.numerator_e]
  exact T.responseNumerator_mul

end HGM.Triple
