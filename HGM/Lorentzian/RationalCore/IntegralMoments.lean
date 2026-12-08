import HGM.Core.Model.Arithmetic
import HGM.Lorentzian.Classification.Bridge
import HGM.Lorentzian.Normalization.RawEndpoint

/-! # Integral coefficients of the moment series -/

noncomputable section

open Polynomial

namespace HGM.Lorentzian

/-- The moments of an integral triple are integers, since its response descends
to an integer power series and `W = (1 + X) * responseSeries`. -/
theorem moment_integral (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (i : ℕ) :
    ∃ a : ℤ, PowerSeries.coeff i (1 + T.functionSeries) = (a : ℝ) := by
  obtain ⟨F, hF⟩ := T.responseSeries_descends (Int.castRingHom ℝ) Int.cast_injective P Q hP hQ
  have h : PowerSeries.map (Int.castRingHom ℝ) (1 + (1 + PowerSeries.X) * F) =
      1 + T.functionSeries := by
    simp only [map_add, map_one, map_mul, PowerSeries.map_X, hF, T.one_add_X_mul_responseSeries]
  refine ⟨PowerSeries.coeff i (1 + (1 + PowerSeries.X) * F), ?_⟩
  rw [← h, PowerSeries.coeff_map]
  rfl

/-- Positive vertical surgery on integer polynomials yields integral core polynomials.
The endpoint divisor of the second spectral polynomial is monic. -/
theorem surgery_integral {P₀ Q₀ : ℤ[X]} {T : HGM.Triple}
    (h : ClassificationBridge.SurgeryRel P₀ Q₀ .Splus T) :
    ∃ P Q : ℤ[X], P.map (Int.castRingHom ℝ) = T.p.poly ∧
      Q.map (Int.castRingHom ℝ) = T.q.poly := by
  refine integral_core_of_integral_spectra T ((X - 1) * P₀)
    (((X + 1) ^ 2 * Q₀) /ₘ (X - 1)) ?_ ?_
  · simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one] using h.1.symm
  · have hm : (X - 1 : ℤ[X]).Monic := monic_X_sub_C 1
    rw [Polynomial.map_divByMonic _ hm, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, ← h.2]
    exact Polynomial.mul_divByMonic_cancel_left T.g (monic_X_sub_C 1)

/-- The surgery with two added endpoint factors on each side also preserves
integrality, with the two core polynomials interchanged. -/
theorem surgery_S2_integral {P₀ Q₀ : ℤ[X]} {T : HGM.Triple}
    (h : ClassificationBridge.SurgeryRel P₀ Q₀ .S2 T) :
    ∃ P Q : ℤ[X], P.map (Int.castRingHom ℝ) = T.p.poly ∧
      Q.map (Int.castRingHom ℝ) = T.q.poly := by
  refine integral_core_of_integral_spectra T ((X - 1) ^ 2 * Q₀)
    ((X + 1) ^ 2 * P₀) ?_ ?_
  · simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_one] using h.1.symm
  · simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one] using h.2.symm

end HGM.Lorentzian
