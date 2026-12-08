import HGM.Lorentzian.RationalCore.IntegralMoments
import HGM.Lorentzian.Vertical.Transfer

/-!
# The two hemisphere surgeries

For each surgery the common multiplier restores the two endpoint squares.
Division by the monic endpoint factors recovers integral spectral polynomials.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian

variable {P₀ Q₀ : ℤ[X]} {T : HGM.Triple}

/-- The endpoint exchange gives integral core polynomials. -/
theorem surgery_S0_integral (h : ClassificationBridge.SurgeryRel P₀ Q₀ .S0 T) :
    ∃ p q : ℤ[X], p.map (Int.castRingHom ℝ) = T.p.poly ∧
      q.map (Int.castRingHom ℝ) = T.q.poly := by
  refine integral_core_of_integral_spectra T (((X - 1) * P₀) /ₘ (X + 1))
    (((X + 1) * Q₀) /ₘ (X - 1)) ?_ ?_
  · have hm : (X + 1 : ℤ[X]).Monic := monic_X_add_C 1
    rw [Polynomial.map_divByMonic _ hm, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, ← h.1]
    exact Polynomial.mul_divByMonic_cancel_left T.f (monic_X_add_C 1)
  · have hm : (X - 1 : ℤ[X]).Monic := monic_X_sub_C 1
    rw [Polynomial.map_divByMonic _ hm, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, ← h.2]
    exact Polynomial.mul_divByMonic_cancel_left T.g (monic_X_sub_C 1)

/-- The negative endpoint surgery gives integral core polynomials. -/
theorem surgery_Sminus_integral (h : ClassificationBridge.SurgeryRel P₀ Q₀ .Sminus T) :
    ∃ p q : ℤ[X], p.map (Int.castRingHom ℝ) = T.p.poly ∧
      q.map (Int.castRingHom ℝ) = T.q.poly := by
  refine integral_core_of_integral_spectra T (((X - 1) ^ 2 * Q₀) /ₘ (X + 1))
    ((X + 1) * P₀) ?_ ?_
  · have hm : (X + 1 : ℤ[X]).Monic := monic_X_add_C 1
    rw [Polynomial.map_divByMonic _ hm, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, ← h.1]
    exact Polynomial.mul_divByMonic_cancel_left T.f (monic_X_add_C 1)
  · simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one] using h.2.symm

namespace VerticalRealization

variable {N : ℕ} (D : Data N)

/-- In the endpoint exchange the common multiplier is `(X - 1) * (X + 1)`. -/
theorem Data.moments_of_S0 (h : ClassificationBridge.SurgeryRel P₀ Q₀ .S0 T)
    (a : EuclideanSpace ℝ (Fin N)) (ha : inner ℝ a a = 2) (hβ : D.β = a + D.R a)
    (hQ : (-D.R.toLinearMap).charpoly = Q₀.map (Int.castRingHom ℝ))
    (hP : (reflectedCore D.R a).charpoly = P₀.map (Int.castRingHom ℝ)) :
    D.Moments T := by
  refine moments_of_multiplied_surgery D ((Polynomial.X - 1) * (Polynomial.X + 1))
    (P₀.map (Int.castRingHom ℝ)) (Q₀.map (Int.castRingHom ℝ))
    ((monic_X_sub_C 1).mul (monic_X_add_C 1)) ?_ ?_ a ha hβ ?_
  · rw [mul_assoc, h.1, pow_two, mul_assoc]
  · rw [mul_comm (Polynomial.X - 1), mul_assoc, h.2, pow_two, mul_assoc]
  · rw [← hQ, ← hP]
    exact core_det_moment D.R a ha

/-- In the negative endpoint surgery the common multiplier is `X + 1`
and the two core polynomials exchange roles. -/
theorem Data.moments_of_Sminus (h : ClassificationBridge.SurgeryRel P₀ Q₀ .Sminus T)
    (a : EuclideanSpace ℝ (Fin N)) (ha : inner ℝ a a = 2) (hβ : D.β = a + D.R a)
    (hP : (-D.R.toLinearMap).charpoly = P₀.map (Int.castRingHom ℝ))
    (hQ : (reflectedCore D.R a).charpoly = Q₀.map (Int.castRingHom ℝ)) :
    D.Moments T := by
  refine moments_of_multiplied_surgery D (Polynomial.X + 1)
    (Q₀.map (Int.castRingHom ℝ)) (P₀.map (Int.castRingHom ℝ))
    (monic_X_add_C 1) h.1 ?_ a ha hβ ?_
  · rw [h.2, pow_two, mul_assoc]
  · rw [← hP, ← hQ]
    exact core_det_moment D.R a ha

end VerticalRealization

end HGM.Lorentzian
