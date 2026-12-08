import HGM.Monoid.Systems.FunctionsIdentitiesNormalization

/-! # Degree of the uncancelled resolvent denominator -/

noncomputable section
open Polynomial

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem charpoly_coeff_zero_ne_zero (T : V ≃ₗ[ℝ] V) :
    T.toLinearMap.charpoly.coeff 0 ≠ 0 := by
  classical
  intro hz
  apply T.isUnit_det'.ne_zero
  rw [← LinearMap.det_toMatrix (Module.finBasis ℝ V),
    Matrix.det_eq_sign_charpoly_coeff, LinearMap.charpoly_toMatrix, hz, mul_zero]

/-- Invertibility preserves the full degree when reversing the characteristic
polynomial, so the determinant polynomial has the actual state dimension. -/
@[simp] theorem determinantPolynomial_natDegree (T : V ≃ₗ[ℝ] V) :
    (determinantPolynomial T.toLinearMap).natDegree = Module.finrank ℝ V := by
  unfold determinantPolynomial
  rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, reverse_natDegree,
    natTrailingDegree_eq_zero.mpr (Or.inr (charpoly_coeff_zero_ne_zero T)),
    Nat.sub_zero, LinearMap.charpoly_natDegree]

/-- The uncancelled response denominator is exactly of the state dimension. -/
@[simp] theorem responseDenominator_natDegree (S : System V) :
    (responseDenominator S).natDegree = Module.finrank ℝ V :=
  determinantPolynomial_natDegree S.B

/-- The top coefficient is the determinant of the generator. -/
theorem determinantPolynomial_top (T : V ≃ₗ[ℝ] V) :
    (determinantPolynomial T.toLinearMap).coeff (Module.finrank ℝ V) =
      LinearMap.det T.toLinearMap := by
  classical
  let b := Module.finBasis ℝ V
  rw [← LinearMap.det_toMatrix b, Matrix.det_eq_sign_charpoly_coeff,
    LinearMap.charpoly_toMatrix, Fintype.card_fin]
  unfold determinantPolynomial
  rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, comp_C_mul_X_coeff,
    coeff_reverse, LinearMap.charpoly_natDegree, revAt_le le_rfl, Nat.sub_self]
  exact mul_comm _ _

end HGM.Reversible
