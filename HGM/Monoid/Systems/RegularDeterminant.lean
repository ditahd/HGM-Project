import HGM.Monoid.Systems.Spectral
import HGM.Monoid.Systems.FunctionsIdentitiesNormalization

/-! # Determinant tests for the regularity hypotheses -/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem determinantPolynomial_eval (L : V →ₗ[ℝ] V) (t : ℝ) :
    (determinantPolynomial L).eval t = LinearMap.det (LinearMap.id + t • L) := by
  classical
  let b := Module.finBasis ℝ V
  have hm : (1 + t • (LinearMap.toMatrix b b L).map (algebraMap ℝ ℝ)) =
      LinearMap.toMatrix b b (LinearMap.id + t • L) := by
    simp
  have h := aeval_determinantPolynomial b L t
  rw [hm, LinearMap.det_toMatrix] at h
  simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using h

theorem determinantPolynomial_eval_one_ne_zero_iff (L : V →ₗ[ℝ] V) :
    (determinantPolynomial L).eval 1 ≠ 0 ↔
      Function.Bijective (fun v : V => v + L v) := by
  rw [determinantPolynomial_eval, one_smul, ne_eq,
    LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot]
  change Function.Injective (addIdentityLinear L) ↔ Function.Bijective (addIdentityLinear L)
  exact ⟨fun h => ⟨h, LinearMap.injective_iff_surjective.mp h⟩, fun h => h.1⟩

theorem responseDenominator_eval_neg_one_ne_zero_iff (S : System V) :
    (responseDenominator S).eval (-1) ≠ 0 ↔
      Function.Bijective (fun v : V => v + S.X v) := by
  have hm : LinearMap.id + (-1 : ℝ) • S.B.toLinearMap =
      addIdentityLinear S.X.toLinearMap := by
    ext v
    simp
  rw [responseDenominator, determinantPolynomial_eval, hm, ne_eq,
    LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot]
  change Function.Injective (addIdentityLinear S.X.toLinearMap) ↔
    Function.Bijective (addIdentityLinear S.X.toLinearMap)
  exact ⟨fun h => ⟨h, LinearMap.injective_iff_surjective.mp h⟩, fun h => h.1⟩

theorem standing_iff_determinantPolynomial (S : System V) :
    Standing S ↔ Reduced S ∧ (responseDenominator S).eval (-1) ≠ 0 ∧
      (determinantPolynomial S.A.toLinearMap).eval 1 ≠ 0 := by
  unfold Standing
  rw [responseDenominator_eval_neg_one_ne_zero_iff,
    determinantPolynomial_eval_one_ne_zero_iff]
  rfl

end HGM.Reversible
