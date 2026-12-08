import HGM.Monoid.Systems.FunctionsIdentitiesNormalization

/-! # Reciprocity of the rational transfer function -/

noncomputable section
open Polynomial

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem determinantPolynomial_conj (T : V →ₗ[ℝ] V) (J : V ≃ₗ[ℝ] V) :
    determinantPolynomial (J.conj T) = determinantPolynomial T := by
  unfold determinantPolynomial
  rw [LinearEquiv.charpoly_conj]

/-- A reversible generator's determinant transforms by the expected scalar
factor under an inverse change of variable. -/
theorem determinantPolynomial_inverse_eval {R : Type*} [CommRing R] [Algebra ℝ R]
    (t s : R) (hst : s * t = 1) (T J : V ≃ₗ[ℝ] V)
    (hJ : J.conj T.toLinearMap = T.symm.toLinearMap) :
    aeval s (determinantPolynomial T.toLinearMap) =
      s ^ Module.finrank ℝ V * algebraMap ℝ R (LinearMap.det T.toLinearMap) *
        aeval t (determinantPolynomial T.toLinearMap) := by
  classical
  let b := Module.finBasis ℝ V
  let M := (LinearMap.toMatrix b b T.toLinearMap).map (algebraMap ℝ R)
  let N := (LinearMap.toMatrix b b T.symm.toLinearMap).map (algebraMap ℝ R)
  have hMN : M * N = 1 := by
    dsimp [M, N]
    rw [← Matrix.map_mul, ← LinearMap.toMatrix_comp b b b]
    simp
  have hm : 1 + s • M = s • (M * (1 + t • N)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hMN, smul_add,
      smul_smul, hst, one_smul, add_comm]
  have hdM : M.det = algebraMap ℝ R (LinearMap.det T.toLinearMap) := by
    exact ((algebraMap ℝ R).map_det _).symm.trans
      (congrArg (algebraMap ℝ R) (LinearMap.det_toMatrix b T.toLinearMap))
  have hdN : (1 + t • N).det = aeval t (determinantPolynomial T.toLinearMap) := by
    rw [← determinantPolynomial_conj T.toLinearMap J, hJ]
    exact (aeval_determinantPolynomial b T.symm.toLinearMap t).symm
  rw [aeval_determinantPolynomial b]
  change (1 + s • M).det = _
  rw [hm, Matrix.det_smul, Matrix.det_mul, hdM, hdN, Fintype.card_fin]
  ring

/-- Substitution in a reversible generator's determinant polynomial. -/
theorem invert_determinantPolynomial (T J : V ≃ₗ[ℝ] V)
    (hJ : J.conj T.toLinearMap = T.symm.toLinearMap) :
    invertSubstitution (algebraMap ℝ[X] (RatFunc ℝ) (determinantPolynomial T.toLinearMap)) =
      (RatFunc.X⁻¹ : RatFunc ℝ) ^ Module.finrank ℝ V *
        RatFunc.C (LinearMap.det T.toLinearMap) *
          algebraMap ℝ[X] (RatFunc ℝ) (determinantPolynomial T.toLinearMap) := by
  rw [invertSubstitution_algebraMap]
  simpa only [RatFunc.aeval_X_left_eq_algebraMap, RatFunc.algebraMap_eq_C] using
    determinantPolynomial_inverse_eval (RatFunc.X : RatFunc ℝ) RatFunc.X⁻¹
      (inv_mul_cancel₀ RatFunc.X_ne_zero) T J hJ

/-- The rank-one multiplier has determinant equal to the system's type. -/
theorem det_U (S : System V) : LinearMap.det S.U.toLinearMap = S.ν := by
  classical
  let b := Module.finBasis ℝ V
  rw [← LinearMap.det_toMatrix b]
  have hu : S.U.toLinearMap = LinearMap.id + S.φ.smulRight S.e := rfl
  rw [hu, map_add, LinearMap.toMatrix_id, LinearMap.toMatrix_smulRight]
  rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hv := b.sum_repr S.e
  have hh := congrArg S.φ hv
  simp only [map_sum, map_smul, smul_eq_mul] at hh
  change 1 + ∑ i, S.φ (b i) * (b.repr S.e) i = _
  rw [Finset.sum_congr rfl (fun i _ => mul_comm _ _), hh, S.φ_e]
  ring

theorem det_A_eq_type_mul_det_B (S : System V) :
    LinearMap.det S.A.toLinearMap = S.ν * LinearMap.det S.B.toLinearMap := by
  have ha : S.A.toLinearMap = S.U.toLinearMap.comp S.B.toLinearMap := by
    ext v
    simp only [RankOneSystem.A_apply, RankOneSystem.B_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, map_neg]
  rw [ha, LinearMap.det_comp, det_U]

/-- Every system's genuine rational transfer function obeys the reciprocal law. -/
theorem function_reciprocal (S : System V) :
    invertSubstitution (function S) = RatFunc.C S.ν * function S := by
  have he : S.E.conj S.B.toLinearMap = S.B.symm.toLinearMap := by
    ext v
    have hEs : S.E.symm v = S.E v := by
      apply S.E.injective
      simp only [LinearEquiv.apply_symm_apply, S.E_involutive]
    change S.E (S.B (S.E.symm v)) = S.B.symm v
    rw [hEs, RankOneSystem.B_apply, map_neg, S.reverse]
    apply S.B.injective
    simp [RankOneSystem.B_apply]
  have hi : S.iota.conj S.A.toLinearMap = S.A.symm.toLinearMap := by
    ext v
    have hIs : S.iota.symm v = S.iota v := by
      apply S.iota.injective
      simp only [LinearEquiv.apply_symm_apply, S.iota_involutive]
    change S.iota (S.A (S.iota.symm v)) = S.A.symm v
    rw [hIs, S.iota_A_iota]
  have hx : ((RatFunc.X⁻¹ : RatFunc ℝ) ^ Module.finrank ℝ V) ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero)
  have hd : RatFunc.C (LinearMap.det S.B.toLinearMap) ≠ 0 := by
    apply (_root_.map_ne_zero RatFunc.C).mpr
    exact S.B.isUnit_det'.ne_zero
  rw [function, map_div₀, invert_determinantPolynomial S.A S.iota hi,
    invert_determinantPolynomial S.B S.E he, det_A_eq_type_mul_det_B, map_mul]
  let k : RatFunc ℝ := RatFunc.X⁻¹ ^ Module.finrank ℝ V
  let d := RatFunc.C (LinearMap.det S.B.toLinearMap)
  let p := algebraMap ℝ[X] (RatFunc ℝ) (determinantPolynomial S.A.toLinearMap)
  let q := algebraMap ℝ[X] (RatFunc ℝ) (determinantPolynomial S.B.toLinearMap)
  change k * (RatFunc.C S.ν * d) * p / (k * d * q) = RatFunc.C S.ν * (p / q)
  calc
    _ = (k * d) * (RatFunc.C S.ν * p) / ((k * d) * q) := by congr 1; ring
    _ = (RatFunc.C S.ν * p) / q := mul_div_mul_left _ _ (mul_ne_zero hx hd)
    _ = _ := by ring

end HGM.Reversible
