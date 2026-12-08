import HGM.Dwork.ModelSupplements
import HGM.Monoid.Triples.PolynomialModelBridge

/-!
# The coordinate change and the polynomial lift in Proposition 13.4

The paper's unsheared coordinates are the inputs to `bezoutLiftEquiv`.
The separate map `unshearedLiftMap` takes the seed-translated second input.
-/

noncomputable section

namespace HGM.Dwork.AngleConfig

open Monoid.PolynomialModelBridge Coupled Polynomial

/-- Identify the two polynomial degree bounds by keeping the polynomial fixed. -/
def liftDegreeEquiv (T : Triple) :
    degreeLT ℝ (1 + T.d) ≃ₗ[ℝ] degreeLT ℝ T.lift.d :=
  LinearEquiv.ofEq _ _ (congrArg (degreeLT ℝ) (Nat.add_comm 1 T.d))

theorem liftDegreeEquiv_val (T : Triple) (v : degreeLT ℝ (1 + T.d)) :
    (liftDegreeEquiv T v : ℝ[X]) = v := by
  rw [liftDegreeEquiv, LinearEquiv.coe_ofEq_apply]

private theorem liftDegreeEquiv_X (T : Triple) (v : degreeLT ℝ (1 + T.d)) :
    liftDegreeEquiv T
        ((Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.X v) =
      T.lift.spectralPair.polySystem.X (liftDegreeEquiv T v) := by
  have hg : (Triple.elementary.spectralPair.productPair T.spectralPair).g = T.lift.g := by
    simp [SpectralPair.productPair, Triple.lift_g, Triple.elementary_g]
  apply Subtype.ext
  rw [liftDegreeEquiv_val, SpectralPair.polySystem_X_apply, SpectralPair.polySystem_X_apply,
    SpectralPair.polyXMap_val, SpectralPair.polyXMap_val,
    Triple.spectralPair_g, hg, liftDegreeEquiv_val]
  have hd : Triple.elementary.d + T.d = T.lift.d := Nat.add_comm 1 T.d
  have he := congrArg (fun d => (v : ℝ[X]).coeff (d - 1)) hd
  dsimp only at he
  rw [he]

private theorem liftDegreeEquiv_c (T : Triple) (v : degreeLT ℝ (1 + T.d)) :
    T.lift.spectralPair.polySystem.c (liftDegreeEquiv T v) =
      (Triple.elementary.spectralPair.productPair T.spectralPair).polySystem.c v := by
  rw [SpectralPair.polySystem_c_apply, SpectralPair.polySystem_c_apply, liftDegreeEquiv_val]

variable {r : ℕ} (C : AngleConfig r)

/-- Lagrangian coordinates in the polynomial companion model. -/
def lagrangianToPoly : ((Fin r → ℝ) × (Fin r → ℝ)) ≃ₗ[ℝ] degreeLT ℝ C.baseTriple.d :=
  C.realizationEquiv.trans C.baseTriple.polyToModel.symm

private theorem lagrangianToPoly_X (p : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.lagrangianToPoly (C.XEquiv p) = C.baseTriple.spectralPair.polySystem.X
      (C.lagrangianToPoly p) := by
  apply C.baseTriple.polyToModel.injective
  simp only [lagrangianToPoly, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    SpectralPair.polySystem_X_apply, Triple.polyToModel_X]
  exact C.realizationEquiv_X p

private theorem lagrangianToPoly_e :
    C.lagrangianToPoly C.eVec = C.baseTriple.spectralPair.polySystem.e := by
  apply C.baseTriple.polyToModel.injective
  simp only [lagrangianToPoly, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    SpectralPair.polySystem_e, Triple.polyToModel_e, realizationEquiv_e]

private theorem lagrangianToPoly_c (p : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.baseTriple.spectralPair.polySystem.c (C.lagrangianToPoly p) =
      C.lagrangianSystem.c p := by
  rw [← Triple.polyToModel_c, lagrangianToPoly, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, realizationEquiv_c]

private def liftStep (p : ℝ × ((Fin r → ℝ) × (Fin r → ℝ))) :=
  (p.1, C.XEquiv p.2 + p.1 • (C.eVec + C.XEquiv C.eVec))

private theorem liftChange_step (p : ℝ × ((Fin r → ℝ) × (Fin r → ℝ))) :
    C.liftSystem.X (C.liftChange p) = C.liftChange (C.liftStep p) := by
  rcases p with ⟨z, x, y⟩
  change C.XPlusEquiv _ = _
  apply Subtype.ext
  ext i <;> simp [liftStep, liftChange, XPlusEquiv, XPlusAmb, XEquiv, eVec, mulW, oneA] <;> ring

private theorem liftChange_obs (p : ℝ × ((Fin r → ℝ) × (Fin r → ℝ))) :
    C.liftSystem.c (C.liftChange p) = p.1 + C.lagrangianSystem.c p.2 := by
  change C.lambdaTheta (p.2.2 + p.1 • C.oneA) = p.1 + C.lambdaTheta p.2.2
  rw [map_add, map_smul, C.lambdaTheta_one, smul_eq_mul, mul_one, add_comm]

private def liftPolyPath (p : ℝ × ((Fin r → ℝ) × (Fin r → ℝ))) :=
  C.baseTriple.lift.polyToModel (liftDegreeEquiv C.baseTriple
    (bezoutLiftEquiv C.baseTriple (p.1, C.lagrangianToPoly p.2)))

private theorem liftPolyPath_step (p : ℝ × ((Fin r → ℝ) × (Fin r → ℝ))) :
    C.baseTriple.lift.system.X (C.liftPolyPath p) = C.liftPolyPath (C.liftStep p) := by
  have h : ((C.liftStep p).1, C.lagrangianToPoly (C.liftStep p).2) =
      (coupled constantFactor C.baseTriple.spectralPair.polySystem).X
        (p.1, C.lagrangianToPoly p.2) := by
    simp only [liftStep, map_add, map_smul, lagrangianToPoly_X, lagrangianToPoly_e]
    rfl
  unfold liftPolyPath
  rw [h, bezoutLiftEquiv_X, liftDegreeEquiv_X]
  exact (C.baseTriple.lift.polyToModel_X _).symm

private theorem liftPolyPath_obs (p : ℝ × ((Fin r → ℝ) × (Fin r → ℝ))) :
    C.baseTriple.lift.system.c (C.liftPolyPath p) = p.1 + C.lagrangianSystem.c p.2 := by
  rw [liftPolyPath, Triple.polyToModel_c, liftDegreeEquiv_c, bezoutLiftEquiv_c]
  change p.1 + C.baseTriple.spectralPair.polySystem.c (C.lagrangianToPoly p.2) = _
  rw [lagrangianToPoly_c]

/-- Proposition 13.4. The lift change followed by the canonical realization
coincides with the paper's polynomial lift `Ψ₊` followed by the model bridge. -/
theorem liftRealizationEquiv_liftChange (p : ℝ × ((Fin r → ℝ) × (Fin r → ℝ))) :
    C.liftRealizationEquiv (C.liftChange p) =
      C.baseTriple.lift.polyToModel (liftDegreeEquiv C.baseTriple
        (bezoutLiftEquiv C.baseTriple (p.1, C.lagrangianToPoly p.2))) := by
  change C.liftRealizationHom.toLinearMap (C.liftChange p) = C.liftPolyPath p
  apply Subtype.ext
  rw [← Triple.system_observation, ← Triple.system_observation]
  apply (C.baseTriple.lift.system.observation_eq_iff_forward _ _).mpr
  intro n
  induction n generalizing p with
  | zero =>
    change C.baseTriple.lift.system.c (C.liftRealizationHom.toLinearMap (C.liftChange p)) =
      C.baseTriple.lift.system.c (C.liftPolyPath p)
    rw [C.liftRealizationHom.pull_c, liftChange_obs, liftPolyPath_obs]
  | succ n ih =>
    rw [pow_succ, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
      ← C.liftRealizationHom.map_X, liftChange_step, liftPolyPath_step]
    exact ih _

/-- With the original Bézout map `Ψ`, translate the second input by `z e`. -/
theorem liftRealizationEquiv_unshearedLiftMap (z : ℝ) (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.liftRealizationEquiv (C.liftChange (z, v)) =
      C.baseTriple.lift.polyToModel (liftDegreeEquiv C.baseTriple
        (unshearedLiftMap C.baseTriple
          (z, C.lagrangianToPoly v + z • C.baseTriple.spectralPair.poly_e))) := by
  rw [liftRealizationEquiv_liftChange, bezoutLiftEquiv_eq_unsheared]

/-- In the lifted polynomial space the same realization is
`z e⁺ + (X + 1) v / 2`, with `v` in polynomial companion coordinates. -/
theorem liftRealizationEquiv_polynomial (z : ℝ) (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    (C.baseTriple.lift.polyToModel.symm (C.liftRealizationEquiv (C.liftChange (z, v))) : ℝ[X]) =
      Polynomial.C z * (C.baseTriple.lift.spectralPair.poly_e : ℝ[X]) +
        Polynomial.C (2⁻¹ : ℝ) * (X + 1) * (C.lagrangianToPoly v : ℝ[X]) := by
  rw [liftRealizationEquiv_liftChange, LinearEquiv.symm_apply_apply, liftDegreeEquiv_val,
    bezoutLiftEquiv_val, SpectralPair.poly_e_val, Triple.spectralPair_g, Triple.spectralPair_f,
    Triple.lift_f, Triple.lift_g]
  norm_num [mul_assoc]

end HGM.Dwork.AngleConfig
