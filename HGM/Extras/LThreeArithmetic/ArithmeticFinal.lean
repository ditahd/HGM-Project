import HGM.Extras.LThreeArithmetic.Rational
import HGM.Extras.LThreeArithmetic.Lattice
import HGM.Core.Zariski.Transport

/-! # Arithmeticity of the actual triple `(1,1,3)`

This specializes the integral discriminant computation to the actual canonical
recurrence representation and its pointwise integer lattice. No finite-index
or arithmeticity hypothesis is used.
-/

noncomputable section
open Matrix HGM.ArithmeticLThree HGM.LThreeLattice

namespace HGM.LThreeArithmeticFinal

abbrev V := Fin 3 → ℚ

def conjugacy : (V ≃ₗ[ℚ] V) ≃*
    (triple.rationalStates ≃ₗ[ℚ] triple.rationalStates) :=
  linearAutConj rationalQuadraticEquiv

theorem coefficient_A (v : V) :
    LThreeRational.coefficientHom (LThreeBinaryGroup.rhoSL LThreeCongruence.P) v =
      ![v 0, 4*v 0+v 1, 4*v 0+2*v 1+v 2] := by
  ext i
  fin_cases i <;>
    norm_num [LThreeRational.coefficientHom_apply, LThreeBinaryGroup.coe_rhoSL,
      LThreeCongruence.P, LThreeStabilizer.binaryMatrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring

theorem coefficient_B (v : V) :
    LThreeRational.coefficientHom
      ((-1) * LThreeBinaryGroup.rhoSL ModularGroup.T) v =
      -![v 0+v 1+v 2, v 1+2*v 2, v 2] := by
  ext i
  fin_cases i <;>
    norm_num [LThreeRational.coefficientHom_apply, LThreeBinaryGroup.coe_rhoSL,
      ModularGroup.T, LThreeStabilizer.binaryMatrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem conjugacy_A :
    conjugacy (LThreeRational.coefficientHom
      (LThreeBinaryGroup.rhoSL LThreeCongruence.P)) = rationalA := by
  apply LinearEquiv.ext
  intro a
  obtain ⟨v, rfl⟩ := rationalQuadraticEquiv.surjective a
  rw [conjugacy, linearAutConj_apply, rationalQuadraticEquiv.symm_apply_apply,
    coefficient_A, rationalA_apply_quadratic]

theorem conjugacy_B :
    conjugacy (LThreeRational.coefficientHom
      ((-1) * LThreeBinaryGroup.rhoSL ModularGroup.T)) = rationalB := by
  apply LinearEquiv.ext
  intro a
  obtain ⟨v, rfl⟩ := rationalQuadraticEquiv.surjective a
  rw [conjugacy, linearAutConj_apply, rationalQuadraticEquiv.symm_apply_apply,
    coefficient_B, rationalB_apply_quadratic]

/-- The integral pair in the discriminant calculation is the actual canonical
pair after the proved quadratic-sequence change of coordinates. -/
theorem generated_conjugacy :
    (LThreeIntegral.generated.map LThreeRational.coefficientHom).map
      conjugacy.toMonoidHom = modelHom.range := by
  rw [LThreeIntegral.generated, LThreeGroupIndex.signedImage,
    MonoidHom.map_closure, MonoidHom.map_closure, modelHom_range]
  simp only [Set.image_insert_eq, Set.image_singleton, MulEquiv.coe_toMonoidHom,
    conjugacy_A, conjugacy_B]

theorem lattice_quadratic_iff (v : V) :
    rationalQuadraticEquiv v ∈ standardLattice ↔
      v ∈ HGM.integerCoordinateLattice (Fin 3) := by
  constructor
  · rintro ⟨w, hw, heq⟩
    exact rationalQuadraticEquiv.injective heq ▸ hw
  · intro hv
    exact ⟨v, hv, rfl⟩

/-- The displayed discriminant is twice the actual canonical rational form. -/
theorem form_quadratic (u v : V) :
    LThreeRational.form u v =
      2 * canonicalForm (rationalQuadraticEquiv u) (rationalQuadraticEquiv v) := by
  rw [canonicalForm_quadratic]
  norm_num [LThreeRational.form, LThreeStabilizer.gram, LThreeStabilizer.D,
    Matrix.toBilin'_apply, Fin.sum_univ_succ]
  ring

theorem integralForm_conjugacy_iff (f : V ≃ₗ[ℚ] V) :
    conjugacy f ∈ integralFormGroup canonicalForm standardLattice ↔
      f ∈ integralFormGroup LThreeRational.form
        (HGM.integerCoordinateLattice (Fin 3)) := by
  constructor
  · rintro ⟨hform, hlattice⟩
    refine ⟨?_, ?_⟩
    · intro u v
      have h := hform (rationalQuadraticEquiv u) (rationalQuadraticEquiv v)
      simp only [conjugacy, linearAutConj_apply,
        rationalQuadraticEquiv.symm_apply_apply] at h
      rw [form_quadratic, form_quadratic, h]
    · intro v
      have h := hlattice (rationalQuadraticEquiv v)
      simpa only [conjugacy, linearAutConj_apply,
        rationalQuadraticEquiv.symm_apply_apply, lattice_quadratic_iff] using h
  · rintro ⟨hform, hlattice⟩
    refine ⟨?_, ?_⟩
    · intro x y
      obtain ⟨u, rfl⟩ := rationalQuadraticEquiv.surjective x
      obtain ⟨v, rfl⟩ := rationalQuadraticEquiv.surjective y
      simp only [conjugacy, linearAutConj_apply,
        rationalQuadraticEquiv.symm_apply_apply]
      have h := hform u v
      rw [form_quadratic, form_quadratic] at h
      linarith
    · intro x
      obtain ⟨v, rfl⟩ := rationalQuadraticEquiv.surjective x
      simpa only [conjugacy, linearAutConj_apply,
        rationalQuadraticEquiv.symm_apply_apply, lattice_quadratic_iff] using hlattice v

theorem integralForm_conjugacy :
    (integralFormGroup LThreeRational.form
      (HGM.integerCoordinateLattice (Fin 3))).map conjugacy.toMonoidHom =
        integralFormGroup canonicalForm standardLattice := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (integralForm_conjugacy_iff g).mpr hg
  · intro hf
    refine ⟨conjugacy.symm f, ?_, conjugacy.apply_symm_apply f⟩
    exact (integralForm_conjugacy_iff _).mp (by simpa using hf)

/-- Finite index for the actual rational canonical group on standard integer
quadratic coefficients. -/
theorem model_standard_relIndex_ne_zero :
    modelHom.range.relIndex (integralFormGroup canonicalForm standardLattice) ≠ 0 := by
  rw [← generated_conjugacy, ← integralForm_conjugacy,
    Subgroup.relIndex_map_map_of_injective _ _ conjugacy.injective]
  exact LThreeRational.generated_relIndex_ne_zero

/-- The arithmeticity assertion of Remark `rem:thin-lorentz`: finite index in
the integral orthogonal group of the actual pointwise integer sequence lattice. -/
theorem model_integral_relIndex_ne_zero :
    modelHom.range.relIndex
      (integralFormGroup canonicalForm triple.integralStates) ≠ 0 :=
  (canonical_index_ne_zero_iff modelHom.range).mp model_standard_relIndex_ne_zero

/-- The literal canonical representation has finite index in its actual
integral form group. -/
theorem arithmetic :
    (triple.integralModelHom 1 1 defect_p_integral defect_q_integral).range.FiniteIndex := by
  have hf (a : triple.modelGeneratedGroup) :
      (triple.integralModelHom 1 1 defect_p_integral defect_q_integral a).val = modelHom a := by
    simp only [Triple.integralModelHom, Polynomial.map_one, modelHom]; rfl
  have hr : (triple.integralModelHom 1 1 defect_p_integral defect_q_integral).range =
      modelHom.range.comap
        (integralFormGroup canonicalForm triple.integralStates).subtype := by
    ext g
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, (hf a).symm⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, Subtype.ext ((hf a).trans ha)⟩
  constructor
  rw [hr, Subgroup.index_comap, Subgroup.range_subtype]
  exact model_integral_relIndex_ne_zero

/-- In particular, this exceptional Lorentzian triple is not thin in its
actual complex Zariski closure and canonical integer lattice. -/
theorem not_modelThin : ¬ triple.ModelThin 1 1 defect_p_integral defect_q_integral := by
  rw [triple.modelThin_iff_relativeIndex]
  intro h
  have h0 : modelHom.range.relIndex
      (triple.modelClosureIntegralGroup 1 1 defect_p_integral defect_q_integral) = 0 := by
    simpa only [Polynomial.map_one, modelHom] using h
  exact model_integral_relIndex_ne_zero
    (Subgroup.relIndex_eq_zero_of_le_right
      (show triple.modelClosureIntegralGroup 1 1 defect_p_integral defect_q_integral ≤
        integralFormGroup canonicalForm triple.integralStates from fun _ h => h.2) h0)

end HGM.LThreeArithmeticFinal
