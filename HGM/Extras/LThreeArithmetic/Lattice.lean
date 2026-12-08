import HGM.Extras.LThreeArithmetic.ArithmeticLThree
import HGM.Core.Model.Thinness
import HGM.Core.Lattices.Basic

/-! # Rational quadratic coordinates and the canonical integral lattice

Quadratic coefficient coordinates identify the rational recurrence states
for `(1,1,3)` with `ℚ³`.  The standard integer coefficient lattice and the
actual pointwise integer sequence lattice give commensurable form groups.
-/

noncomputable section

open Polynomial
open HGM.ArithmeticLThree

namespace HGM.LThreeLattice

abbrev RationalCoordinates := Fin 3 → ℚ

@[simp] theorem rationalVector_two (a b c : ℚ) :
    (![a, b, c] : RationalCoordinates) 2 = c := rfl

/-- Initial values with the concrete dimension made explicit. -/
def rationalInitialThree : triple.rationalStates →ₗ[ℚ] RationalCoordinates :=
  triple.rationalInitial

@[simp] theorem rationalInitialThree_cast (a : triple.rationalStates) (i : Fin 3) :
    (rationalInitialThree a i : ℝ) = (a : triple.ModelSpace) i :=
  triple.rationalInitial_cast a i

/-- The rational recurrence state with the prescribed quadratic coefficients. -/
def rationalQuadratic (v : RationalCoordinates) : triple.rationalStates :=
  ⟨quadratic (fun i => (v i : ℝ)), fun n =>
    ⟨v 0 + v 1 * n + v 2 * (n : ℚ) ^ 2, by
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow,
        quadratic_apply]⟩⟩

@[simp] theorem rationalQuadratic_coe (v : RationalCoordinates) :
    (rationalQuadratic v : triple.ModelSpace) = quadratic (fun i => (v i : ℝ)) := rfl

/-- Rational quadratic coefficients, with inverse given by finite differences
of the canonical rational initial-value coordinates. -/
def rationalQuadraticEquiv : RationalCoordinates ≃ₗ[ℚ] triple.rationalStates where
  toFun := rationalQuadratic
  invFun a := ![rationalInitialThree a 0,
    (4 * rationalInitialThree a 1 - rationalInitialThree a 2 -
      3 * rationalInitialThree a 0) / 2,
    (rationalInitialThree a 2 - 2 * rationalInitialThree a 1 +
      rationalInitialThree a 0) / 2]
  left_inv v := by
    funext i
    fin_cases i <;> apply Rat.cast_injective (α := ℝ) <;>
      norm_num [rationalQuadratic, quadratic] <;> ring_nf; rfl
  right_inv a := by
    apply Subtype.ext
    apply triple.modelInitialEquiv.injective
    ext i
    change quadratic (fun j =>
      ((![rationalInitialThree a 0,
        (4 * rationalInitialThree a 1 - rationalInitialThree a 2 -
          3 * rationalInitialThree a 0) / 2,
        (rationalInitialThree a 2 - 2 * rationalInitialThree a 1 +
          rationalInitialThree a 0) / 2] : RationalCoordinates) j : ℝ)) i =
        (a : triple.ModelSpace) i
    fin_cases i <;> norm_num [quadratic] <;> ring
  map_add' v w := by
    apply Subtype.ext
    ext n
    simp [rationalQuadratic, quadratic, add_mul]
    ring
  map_smul' r v := by
    have hs (x : ℝ) : r • x = (r : ℝ) * x :=
      (Rat.cast_smul_eq_qsmul ℝ r x).symm
    apply Subtype.ext
    ext n
    simp [rationalQuadratic, quadratic, hs, smul_eq_mul, mul_add, mul_assoc]

@[simp] theorem rationalQuadraticEquiv_apply (v : RationalCoordinates) :
    rationalQuadraticEquiv v = rationalQuadratic v := rfl

/-- The image of the standard integral coefficient lattice in actual states. -/
def standardLattice : Submodule ℤ triple.rationalStates :=
  (integerCoordinateLattice (Fin 3)).map
    (rationalQuadraticEquiv.toLinearMap.restrictScalars ℤ)

theorem standardLattice_fg : standardLattice.FG :=
  (integerCoordinateLattice_fg (Fin 3)).map _

theorem standardLattice_span :
    Submodule.span ℚ (standardLattice : Set triple.rationalStates) = ⊤ := by
  have hgen (i : Fin 3) : rationalQuadraticEquiv (Pi.basisFun ℚ (Fin 3) i) ∈
      standardLattice := by
    refine ⟨Pi.basisFun ℚ (Fin 3) i, ?_, rfl⟩
    rw [integerCoordinateLattice_eq_span]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hsp := ((Pi.basisFun ℚ (Fin 3)).map rationalQuadraticEquiv).span_eq
  apply top_unique
  rw [← hsp]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact hgen i

theorem defect_p_integral : (1 : ℤ[X]).map (Int.castRingHom ℝ) = triple.p.poly := by
  simp [triple, Triple.lift, Triple.elementary]

theorem defect_q_integral : (1 : ℤ[X]).map (Int.castRingHom ℝ) = triple.q.poly := by
  simp [triple, Triple.lift, Triple.elementary]

theorem defect_p_rational : (1 : ℚ[X]).map (Rat.castHom ℝ) = triple.p.poly := by
  simp [triple, Triple.lift, Triple.elementary]

theorem defect_q_rational : (1 : ℚ[X]).map (Rat.castHom ℝ) = triple.q.poly := by
  simp [triple, Triple.lift, Triple.elementary]

/-- The actual canonical representation restricted to its rational states. -/
def modelHom := triple.rationalModelHom 1 1 defect_p_rational defect_q_rational

/-- The exact rational restriction of the actual canonical generator `A`. -/
def rationalA : triple.rationalStates ≃ₗ[ℚ] triple.rationalStates :=
  modelHom ⟨triple.system.A, Subgroup.subset_closure (by simp)⟩

/-- The exact rational restriction of the actual canonical generator `B`. -/
def rationalB : triple.rationalStates ≃ₗ[ℚ] triple.rationalStates :=
  modelHom ⟨triple.system.B, Subgroup.subset_closure (by simp)⟩

theorem rationalA_apply_quadratic (v : RationalCoordinates) :
    rationalA (rationalQuadraticEquiv v) =
      rationalQuadraticEquiv ![v 0, 4 * v 0 + v 1, 4 * v 0 + 2 * v 1 + v 2] := by
  apply Subtype.ext
  change triple.system.A (quadratic (fun i => (v i : ℝ))) =
    quadratic (fun i => ((![v 0, 4 * v 0 + v 1,
      4 * v 0 + 2 * v 1 + v 2] : RationalCoordinates) i : ℝ))
  rw [A_quadratic]
  congr 1
  funext i
  fin_cases i <;> norm_num [Acoords]

theorem rationalB_apply_quadratic (v : RationalCoordinates) :
    rationalB (rationalQuadraticEquiv v) =
      rationalQuadraticEquiv (-![v 0 + v 1 + v 2, v 1 + 2 * v 2, v 2]) := by
  apply Subtype.ext
  change triple.system.B (quadratic (fun i => (v i : ℝ))) =
    quadratic (fun i => ((-![v 0 + v 1 + v 2, v 1 + 2 * v 2, v 2] :
      RationalCoordinates) i : ℝ))
  rw [B_quadratic]
  ext n
  norm_num [quadratic, Xcoords]
  ring

/-- The canonical rational generator `A` in quadratic coefficient coordinates. -/
theorem rationalA_coordinates (v : RationalCoordinates) :
    rationalQuadraticEquiv.symm (rationalA (rationalQuadraticEquiv v)) =
      ![v 0, 4 * v 0 + v 1, 4 * v 0 + 2 * v 1 + v 2] := by
  rw [rationalA_apply_quadratic, rationalQuadraticEquiv.symm_apply_apply]

/-- The canonical rational generator `B` in quadratic coefficient coordinates. -/
theorem rationalB_coordinates (v : RationalCoordinates) :
    rationalQuadraticEquiv.symm (rationalB (rationalQuadraticEquiv v)) =
      -![v 0 + v 1 + v 2, v 1 + 2 * v 2, v 2] := by
  rw [rationalB_apply_quadratic, rationalQuadraticEquiv.symm_apply_apply]

theorem modelHom_range : modelHom.range = Subgroup.closure {rationalA, rationalB} := by
  simpa only [modelHom, rationalA, rationalB] using
    triple.rationalModelHom_range_eq_closure 1 1 defect_p_rational defect_q_rational

/-- The genuine canonical rational form Ω, without choosing a replacement form. -/
def canonicalForm : LinearMap.BilinForm ℚ triple.rationalStates :=
  triple.integralOmegaForm 1 1 defect_p_integral defect_q_integral

/-- The two arithmetic form groups are commensurable in the actual rational model. -/
theorem canonicalFormGroups_commensurable :
    (integralFormGroup canonicalForm standardLattice).Commensurable
      (integralFormGroup canonicalForm triple.integralStates) :=
  HGM.Core.Lattice.integralFormGroup_commensurable canonicalForm
    standardLattice triple.integralStates standardLattice_fg standardLattice_span
    (triple.integralStates_fg 1 defect_q_integral)
    (triple.integralStates_span 1 defect_q_integral)

/-- Finite relative index transfers from integer quadratic coefficients to the
manuscript's actual pointwise integer sequence lattice. -/
theorem canonical_index_ne_zero_iff
    (Γ : Subgroup (triple.rationalStates ≃ₗ[ℚ] triple.rationalStates)) :
    Γ.relIndex (integralFormGroup canonicalForm standardLattice) ≠ 0 ↔
      Γ.relIndex (integralFormGroup canonicalForm triple.integralStates) ≠ 0 :=
  HGM.Core.LatticeIndex.relIndex_ne_zero_iff_of_commensurable
    canonicalFormGroups_commensurable

/-- Infinite relative index transfers in the same exact ambient rational group. -/
theorem canonical_index_eq_zero_iff
    (Γ : Subgroup (triple.rationalStates ≃ₗ[ℚ] triple.rationalStates)) :
    Γ.relIndex (integralFormGroup canonicalForm standardLattice) = 0 ↔
      Γ.relIndex (integralFormGroup canonicalForm triple.integralStates) = 0 :=
  HGM.Core.LatticeIndex.relIndex_eq_zero_iff_of_commensurable
    canonicalFormGroups_commensurable

/-- The actual rational form is the negative of the displayed orthogonal Gram form. -/
theorem canonicalForm_quadratic (u v : RationalCoordinates) :
    canonicalForm (rationalQuadraticEquiv u) (rationalQuadraticEquiv v) =
      -(u 0 * v 2 + u 2 * v 0 - u 1 * v 1 / 2) := by
  apply Rat.cast_injective (α := ℝ)
  rw [canonicalForm, triple.integralOmegaForm_cast]
  have hQ := canonical_gram (fun i => (u i : ℝ)) (fun i => (v i : ℝ))
  change triple.omegaForm (quadratic (fun i => (u i : ℝ)))
    (quadratic (fun i => (v i : ℝ))) = _
  change -triple.omegaForm (quadratic (fun i => (u i : ℝ)))
    (quadratic (fun i => (v i : ℝ))) = gram _ _ at hQ
  simp only [Rat.cast_neg, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
    Rat.cast_ofNat]
  simpa only [gram, neg_neg] using congrArg Neg.neg hQ

end HGM.LThreeLattice
