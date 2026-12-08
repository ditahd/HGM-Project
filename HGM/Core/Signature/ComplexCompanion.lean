import HGM.Core.Signature.ComplexPerturb
import HGM.Core.Companion.LeveltCompanion
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-! # Complex companion families for the repeated-root signature argument -/

noncomputable section

open scoped BigOperators

namespace HGM.Core.ComplexSignatureCompanion

open Polynomial Matrix HGM.LeveltTheorem HGM.SignaturePhases
open HGM.Core.ComplexSignaturePerturb

theorem rootPolynomial_monic {d : ℕ} (α : Fin d → ℝ) :
    (rootPolynomial α).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem rootPolynomial_natDegree {d : ℕ} (α : Fin d → ℝ) :
    (rootPolynomial α).natDegree = d := by
  rw [rootPolynomial, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

theorem rootPolynomial_coeff_zero_ne {d : ℕ} (α : Fin d → ℝ) :
    (rootPolynomial α).coeff 0 ≠ 0 := by
  simp only [rootPolynomial, coeff_zero_prod, coeff_sub, coeff_X_zero, coeff_C_zero,
    zero_sub]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (circleRoot_ne_zero _))

/-- Cross-disjoint normalized angle lists give coprime complex spectral
polynomials, whether or not either list has repeated entries. -/
theorem rootPolynomial_isCoprime {d m : ℕ} (α : Fin d → ℝ) (β : Fin m → ℝ)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1) (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    (hdisjoint : ∀ i k, β k ≠ α i) :
    IsCoprime (rootPolynomial α) (rootPolynomial β) := by
  apply IsCoprime.prod_left
  intro i _
  apply IsCoprime.prod_right
  intro k _
  exact isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero.mpr (rootExp_ne_of_ne (hα i).1 (hα i).2
      (hβ k).1 (hβ k).2 (hdisjoint i k).symm)).isUnit

theorem rootPolynomial_ne {d : ℕ} [Nonempty (Fin d)] (α β : Fin d → ℝ)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1) (hβ : ∀ k, 0 ≤ β k ∧ β k < 1)
    (hdisjoint : ∀ i k, β k ≠ α i) : rootPolynomial α ≠ rootPolynomial β := by
  classical
  obtain ⟨i⟩ := ‹Nonempty (Fin d)›
  have hp : (rootPolynomial α).eval (rootExp (α i)) = 0 := by
    simp only [rootPolynomial, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hq : (rootPolynomial β).eval (rootExp (α i)) ≠ 0 := by
    simp only [rootPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    exact sub_ne_zero.mpr (rootExp_ne_of_ne (hα i).1 (hα i).2
      (hβ k).1 (hβ k).2 (hdisjoint i k).symm)
  intro h
  exact hq (h ▸ hp)

/-- The standard companion matrix of a complete unit-circle root list. -/
def angleCompanion {n : ℕ} (α : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)
    (companion (coefficients (rootPolynomial α) n))

theorem angleCompanion_toLin' {n : ℕ} (α : Fin (n + 1) → ℝ) :
    (angleCompanion α).toLin' = companion (coefficients (rootPolynomial α) n) := by
  simp [angleCompanion]

theorem angleCompanion_charpoly {n : ℕ} (α : Fin (n + 1) → ℝ) :
    (angleCompanion α).charpoly = rootPolynomial α := by
  rw [angleCompanion, LinearMap.charpoly_toMatrix]
  exact companion_charpoly _ (rootPolynomial_monic α) (rootPolynomial_natDegree α)

theorem angleCompanion_isUnit {n : ℕ} (α : Fin (n + 1) → ℝ) :
    IsUnit (angleCompanion α) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [angleCompanion, LinearMap.det_toMatrix]
  exact (companionEquiv (coefficients (rootPolynomial α) n)
    (rootPolynomial_coeff_zero_ne α)).isUnit_det'

theorem angleCompanion_sub_apply {n : ℕ}
    (α β : Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℂ) :
    (angleCompanion α).toLin' v - (angleCompanion β).toLin' v =
      v (Fin.last n) • (coefficients (rootPolynomial β) n -
        coefficients (rootPolynomial α) n) := by
  rw [angleCompanion_toLin', angleCompanion_toLin', companion_sub_apply]

theorem angleCompanion_sub_finrank {n : ℕ}
    (α β : Fin (n + 1) → ℝ) (hpoly : rootPolynomial α ≠ rootPolynomial β) :
    Module.finrank ℂ (LinearMap.range
      ((angleCompanion α).toLin' - (angleCompanion β).toLin')) = 1 := by
  rw [angleCompanion_toLin', angleCompanion_toLin']
  exact companion_sub_finrank _ _ (coefficients_ne_of_polynomial_ne _ _
    (rootPolynomial_monic α) (rootPolynomial_monic β)
    (rootPolynomial_natDegree α) (rootPolynomial_natDegree β) hpoly)

/-- Standard companion matrices depend continuously on every coefficient
of their defining spectral polynomial. -/
theorem continuous_angleCompanion {S : Type*} [TopologicalSpace S] {n : ℕ}
    (α : S → Fin (n + 1) → ℝ)
    (hα : ∀ i, Continuous (fun s => α s i)) : Continuous (fun s => angleCompanion (α s)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [angleCompanion, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [companion_zero, coefficients]
    exact (continuous_rootPolynomial_coeff α hα 0).neg.mul continuous_const
  · simp only [companion_succ, coefficients]
    exact continuous_const.sub ((continuous_rootPolynomial_coeff α hα k.succ).mul
      continuous_const)

theorem continuous_splitCompanion {n : ℕ} (α : Fin (n + 1) → ℝ) :
    Continuous (fun ε => angleCompanion (split α ε)) :=
  continuous_angleCompanion _ (fun i => (continuous_apply i).comp (continuous_split α))

end HGM.Core.ComplexSignatureCompanion
