import HGM.Core.Companion.LeveltCompanion
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Tactic

/-! # Integral entries of actual companion matrices and their inverses -/

noncomputable section

namespace HGM.Core.IntegralCompanion

open HGM.LeveltTheorem Polynomial

variable {K : Type*} [Field K]

def companionMatrix (P : K[X]) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  LinearMap.toMatrixAlgEquiv' (companion (coefficients P n))

/-- The standard companion matrix as an actual unit of the matrix ring. -/
def companionUnit {n : ℕ} (P : K[X]) (h0 : P.coeff 0 ≠ 0) :
    (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ :=
  Units.map (LinearMap.toMatrixAlgEquiv' :
    (Coordinates K n →ₗ[K] Coordinates K n) ≃ₐ[K]
      Matrix (Fin (n + 1)) (Fin (n + 1)) K).toMonoidHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (companionEquiv (coefficients P n) h0))

@[simp] theorem companionUnit_val {n : ℕ} (P : K[X]) (h0 : P.coeff 0 ≠ 0) :
    (companionUnit (n := n) P h0 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
      companionMatrix P n := rfl

@[simp] theorem companionUnit_inv_val {n : ℕ} (P : K[X]) (h0 : P.coeff 0 ≠ 0) :
    (↑((companionUnit (n := n) P h0)⁻¹) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
      LinearMap.toMatrixAlgEquiv'
        (companionEquiv (coefficients P n) h0).symm.toLinearMap := rfl

theorem companionMatrix_map {L : Type*} [Field L] (φ : K →+* L)
    (P : K[X]) (n : ℕ) :
    (companionMatrix P n).map φ = companionMatrix (P.map φ) n := by
  ext i j
  change φ (companion (coefficients P n) (epsilon j) i) =
    companion (coefficients (P.map φ) n) (epsilon j) i
  by_cases h : Fin.last n = j <;>
    refine Fin.cases ?_ (fun k => ?_) i <;>
      simp [companion_zero, companion_succ, coefficients, epsilon_apply, h]

theorem companionUnit_map_val {L : Type*} [Field L] (φ : K →+* L)
    {n : ℕ} (P : K[X]) (h0 : P.coeff 0 ≠ 0) :
    (companionUnit (n := n) P h0 : Matrix (Fin (n + 1)) (Fin (n + 1)) K).map φ =
      companionMatrix (P.map φ) n := by
  rw [companionUnit_val, companionMatrix_map]

theorem companionMatrix_charpoly {n : ℕ} (P : K[X]) (hP : P.Monic)
    (hdeg : P.natDegree = n + 1) : (companionMatrix P n).charpoly = P := by
  change (LinearMap.toMatrix' (companion (coefficients P n))).charpoly = P
  rw [← LinearMap.toMatrix_eq_toMatrix', LinearMap.charpoly_toMatrix]
  exact companion_charpoly P hP hdeg

theorem companionUnit_map_charpoly {L : Type*} [Field L] (φ : K →+* L)
    {n : ℕ} (P : K[X]) (hP : P.Monic) (hdeg : P.natDegree = n + 1)
    (h0 : P.coeff 0 ≠ 0) :
    ((companionUnit (n := n) P h0 : Matrix (Fin (n + 1)) (Fin (n + 1)) K).map φ).charpoly
      = P.map φ := by
  rw [companionUnit_map_val]
  exact companionMatrix_charpoly (P.map φ) (hP.map φ) (by simpa using hdeg)

def EntryIntegral {ι : Type*} (M : Matrix ι ι K) : Prop :=
  ∀ i j, IsIntegral ℤ (M i j)

theorem companion_maps_integral {n : ℕ} (a v : Coordinates K n)
    (ha : ∀ i, IsIntegral ℤ (a i)) (hv : ∀ i, IsIntegral ℤ (v i)) :
    ∀ i, IsIntegral ℤ (companion a v i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (ha 0).neg.mul (hv _)
  · exact (hv j.castSucc).sub ((ha j.succ).mul (hv _))

theorem companion_inverse_maps_integral {n : ℕ} (a v : Coordinates K n)
    (h0 : a 0 ≠ 0) (ha : ∀ i, IsIntegral ℤ (a i))
    (hi : IsIntegral ℤ (a 0)⁻¹) (hv : ∀ i, IsIntegral ℤ (v i)) :
    ∀ i, IsIntegral ℤ ((companionEquiv a h0).symm v i) := by
  let w := (companionEquiv a h0).symm v
  have hAw : companion a w = v := (companionEquiv a h0).apply_symm_apply v
  have hlast : w (Fin.last n) = -(a 0)⁻¹ * v 0 := by
    have hz := congrFun hAw 0
    change -a 0 * w (Fin.last n) = v 0 at hz
    calc
      w (Fin.last n) = -(a 0)⁻¹ * (-a 0 * w (Fin.last n)) := by
        field_simp [h0]
      _ = -(a 0)⁻¹ * v 0 := by rw [hz]
  have hlastI : IsIntegral ℤ (w (Fin.last n)) := by
    rw [hlast]
    exact hi.neg.mul (hv 0)
  intro i
  change IsIntegral ℤ (w i)
  refine Fin.lastCases hlastI (fun j => ?_) i
  have hj := congrFun hAw j.succ
  change w j.castSucc - a j.succ * w (Fin.last n) = v j.succ at hj
  rw [sub_eq_iff_eq_add] at hj
  rw [hj]
  exact (hv j.succ).add ((ha j.succ).mul hlastI)

theorem epsilon_integral {n : ℕ} (j i : Fin (n + 1)) :
    IsIntegral ℤ (epsilon (K := K) j i) := by
  classical
  simp only [epsilon_apply]
  split_ifs <;> first | exact isIntegral_one | exact isIntegral_zero

theorem companionUnit_entries_integral {n : ℕ} (P : K[X]) (h0 : P.coeff 0 ≠ 0)
    (hcoeff : ∀ i, IsIntegral ℤ (P.coeff i)) :
    EntryIntegral (companionUnit (n := n) P h0 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) := by
  intro i j
  change IsIntegral ℤ (companion (coefficients P n) (epsilon j) i)
  exact companion_maps_integral _ _ (fun k => hcoeff k) (epsilon_integral j) i

theorem companionUnit_inverse_entries_integral {n : ℕ} (P : K[X])
    (h0 : P.coeff 0 ≠ 0) (hcoeff : ∀ i, IsIntegral ℤ (P.coeff i))
    (hi : IsIntegral ℤ (P.coeff 0)⁻¹) :
    EntryIntegral (↑((companionUnit (n := n) P h0)⁻¹) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) K) := by
  intro i j
  change IsIntegral ℤ ((companionEquiv (coefficients P n) h0).symm (epsilon j) i)
  exact companion_inverse_maps_integral _ _ h0 (fun k => hcoeff k) hi
    (epsilon_integral j) i

end HGM.Core.IntegralCompanion
