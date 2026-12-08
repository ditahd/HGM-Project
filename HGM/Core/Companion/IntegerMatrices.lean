import HGM.Core.Model.CompanionLattice
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Group.Int.Units

/-! # Literal unimodular integer companion matrices

The previously proved lattice-preservation statement is realized here by
an explicit integer inverse.  The resulting integer matrices cast to the
actual standard companion matrices of the spectral polynomials.
-/

noncomputable section

namespace HGM.CompanionIntegerMatrices

open Polynomial

abbrev Vector (n : ℕ) := Fin (n + 1) → ℤ

def companion {n : ℕ} (a : Vector n) : Vector n →ₗ[ℤ] Vector n where
  toFun v := Fin.cons (-a 0 * v (Fin.last n))
    (fun i => v i.castSucc - a i.succ * v (Fin.last n))
  map_add' v w := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp <;> ring
  map_smul' r v := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp <;> ring

def inverse {n : ℕ} (a : Vector n) : Vector n →ₗ[ℤ] Vector n where
  toFun v := Fin.snoc (fun i => v i.succ - a i.succ * a 0 * v 0) (-a 0 * v 0)
  map_add' v w := by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp <;> ring
  map_smul' r v := by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp <;> ring

@[simp] theorem companion_zero {n : ℕ} (a v : Vector n) :
    companion a v 0 = -a 0 * v (Fin.last n) := rfl

@[simp] theorem companion_succ {n : ℕ} (a v : Vector n) (i : Fin n) :
    companion a v i.succ = v i.castSucc - a i.succ * v (Fin.last n) := by
  simp [companion]

@[simp] theorem inverse_last {n : ℕ} (a v : Vector n) :
    inverse a v (Fin.last n) = -a 0 * v 0 := by simp [inverse]

@[simp] theorem inverse_castSucc {n : ℕ} (a v : Vector n) (i : Fin n) :
    inverse a v i.castSucc = v i.succ - a i.succ * a 0 * v 0 := by simp [inverse]

theorem companion_inverse {n : ℕ} (a : Vector n) (h0 : a 0 * a 0 = 1) (v : Vector n) :
    companion a (inverse a v) = v := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [companion_zero, inverse_last]
    calc
      -a 0 * (-a 0 * v 0) = (a 0 * a 0) * v 0 := by ring
      _ = v 0 := by rw [h0, one_mul]
  · simp only [companion_succ, inverse_castSucc, inverse_last]
    ring

theorem inverse_companion {n : ℕ} (a : Vector n) (h0 : a 0 * a 0 = 1) (v : Vector n) :
    inverse a (companion a v) = v := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [inverse_last, companion_zero]
    calc
      -a 0 * (-a 0 * v (Fin.last n)) = (a 0 * a 0) * v (Fin.last n) := by ring
      _ = v (Fin.last n) := by rw [h0, one_mul]
  · simp only [inverse_castSucc, companion_succ, companion_zero]
    calc
      v j.castSucc - a j.succ * v (Fin.last n) -
          a j.succ * a 0 * (-a 0 * v (Fin.last n)) =
          v j.castSucc + a j.succ * ((a 0 * a 0) - 1) * v (Fin.last n) := by ring
      _ = v j.castSucc := by rw [h0]; ring

/-- An actual integer-linear automorphism, with the displayed integer inverse. -/
def companionEquiv {n : ℕ} (a : Vector n) (h0 : a 0 * a 0 = 1) : Vector n ≃ₗ[ℤ] Vector n :=
  LinearEquiv.ofLinear (companion a) (inverse a)
    (LinearMap.ext (companion_inverse a h0)) (LinearMap.ext (inverse_companion a h0))

def matrix {n : ℕ} (a : Vector n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  LinearMap.toMatrix' (companion a)

/-- Literal unimodularity of the standard integer companion matrix. -/
theorem determinant_isUnit {n : ℕ} (a : Vector n) (h0 : a 0 * a 0 = 1) :
    IsUnit (matrix a).det := by
  rw [matrix, LinearMap.det_toMatrix']
  exact (companionEquiv a h0).isUnit_det'

theorem matrix_isUnit {n : ℕ} (a : Vector n) (h0 : a 0 * a 0 = 1) : IsUnit (matrix a) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (determinant_isUnit a h0)

theorem determinant_eq_one_or_neg_one {n : ℕ} (a : Vector n) (h0 : a 0 * a 0 = 1) :
    (matrix a).det = 1 ∨ (matrix a).det = -1 :=
  Int.isUnit_iff.mp (determinant_isUnit a h0)

def castVector {n : ℕ} (v : Fin n → ℤ) : Fin n → ℝ := fun i => (v i : ℝ)

theorem companion_cast {n : ℕ} (a v : Vector n) :
    castVector (companion a v) = CompanionCoordinates.companion (castVector a) (castVector v) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [castVector, companion, CompanionCoordinates.companion]

@[simp] theorem castVector_single {n : ℕ} (j : Fin n) :
    castVector (Pi.single j (1 : ℤ)) = (Pi.single j (1 : ℝ)) := by
  ext i
  by_cases h : i = j <;> simp [castVector, Pi.single_apply, h]

/-- The matrices are in the same standard companion convention, including
their actual entries after the integer-to-real scalar embedding. -/
theorem matrix_cast {n : ℕ} (a : Vector n) :
    (matrix a).map (Int.castRingHom ℝ) =
      LinearMap.toMatrix' (CompanionCoordinates.companion (castVector a)) := by
  ext i j
  have h := congrFun (companion_cast a (Pi.single j 1)) i
  simpa only [matrix, Matrix.map_apply, LinearMap.toMatrix'_apply, castVector_single,
    castVector] using h

def spectralF (T : Triple) (P : ℤ[X]) : ℤ[X] := (X - 1) ^ T.kappa1 * P
def spectralG (T : Triple) (Q : ℤ[X]) : ℤ[X] := (X + 1) ^ T.kappa2 * Q

def spectralA (T : Triple) (P : ℤ[X]) := matrix (fun i : Fin (T.d-1+1) => (spectralF T P).coeff i)
def spectralB (T : Triple) (Q : ℤ[X]) := matrix (fun i : Fin (T.d-1+1) => (spectralG T Q).coeff i)

theorem spectralA_cast (T : Triple) (P : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly) :
    (spectralA T P).map (Int.castRingHom ℝ) =
      LinearMap.toMatrix' (CompanionCoordinates.companion
        (CompanionCoordinates.coefficients T.f (T.d-1))) := by
  have hF : (spectralF T P).map (Int.castRingHom ℝ) = T.f := by
    simp [spectralF, Triple.f, hP]
  rw [spectralA, matrix_cast]
  congr 2
  ext i
  simpa only [castVector, CompanionCoordinates.coefficients, Polynomial.coeff_map] using
    congrArg (fun p : ℝ[X] => p.coeff i) hF

theorem spectralB_cast (T : Triple) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    (spectralB T Q).map (Int.castRingHom ℝ) =
      LinearMap.toMatrix' (CompanionCoordinates.companion
        (CompanionCoordinates.coefficients T.g (T.d-1))) := by
  have hG : (spectralG T Q).map (Int.castRingHom ℝ) = T.g := by
    simp [spectralG, Triple.g, hQ]
  rw [spectralB, matrix_cast]
  congr 2
  ext i
  simpa only [castVector, CompanionCoordinates.coefficients, Polynomial.coeff_map] using
    congrArg (fun p : ℝ[X] => p.coeff i) hG

theorem spectralA_constant_square (T : Triple) (P : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly) :
    (spectralF T P).coeff 0 * (spectralF T P).coeff 0 = 1 := by
  have hF : (spectralF T P).map (Int.castRingHom ℝ) = T.f := by
    simp [spectralF, Triple.f, hP]
  have h0 : (((spectralF T P).coeff 0 : ℤ) : ℝ) = T.nu := by
    have h := congrArg (fun p : ℝ[X] => p.coeff 0) hF
    change ((spectralF T P).map (Int.castRingHom ℝ)).coeff 0 = T.f.coeff 0 at h
    rw [Polynomial.coeff_map] at h
    simpa only [Polynomial.coeff_zero_eq_eval_zero, T.f_eval_zero] using h
  have hreal : ((((spectralF T P).coeff 0 : ℤ) : ℝ)) *
      ((((spectralF T P).coeff 0 : ℤ) : ℝ)) = 1 := by
    rw [h0]
    simpa only [pow_two] using T.nu_sq
  exact_mod_cast hreal

theorem spectralB_constant_square (T : Triple) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    (spectralG T Q).coeff 0 * (spectralG T Q).coeff 0 = 1 := by
  have hG : (spectralG T Q).map (Int.castRingHom ℝ) = T.g := by
    simp [spectralG, Triple.g, hQ]
  have h0 : (((spectralG T Q).coeff 0 : ℤ) : ℝ) = 1 := by
    have h := congrArg (fun p : ℝ[X] => p.coeff 0) hG
    change ((spectralG T Q).map (Int.castRingHom ℝ)).coeff 0 = T.g.coeff 0 at h
    rw [Polynomial.coeff_map] at h
    simpa only [Polynomial.coeff_zero_eq_eval_zero, T.g_eval_zero] using h
  have hreal : ((((spectralG T Q).coeff 0 : ℤ) : ℝ)) *
      ((((spectralG T Q).coeff 0 : ℤ) : ℝ)) = 1 := by rw [h0]; norm_num
  exact_mod_cast hreal

/-- The two actual spectral companion matrices belong to `GL_d(ℤ)`. -/
theorem spectral_matrices_unimodular (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    IsUnit (spectralA T P) ∧ IsUnit (spectralB T Q) :=
  ⟨matrix_isUnit _ (spectralA_constant_square T P hP),
   matrix_isUnit _ (spectralB_constant_square T Q hQ)⟩

theorem spectral_determinants_eq_one_or_neg_one (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    ((spectralA T P).det = 1 ∨ (spectralA T P).det = -1) ∧
      ((spectralB T Q).det = 1 ∨ (spectralB T Q).det = -1) :=
  ⟨determinant_eq_one_or_neg_one _ (spectralA_constant_square T P hP),
   determinant_eq_one_or_neg_one _ (spectralB_constant_square T Q hQ)⟩

end HGM.CompanionIntegerMatrices
