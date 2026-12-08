import HGM.Core.Signature.RootPhases
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic

/-!+# Conjugate contragredients of unit-circle matrix pairs

The characteristic polynomial of the conjugate contragredient is unchanged
when every characteristic root lies on the unit circle.  The proof compares
with a diagonal matrix having the prescribed roots, so repeated roots require
no diagonalizability assumption on the original matrix.
-/

noncomputable section

open scoped BigOperators Matrix ComplexOrder

namespace HGM.Core.ComplexSignatureDuality

open Matrix Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complex conjugate contragredient matrix. -/
def dual (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := (Aᴴ)⁻¹

/-- Equal characteristic polynomials give equal determinants. -/
theorem det_eq_of_charpoly_eq {K : Type*} [CommRing K] {A B : Matrix ι ι K}
    (h : A.charpoly = B.charpoly) : A.det = B.det := by
  rw [A.det_eq_sign_charpoly_coeff, B.det_eq_sign_charpoly_coeff, h]

/-- Invertibility is determined by the characteristic polynomial. -/
theorem isUnit_of_charpoly_eq {K : Type*} [CommRing K] {A B : Matrix ι ι K}
    (h : A.charpoly = B.charpoly) (hB : IsUnit B) : IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [det_eq_of_charpoly_eq h]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hB

/-- Inversion of nonsingular matrices depends only on their characteristic
polynomials. -/
theorem charpoly_inv_eq_of_charpoly_eq {K : Type*} [CommRing K] {A B : Matrix ι ι K}
    (hA : IsUnit A) (hB : IsUnit B) (h : A.charpoly = B.charpoly) :
    A⁻¹.charpoly = B⁻¹.charpoly := by
  rw [Matrix.charpoly_inv A hA, Matrix.charpoly_inv B hB,
    ← Matrix.reverse_charpoly A, ← Matrix.reverse_charpoly B,
    det_eq_of_charpoly_eq h, h]

/-- Conjugate transposition transports equality of characteristic polynomials. -/
theorem charpoly_conjTranspose_eq_of_charpoly_eq {A B : Matrix ι ι ℂ}
    (h : A.charpoly = B.charpoly) : Aᴴ.charpoly = Bᴴ.charpoly := by
  change (Aᵀ.map (starRingEnd ℂ)).charpoly = (Bᵀ.map (starRingEnd ℂ)).charpoly
  rw [Matrix.charpoly_map, Matrix.charpoly_map,
    Matrix.charpoly_transpose, Matrix.charpoly_transpose, h]

/-- A diagonal unit-circle matrix is fixed by conjugate contragredience. -/
theorem dual_diagonal (a : ι → ℂ) (ha : ∀ i, star (a i) * a i = 1) :
    dual (Matrix.diagonal a) = Matrix.diagonal a := by
  unfold dual
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  simp only [Pi.star_apply]
  have h : (fun i => a i * star (a i)) = (fun _ : ι => (1 : ℂ)) := by
    funext i
    simpa only [mul_comm] using ha i
  rw [h, Matrix.diagonal_one]

/-- No simplicity hypothesis is needed: prescribed unit-circle roots make
the original matrix and its conjugate contragredient isospectral. -/
theorem charpoly_dual_eq_of_unit_roots (A : Matrix ι ι ℂ) (a : ι → ℂ)
    (hpoly : A.charpoly = ∏ i, (X - C (a i)))
    (ha : ∀ i, star (a i) * a i = 1) :
    (dual A).charpoly = A.charpoly := by
  let D : Matrix ι ι ℂ := Matrix.diagonal a
  have hD : D.charpoly = A.charpoly := by
    change (Matrix.diagonal a).charpoly = A.charpoly
    rw [Matrix.charpoly_diagonal, hpoly]
  have hdu : IsUnit (Dᴴ) := by
    apply IsUnit.of_mul_eq_one_right D
    change Matrix.diagonal a * (Matrix.diagonal a)ᴴ = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    simp only [Pi.star_apply]
    have h : (fun i => a i * star (a i)) = (fun _ : ι => (1 : ℂ)) := by
      funext i
      simpa only [mul_comm] using ha i
    rw [h, Matrix.diagonal_one]
  have hAD : Aᴴ.charpoly = Dᴴ.charpoly :=
    charpoly_conjTranspose_eq_of_charpoly_eq hD.symm
  have hAu : IsUnit (Aᴴ) := by
    exact isUnit_of_charpoly_eq hAD hdu
  calc
    (dual A).charpoly = (dual D).charpoly :=
      charpoly_inv_eq_of_charpoly_eq hAu hdu hAD
    _ = D.charpoly := by rw [dual_diagonal a ha]
    _ = A.charpoly := hD

/-- The exponential parametrization used in the paper supplies the required
unit-circle identities. -/
theorem charpoly_dual_eq_of_angles (A : Matrix ι ι ℂ) (α : ι → ℝ)
    (hpoly : A.charpoly = ∏ i, (X - C (SignaturePhases.rootExp (α i)))) :
    (dual A).charpoly = A.charpoly :=
  charpoly_dual_eq_of_unit_roots A _ hpoly
    (fun i => SignaturePhases.star_rootExp_mul_self (α i))

/-- Invertibility of the original matrix implies invertibility of its
conjugate contragredient. -/
theorem isUnit_dual {A : Matrix ι ι ℂ} (hA : IsUnit A) : IsUnit (dual A) := by
  exact Matrix.isUnit_nonsing_inv_iff.mpr hA.star

/-- Prescribed unit-circle roots imply invertibility. -/
theorem isUnit_of_unit_roots (A : Matrix ι ι ℂ) (a : ι → ℂ)
    (hpoly : A.charpoly = ∏ i, (X - C (a i)))
    (ha : ∀ i, star (a i) * a i = 1) : IsUnit A := by
  have hD : IsUnit (Matrix.diagonal a) := by
    apply IsUnit.of_mul_eq_one (Matrix.diagonal (star a))
    rw [Matrix.diagonal_mul_diagonal]
    simp only [Pi.star_apply]
    have h : (fun i => a i * star (a i)) = (fun _ : ι => (1 : ℂ)) := by
      funext i
      simpa only [mul_comm] using ha i
    rw [h, Matrix.diagonal_one]
  apply isUnit_of_charpoly_eq _ hD
  rw [Matrix.charpoly_diagonal, hpoly]

/-- An intertwiner with the conjugate contragredient is the matrix of an
invariant sesquilinear form. -/
theorem invariant_of_intertwines_dual {A T : Matrix ι ι ℂ} (hA : IsUnit A)
    (hT : T * A = dual A * T) : Aᴴ * T * A = T := by
  have hAH : IsUnit Aᴴ := hA.star
  calc
    Aᴴ * T * A = Aᴴ * (T * A) := Matrix.mul_assoc _ _ _
    _ = Aᴴ * (dual A * T) := by rw [hT]
    _ = T := by
      rw [← Matrix.mul_assoc]
      unfold dual
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hAH),
        Matrix.one_mul]

omit [DecidableEq ι] in
/-- Negating a matrix preserves its column-space dimension. -/
theorem rank_neg {K : Type*} [Field K] (A : Matrix ι ι K) : (-A).rank = A.rank := by
  have h : (-A).mulVecLin = -(A.mulVecLin) := by
    apply LinearMap.ext
    intro x
    change (-A) *ᵥ x = -(A *ᵥ x)
    exact Matrix.neg_mulVec x A
  unfold Matrix.rank
  rw [h, LinearMap.range_neg]

omit [DecidableEq ι] in
/-- Reversing a matrix difference preserves its rank. -/
theorem rank_sub_rev {K : Type*} [Field K] (A B : Matrix ι ι K) :
    (A - B).rank = (B - A).rank := by
  rw [show A - B = -(B - A) by abel, rank_neg]

/-- Rank of the difference is preserved by conjugate contragredience, with
the order reversed by the inverse-difference identity. -/
theorem rank_dual_sub_dual (A B : Matrix ι ι ℂ) (hA : IsUnit A) (hB : IsUnit B) :
    (dual A - dual B).rank = (B - A).rank := by
  have hAH : IsUnit Aᴴ := hA.star
  have hBH : IsUnit Bᴴ := hB.star
  have hiA : IsUnit (Aᴴ)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hAH
  have hiB : IsUnit (Bᴴ)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hBH
  unfold dual
  rw [Matrix.inv_sub_inv (iff_of_true hAH hBH),
    Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp hiB),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp hiA),
    ← Matrix.conjTranspose_sub, Matrix.rank_conjTranspose]

/-- Rank preservation in the original order. -/
theorem rank_dual_sub_dual_eq (A B : Matrix ι ι ℂ)
    (hA : IsUnit A) (hB : IsUnit B) :
    (dual A - dual B).rank = (A - B).rank := by
  rw [rank_dual_sub_dual A B hA hB, rank_sub_rev B A]

section TransposeDual

variable {K : Type*} [Field K]

/-- The ordinary contragredient matrix, available over any field. -/
def transposeDual (A : Matrix ι ι K) : Matrix ι ι K := (Aᵀ)⁻¹

/-- The exact normalized reciprocal characteristic polynomial of the
ordinary contragredient. -/
theorem charpoly_transposeDual (A : Matrix ι ι K) (hA : IsUnit A) :
    (transposeDual A).charpoly =
      (-1) ^ Fintype.card ι * C (Ring.inverse A.det) * A.charpoly.reverse := by
  unfold transposeDual
  rw [← Matrix.transpose_nonsing_inv, Matrix.charpoly_transpose,
    Matrix.charpoly_inv A hA, ← Matrix.reverse_charpoly]

/-- A normalized reciprocal characteristic polynomial is unchanged by the
ordinary contragredient. -/
theorem charpoly_transposeDual_eq (A : Matrix ι ι K) (hA : IsUnit A)
    (hrec : (-1) ^ Fintype.card ι * C (Ring.inverse A.det) * A.charpoly.reverse =
      A.charpoly) :
    (transposeDual A).charpoly = A.charpoly := by
  rw [charpoly_transposeDual A hA, hrec]

/-- The ordinary contragredient preserves the rank of pair differences. -/
theorem rank_transposeDual_sub_transposeDual (A B : Matrix ι ι K)
    (hA : IsUnit A) (hB : IsUnit B) :
    (transposeDual A - transposeDual B).rank = (A - B).rank := by
  have hAT : IsUnit Aᵀ := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    simpa only [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hBT : IsUnit Bᵀ := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    simpa only [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det _).mp hB
  have hiA : IsUnit (Aᵀ)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hAT
  have hiB : IsUnit (Bᵀ)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hBT
  unfold transposeDual
  rw [Matrix.inv_sub_inv (iff_of_true hAT hBT),
    Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp hiB),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp hiA),
    ← Matrix.transpose_sub, Matrix.rank_transpose, rank_sub_rev B A]

end TransposeDual

end HGM.Core.ComplexSignatureDuality
