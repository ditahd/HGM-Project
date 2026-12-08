import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Tactic.Ring

/-! # Characteristic polynomials under sign change

This is the characteristic-polynomial calculation used to recognize the
starred operators in `lem:dual-data` (b).
-/

noncomputable section

namespace HGM.Duality

open Polynomial

/-- Substituting `-x` in the characteristic polynomial multiplies the
characteristic polynomial of the negative operator by the dimension sign. -/
theorem matrix_charpoly_comp_neg {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (M : Matrix n n R) :
    M.charpoly.comp (-X) = (-1 : R[X]) ^ Fintype.card n * (-M).charpoly := by
  have hm : M.charmatrix.map (compRingHom (-X)) = -(-M).charmatrix := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.map_apply, coe_compRingHom_apply, Matrix.charmatrix_apply_eq,
        sub_comp, X_comp, C_comp, Matrix.neg_apply, neg_sub, map_neg]
      ring
    · simp only [Matrix.map_apply, coe_compRingHom_apply,
        Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.neg_apply, C_comp, map_neg,
        neg_neg]
  have hd := congrArg Matrix.det hm
  have hmapped : (M.charmatrix.map (compRingHom (-X))).det =
      M.charpoly.comp (-X) := by
    simpa only [RingHom.mapMatrix_apply, coe_compRingHom_apply, Matrix.charpoly] using
      (RingHom.map_det (compRingHom (-X : R[X])) M.charmatrix).symm
  rw [hmapped, Matrix.det_neg] at hd
  exact hd

/-- Characteristic polynomial of the negative of a matrix. -/
theorem matrix_charpoly_neg {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (M : Matrix n n R) :
    (-M).charpoly = C ((-1 : R) ^ Fintype.card n) * M.charpoly.comp (-X) := by
  have hs : (-1 : R[X]) ^ Fintype.card n * (-1 : R[X]) ^ Fintype.card n = 1 := by
    rw [← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
    simp
  rw [matrix_charpoly_comp_neg, C_pow, C_neg, C_1, ← mul_assoc, hs, one_mul]

/-- The basis-independent characteristic polynomial identity for `-T`. -/
theorem charpoly_neg {R V : Type*} [CommRing R] [StrongRankCondition R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (T : Module.End R V) :
    (-T).charpoly = C ((-1 : R) ^ Module.finrank R V) * T.charpoly.comp (-X) := by
  unfold LinearMap.charpoly
  rw [map_neg, matrix_charpoly_neg, Module.finrank_eq_card_chooseBasisIndex]

end HGM.Duality
