import HGM.Core.Companion.Basic
import HGM.Lorentzian.Classification.PolynomialModel
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The determinant series of a reflected Euclidean core -/

noncomputable section

namespace HGM.Lorentzian

open HGM.Companion

/-- The reflection case of the rank-one resolvent formula. -/
theorem det_reflection {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]
    (t : K) (M N P : Matrix n n K) (u : Matrix n Unit K) (c : Matrix Unit n K)
    (hN : N = M - u * c * M) (hcu : (c * u) () () = 2)
    (hP : (1 + t • M) * P = 1) :
    (1 + t • M).det * ((c * P * u) () () - 1) = (1 + t • N).det := by
  have hMP : t • (M * P) = 1 - P := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at hP
    exact eq_sub_of_add_eq' hP
  have hprod : (1 + t • N) * P = 1 + u * (c * P - c) := by
    rw [hN, smul_sub, ← add_sub_assoc, Matrix.sub_mul, hP, Matrix.smul_mul,
      Matrix.mul_assoc, ← Matrix.mul_smul, hMP, Matrix.mul_assoc,
      Matrix.mul_sub, Matrix.mul_one, ← neg_sub (c * P) c, Matrix.mul_neg, sub_neg_eq_add]
  have hd : (1 + t • N).det * P.det = (c * P * u) () () - 1 := by
    rw [← Matrix.det_mul, hprod, Matrix.det_one_add_mul_comm, Matrix.det_unique,
      Matrix.sub_mul, Matrix.add_apply, Matrix.one_apply_eq, Matrix.sub_apply, hcu]
    ring
  have hi : (1 + t • M).det * P.det = 1 := by
    rw [← Matrix.det_mul, hP, Matrix.det_one]
  rw [← hd, mul_left_comm, hi, mul_one]

variable {N : ℕ} (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
  (a : EuclideanSpace ℝ (Fin N))

/-- The core map obtained by reflecting the image of `-R` in the root `a`. -/
def reflectedCore : Module.End ℝ (EuclideanSpace ℝ (Fin N)) :=
  -R.toLinearMap - ((innerSL ℝ a).toLinearMap.smulRight a).comp (-R.toLinearMap)

theorem reflectedCore_apply (x : EuclideanSpace ℝ (Fin N)) :
    reflectedCore R a x = -R x - inner ℝ a (-R x) • a := rfl

/-- The ratio of the two reversed characteristic polynomials produces the
Euclidean orbit moments, with the constant term reduced by one. -/
theorem core_det_moment (ha : inner ℝ a a = 2) :
    (((-R.toLinearMap).charpoly.reverse.comp (-Polynomial.X)) : PowerSeries ℝ) *
        (PowerSeries.mk (fun k => inner ℝ a ((R ^ k) a)) - 1) =
      (((reflectedCore R a).charpoly.reverse.comp (-Polynomial.X)) : PowerSeries ℝ) := by
  let b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin N))
  let c := (innerSL ℝ a).toLinearMap
  let M := LinearMap.toMatrix b b (-R.toLinearMap)
  let A := LinearMap.toMatrix b b (reflectedCore R a)
  let u := basisColumn b a
  let v := basisRow b c
  have hA : A = M - u * v * M := by
    have h := toMatrix_rank_one b (-R.toLinearMap) a c
    rw [map_add] at h
    unfold A reflectedCore
    rw [map_sub, add_left_cancel h]
  have hAc : A.map PowerSeries.C = M.map PowerSeries.C -
      u.map PowerSeries.C * v.map PowerSeries.C * M.map PowerSeries.C := by
    rw [hA, Matrix.map_sub PowerSeries.C (map_sub _), Matrix.map_mul, Matrix.map_mul]
  have hvu : (v.map PowerSeries.C * u.map PowerSeries.C) () () = 2 := by
    rw [← Matrix.map_mul, Matrix.map_apply, basisRow_mul_basisColumn]
    change PowerSeries.C (inner ℝ a a) = 2
    rw [ha, map_ofNat]
  have h := det_reflection PowerSeries.X (M.map PowerSeries.C) (A.map PowerSeries.C)
    (geometricResolvent M) (u.map PowerSeries.C) (v.map PowerSeries.C) hAc hvu
    (mul_geometricResolvent M)
  rw [observe_geometricResolvent] at h
  simp only [M, A, v, u, det_series_eq_reverse_charpoly, basis_observation_powers,
    neg_neg, linearEquiv_toLinearMap_pow_apply] at h
  exact h

end HGM.Lorentzian
