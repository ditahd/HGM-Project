import HGM.Lorentzian.RationalCore.Rigidity
import HGM.Lorentzian.RationalCore.DetMoment
import HGM.Lorentzian.RationalCore.RationalMomentSeries

/-! # Moments of the normalized rational companion orbit -/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial Companion McKeeSmyth McKeeSmyth.InterlacingData

private lemma rescale_poly (p : ℚ[X]) :
    PowerSeries.rescale (-1 : ℚ) (p : PowerSeries ℚ) =
      (p.comp (-X) : PowerSeries ℚ) := by
  ext k
  rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_coe,
    show (-X : ℚ[X]) = C (-1 : ℚ) * X by simp, comp_C_mul_X_coeff, mul_comm]

private lemma cast_reverse (p : ℤ[X]) (hp : p.Monic) :
    PowerSeries.map (Int.castRingHom ℚ) (p.reverse : PowerSeries ℤ) =
      ((p.map (Int.castRingHom ℚ)).reverse : PowerSeries ℚ) := by
  ext k
  simp only [PowerSeries.coeff_map, Polynomial.coeff_coe, coeff_reverse,
    hp.natDegree_map, Polynomial.coeff_map]

private lemma reverse_const (p : ℚ[X]) (hp : p.Monic) :
    PowerSeries.constantCoeff (p.reverse.comp (-X) : PowerSeries ℚ) = 1 := by
  rw [← rescale_poly, ← PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.coeff_rescale, pow_zero, one_mul, Polynomial.coeff_coe, coeff_zero_reverse]
  exact hp

variable {P Q : ℤ[X]} (D : InterlacingData P Q) (b : Bool)

theorem R_pow_apply (k : ℕ) (x : E D) :
    (R D b ^ k) x = (-1 : ℚ) ^ k • (S D b ^ k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, R_apply, map_smul,
      pow_succ' (S D b), LinearEquiv.mul_apply, pow_succ' (-1 : ℚ), neg_one_mul, neg_smul]

variable {a : E D} {G : LinearMap.BilinForm ℚ (E D)}
  (hG : Normalized (S D b) (S D (!b)) a G)
  (ha : ∃ x, x - S D (!b) ((S D b).symm x) = a)

include hG ha

/-- Cleared determinant quotient in Proposition 8.1 for the signed orbit of the prescribed
exceptional vector. Both choices of the denominator companion are allowed. -/
theorem core_moments :
    ((S D b).toLinearMap.charpoly.reverse.comp (-X) : PowerSeries ℚ) *
      (PowerSeries.mk (fun k => G a ((R D b ^ k) a)) - 1) =
    ((S D (!b)).toLinearMap.charpoly.reverse.comp (-X) : PowerSeries ℚ) := by
  let e := Module.finBasis ℚ (E D)
  let M := LinearMap.toMatrix e e (S D b).toLinearMap
  let N := LinearMap.toMatrix e e (S D (!b)).toLinearMap
  let u := basisColumn e a
  let c := basisRow e (G a)
  have hS : (S D (!b)).toLinearMap =
      (S D b).toLinearMap - ((G a).smulRight a).comp (S D b).toLinearMap := by
    apply LinearMap.ext
    intro x
    change S D (!b) x = S D b x - G a (S D b x) • a
    have hn : a ≠ 0 := by
      intro h
      have hh := hG.norm
      simp [h] at hh
    simpa only [LinearEquiv.symm_apply_apply] using core_reflection D b a hn ha hG (S D b x)
  have hN : N = M - u * c * M := by
    have h := toMatrix_rank_one e (S D b).toLinearMap a (G a)
    rw [map_add] at h
    unfold N
    rw [hS, map_sub, add_left_cancel h]
  have hNc : N.map PowerSeries.C = M.map PowerSeries.C -
      u.map PowerSeries.C * c.map PowerSeries.C * M.map PowerSeries.C := by
    rw [hN, Matrix.map_sub PowerSeries.C (map_sub _), Matrix.map_mul, Matrix.map_mul]
  have hcu : (c.map PowerSeries.C * u.map PowerSeries.C) () () = 2 := by
    rw [← Matrix.map_mul, Matrix.map_apply, basisRow_mul_basisColumn, hG.norm, map_ofNat]
  have h := det_reflection PowerSeries.X (M.map PowerSeries.C) (N.map PowerSeries.C)
    (geometricResolvent M) (u.map PowerSeries.C) (c.map PowerSeries.C) hNc hcu
    (mul_geometricResolvent M)
  rw [observe_geometricResolvent] at h
  simpa only [M, N, c, u, det_series_eq_reverse_charpoly, basis_observation_powers,
    ← R_toLinearMap, linearEquiv_toLinearMap_pow_apply] using h

/-- The two equalities of the core moment formula, in any basis. Here
`geometricResolvent M` is the inverse of `I + t S₀ = I - t R` and the
observing covector is `G a ∘ R`. -/
theorem core_moment_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℚ (E D)) :
    let M := LinearMap.toMatrix e e (S D b).toLinearMap
    let N := LinearMap.toMatrix e e (S D (!b)).toLinearMap
    let t : PowerSeries ℚ := PowerSeries.X
    let c := basisRow e ((G a).comp (R D b).toLinearMap)
    let H := 2 + t * (c.map PowerSeries.C * geometricResolvent M *
      (basisColumn e a).map PowerSeries.C) () ()
    1 + (1 + t • N.map PowerSeries.C).det * (1 + t • M.map PowerSeries.C).det⁻¹ = H ∧
    H = PowerSeries.mk (fun k => G a ((R D b ^ k) a)) := by
  dsimp only
  rw [observe_geometricResolvent, det_series_eq_reverse_charpoly, det_series_eq_reverse_charpoly]
  simp only [basis_observation_powers, ← R_toLinearMap, linearEquiv_toLinearMap_pow_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hshift : 2 + PowerSeries.X * PowerSeries.mk (fun k => G a (R D b ((R D b ^ k) a))) =
      PowerSeries.mk (fun k => G a ((R D b ^ k) a)) := by
    have h₀ : G a ((R D b ^ 0) a) = 2 := by simpa using hG.norm
    conv_rhs => rw [PowerSeries.eq_X_mul_shift_add_const (PowerSeries.mk _)]
    simp only [PowerSeries.coeff_mk, ← PowerSeries.coeff_zero_eq_constantCoeff,
      h₀, map_ofNat, pow_succ', LinearEquiv.mul_apply]
    exact add_comm _ _
  refine ⟨?_, hshift⟩
  rw [hshift, ← core_moments D b hG ha, mul_right_comm, PowerSeries.mul_inv_cancel,
    one_mul, add_sub_cancel]
  rw [reverse_const _ (S D b).toLinearMap.charpoly_monic]
  exact one_ne_zero

/-- The signed moments are integers computed from the two actual integral
core polynomials. Interchanging the companions exchanges numerator and denominator. -/
theorem signed_moment (k : ℕ) :
    G a ((R D b ^ k) a) = (-1 : ℚ) ^ k * (momentSeq (poly D (!b)) (poly D b) D.m k : ℚ) := by
  have hm (d : Bool) : (poly D d).Monic := by cases d <;> [exact D.hQm; exact D.hPm]
  have hd (d : Bool) : (poly D d).natDegree = D.m := by cases d <;> [exact D.hQd; exact D.hPd]
  have hs := congrArg (PowerSeries.map (Int.castRingHom ℚ))
    (momentSeq_series (hm (!b)) (hm b) (hd (!b)) (hd b))
  rw [map_mul, map_sub, map_one, cast_reverse _ (hm b), cast_reverse _ (hm (!b)),
    ← S_charpoly, ← S_charpoly] at hs
  have ht := congrArg (PowerSeries.rescale (-1 : ℚ)) hs
  rw [map_mul, map_sub, map_one, rescale_poly, rescale_poly] at ht
  have hn : ((S D b).toLinearMap.charpoly.reverse.comp (-X) : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := reverse_const _ (S D b).toLinearMap.charpoly_monic
    rw [h, map_zero] at h'
    exact zero_ne_one h'
  have he := sub_left_inj.mp (mul_left_cancel₀ hn ((core_moments D b hG ha).trans ht.symm))
  have hk := congrArg (PowerSeries.coeff k) he
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
    Int.coe_castRingHom] using hk

/-- Entries of the unsigned orbit Gram matrix, including indices beyond the
first basis block. -/
theorem orbit_pairing (i j : ℕ) :
    G ((S D b ^ i) a) ((S D b ^ j) a) =
      (momentSeq (poly D (!b)) (poly D b) D.m (Int.natAbs ((i : ℤ) - j)) : ℚ) := by
  have h (k : ℕ) :
      G a ((S D b ^ k) a) = (momentSeq (poly D (!b)) (poly D b) D.m k : ℚ) := by
    have hk := signed_moment D b hG ha k
    rw [R_pow_apply, map_smul, smul_eq_mul] at hk
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hk
  induction i generalizing j with
  | zero => simpa using h j
  | succ i ih =>
    cases j with
    | zero => simpa using (hG.symm.eq ((S D b ^ (i + 1)) a) a).trans (h (i + 1))
    | succ j =>
      rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply,
        hG.inv₀, ih j, show ((↑(i + 1) : ℤ) - ↑(j + 1)) = (i : ℤ) - j by omega]

end HGM.Lorentzian.RationalCore
