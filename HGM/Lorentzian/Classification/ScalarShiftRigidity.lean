import HGM.Core.Model.Lorentz
import Mathlib.Algebra.Polynomial.Expand


/-!
# Scalar-shift rigidity for Lorentzian spectral pairs

This file closes the scalar-shift assertion for every normalized Lorentzian
unit-circle triple.  The target consists of actual monic real polynomials;
the two hypotheses about their complex root multisets include multiplicity.
No classification, primitivity, certificate, or external-literature premise
is used.

The proof is shorter than the manuscript's primitivity argument.  The
existing Lorentzian positivity theorem gives the real trace difference
`delta > 2`.  A common scalar shift multiplies that nonzero real number by
the scalar.  Since the target trace difference is real, the scalar is real.
The root `1` of the source's first polynomial then forces its norm to be one.

This result does not by itself normalize an arbitrary unnormalized
Lorentzian pair, and it does not assert group-theoretic primitivity.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian

/-- The sum of the actual complex roots of a monic real polynomial is real. -/
theorem sum_aroots_eq_neg_nextCoeff (P : ℝ[X]) (hP : P.Monic) :
    (P.aroots ℂ).sum = -(P.nextCoeff : ℂ) := by
  have h := (IsAlgClosed.splits (P.map (algebraMap ℝ ℂ))).nextCoeff_eq_neg_sum_roots_of_monic
    (hP.map (algebraMap ℝ ℂ))
  have hn := congrArg (fun z : ℂ => -z) h
  simpa only [Polynomial.nextCoeff_map_eq, neg_neg] using hn.symm


/-- A complex number of norm one that multiplies a nonzero real number
to a real number is either `1` or `-1`. -/
theorem scalar_eq_one_or_neg_one_of_real_trace (delta epsilon : ℝ)
    (hdelta : delta ≠ 0) (lambda : ℂ)
    (htrace : (epsilon : ℂ) = lambda * (delta : ℂ))
    (hnorm : ‖lambda‖ = 1) : lambda = 1 ∨ lambda = -1 := by
  have himprod := congrArg Complex.im htrace
  have him : lambda.im = 0 := by
    have hprod : lambda.im * delta = 0 := by
      simpa only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        mul_zero, zero_add] using himprod.symm
    exact (mul_eq_zero.mp hprod).resolve_right hdelta
  have hre : lambda.re ^ 2 = 1 := by
    have hs := Complex.sq_norm_sub_sq_re lambda
    rw [hnorm, him] at hs
    nlinarith
  rcases sq_eq_one_iff.mp hre with hre | hre
  · left
    apply Complex.ext <;> simp [hre, him]
  · right
    apply Complex.ext <;> simp [hre, him]


/-- Lorentzian unit-circle triples have a strictly positive, nonzero trace
difference, without an arithmetic or classification hypothesis. -/
theorem lorentzian_traceDifference_gt_two (T : HGM.Triple)
    (hLor : T.Lorentzian) (huc : T.UnitCircle) (hd : 3 ≤ T.d) :
    2 < T.traceDifference := by
  have hpos : T.Positive :=
    (T.lorentz hLor.1 hLor.2.1 hd huc (Or.inl hLor.2.2.1)).2.1
  exact (T.trace_bound hpos).2 hLor.2.1 |>.2 hd


/-- The two spectral polynomials of a Lorentzian unit-circle triple cannot
both be polynomials in a common proper power of `X`.

This is polynomial primitivity.  It is not a definition of, or replacement
for, primitivity of the associated linear group. -/
theorem lorentzian_no_common_power_composition (T : HGM.Triple)
    (hLor : T.Lorentzian) (huc : T.UnitCircle) (hd : 3 ≤ T.d)
    (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∃ P Q : ℝ[X], T.f = P.comp (X ^ k) ∧ T.g = Q.comp (X ^ k) := by
  rintro ⟨P, Q, hf, hg⟩
  have hkpos : 0 < k := by omega
  have hkndvd : ¬ k ∣ 1 := by
    intro h
    have := Nat.le_of_dvd Nat.one_pos h
    omega
  have hf1 : T.f.coeff 1 = 0 := by
    rw [hf, ← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand hkpos,
      if_neg hkndvd]
  have hg1 : T.g.coeff 1 = 0 := by
    rw [hg, ← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand hkpos,
      if_neg hkndvd]
  have hdelta : T.traceDifference = 0 := by
    rw [T.traceDifference_eq_low_coeff, hf1, hg1, mul_zero, sub_zero]
  have hgt := lorentzian_traceDifference_gt_two T hLor huc hd
  rw [hdelta] at hgt
  norm_num at hgt


/-- **Scalar-shift rigidity.** If a common scalar multiplies the two
complex root multisets of a Lorentzian unit-circle triple into those of
monic real polynomials, and the target first polynomial has unit-circle
roots, that scalar is `1` or `-1`.

The target need not already be normalized, integral, or Lorentzian.  The
unit-circle hypothesis on its first polynomial alone suffices. -/
theorem scalar_shift_rigidity (T : HGM.Triple)
    (hLor : T.Lorentzian) (huc : T.UnitCircle) (hd : 3 ≤ T.d)
    (F G : ℝ[X]) (hF : F.Monic) (hG : G.Monic)
    (hFuc : HGM.UnitCircle.UnitCircleRoots F) (lambda : ℂ)
    (hshiftF : F.aroots ℂ = (T.f.aroots ℂ).map (fun z => lambda * z))
    (hshiftG : G.aroots ℂ = (T.g.aroots ℂ).map (fun z => lambda * z)) :
    lambda = 1 ∨ lambda = -1 := by
  have hdelta : T.traceDifference ≠ 0 := by
    have hgt := lorentzian_traceDifference_gt_two T hLor huc hd
    linarith
  have hsum (s : Multiset ℂ) :
      (s.map (fun z => lambda * z)).sum = lambda * s.sum := by
    simpa only [Multiset.map_id'] using
      (Multiset.sum_map_mul_left (s := s) (a := lambda) (f := fun z : ℂ => z))
  have htrace : ((G.nextCoeff - F.nextCoeff : ℝ) : ℂ) =
      lambda * (T.traceDifference : ℂ) := by
    calc
      _ = (F.aroots ℂ).sum - (G.aroots ℂ).sum := by
        rw [sum_aroots_eq_neg_nextCoeff F hF, sum_aroots_eq_neg_nextCoeff G hG]
        push_cast
        ring
      _ = lambda * ((T.f.aroots ℂ).sum - (T.g.aroots ℂ).sum) := by
        rw [hshiftF, hshiftG, hsum, hsum]
        ring
      _ = _ := by rw [T.traceDifference_eq_sum_roots]
  have hone : (1 : ℂ) ∈ T.f.aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨T.f_monic.ne_zero, ?_⟩
    simp only [Polynomial.aeval_def, Polynomial.eval₂_at_one, T.f_eval_one, map_zero]
  have hlambda : lambda ∈ F.aroots ℂ := by
    rw [hshiftF]
    exact Multiset.mem_map.mpr ⟨1, hone, mul_one lambda⟩
  have hnorm : ‖lambda‖ = 1 :=
    hFuc lambda (Polynomial.mem_aroots.mp hlambda).2
  exact scalar_eq_one_or_neg_one_of_real_trace T.traceDifference
    (G.nextCoeff - F.nextCoeff) hdelta lambda htrace hnorm


/-- For two normalized triples with the same ordering of the two spectra,
the only possible common scalar shift is `1`.  The sign `-1` exchanges
the endpoint roles, so it requires a simultaneous interchange. -/
theorem normalized_scalar_shift_eq_one (T S : HGM.Triple)
    (hLor : T.Lorentzian) (huc : T.UnitCircle) (hd : 3 ≤ T.d)
    (hSuc : S.UnitCircle) (lambda : ℂ)
    (hshiftF : S.f.aroots ℂ = (T.f.aroots ℂ).map (fun z => lambda * z))
    (hshiftG : S.g.aroots ℂ = (T.g.aroots ℂ).map (fun z => lambda * z)) :
    lambda = 1 := by
  rcases scalar_shift_rigidity T hLor huc hd S.f S.g S.f_monic S.g_monic
    (S.f_unitCircle hSuc) lambda hshiftF hshiftG with h | h
  · exact h
  · have hone : (1 : ℂ) ∈ T.f.aroots ℂ := by
      rw [Polynomial.mem_aroots]
      refine ⟨T.f_monic.ne_zero, ?_⟩
      simp only [Polynomial.aeval_def, Polynomial.eval₂_at_one, T.f_eval_one, map_zero]
    have hneg : (-1 : ℂ) ∈ S.f.aroots ℂ := by
      rw [hshiftF]
      exact Multiset.mem_map.mpr ⟨1, hone, by simp [h]⟩
    have hz := (Polynomial.mem_aroots.mp hneg).2
    have heval : S.f.eval (-1) = 0 := by
      have hcast : Polynomial.eval₂ (algebraMap ℝ ℂ) (-1) S.f =
          ((S.f.eval (-1) : ℝ) : ℂ) := by
        simpa only [map_neg, map_one] using
          (Polynomial.eval₂_at_apply (p := S.f) (algebraMap ℝ ℂ) (-1))
      have hz' : ((S.f.eval (-1) : ℝ) : ℂ) = 0 := by
        simpa only [Polynomial.aeval_def, hcast] using hz
      exact_mod_cast hz'
    exact False.elim (S.f_eval_neg_one_ne_zero heval)


end HGM.Lorentzian
