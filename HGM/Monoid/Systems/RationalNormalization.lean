import HGM.Monoid.Systems.FunctionsDefs
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Div

/-!
# Normalized reduced presentations of rational functions

These results use arbitrary real rational functions; no restriction on their
zeros or poles is imposed.
-/

noncomputable section

open Polynomial

namespace HGM.Reversible

/-- A reduced presentation whose denominator has constant term one. -/
structure NormalizedFraction (F : RatFunc ℝ) where
  numerator : ℝ[X]
  denominator : ℝ[X]
  fraction : algebraMap ℝ[X] (RatFunc ℝ) numerator /
    algebraMap ℝ[X] (RatFunc ℝ) denominator = F
  coprime : IsCoprime numerator denominator
  numerator_zero : numerator.coeff 0 = 1
  denominator_zero : denominator.coeff 0 = 1

namespace NormalizedFraction

variable {F : RatFunc ℝ} (q : NormalizedFraction F)

theorem numerator_ne_zero : q.numerator ≠ 0 := by
  intro h
  have := q.numerator_zero
  simp [h] at this

theorem denominator_ne_zero : q.denominator ≠ 0 := by
  intro h
  have := q.denominator_zero
  simp [h] at this

end NormalizedFraction

/-- Any rational function taking the value one at zero has a genuine coprime
polynomial presentation with both constant terms equal to one. -/
def normalizedFraction (F : RatFunc ℝ)
    (hF : RatFunc.eval (RingHom.id ℝ) 0 F = 1) : NormalizedFraction F := by
  have hD : F.denom.coeff 0 ≠ 0 := by
    have h := RatFunc.eval₂_denom_ne_zero (by rw [hF]; exact one_ne_zero)
    simpa using h
  have hN : F.num.coeff 0 = F.denom.coeff 0 := by
    have h := hF
    simp only [RatFunc.eval, Polynomial.eval₂_id,
      ← Polynomial.coeff_zero_eq_eval_zero] at h
    exact (div_eq_one_iff_eq hD).mp h
  let a : ℝ := (F.denom.coeff 0)⁻¹
  have ha : a ≠ 0 := inv_ne_zero hD
  have hCa : IsUnit (Polynomial.C a) :=
    (isUnit_iff_ne_zero.mpr ha).map Polynomial.C
  refine ⟨C a * F.num, C a * F.denom, ?_, ?_, ?_, ?_⟩
  · rw [map_mul, map_mul, mul_div_mul_left]
    · exact RatFunc.num_div_denom F
    · exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr ha)
  · exact (isCoprime_mul_unit_left hCa _ _).mpr (RatFunc.isCoprime_num_denom F)
  · simp [a, hN, hD]
  · simp [a, hD]

/-- Clearing the power of the indeterminate in inverse substitution gives
the ordinary polynomial reversal. -/
theorem invertSubstitution_polynomial_mul_pow (p : ℝ[X]) :
    invertSubstitution (algebraMap ℝ[X] (RatFunc ℝ) p) *
      RatFunc.X ^ p.natDegree =
        algebraMap ℝ[X] (RatFunc ℝ) p.reverse := by
  letI : Invertible ((RatFunc.X : RatFunc ℝ)⁻¹) :=
    invertibleOfNonzero (inv_ne_zero RatFunc.X_ne_zero)
  have h := Polynomial.eval₂_reverse_mul_pow RatFunc.C
    ((RatFunc.X : RatFunc ℝ)⁻¹) p
  simp only [invOf_eq_inv, inv_inv] at h
  change Polynomial.aeval (RatFunc.X : RatFunc ℝ) p.reverse *
    RatFunc.X⁻¹ ^ p.natDegree = Polynomial.aeval RatFunc.X⁻¹ p at h
  rw [RatFunc.aeval_X_left_eq_algebraMap] at h
  rw [invertSubstitution_algebraMap, ← h]
  simp [RatFunc.X_ne_zero]

namespace NormalizedFraction

variable {F : RatFunc ℝ} (q : NormalizedFraction F)

/-- Polynomial identity obtained from the actual reciprocal rational
function, before its powers of `X` are cancelled. -/
theorem reciprocal_cross (ν : ℝ)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    Polynomial.X ^ q.denominator.natDegree * q.numerator.reverse * q.denominator =
      Polynomial.C ν * Polynomial.X ^ (q.numerator.natDegree + 1) *
        q.numerator * q.denominator.reverse := by
  let j := algebraMap ℝ[X] (RatFunc ℝ)
  have hD : j q.denominator ≠ 0 :=
    RatFunc.algebraMap_ne_zero q.denominator_ne_zero
  have hiD : invertSubstitution (j q.denominator) ≠ 0 :=
    (map_ne_zero invertSubstitution).mpr hD
  have hh : invertSubstitution (j q.numerator) / invertSubstitution (j q.denominator) =
      RatFunc.C ν * RatFunc.X * (j q.numerator / j q.denominator) := by
    rw [← q.fraction] at hrec
    simpa [map_div₀, j] using hrec
  have hc : invertSubstitution (j q.numerator) * j q.denominator =
      RatFunc.C ν * RatFunc.X * j q.numerator *
        invertSubstitution (j q.denominator) := by
    apply (div_eq_div_iff hiD hD).mp
    simpa [mul_div_assoc] using hh
  apply RatFunc.algebraMap_injective ℝ
  change j _ = j _
  have hjX : j Polynomial.X = RatFunc.X := rfl
  have hjC : j (Polynomial.C ν) = RatFunc.C ν := rfl
  simp only [map_mul, map_pow, hjX, hjC]
  have hp := invertSubstitution_polynomial_mul_pow q.numerator
  have hd := invertSubstitution_polynomial_mul_pow q.denominator
  change invertSubstitution (j q.numerator) * RatFunc.X ^ q.numerator.natDegree =
    j q.numerator.reverse at hp
  change invertSubstitution (j q.denominator) * RatFunc.X ^ q.denominator.natDegree =
    j q.denominator.reverse at hd
  rw [← hp, ← hd, pow_succ]
  calc
    _ = (invertSubstitution (j q.numerator) * j q.denominator) *
        (RatFunc.X ^ q.numerator.natDegree * RatFunc.X ^ q.denominator.natDegree) := by ring
    _ = _ := by rw [hc]; ring

/-- Reciprocity and the nonzero value at zero force a simple zero at infinity;
in particular the response is a proper rational function. -/
theorem degree_gap (ν : ℝ) (hν : ν ≠ 0)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    q.denominator.natDegree = q.numerator.natDegree + 1 := by
  have hP := q.numerator_ne_zero
  have hD := q.denominator_ne_zero
  have hPr : q.numerator.reverse ≠ 0 := Polynomial.reverse_eq_zero.not.mpr hP
  have hDr : q.denominator.reverse ≠ 0 := Polynomial.reverse_eq_zero.not.mpr hD
  have hC : Polynomial.C ν ≠ (0 : ℝ[X]) := Polynomial.C_ne_zero.mpr hν
  have hPt : q.numerator.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (.inr (by rw [q.numerator_zero]; exact one_ne_zero))
  have hDt : q.denominator.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (.inr (by rw [q.denominator_zero]; exact one_ne_zero))
  have hCt : (Polynomial.C ν).natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (.inr (by simpa using hν))
  have hh := congrArg Polynomial.natTrailingDegree (q.reciprocal_cross ν hrec)
  simpa [Polynomial.natTrailingDegree_mul, hP, hD, hPr, hDr, hC,
    Polynomial.X_ne_zero, hPt, hDt, hCt, Polynomial.natTrailingDegree_X_pow,
    Polynomial.natTrailingDegree_reverse] using hh

/-- Clearing the powers in reciprocal substitution gives the reduced
numerator/denominator reversal equation. -/
theorem reversal_cross (ν : ℝ) (hν : ν ≠ 0)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    q.numerator.reverse * q.denominator =
      Polynomial.C ν * q.numerator * q.denominator.reverse := by
  have hh := q.reciprocal_cross ν hrec
  rw [q.degree_gap ν hν hrec] at hh
  apply mul_left_cancel₀ (pow_ne_zero (q.numerator.natDegree + 1)
    (Polynomial.X_ne_zero : (Polynomial.X : ℝ[X]) ≠ 0))
  calc
    _ = Polynomial.X ^ (q.numerator.natDegree + 1) *
        q.numerator.reverse * q.denominator := by ring
    _ = _ := hh
    _ = _ := by ring

/-- The normalized reduced denominator reverses by its own leading
coefficient. This includes poles off the unit circle. -/
theorem denominator_reverse (ν : ℝ) (hν : ν ≠ 0)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    q.denominator.reverse = Polynomial.C q.denominator.leadingCoeff * q.denominator := by
  have hh := q.reversal_cross ν hν hrec
  have hC : IsUnit (Polynomial.C ν) :=
    (isUnit_iff_ne_zero.mpr hν).map Polynomial.C
  have hcop : IsCoprime q.denominator (Polynomial.C ν * q.numerator) :=
    (isCoprime_mul_unit_left_right hC _ _).mpr q.coprime.symm
  have hdvd : q.denominator ∣ q.denominator.reverse := by
    apply hcop.dvd_of_dvd_mul_left
    refine ⟨q.numerator.reverse, ?_⟩
    rw [← hh]
    ring
  obtain ⟨r, hr⟩ := hdvd
  have hr0 : r ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hr
    exact q.denominator_ne_zero (Polynomial.reverse_eq_zero.mp hr)
  have hrdeg : r.natDegree = 0 := by
    have hd := q.denominator.reverse_natDegree_le
    rw [hr, Polynomial.natDegree_mul q.denominator_ne_zero hr0] at hd
    omega
  obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp hrdeg
  have ha : a = q.denominator.leadingCoeff := by
    have h := congrArg (fun p : ℝ[X] => p.coeff 0) hr
    simpa [q.denominator_zero] using h.symm
  rw [ha, mul_comm] at hr
  exact hr

/-- Numerator reciprocity is the companion reflection identity needed to
construct the entire bilateral recurrent sequence. -/
theorem numerator_reflect (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    Polynomial.reflect (q.denominator.natDegree - 1) q.numerator =
      Polynomial.C (ν * q.denominator.leadingCoeff) * q.numerator := by
  have hν0 : ν ≠ 0 := by intro h; simp [h] at hν
  have hh := q.reversal_cross ν hν0 hrec
  rw [q.denominator_reverse ν hν0 hrec] at hh
  have hg := q.degree_gap ν hν0 hrec
  have hr : Polynomial.reflect (q.denominator.natDegree - 1) q.numerator =
      q.numerator.reverse := by rw [hg, Nat.add_sub_cancel]; rfl
  rw [hr]
  apply mul_right_cancel₀ q.denominator_ne_zero
  calc
    _ = _ := hh
    _ = _ := by rw [map_mul]; ring

theorem denominator_reciprocal_coeff (ν : ℝ) (hν : ν ≠ 0)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F)
    (i : ℕ) (hi : i ≤ q.denominator.natDegree) :
    q.denominator.coeff (q.denominator.natDegree - i) =
      q.denominator.leadingCoeff * q.denominator.coeff i := by
  have h := congrArg (fun p : ℝ[X] => p.coeff i) (q.denominator_reverse ν hν hrec)
  simpa [Polynomial.coeff_reverse, Polynomial.revAt_le hi] using h

theorem denominator_leadingCoeff_sq (ν : ℝ) (hν : ν ≠ 0)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    q.denominator.leadingCoeff * q.denominator.leadingCoeff = 1 := by
  have h := q.denominator_reciprocal_coeff ν hν hrec
    q.denominator.natDegree le_rfl
  simpa only [Nat.sub_self, q.denominator_zero] using h.symm

theorem denominator_degree_pos (ν : ℝ) (hν : ν ≠ 0)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    0 < q.denominator.natDegree := by
  rw [q.degree_gap ν hν hrec]
  omega

theorem numerator_degree_lt (ν : ℝ) (hν : ν ≠ 0)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    q.numerator.natDegree < q.denominator.natDegree := by
  rw [q.degree_gap ν hν hrec]
  omega

theorem presentation_cross (r : NormalizedFraction F) :
    q.numerator * r.denominator = r.numerator * q.denominator := by
  apply RatFunc.algebraMap_injective ℝ
  simp only [map_mul]
  exact (div_eq_div_iff
    (RatFunc.algebraMap_ne_zero q.denominator_ne_zero)
    (RatFunc.algebraMap_ne_zero r.denominator_ne_zero)).mp
      (q.fraction.trans r.fraction.symm)

/-- The normalized lowest-terms denominator is unique, without any
reciprocity hypothesis. -/
theorem denominator_unique (r : NormalizedFraction F) :
    q.denominator = r.denominator := by
  have hc := q.presentation_cross r
  have hqr : q.denominator ∣ r.denominator := by
    apply q.coprime.symm.dvd_of_dvd_mul_left
    refine ⟨r.numerator, ?_⟩
    rw [hc]
    ring
  have hrq : r.denominator ∣ q.denominator := by
    apply r.coprime.symm.dvd_of_dvd_mul_left
    refine ⟨q.numerator, ?_⟩
    rw [← hc]
    ring
  obtain ⟨k, hk⟩ := hqr
  have hk0 : k ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hk
    exact r.denominator_ne_zero hk
  have hdeg : k.natDegree = 0 := by
    have h := Polynomial.natDegree_le_of_dvd hrq q.denominator_ne_zero
    rw [hk, Polynomial.natDegree_mul q.denominator_ne_zero hk0] at h
    omega
  obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg
  have ha : a = 1 := by
    have h := congrArg (fun p : ℝ[X] => p.coeff 0) hk
    simpa [q.denominator_zero, r.denominator_zero] using h.symm
  rw [ha] at hk
  simpa using hk.symm

theorem numerator_unique (r : NormalizedFraction F) :
    q.numerator = r.numerator := by
  have hc := q.presentation_cross r
  rw [q.denominator_unique r] at hc
  exact mul_right_cancel₀ r.denominator_ne_zero hc

end NormalizedFraction

end HGM.Reversible
