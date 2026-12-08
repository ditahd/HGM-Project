import HGM.Monoid.Systems.RationalNormalization
import HGM.Monoid.Systems.RationalSeam
import HGM.Monoid.Systems.SequencesRecurrence
import HGM.Monoid.Systems.RationalMinimality
import HGM.Core.Reversible.CoupledResponse

/-!
# The bilateral sequence of an arbitrary reciprocal rational response

The rational function supplies a normalized coprime fraction. Its genuine
inverse-variable identity supplies the polynomial reflection identities, and
the numerator isomorphism then supplies an all-integer recurrence.
-/

noncomputable section

open Polynomial

namespace HGM.Reversible.NormalizedFraction

variable {F : RatFunc ℝ} (q : HGM.Reversible.NormalizedFraction F)

private theorem sign_ne_zero {ν : ℝ} (hν : ν * ν = 1) : ν ≠ 0 := by
  intro h
  simp [h] at hν

/-- The leading coefficient of the actual reduced denominator as a unit. -/
def denominatorUnit : ℝˣ :=
  Units.mk0 q.denominator.leadingCoeff
    (Polynomial.leadingCoeff_ne_zero.mpr q.denominator_ne_zero)

@[simp] theorem denominatorUnit_val :
    (q.denominatorUnit : ℝ) = q.denominator.leadingCoeff := rfl

/-- The actual reduced numerator, viewed in its forced degree range. -/
def properNumerator (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    Polynomial.degreeLT ℝ q.denominator.natDegree :=
  ⟨q.numerator, Polynomial.mem_degreeLT.mpr
    ((Polynomial.natDegree_lt_iff_degree_lt q.numerator_ne_zero).mp
      (q.numerator_degree_lt ν (sign_ne_zero hν) hrec))⟩

@[simp] theorem properNumerator_val (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    (q.properNumerator ν hν hrec : ℝ[X]) = q.numerator := rfl

/-- The response determines a real bilateral recurrence, including every
index crossing zero. -/
def recurrence (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    HGM.Sequence.space q.denominator.natDegree q.denominator.coeff :=
  rationalSequence q.denominator q.denominator.natDegree
    (q.denominator_degree_pos ν (sign_ne_zero hν) hrec)
    q.denominator_zero q.denominatorUnit rfl (q.properNumerator ν hν hrec)

@[simp] theorem recurrence_zero (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    q.recurrence ν hν hrec 0 = 1 := by
  rw [recurrence, rationalSequence_zero]
  exact q.numerator_zero

theorem recurrence_reflect (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) (n : ℤ) :
    q.recurrence ν hν hrec (-1 - n) = -ν * q.recurrence ν hν hrec n := by
  apply rationalSequence_reflect
  · intro i hi
    exact q.denominator_reciprocal_coeff ν (sign_ne_zero hν) hrec i hi
  · exact q.numerator_reflect ν hν hrec

theorem recurrence_positivePart (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    HGM.Sequence.positivePart q.denominator.natDegree q.denominator.coeff
      (q.recurrence ν hν hrec) =
        (q.numerator : PowerSeries ℝ) * (q.denominator : PowerSeries ℝ)⁻¹ := by
  exact rationalSequence_positivePart q.denominator q.denominator.natDegree le_rfl
    (q.denominator_degree_pos ν (sign_ne_zero hν) hrec)
    q.denominator_zero q.denominatorUnit rfl (q.properNumerator ν hν hrec)

/-- The resulting recurrence is a reversible recurrence sequence in the intrinsic
finite-dimensional shift-span definition. -/
def toSequence (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    HGM.Reversible.Sequence ν := by
  letI : FiniteDimensional ℝ
      (HGM.Sequence.space q.denominator.natDegree q.denominator.coeff) :=
    recurrenceSpace_finiteDimensional q.denominator q.denominator.natDegree
      (q.denominator_degree_pos ν (sign_ne_zero hν) hrec)
      q.denominator_zero q.denominatorUnit rfl
  exact HGM.Reversible.Sequence.of_recurrence (q.recurrence ν hν hrec) hν
    (q.recurrence_zero ν hν hrec) (q.recurrence_reflect ν hν hrec)

@[simp] theorem toSequence_coeff (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    (q.toSequence ν hν hrec).coeff = (q.recurrence ν hν hrec : ℤ → ℝ) := rfl

theorem toSequence_coeff_nonnegative (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) (n : ℕ) :
    (q.toSequence ν hν hrec).coeff n = PowerSeries.coeff n
      ((q.numerator : PowerSeries ℝ) * (q.denominator : PowerSeries ℝ)⁻¹) := by
  have h := congrArg (PowerSeries.coeff n) (q.recurrence_positivePart ν hν hrec)
  simpa only [HGM.Sequence.positivePart_coeff, toSequence_coeff] using h

/-- The constructed sequence is exactly the paper's explicit extension of
the Taylor coefficients, including all negative indices. -/
theorem toSequence_signedExtension (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    rationalSignedExtension ν (fun n => PowerSeries.coeff n
      ((q.numerator : PowerSeries ℝ) * (q.denominator : PowerSeries ℝ)⁻¹)) =
        (q.toSequence ν hν hrec).coeff := by
  rw [toSequence_coeff]
  apply rationalSequence_signedExtension q.denominator q.denominator.natDegree le_rfl
    (q.denominator_degree_pos ν (sign_ne_zero hν) hrec)
    q.denominator_zero q.denominatorUnit rfl (q.properNumerator ν hν hrec) ν
  · intro i hi
    exact q.denominator_reciprocal_coeff ν (sign_ne_zero hν) hrec i hi
  · exact q.numerator_reflect ν hν hrec

/-- The actual scalar resolvent series of the literal sequence model is the
given reduced rational response. -/
theorem toSequence_response (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    (q.toSequence ν hν hrec).system.response =
      (q.numerator : PowerSeries ℝ) * (q.denominator : PowerSeries ℝ)⁻¹ := by
  rw [← q.recurrence_positivePart ν hν hrec]
  ext n
  rw [HGM.RankOneSystem.coeff_response, HGM.Sequence.positivePart_coeff]
  have hh := congrFun (q.toSequence ν hν hrec).system_response (n : ℤ)
  change (q.toSequence ν hν hrec).system.c
    (((q.toSequence ν hν hrec).system.X ^ (n : ℤ))
      (q.toSequence ν hν hrec).system.e) = q.recurrence ν hν hrec n at hh
  simpa only [zpow_natCast] using hh

theorem toSequence_response_identity (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    (q.denominator : PowerSeries ℝ) * (q.toSequence ν hν hrec).system.response =
      (q.numerator : PowerSeries ℝ) := by
  rw [q.toSequence_response ν hν hrec]
  have hD : PowerSeries.constantCoeff (q.denominator : PowerSeries ℝ) ≠ 0 := by
    simpa only [Polynomial.constantCoeff_coe, q.denominator_zero] using
      (one_ne_zero : (1 : ℝ) ≠ 0)
  calc
    _ = (q.numerator : PowerSeries ℝ) *
        ((q.denominator : PowerSeries ℝ) * (q.denominator : PowerSeries ℝ)⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel _ hD, mul_one]

/-- Coprimality forces the rational sequence to span the full recurrence
space; cyclicity is a theorem here. -/
theorem recurrence_shiftSpan (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    shiftSpan (q.recurrence ν hν hrec : ℤ → ℝ) =
      HGM.Sequence.space q.denominator.natDegree q.denominator.coeff := by
  apply shiftSpan_eq_recurrence_of_coprime q.denominator
    (q.denominator_degree_pos ν (sign_ne_zero hν) hrec)
    q.denominator_zero (q.recurrence ν hν hrec)
  rw [recurrence, rationalSequence_numerator]
  exact q.coprime.symm

theorem toSequence_shiftSpan (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    shiftSpan (q.toSequence ν hν hrec).coeff =
      HGM.Sequence.space q.denominator.natDegree q.denominator.coeff := by
  rw [toSequence_coeff]
  exact q.recurrence_shiftSpan ν hν hrec

/-- The dimension of the literal reduced model is the degree of the actual
reduced denominator of the rational response. -/
theorem toSequence_finrank (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    Module.finrank ℝ (shiftSpan (q.toSequence ν hν hrec).coeff) =
      q.denominator.natDegree :=
  sequence_system_finrank_of_recurrence (q.toSequence ν hν hrec) q.denominator
    (q.denominator_degree_pos ν (sign_ne_zero hν) hrec)
    q.denominator_zero (q.toSequence_shiftSpan ν hν hrec)

theorem toSequence_charpoly (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F) :
    (q.toSequence ν hν hrec).system.X.toLinearMap.charpoly =
      q.denominator.reverse :=
  sequence_system_charpoly_of_recurrence (q.toSequence ν hν hrec) q.denominator
    (q.denominator_degree_pos ν (sign_ne_zero hν) hrec)
    q.denominator_zero (q.toSequence_shiftSpan ν hν hrec)

/-- In every basis, the literal model has `det(I-tX)=Δ` exactly. -/
theorem toSequence_det (ν : ℝ) (hν : ν * ν = 1)
    (hrec : invertSubstitution F = RatFunc.C ν * RatFunc.X * F)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (shiftSpan (q.toSequence ν hν hrec).coeff)) :
    (1 - (Polynomial.X : ℝ[X]) •
      (LinearMap.toMatrix b b (q.toSequence ν hν hrec).system.X.toLinearMap).map
        Polynomial.C).det = q.denominator :=
  sequence_system_det_of_recurrence (q.toSequence ν hν hrec) q.denominator
    (q.denominator_degree_pos ν (sign_ne_zero hν) hrec)
    q.denominator_zero (q.toSequence_shiftSpan ν hν hrec) b

end HGM.Reversible.NormalizedFraction
