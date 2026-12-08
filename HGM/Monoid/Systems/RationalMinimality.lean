import HGM.Core.Reversible.SequenceSeries
import HGM.Core.Reversible.TransferMinimality
import HGM.Monoid.Systems.SequencesRecurrence
import HGM.Core.LinearAlgebra.CyclicModule
import Mathlib.RingTheory.AdjoinRoot

/-! Minimality for an arbitrary real rational recurrence.  No spectral or
reciprocity condition is imposed on the denominator in this file. -/

noncomputable section

open Polynomial Finset

namespace HGM.Reversible

private lemma denominator_ne_zero (D : ℝ[X]) (h0 : D.coeff 0 = 1) : D ≠ 0 := by
  intro h
  simp [h] at h0

/-- Initial coordinates for any normalized polynomial denominator. -/
def recurrenceInitialEquiv (D : ℝ[X]) (hd : 0 < D.natDegree)
    (h0 : D.coeff 0 = 1) :
    Sequence.space D.natDegree D.coeff ≃ₗ[ℝ] (Fin D.natDegree → ℝ) :=
  Sequence.initialEquiv D.natDegree D.coeff hd h0
    (Units.mk0 D.leadingCoeff (leadingCoeff_ne_zero.mpr (denominator_ne_zero D h0)))
    (by simp)

/-- The recurrence space has the exact denominator degree as its dimension. -/
theorem recurrence_finrank (D : ℝ[X]) (hd : 0 < D.natDegree)
    (h0 : D.coeff 0 = 1) :
    Module.finrank ℝ (Sequence.space D.natDegree D.coeff) = D.natDegree := by
  rw [(recurrenceInitialEquiv D hd h0).finrank_eq, Module.finrank_fin_fun]

def recurrenceFiniteDimensional (D : ℝ[X]) (hd : 0 < D.natDegree)
    (h0 : D.coeff 0 = 1) : FiniteDimensional ℝ (Sequence.space D.natDegree D.coeff) :=
  FiniteDimensional.of_injective (recurrenceInitialEquiv D hd h0).toLinearMap
    (recurrenceInitialEquiv D hd h0).injective

/-- The generating numerator, regarded as an element of the denominator quotient. -/
def numeratorClass (D : ℝ[X]) :
    Sequence.space D.natDegree D.coeff →ₗ[ℝ] AdjoinRoot D where
  toFun a := AdjoinRoot.mk D (Sequence.numerator D.natDegree D.coeff a)
  map_add' a b := by simp
  map_smul' r a := by simp [← AdjoinRoot.smul_mk]

@[simp] theorem numeratorClass_apply (D : ℝ[X])
    (a : Sequence.space D.natDegree D.coeff) :
    numeratorClass D a = AdjoinRoot.mk D
      ((Sequence.numerator D.natDegree D.coeff a : Polynomial.degreeLT ℝ D.natDegree) :
        ℝ[X]) := rfl

/-- No information is lost by taking the numerator modulo its fixed denominator. -/
theorem numeratorClass_injective (D : ℝ[X]) (hd : 0 < D.natDegree)
    (h0 : D.coeff 0 = 1) : Function.Injective (numeratorClass D) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro a ha
  have hdiv : D ∣ ((Sequence.numerator D.natDegree D.coeff a :
      Polynomial.degreeLT ℝ D.natDegree) : ℝ[X]) := AdjoinRoot.mk_eq_zero.mp ha
  have hn : ((Sequence.numerator D.natDegree D.coeff a :
      Polynomial.degreeLT ℝ D.natDegree) : ℝ[X]) = 0 := by
    by_contra hne
    have hsmall := (Polynomial.natDegree_lt_iff_degree_lt hne).mpr
      (Polynomial.mem_degreeLT.mp (Sequence.numerator D.natDegree D.coeff a).property)
    exact (not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdiv hne)) hsmall
  apply (Sequence.numeratorEquiv D.natDegree D.coeff hd h0
    (Units.mk0 D.leadingCoeff (leadingCoeff_ne_zero.mpr (denominator_ne_zero D h0)))
    (by simp)).injective
  simp only [Sequence.numeratorEquiv_apply, map_zero]
  exact Subtype.ext hn

/-- The inverse bilateral shift acts on numerator classes by multiplication by t. -/
theorem numeratorClass_inverse_shift (D : ℝ[X])
    (a : Sequence.space D.natDegree D.coeff) :
    numeratorClass D ((Sequence.shift D.natDegree D.coeff).symm a) =
      AdjoinRoot.root D * numeratorClass D a := by
  have hh := congrArg (AdjoinRoot.mk D)
    (Sequence.numerator_shift D D.natDegree le_rfl
      ((Sequence.shift D.natDegree D.coeff).symm a))
  simpa only [LinearEquiv.apply_symm_apply, map_mul, AdjoinRoot.mk_X,
    map_sub, AdjoinRoot.mk_self, mul_zero, sub_zero, numeratorClass_apply] using hh.symm

theorem numeratorClass_inverse_shift_pow (D : ℝ[X])
    (a : Sequence.space D.natDegree D.coeff) (n : ℕ) :
    numeratorClass D (((Sequence.shift D.natDegree D.coeff).symm.toLinearMap ^ n) a) =
      AdjoinRoot.root D ^ n * numeratorClass D a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change numeratorClass D ((Sequence.shift D.natDegree D.coeff).symm _) = _
    rw [numeratorClass_inverse_shift, ih,
      pow_succ', mul_assoc]

/-- Polynomial calculus for the inverse shift is ordinary multiplication modulo Δ. -/
theorem numeratorClass_inverse_shift_aeval (D Q : ℝ[X])
    (a : Sequence.space D.natDegree D.coeff) :
    numeratorClass D
        (aeval (Sequence.shift D.natDegree D.coeff).symm.toLinearMap Q a) =
      AdjoinRoot.mk D Q * numeratorClass D a := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_mul]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial]
    rw [← smul_eq_C_mul, map_smul, aeval_X_pow]
    simp only [LinearMap.smul_apply, map_smul, numeratorClass_inverse_shift_pow,
      ← AdjoinRoot.smul_mk, map_pow, AdjoinRoot.mk_X, smul_mul_assoc]

/-- Coprimality, rather than a cyclicity hypothesis, makes the rational response
generate the whole recurrence space under the inverse shift. -/
theorem inverse_shift_cyclic_of_coprime_numerator (D : ℝ[X])
    (hd : 0 < D.natDegree) (h0 : D.coeff 0 = 1)
    (a : Sequence.space D.natDegree D.coeff)
    (hcop : IsCoprime D ((Sequence.numerator D.natDegree D.coeff a :
      Polynomial.degreeLT ℝ D.natDegree) : ℝ[X])) :
    Companion.Cyclic (Sequence.shift D.natDegree D.coeff).symm.toLinearMap a := by
  obtain ⟨u, v, huv⟩ := hcop
  have hunit : AdjoinRoot.mk D v * numeratorClass D a = 1 := by
    have hh := congrArg (AdjoinRoot.mk D) huv
    simpa only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add,
      map_one, numeratorClass_apply] using hh
  apply top_unique
  intro b _
  let Q : ℝ[X] :=
    ((Sequence.numerator D.natDegree D.coeff b : Polynomial.degreeLT ℝ D.natDegree) :
      ℝ[X]) * v
  have heq : aeval (Sequence.shift D.natDegree D.coeff).symm.toLinearMap Q a = b := by
    apply numeratorClass_injective D hd h0
    rw [numeratorClass_inverse_shift_aeval]
    dsimp only [Q]
    rw [map_mul, mul_assoc, hunit, mul_one]
    rfl
  rw [← heq]
  exact Companion.aeval_mem_of_invariant (Companion.cyclicSpan_invariant _ _)
    (Companion.self_mem_cyclicSpan _ _) Q

/-- The same response is cyclic for the forward shift; finite dimensionality
turns forward invariance into invariance under the inverse shift. -/
theorem shift_cyclic_of_coprime_numerator (D : ℝ[X])
    (hd : 0 < D.natDegree) (h0 : D.coeff 0 = 1)
    (a : Sequence.space D.natDegree D.coeff)
    (hcop : IsCoprime D ((Sequence.numerator D.natDegree D.coeff a :
      Polynomial.degreeLT ℝ D.natDegree) : ℝ[X])) :
    Companion.Cyclic (Sequence.shift D.natDegree D.coeff).toLinearMap a := by
  letI := recurrenceFiniteDimensional D hd h0
  apply Companion.eq_top_of_cyclic
    (inverse_shift_cyclic_of_coprime_numerator D hd h0 a hcop)
  · intro b hb
    apply TransferMinimality.mem_of_image_mem
      (Sequence.shift D.natDegree D.coeff).toLinearMap
      (Sequence.shift D.natDegree D.coeff).injective _
      (Companion.cyclicSpan_invariant _ _)
    simpa only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hb
  · exact Companion.self_mem_cyclicSpan _ _

/-- A polynomial generating-function identity identifies the canonical numerator. -/
theorem numerator_eq_of_series_identity (D P : ℝ[X])
    (a : Sequence.space D.natDegree D.coeff)
    (hgen : (D : PowerSeries ℝ) * Sequence.positivePart D.natDegree D.coeff a = P) :
    ((Sequence.numerator D.natDegree D.coeff a :
      Polynomial.degreeLT ℝ D.natDegree) : ℝ[X]) = P := by
  apply Polynomial.coe_injective (R := ℝ)
  exact (Sequence.polynomial_mul_positivePart D D.natDegree le_rfl a).symm.trans hgen

/-- Every other polynomial denominator of this response is divisible by Δ. -/
theorem denominator_dvd_of_series_identity (D P E Q : ℝ[X])
    (a : Sequence.space D.natDegree D.coeff) (hcop : IsCoprime D P)
    (hgen : (D : PowerSeries ℝ) * Sequence.positivePart D.natDegree D.coeff a = P)
    (hother : (E : PowerSeries ℝ) * Sequence.positivePart D.natDegree D.coeff a = Q) :
    D ∣ E := by
  have heq : D * Q = E * P := by
    apply Polynomial.coe_injective (R := ℝ)
    simp only [Polynomial.coe_mul]
    rw [← hgen, ← hother]
    ring
  apply hcop.dvd_of_dvd_mul_left
  rw [mul_comm P E, ← heq]
  exact dvd_mul_right D Q

theorem denominator_degree_le_of_series_identity (D P E Q : ℝ[X])
    (a : Sequence.space D.natDegree D.coeff) (hcop : IsCoprime D P)
    (hgen : (D : PowerSeries ℝ) * Sequence.positivePart D.natDegree D.coeff a = P)
    (hother : (E : PowerSeries ℝ) * Sequence.positivePart D.natDegree D.coeff a = Q)
    (hE : E ≠ 0) : D.natDegree ≤ E.natDegree :=
  natDegree_le_of_dvd (denominator_dvd_of_series_identity D P E Q a hcop hgen hother) hE

theorem shift_cyclic_of_rational_identity (D P : ℝ[X])
    (hd : 0 < D.natDegree) (h0 : D.coeff 0 = 1)
    (a : Sequence.space D.natDegree D.coeff) (hcop : IsCoprime D P)
    (hgen : (D : PowerSeries ℝ) * Sequence.positivePart D.natDegree D.coeff a = P) :
    Companion.Cyclic (Sequence.shift D.natDegree D.coeff).toLinearMap a := by
  apply shift_cyclic_of_coprime_numerator D hd h0 a
  rwa [numerator_eq_of_series_identity D P a hgen]

theorem recurrence_shift_pow_apply (D : ℝ[X]) (k : ℕ)
    (a : Sequence.space D.natDegree D.coeff) (n : ℤ) :
    ((Sequence.shift D.natDegree D.coeff).toLinearMap ^ k) a n = a (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((Sequence.shift D.natDegree D.coeff).toLinearMap ^ k) a (n + 1) = _
    rw [ih]
    exact congrArg a (by simp only [Nat.cast_add, Nat.cast_one]; omega)

theorem recurrence_inverse_shift_pow_apply (D : ℝ[X]) (k : ℕ)
    (a : Sequence.space D.natDegree D.coeff) (n : ℤ) :
    ((Sequence.shift D.natDegree D.coeff).symm.toLinearMap ^ k) a n = a (n - k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((Sequence.shift D.natDegree D.coeff).symm.toLinearMap ^ k) a (n - 1) = _
    rw [ih]
    exact congrArg a (by simp only [Nat.cast_add, Nat.cast_one]; omega)

/-- Reversing the polynomial exchanges forward and inverse shift annihilators. -/
theorem inverse_shift_aeval_reverse (D H : ℝ[X])
    (a : Sequence.space D.natDegree D.coeff) :
    aeval (Sequence.shift D.natDegree D.coeff).symm.toLinearMap H.reverse a =
      ((Sequence.shift D.natDegree D.coeff).symm.toLinearMap ^ H.natDegree)
        (aeval (Sequence.shift D.natDegree D.coeff).toLinearMap H a) := by
  ext n
  rw [recurrence_inverse_shift_pow_apply,
    aeval_eq_sum_range' (Nat.lt_succ_of_le H.reverse_natDegree_le), aeval_eq_sum_range]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    recurrence_shift_pow_apply, recurrence_inverse_shift_pow_apply]
  rw [← sum_range_reflect
    (fun i => H.coeff i * a (n - H.natDegree + i)) (H.natDegree + 1)]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ H.natDegree := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [coeff_reverse, revAt_le hi']
  simp only [Nat.add_sub_cancel]
  apply congrArg (fun x => H.coeff (H.natDegree - i) * x)
  apply congrArg a
  rw [Nat.cast_sub hi']
  omega

/-- Every forward annihilator contains the reversed reduced denominator. -/
theorem denominator_dvd_reverse_of_annihilator (D P H : ℝ[X])
    (a : Sequence.space D.natDegree D.coeff) (hcop : IsCoprime D P)
    (hgen : (D : PowerSeries ℝ) * Sequence.positivePart D.natDegree D.coeff a = P)
    (hann : aeval (Sequence.shift D.natDegree D.coeff).toLinearMap H a = 0) :
    D ∣ H.reverse := by
  have hi : aeval (Sequence.shift D.natDegree D.coeff).symm.toLinearMap H.reverse a = 0 := by
    rw [inverse_shift_aeval_reverse, hann, map_zero]
  have hm := congrArg (numeratorClass D) hi
  rw [numeratorClass_inverse_shift_aeval, map_zero, numeratorClass_apply,
    numerator_eq_of_series_identity D P a hgen] at hm
  have hdiv : D ∣ P * H.reverse := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_mul, mul_comm]
    exact hm
  exact hcop.dvd_of_dvd_mul_left hdiv

/-- A nonzero annihilator cannot have degree below the reduced denominator. -/
theorem denominator_degree_le_annihilator_degree (D P H : ℝ[X])
    (a : Sequence.space D.natDegree D.coeff) (hcop : IsCoprime D P)
    (hgen : (D : PowerSeries ℝ) * Sequence.positivePart D.natDegree D.coeff a = P)
    (hH : H ≠ 0)
    (hann : aeval (Sequence.shift D.natDegree D.coeff).toLinearMap H a = 0) :
    D.natDegree ≤ H.natDegree := by
  exact (natDegree_le_of_dvd
    (denominator_dvd_reverse_of_annihilator D P H a hcop hgen hann)
    (Polynomial.reverse_eq_zero.not.mpr hH)).trans H.reverse_natDegree_le

/-- The recurrence itself annihilates the actual bilateral shift. -/
theorem recurrence_shift_aeval_reverse (D : ℝ[X]) (h0 : D.coeff 0 = 1) :
    aeval (Sequence.shift D.natDegree D.coeff).toLinearMap D.reverse = 0 := by
  ext a n
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le D.reverse_natDegree_le)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    recurrence_shift_pow_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero,
    Pi.zero_apply]
  have hc (i : ℕ) (hi : i ∈ range (D.natDegree + 1)) :
      D.reverse.coeff i = D.coeff (D.natDegree - i) := by
    rw [coeff_reverse, revAt_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [sum_congr rfl (fun i hi => by rw [hc i hi])]
  rw [sum_range_succ, Nat.sub_self, h0, one_mul]
  rw [(Sequence.mem_space_iff_forward h0 a).mp a.property n]
  simp only [neg_mul, sum_neg_distrib, add_neg_cancel]

/-- The shift characteristic polynomial is exactly the reversed normalized
denominator, including arbitrary real roots and multiplicities. -/
theorem recurrence_shift_charpoly (D : ℝ[X])
    [FiniteDimensional ℝ (Sequence.space D.natDegree D.coeff)]
    (hd : 0 < D.natDegree) (h0 : D.coeff 0 = 1) :
    (Sequence.shift D.natDegree D.coeff).toLinearMap.charpoly = D.reverse := by
  have h0ne : D.coeff 0 ≠ 0 := by rw [h0]; exact one_ne_zero
  have hmonic : D.reverse.Monic := by
    rw [Monic, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero h0ne, h0]
  have hdeg : D.reverse.natDegree = D.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr h0ne), Nat.sub_zero]
  apply Companion.charpoly_eq_of_observations hd (recurrence_finrank D hd h0)
    (Sequence.shift D.natDegree D.coeff).toLinearMap Sequence.c ?_
    D.reverse hmonic hdeg (recurrence_shift_aeval_reverse D h0)
  intro v
  refine ⟨(recurrenceInitialEquiv D hd h0).symm v, ?_⟩
  funext i
  change ((Sequence.shift D.natDegree D.coeff).toLinearMap ^ (i : ℕ))
    ((recurrenceInitialEquiv D hd h0).symm v) 0 = v i
  rw [recurrence_shift_pow_apply, zero_add]
  have hh := congrFun ((recurrenceInitialEquiv D hd h0).apply_symm_apply v) i
  simpa only [recurrenceInitialEquiv, Sequence.initialEquiv_apply] using hh

/-- The annihilator ideal of a reduced rational response is exactly the
principal ideal of the reversed denominator. -/
theorem recurrence_annihilator_iff (D P H : ℝ[X])
    (hd : 0 < D.natDegree) (h0 : D.coeff 0 = 1)
    (a : HGM.Sequence.space D.natDegree D.coeff) (hcop : IsCoprime D P)
    (hgen : (D : PowerSeries ℝ) * HGM.Sequence.positivePart D.natDegree D.coeff a = P) :
    aeval (HGM.Sequence.shift D.natDegree D.coeff).toLinearMap H a = 0 ↔
      D.reverse ∣ H := by
  letI := recurrenceFiniteDimensional D hd h0
  have hc := recurrence_shift_charpoly D hd h0
  have hm : D.reverse.Monic := hc ▸ LinearMap.charpoly_monic _
  have hdeg : D.reverse.natDegree =
      Module.finrank ℝ (HGM.Sequence.space D.natDegree D.coeff) :=
    hc ▸ LinearMap.charpoly_natDegree _
  exact CyclicModule.evalVector_eq_zero_iff_dvd _ a D.reverse H
    (recurrence_shift_aeval_reverse D h0) hm hdeg
    (shift_cyclic_of_rational_identity D P hd h0 a hcop hgen)

theorem normalized_reverse_reverse (D : ℝ[X]) (h0 : D.coeff 0 = 1) :
    D.reverse.reverse = D := by
  have h0ne : D.coeff 0 ≠ 0 := by rw [h0]; exact one_ne_zero
  have hdeg : D.reverse.natDegree = D.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr h0ne), Nat.sub_zero]
  change D.reverse.reflect D.reverse.natDegree = D
  rw [hdeg]
  exact Polynomial.reflect_reflect

/-- The determinant denominator is exactly Δ, without cancellation or scaling. -/
theorem recurrence_shift_det (D : ℝ[X])
    [FiniteDimensional ℝ (Sequence.space D.natDegree D.coeff)]
    (hd : 0 < D.natDegree) (h0 : D.coeff 0 = 1) {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Sequence.space D.natDegree D.coeff)) :
    (1 - (Polynomial.X : ℝ[X]) •
      (LinearMap.toMatrix b b (Sequence.shift D.natDegree D.coeff).toLinearMap).map
        Polynomial.C).det = D := by
  rw [← Matrix.charpolyRev, ← Matrix.reverse_charpoly, LinearMap.charpoly_toMatrix,
    recurrence_shift_charpoly D hd h0, normalized_reverse_reverse D h0]

/-- A reduced rational numerator generates every solution of its recurrence. -/
theorem shiftSpan_eq_recurrence_of_coprime (D : ℝ[X])
    (hd : 0 < D.natDegree) (h0 : D.coeff 0 = 1)
    (a : HGM.Sequence.space D.natDegree D.coeff)
    (hcop : IsCoprime D ((HGM.Sequence.numerator D.natDegree D.coeff a :
      Polynomial.degreeLT ℝ D.natDegree) : ℝ[X])) :
    shiftSpan (a : ℤ → ℝ) = HGM.Sequence.space D.natDegree D.coeff := by
  let P : Submodule ℝ (HGM.Sequence.space D.natDegree D.coeff) :=
    (shiftSpan (a : ℤ → ℝ)).comap (HGM.Sequence.space D.natDegree D.coeff).subtype
  have hP : P = ⊤ := by
    apply Companion.eq_top_of_cyclic (shift_cyclic_of_coprime_numerator D hd h0 a hcop)
    · intro b hb
      exact shifted_mem_of_mem_shiftSpan (a : ℤ → ℝ) 1 hb
    · exact self_mem_shiftSpan (a : ℤ → ℝ)
  apply le_antisymm (shiftSpan_le_recurrence a)
  intro b hb
  have hmem : (⟨b, hb⟩ : HGM.Sequence.space D.natDegree D.coeff) ∈ P := by
    rw [hP]
    exact Submodule.mem_top
  exact hmem

theorem shiftSpan_eq_recurrence_of_rational_identity (D P : ℝ[X])
    (hd : 0 < D.natDegree) (h0 : D.coeff 0 = 1)
    (a : HGM.Sequence.space D.natDegree D.coeff) (hcop : IsCoprime D P)
    (hgen : (D : PowerSeries ℝ) * HGM.Sequence.positivePart D.natDegree D.coeff a = P) :
    shiftSpan (a : ℤ → ℝ) = HGM.Sequence.space D.natDegree D.coeff := by
  apply shiftSpan_eq_recurrence_of_coprime D hd h0 a
  rwa [numerator_eq_of_series_identity D P a hgen]

theorem shiftSpan_finrank_of_rational_identity (D P : ℝ[X])
    (hd : 0 < D.natDegree) (h0 : D.coeff 0 = 1)
    (a : HGM.Sequence.space D.natDegree D.coeff) (hcop : IsCoprime D P)
    (hgen : (D : PowerSeries ℝ) * HGM.Sequence.positivePart D.natDegree D.coeff a = P) :
    Module.finrank ℝ (shiftSpan (a : ℤ → ℝ)) = D.natDegree := by
  rw [shiftSpan_eq_recurrence_of_rational_identity D P hd h0 a hcop hgen,
    recurrence_finrank D hd h0]

/-- The dimension statement transferred to the literal sequence-model states. -/
theorem sequence_system_finrank_of_recurrence {ν : ℝ} (s : Sequence ν)
    (D : ℝ[X]) (hd : 0 < D.natDegree) (h0 : D.coeff 0 = 1)
    (hspace : shiftSpan s.coeff = HGM.Sequence.space D.natDegree D.coeff) :
    Module.finrank ℝ (shiftSpan s.coeff) = D.natDegree := by
  rw [(LinearEquiv.ofEq _ _ hspace).finrank_eq, recurrence_finrank D hd h0]

/-- The actual sequence-model shift has the reduced denominator characteristic
polynomial, rather than merely an abstract isomorphic operator. -/
theorem sequence_system_charpoly_of_recurrence {ν : ℝ} (s : Sequence ν)
    (D : ℝ[X]) (hd : 0 < D.natDegree) (h0 : D.coeff 0 = 1)
    (hspace : shiftSpan s.coeff = HGM.Sequence.space D.natDegree D.coeff) :
    s.system.X.toLinearMap.charpoly = D.reverse := by
  letI := recurrenceFiniteDimensional D hd h0
  let E : shiftSpan s.coeff ≃ₗ[ℝ] HGM.Sequence.space D.natDegree D.coeff :=
    LinearEquiv.ofEq _ _ hspace
  have hconj : E.conj s.system.X.toLinearMap =
      (HGM.Sequence.shift D.natDegree D.coeff).toLinearMap := by
    ext a n
    rfl
  rw [← E.charpoly_conj s.system.X.toLinearMap, hconj,
    recurrence_shift_charpoly D hd h0]

theorem sequence_system_det_of_recurrence {ν : ℝ} (s : Sequence ν)
    (D : ℝ[X]) (hd : 0 < D.natDegree) (h0 : D.coeff 0 = 1)
    (hspace : shiftSpan s.coeff = HGM.Sequence.space D.natDegree D.coeff)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (shiftSpan s.coeff)) :
    (1 - (Polynomial.X : ℝ[X]) •
      (LinearMap.toMatrix b b s.system.X.toLinearMap).map Polynomial.C).det = D := by
  rw [← Matrix.charpolyRev, ← Matrix.reverse_charpoly, LinearMap.charpoly_toMatrix,
    sequence_system_charpoly_of_recurrence s D hd h0 hspace,
    normalized_reverse_reverse D h0]

end HGM.Reversible
