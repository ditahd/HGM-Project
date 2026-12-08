import HGM.Core.Reversible.SequenceSeries
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Bilateral sequences from reciprocal polynomial fractions

The numerator isomorphism constructs an actual bilateral recurrence before any
reflection identity is imposed.  Consequently the resulting recurrence holds at
every integer, including the indices crossing the positive/negative seam.
-/

noncomputable section

namespace HGM.Reversible

variable {R : Type*} [CommRing R]

/-- The coefficient version of the numerator reflection identity. -/
theorem numerator_reflect_iff (d : ℕ) (hpos : 0 < d)
    (P : Polynomial.degreeLT R d) (r : R) :
    Polynomial.reflect (d - 1) (P : Polynomial R) = Polynomial.C r * P ↔
      ∀ i < d, (P : Polynomial R).coeff (d - 1 - i) = r * (P : Polynomial R).coeff i := by
  have hz : ∀ i, d ≤ i → (P : Polynomial R).coeff i = 0 :=
    (Polynomial.degree_lt_iff_coeff_zero _ _).mp (Polynomial.mem_degreeLT.mp P.property)
  constructor
  · intro h i hi
    have hh := congrArg (fun Q : Polynomial R => Q.coeff i) h
    dsimp only at hh
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (show i ≤ d - 1 by omega),
      Polynomial.coeff_C_mul] at hh
    exact hh
  · intro h
    ext i
    rw [Polynomial.coeff_reflect, Polynomial.coeff_C_mul]
    by_cases hi : i < d
    · rw [Polynomial.revAt_le (by omega)]
      exact h i hi
    · rw [Polynomial.revAt_eq_self_of_lt (by omega), hz i (by omega), mul_zero]

/-- The bilateral recurrence whose fixed-denominator numerator is `P`. -/
def rationalSequence (D : Polynomial R) (d : ℕ) (hpos : 0 < d)
    (hD0 : D.coeff 0 = 1) (u : Rˣ) (hd : D.coeff d = u)
    (P : Polynomial.degreeLT R d) : Sequence.space d D.coeff :=
  (Sequence.numeratorEquiv d D.coeff hpos hD0 u hd).symm P

@[simp] theorem rationalSequence_numerator (D : Polynomial R) (d : ℕ) (hpos : 0 < d)
    (hD0 : D.coeff 0 = 1) (u : Rˣ) (hd : D.coeff d = u)
    (P : Polynomial.degreeLT R d) :
    Sequence.numerator d D.coeff (rationalSequence D d hpos hD0 u hd P) = P := by
  rw [← Sequence.numeratorEquiv_apply d D.coeff hpos hD0 u hd]
  exact (Sequence.numeratorEquiv d D.coeff hpos hD0 u hd).apply_symm_apply P

/-- The recurrence includes every seam index; it is not merely eventual. -/
theorem rationalSequence_recurrence (D : Polynomial R) (d : ℕ) (hpos : 0 < d)
    (hD0 : D.coeff 0 = 1) (u : Rˣ) (hd : D.coeff d = u)
    (P : Polynomial.degreeLT R d) (n : ℤ) :
    ∑ i ∈ Finset.range (d + 1), D.coeff i *
      rationalSequence D d hpos hD0 u hd P (n - i) = 0 :=
  (rationalSequence D d hpos hD0 u hd P).property n

@[simp] theorem rationalSequence_zero (D : Polynomial R) (d : ℕ) (hpos : 0 < d)
    (hD0 : D.coeff 0 = 1) (u : Rˣ) (hd : D.coeff d = u)
    (P : Polynomial.degreeLT R d) :
    rationalSequence D d hpos hD0 u hd P 0 = (P : Polynomial R).coeff 0 := by
  have hh := Sequence.numerator_eval_zero d D.coeff hpos hD0
    (rationalSequence D d hpos hD0 u hd P)
  rw [rationalSequence_numerator, ← Polynomial.coeff_zero_eq_eval_zero] at hh
  exact hh.symm

/-- Denominator reciprocity and constant coefficient one force a square-one sign. -/
theorem denominator_sign_sq (D : Polynomial R) (d : ℕ)
    (hD0 : D.coeff 0 = 1) (u : Rˣ) (hd : D.coeff d = u)
    (hrec : ∀ i ≤ d, D.coeff (d - i) = (u : R) * D.coeff i) :
    (u : R) * (u : R) = 1 := by
  simpa only [Nat.sub_self, hD0, hd] using (hrec d le_rfl).symm

/-- A reciprocal numerator gives signed reversal on the full bilateral sequence. -/
theorem rationalSequence_reversal (D : Polynomial R) (d : ℕ) (hpos : 0 < d)
    (hD0 : D.coeff 0 = 1) (u : Rˣ) (hd : D.coeff d = u)
    (P : Polynomial.degreeLT R d) (ν : R)
    (hrec : ∀ i ≤ d, D.coeff (d - i) = (u : R) * D.coeff i)
    (hP : Polynomial.reflect (d - 1) (P : Polynomial R) =
      Polynomial.C (ν * (u : R)) * (P : Polynomial R)) :
    Sequence.reversal d D.coeff (u : R) hrec
        (rationalSequence D d hpos hD0 u hd P) =
      ν • rationalSequence D d hpos hD0 u hd P := by
  have hu := denominator_sign_sq D d hD0 u hd hrec
  apply (Sequence.numeratorEquiv d D.coeff hpos hD0 u hd).injective
  simp only [Sequence.numeratorEquiv_apply]
  apply Subtype.ext
  change ((Sequence.numerator d D.coeff
    (Sequence.reversal d D.coeff (u : R) hrec
      (rationalSequence D d hpos hD0 u hd P)) : Polynomial.degreeLT R d) : Polynomial R) = _
  rw [Sequence.numerator_reversal d D.coeff hpos (u : R) hu hrec,
    map_smul, rationalSequence_numerator]
  change Polynomial.C (u : R) * Polynomial.reflect (d - 1) (P : Polynomial R) =
    ν • (P : Polynomial R)
  rw [hP, Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]
  have he : (u : R) * (ν * (u : R)) = ν := by
    calc
      (u : R) * (ν * (u : R)) = ν * ((u : R) * (u : R)) := by ring
      _ = ν := by rw [hu, mul_one]
  rw [he]

/-- The reflection formula agrees across the seam and at every integer index. -/
theorem rationalSequence_reflect (D : Polynomial R) (d : ℕ) (hpos : 0 < d)
    (hD0 : D.coeff 0 = 1) (u : Rˣ) (hd : D.coeff d = u)
    (P : Polynomial.degreeLT R d) (ν : R)
    (hrec : ∀ i ≤ d, D.coeff (d - i) = (u : R) * D.coeff i)
    (hP : Polynomial.reflect (d - 1) (P : Polynomial R) =
      Polynomial.C (ν * (u : R)) * (P : Polynomial R)) (n : ℤ) :
    rationalSequence D d hpos hD0 u hd P (-1 - n) =
      -ν * rationalSequence D d hpos hD0 u hd P n := by
  have hh := congrArg (fun a : Sequence.space d D.coeff => a n)
    (rationalSequence_reversal D d hpos hD0 u hd P ν hrec hP)
  change -rationalSequence D d hpos hD0 u hd P (-1 - n) =
    ν * rationalSequence D d hpos hD0 u hd P n at hh
  simpa only [neg_neg, neg_mul] using congrArg Neg.neg hh

/-- The power series is exactly the original proper polynomial fraction. -/
theorem rationalSequence_positivePart {K : Type*} [Field K]
    (D : Polynomial K) (d : ℕ) (hD : D.natDegree ≤ d) (hpos : 0 < d)
    (hD0 : D.coeff 0 = 1) (u : Kˣ) (hd : D.coeff d = u)
    (P : Polynomial.degreeLT K d) :
    Sequence.positivePart d D.coeff (rationalSequence D d hpos hD0 u hd P) =
      ((P : Polynomial K) : PowerSeries K) * (D : PowerSeries K)⁻¹ := by
  rw [Sequence.positivePart_eq_numerator_mul_inv D d hD (by rw [hD0]; exact one_ne_zero),
    rationalSequence_numerator]

/-- A denominator and numerator determine the bilateral sequence uniquely. -/
theorem rationalSequence_unique (D : Polynomial R) (d : ℕ) (hpos : 0 < d)
    (hD0 : D.coeff 0 = 1) (u : Rˣ) (hd : D.coeff d = u)
    (P : Polynomial.degreeLT R d) (a : Sequence.space d D.coeff)
    (ha : Sequence.numerator d D.coeff a = P) :
    a = rationalSequence D d hpos hD0 u hd P := by
  apply (Sequence.numeratorEquiv d D.coeff hpos hD0 u hd).injective
  simpa only [Sequence.numeratorEquiv_apply, rationalSequence_numerator] using ha

/-- All bilateral solutions of a recurrence with invertible endpoints form a
finite-dimensional space. -/
theorem recurrenceSpace_finiteDimensional {K : Type*} [Field K]
    (D : Polynomial K) (d : ℕ) (hpos : 0 < d)
    (hD0 : D.coeff 0 = 1) (u : Kˣ) (hd : D.coeff d = u) :
    FiniteDimensional K (Sequence.space d D.coeff) :=
  (Sequence.initialEquiv d D.coeff hpos hD0 u hd).symm.finiteDimensional

/-- The explicit positive/negative extension used in the paper. -/
def rationalSignedExtension (ν : R) (a : ℕ → R) (n : ℤ) : R :=
  if 0 ≤ n then a n.toNat else -ν * a (-1 - n).toNat

theorem rationalSignedExtension_eq (ν : R) (a : ℤ → R)
    (ha : ∀ n, a (-1 - n) = -ν * a n) :
    rationalSignedExtension ν (fun n : ℕ => a n) = a := by
  funext n
  by_cases hn : 0 ≤ n
  · simp only [rationalSignedExtension, if_pos hn, Int.toNat_of_nonneg hn]
  · have hn' : 0 ≤ -1 - n := by omega
    simp only [rationalSignedExtension, if_neg hn, Int.toNat_of_nonneg hn']
    have hh := ha (-1 - n)
    have he : (-1 : ℤ) - (-1 - n) = n := by omega
    rw [he] at hh
    exact hh.symm

/-- The actual sequence is the explicit signed extension of the coefficients of
`P/D`. This identifies the seam construction with the recurrence-space witness. -/
theorem rationalSequence_signedExtension {K : Type*} [Field K]
    (D : Polynomial K) (d : ℕ) (hD : D.natDegree ≤ d) (hpos : 0 < d)
    (hD0 : D.coeff 0 = 1) (u : Kˣ) (hd : D.coeff d = u)
    (P : Polynomial.degreeLT K d) (ν : K)
    (hrec : ∀ i ≤ d, D.coeff (d - i) = (u : K) * D.coeff i)
    (hP : Polynomial.reflect (d - 1) (P : Polynomial K) =
      Polynomial.C (ν * (u : K)) * (P : Polynomial K)) :
    rationalSignedExtension ν
      (fun n => PowerSeries.coeff n
        (((P : Polynomial K) : PowerSeries K) * (D : PowerSeries K)⁻¹)) =
      (rationalSequence D d hpos hD0 u hd P : ℤ → K) := by
  rw [← rationalSequence_positivePart D d hD hpos hD0 u hd P]
  simp only [Sequence.positivePart_coeff]
  exact rationalSignedExtension_eq ν _
    (rationalSequence_reflect D d hpos hD0 u hd P ν hrec hP)

/-- In particular the explicit signed extension satisfies the denominator
recurrence for every integer, including all seam indices. -/
theorem rationalSignedExtension_recurrence {K : Type*} [Field K]
    (D : Polynomial K) (d : ℕ) (hD : D.natDegree ≤ d) (hpos : 0 < d)
    (hD0 : D.coeff 0 = 1) (u : Kˣ) (hd : D.coeff d = u)
    (P : Polynomial.degreeLT K d) (ν : K)
    (hrec : ∀ i ≤ d, D.coeff (d - i) = (u : K) * D.coeff i)
    (hP : Polynomial.reflect (d - 1) (P : Polynomial K) =
      Polynomial.C (ν * (u : K)) * (P : Polynomial K)) (n : ℤ) :
    ∑ i ∈ Finset.range (d + 1), D.coeff i *
      rationalSignedExtension ν
        (fun j => PowerSeries.coeff j
          (((P : Polynomial K) : PowerSeries K) * (D : PowerSeries K)⁻¹)) (n - i) = 0 := by
  rw [rationalSequence_signedExtension D d hD hpos hD0 u hd P ν hrec hP]
  exact rationalSequence_recurrence D d hpos hD0 u hd P n

end HGM.Reversible
