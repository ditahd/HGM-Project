import HGM.Core.Reversible.SequenceNumerator
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section
namespace HGM.Sequence
open Finset
variable {R : Type*} [CommRing R]

lemma eval_reflect_one (P : Polynomial R) (N : ℕ) (hN : P.natDegree ≤ N) :
    (Polynomial.reflect N P).eval 1 = P.eval 1 := by
  letI : Invertible (1 : R) := ⟨1, by simp, by simp⟩
  have hh := Polynomial.eval₂_reflect_mul_pow (RingHom.id R) (1 : R) N P hN
  simpa only [invOf_one, one_pow, mul_one, Polynomial.eval₂_id] using hh

lemma numeratorEval_reversal_one (d : ℕ) (Δ : ℕ → R) (hpos : 0 < d) (ν : R)
    (hν : ν * ν = 1) (hrec : ∀ i ≤ d, Δ (d-i) = ν * Δ i)
    (a : space d Δ) :
    numeratorEval d Δ 1 (reversal d Δ ν hrec a) = ν * numeratorEval d Δ 1 a := by
  let P : Polynomial R := numerator d Δ a
  have hN : P.natDegree ≤ d-1 := by
    by_cases hp : P = 0
    · simp [hp]
    · have hh := (Polynomial.natDegree_lt_iff_degree_lt hp).mpr
        (Polynomial.mem_degreeLT.mp (numerator d Δ a).property)
      omega
  simp only [numeratorEval_apply]
  rw [numerator_reversal d Δ hpos ν hν hrec, Polynomial.eval_mul, Polynomial.eval_C,
    eval_reflect_one _ _ hN]

/-- The formal series of the nonnegative terms of an actual bilateral sequence. -/
def positivePart (d : ℕ) (Δ : ℕ → R) (a : space d Δ) : PowerSeries R :=
  PowerSeries.mk (fun n => a n)

@[simp] lemma positivePart_coeff (d : ℕ) (Δ : ℕ → R) (a : space d Δ) (n : ℕ) :
    PowerSeries.coeff n (positivePart d Δ a) = a n := PowerSeries.coeff_mk _ _

lemma convolution_large_eq_zero (D : Polynomial R) (d : ℕ) (hD : D.natDegree ≤ d)
    (a : space d D.coeff) (n : ℕ) (hn : d ≤ n) :
    convolution D.coeff (fun k => a k) n = 0 := by
  rw [convolution_reflect]
  have hs : (∑ i ∈ range (d+1), D.coeff i * a ((n-i : ℕ) : ℤ)) =
      ∑ i ∈ range (n+1), D.coeff i * a ((n-i : ℕ) : ℤ) := by
    apply sum_subset (range_mono (by omega))
    intro i hi hnot
    have hdi : d < i := by have := mem_range.not.mp hnot; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hD hdi), zero_mul]
  rw [← hs]
  convert a.property (n : ℤ) using 1
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by have := mem_range.mp hi; omega
  rw [Nat.cast_sub hi']

/-- The fixed-denominator generating-function identity in `lem:seq`. -/
lemma polynomial_mul_positivePart (D : Polynomial R) (d : ℕ) (hD : D.natDegree ≤ d)
    (a : space d D.coeff) :
    (D : PowerSeries R) * positivePart d D.coeff a =
      ((numerator d D.coeff a : Polynomial.degreeLT R d) : Polynomial R) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe, positivePart_coeff]
  change (∑ i ∈ range (n+1), D.coeff i * a ((n-i : ℕ) : ℤ)) = _
  rw [← convolution_reflect D.coeff (fun k : ℕ => a (k : ℤ)) n]
  by_cases hn : n < d
  · exact (numerator_coeff d D.coeff a n hn).symm
  · rw [convolution_large_eq_zero D d hD a n (by omega),
      numerator_coeff_eq_zero d D.coeff a n (by omega)]

lemma positivePart_shift (d : ℕ) (Δ : ℕ → R) (a : space d Δ) :
    PowerSeries.X * positivePart d Δ (shift d Δ a) =
      positivePart d Δ a - PowerSeries.C (c a) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, map_sub, positivePart_coeff, PowerSeries.coeff_zero_C]
    simp [c]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [map_sub, positivePart_coeff, PowerSeries.coeff_C, Nat.succ_ne_zero,
      if_false, sub_zero]
    simp [shift]

/-- The manuscript's shift action, expressed without polynomial division. -/
lemma numerator_shift (D : Polynomial R) (d : ℕ) (hD : D.natDegree ≤ d)
    (a : space d D.coeff) :
    Polynomial.X * ((numerator d D.coeff (shift d D.coeff a) : Polynomial.degreeLT R d) :
      Polynomial R) =
      ((numerator d D.coeff a : Polynomial.degreeLT R d) : Polynomial R) -
        Polynomial.C (c a) * D := by
  apply Polynomial.coe_injective (R := R)
  simp only [Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_sub, Polynomial.coe_C]
  rw [← polynomial_mul_positivePart D d hD (shift d D.coeff a),
    ← polynomial_mul_positivePart D d hD a]
  calc
    PowerSeries.X * ((D : PowerSeries R) * positivePart d D.coeff (shift d D.coeff a)) =
        (D : PowerSeries R) * (PowerSeries.X * positivePart d D.coeff (shift d D.coeff a)) := by ring
    _ = _ := by rw [positivePart_shift]; ring

lemma numeratorEval_shift_one (D : Polynomial R) (d : ℕ) (hD : D.natDegree ≤ d)
    (hroot : D.eval 1 = 0) (a : space d D.coeff) :
    numeratorEval d D.coeff 1 (shift d D.coeff a) = numeratorEval d D.coeff 1 a := by
  have hh := congrArg (fun P : Polynomial R => P.eval 1) (numerator_shift D d hD a)
  simpa [numeratorEval_apply, hroot] using hh

/-- No other polynomial with the fixed denominator represents this sequence. -/
lemma existsUnique_numerator (D : Polynomial R) (d : ℕ) (hD : D.natDegree ≤ d)
    (a : space d D.coeff) :
    ∃! P : Polynomial.degreeLT R d,
      (D : PowerSeries R) * positivePart d D.coeff a = ((P : Polynomial R) : PowerSeries R) := by
  refine ⟨numerator d D.coeff a, polynomial_mul_positivePart D d hD a, ?_⟩
  intro P hP
  apply Subtype.ext
  apply Polynomial.coe_injective (R := R)
  exact hP.symm.trans (polynomial_mul_positivePart D d hD a)

lemma positivePart_eq_numerator_mul_inv {K : Type*} [Field K]
    (D : Polynomial K) (d : ℕ) (hD : D.natDegree ≤ d) (hD0 : D.coeff 0 ≠ 0)
    (a : space d D.coeff) :
    positivePart d D.coeff a =
      (((numerator d D.coeff a : Polynomial.degreeLT K d) : Polynomial K) : PowerSeries K) *
        (D : PowerSeries K)⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simpa using hD0)).mpr
  rw [mul_comm, polynomial_mul_positivePart D d hD a]

end HGM.Sequence
