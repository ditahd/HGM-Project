import HGM.Core.Meyer.HilbertDefs
import HGM.Core.Meyer.OddSymbolScale
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Actual real Hilbert solubility and diagonal normalization -/

namespace HGM.Core.MeyerHilbert

open HGM.Core.MeyerDescent HGM.Core.MeyerOddSymbol

/-- The real Hilbert equation is soluble precisely when its two
parameters are not both negative. This includes zero parameters. -/
theorem real_hilbert_isotropic_iff (a b : ℝ) :
    TernaryIsotropic (1 : ℝ) (-a) (-b) ↔ ¬(a < 0 ∧ b < 0) := by
  constructor
  · rintro ⟨x, y, z, hne, hz⟩ ⟨ha, hb⟩
    have hx : 0 ≤ x ^ 2 := sq_nonneg x
    have hy : 0 ≤ (-a) * y ^ 2 := mul_nonneg (le_of_lt (neg_pos.mpr ha)) (sq_nonneg y)
    have hzz : 0 ≤ (-b) * z ^ 2 := mul_nonneg (le_of_lt (neg_pos.mpr hb)) (sq_nonneg z)
    have hx0 : x = 0 := (sq_eq_zero_iff.mp (by nlinarith : x ^ 2 = 0))
    have hy0 : y = 0 := by
      have ht : (-a) * y ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left (ne_of_gt (neg_pos.mpr ha)))
    have hz0 : z = 0 := by
      have ht : (-b) * z ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left (ne_of_gt (neg_pos.mpr hb)))
    simp_all
  · intro h
    by_cases ha : 0 ≤ a
    · refine ⟨Real.sqrt a, 1, 0, Or.inr (Or.inl one_ne_zero), ?_⟩
      nlinarith [Real.sq_sqrt ha]
    · have hb : 0 ≤ b := by
        by_contra hb
        exact h ⟨lt_of_not_ge ha, lt_of_not_ge hb⟩
      refine ⟨Real.sqrt b, 0, 1, Or.inr (Or.inr one_ne_zero), ?_⟩
      nlinarith [Real.sq_sqrt hb]

theorem integer_real_isotropic_iff (a b : ℤ) :
    TernaryIsotropic (1 : ℝ) (-(a : ℝ)) (-(b : ℝ)) ↔ realSign a b = 1 := by
  rw [real_hilbert_isotropic_iff]
  have ha : (a : ℝ) < 0 ↔ a < 0 := by norm_cast
  have hb : (b : ℝ) < 0 ↔ b < 0 := by norm_cast
  rw [ha, hb]
  by_cases h : a < 0 ∧ b < 0 <;> simp [realSign, h]

/-- Dividing by the first nonzero coefficient is an exact equivalence
over any field, with the Hilbert parameters `-B/A` and `-C/A`. -/
theorem ternary_isotropic_ratio_iff {K : Type*} [Field K]
    (A B C : K) (hA : A ≠ 0) :
    TernaryIsotropic A B C ↔
      TernaryIsotropic (1 : K) (-(-B / A)) (-(-C / A)) := by
  simpa [div_eq_mul_inv, hA, mul_comm] using
    (ternary_common_scale_iff A B C A⁻¹ (inv_ne_zero hA)).symm

/-- A pair of independently chosen rational square classes gives the
same Hilbert equation in every characteristic-zero field. -/
theorem hilbert_rational_square_classes_iff {K : Type*} [Field K] [CharZero K]
    (a b : ℤ) (u v : ℚ) (hu : u ≠ 0) (hv : v ≠ 0) :
    TernaryIsotropic (1 : K) (-((((a : ℚ) * u ^ 2) : ℚ) : K))
        (-((((b : ℚ) * v ^ 2) : ℚ) : K)) ↔
      TernaryIsotropic (1 : K) (-(a : K)) (-(b : K)) := by
  have huK : (u : K) ≠ 0 := by exact_mod_cast hu
  have hvK : (v : K) ≠ 0 := by exact_mod_cast hv
  simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, neg_mul, one_pow, mul_one] using
    ternary_square_scale_iff (1 : K) (-(a : K)) (-(b : K)) 1 (u : K) (v : K)
      one_ne_zero huK hvK

end HGM.Core.MeyerHilbert
