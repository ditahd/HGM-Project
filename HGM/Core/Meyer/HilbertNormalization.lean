import HGM.Core.Meyer.HilbertRational
import HGM.Core.Meyer.HilbertReal

/-! # One rational Hilbert normalization valid at every completion -/

namespace HGM.Core.MeyerHilbert

open HGM.Core.MeyerDescent

/-- Shared rational square-class parameters identify a rational diagonal
form with the same integer Hilbert equation over every completion. -/
theorem rational_ternary_hilbert_normalization
    (A B C : ℚ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    ∃ a b : ℤ, Squarefree a ∧ Squarefree b ∧
      ∀ (K : Type*) [Field K] [CharZero K],
        TernaryIsotropic (A : K) (B : K) (C : K) ↔
          TernaryIsotropic (1 : K) (-(a : K)) (-(b : K)) := by
  have hx0 : -B / A ≠ 0 := div_ne_zero (neg_ne_zero.mpr hB) hA
  have hy0 : -C / A ≠ 0 := div_ne_zero (neg_ne_zero.mpr hC) hA
  obtain ⟨a, u, ha, ha0, hu, hxu⟩ := rational_squarefree_mul_square (-B / A) hx0
  obtain ⟨b, v, hb, hb0, hv, hyv⟩ := rational_squarefree_mul_square (-C / A) hy0
  refine ⟨a, b, ha, hb, ?_⟩
  intro K _ _
  have hAK : (A : K) ≠ 0 := by exact_mod_cast hA
  rw [ternary_isotropic_ratio_iff (A : K) (B : K) (C : K) hAK]
  have hxK : -(B : K) / (A : K) = (a : K) * (u : K) ^ 2 := by
    have h := congrArg (fun t : ℚ => (t : K)) hxu
    simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast] using h
  have hyK : -(C : K) / (A : K) = (b : K) * (v : K) ^ 2 := by
    have h := congrArg (fun t : ℚ => (t : K)) hyv
    simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast] using h
  rw [hxK, hyK]
  have huK : (u : K) ≠ 0 := by exact_mod_cast hu
  have hvK : (v : K) ≠ 0 := by exact_mod_cast hv
  simpa only [neg_mul, one_pow, mul_one] using
    HGM.Core.MeyerOddSymbol.ternary_square_scale_iff
      (1 : K) (-(a : K)) (-(b : K)) 1 (u : K) (v : K) one_ne_zero huK hvK

end HGM.Core.MeyerHilbert
