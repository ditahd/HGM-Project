import HGM.Monoid.OffCircle.PolesBasic

/-! The two real quadratic roots, their exact complex factorization, and
the denominator multiplicity needed for the off-circle pole. -/

noncomputable section

open Polynomial

namespace HGM.Monoid.Triples.OffCirclePoles

def outerRoot : ℝ := (-Real.sqrt 5 - 3) / 2

theorem outerRoot_lt_neg_one : outerRoot < -1 := by
  have hs := Real.sqrt_nonneg (5 : ℝ)
  dsimp [outerRoot]
  linarith

theorem roots_sum : offCircleRoot + outerRoot = -3 := by
  dsimp [offCircleRoot, outerRoot]
  ring

theorem roots_product : offCircleRoot * outerRoot = 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  dsimp [offCircleRoot, outerRoot]
  nlinarith

theorem roots_ne : offCircleRoot ≠ outerRoot := by
  intro h
  have hsmall := offCircleRoot_gt_neg_one
  rw [h] at hsmall
  linarith [outerRoot_lt_neg_one]

theorem rootC_ne_one : (offCircleRoot : ℂ) ≠ 1 := by
  exact_mod_cast (ne_of_lt (lt_trans offCircleRoot_neg (by norm_num : (0 : ℝ) < 1)))

theorem rootC_ne_neg_one : (offCircleRoot : ℂ) ≠ -1 := by
  exact_mod_cast (ne_of_gt offCircleRoot_gt_neg_one)

theorem outerC_ne_neg_one : (outerRoot : ℂ) ≠ -1 := by
  exact_mod_cast (ne_of_lt outerRoot_lt_neg_one)

theorem rootsC_ne : (offCircleRoot : ℂ) ≠ (outerRoot : ℂ) := by
  exact_mod_cast roots_ne

theorem quadratic_factor :
    (1 + 3 * (X : ℂ[X]) + X ^ 2) =
      (X - C (offCircleRoot : ℂ)) * (X - C (outerRoot : ℂ)) := by
  have hs : (offCircleRoot : ℂ) + (outerRoot : ℂ) = -3 := by exact_mod_cast roots_sum
  have hp : (offCircleRoot : ℂ) * (outerRoot : ℂ) = 1 := by exact_mod_cast roots_product
  calc
    _ = X ^ 2 - C ((offCircleRoot : ℂ) + (outerRoot : ℂ)) * X +
        C ((offCircleRoot : ℂ) * (outerRoot : ℂ)) := by
      rw [hs, hp]
      norm_num [Polynomial.C_ofNat]
      ring
    _ = _ := by simp only [map_add, map_mul]; ring

def complexNumerator (d : ℕ) : ℂ[X] := (numerator d).map (algebraMap ℝ ℂ)

def complexDenominator (d : ℕ) : ℂ[X] := (denominator d).map (algebraMap ℝ ℂ)

@[simp] theorem complexNumerator_eq (d : ℕ) :
    complexNumerator d = (1 + X) ^ (d - 1) := by
  simp [complexNumerator, numerator]

theorem complexDenominator_eq (d : ℕ) :
    complexDenominator d = (1 - X) ^ (d - 2) * (1 + 3 * X + X ^ 2) := by
  simp [complexDenominator, denominator]

theorem complexDenominator_ne_zero (d : ℕ) : complexDenominator d ≠ 0 :=
  Polynomial.map_ne_zero (denominator_ne_zero d)

theorem complexDenominator_factor (d : ℕ) :
    complexDenominator d = (1 - X) ^ (d - 2) *
      (X - C (offCircleRoot : ℂ)) * (X - C (outerRoot : ℂ)) := by
  rw [complexDenominator_eq, quadratic_factor]
  ring

theorem complexNumerator_eval_ne_zero (d : ℕ) (z : ℂ) (hz : z ≠ -1) :
    (complexNumerator d).eval z ≠ 0 := by
  rw [complexNumerator_eq, eval_pow, eval_add, eval_one, eval_X]
  apply pow_ne_zero
  intro h
  exact hz (eq_neg_of_add_eq_zero_right h)

/-- These are all complex denominator roots, not merely its real roots. -/
theorem complexDenominator_roots (d : ℕ) (hd : 3 ≤ d) (z : ℂ) :
    (complexDenominator d).eval z = 0 ↔
      z = 1 ∨ z = (offCircleRoot : ℂ) ∨ z = (outerRoot : ℂ) := by
  rw [complexDenominator_factor]
  simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C, mul_eq_zero,
    pow_eq_zero_iff (by omega : d - 2 ≠ 0), sub_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h.symm)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem complexNumerator_ne_zero_at_denominator_root (d : ℕ) (hd : 3 ≤ d) (z : ℂ)
    (hz : (complexDenominator d).eval z = 0) :
    (complexNumerator d).eval z ≠ 0 := by
  apply complexNumerator_eval_ne_zero
  rcases (complexDenominator_roots d hd z).mp hz with h | h | h
  · rw [h]; norm_num
  · rw [h]; exact rootC_ne_neg_one
  · rw [h]; exact outerC_ne_neg_one

/-- The inner quadratic root has multiplicity one in the displayed
denominator; the numerator theorem will transfer this to the reduced fraction. -/
theorem complexDenominator_root_order (d : ℕ) :
    (complexDenominator d).rootMultiplicity (offCircleRoot : ℂ) = 1 := by
  let U : ℂ[X] := (1 - X) ^ (d - 2) * (X - C (outerRoot : ℂ))
  have hUeval : U.eval (offCircleRoot : ℂ) ≠ 0 := by
    simp only [U, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr rootC_ne_one.symm))
      (sub_ne_zero.mpr rootsC_ne)
  have hU : U ≠ 0 := by intro h; simp [h] at hUeval
  have hfac : complexDenominator d = (X - C (offCircleRoot : ℂ)) * U := by
    rw [complexDenominator_factor]
    dsimp only [U]
    ring
  rw [hfac, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) hU),
    rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero hUeval, add_zero]

theorem inner_modulus_lt_one : ‖(offCircleRoot : ℂ)‖ < 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using offCircleRoot_abs_lt_one

theorem one_lt_outer_modulus : 1 < ‖(outerRoot : ℂ)‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (lt_trans outerRoot_lt_neg_one (by norm_num))]
  linarith [outerRoot_lt_neg_one]

theorem inner_modulus_eq : ‖(offCircleRoot : ℂ)‖ = (3 - Real.sqrt 5) / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg offCircleRoot_neg]
  dsimp only [offCircleRoot]
  ring

end HGM.Monoid.Triples.OffCirclePoles
