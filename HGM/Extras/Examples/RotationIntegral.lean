import HGM.Extras.Examples.Rotation
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-! # Integral angles in the dimension-two example

The open interval for the angle forces an integral trace to be `-1`, `0`, or
`1`; these three cases are exactly the cyclotomic polynomials of orders
three, four, and six.
-/

noncomputable section
open Polynomial Matrix

namespace HGM.Extras.Examples

theorem integral_rotation_trace_iff {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (∃ m : ℤ, (m : ℝ) = 2 * Real.cos θ) ↔
      2 * Real.cos θ = -1 ∨ 2 * Real.cos θ = 0 ∨ 2 * Real.cos θ = 1 := by
  have hhi : Real.cos θ < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := θ)
      (by norm_num) hθπ.le hθ0
    simpa using h
  have hlo : -1 < Real.cos θ := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := θ) (y := Real.pi)
      hθ0.le le_rfl hθπ
    simpa using h
  constructor
  · rintro ⟨m, hm⟩
    have hmlo : (-2 : ℤ) < m := by exact_mod_cast (show (-2 : ℝ) < (m : ℝ) by linarith)
    have hmhi : m < (2 : ℤ) := by exact_mod_cast (show (m : ℝ) < (2 : ℝ) by linarith)
    have hmval : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hmval with rfl | rfl | rfl <;> simp_all
  · rintro (h | h | h)
    · exact ⟨-1, by simpa using h.symm⟩
    · exact ⟨0, by simpa using h.symm⟩
    · exact ⟨1, by simpa using h.symm⟩

def rotationCompanionIntegral (θ : ℝ) : Prop :=
  ∃ M : Matrix (Fin 2) (Fin 2) ℤ,
    M.map (Int.castRingHom ℝ) = rotationCompanion θ

theorem rotationCompanionIntegral_iff_trace (θ : ℝ) :
    rotationCompanionIntegral θ ↔ ∃ m : ℤ, (m : ℝ) = 2 * Real.cos θ := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M 1 1, ?_⟩
    simpa [rotationCompanion] using congrArg
      (fun N : Matrix (Fin 2) (Fin 2) ℝ => N 1 1) hM
  · rintro ⟨m, hm⟩
    refine ⟨!![0, -1; 1, m], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotationCompanion, hm]

theorem rotationCompanionIntegral_iff {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    rotationCompanionIntegral θ ↔
      2 * Real.cos θ = -1 ∨ 2 * Real.cos θ = 0 ∨ 2 * Real.cos θ = 1 := by
  rw [rotationCompanionIntegral_iff_trace, integral_rotation_trace_iff hθ0 hθπ]

theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

/-- The literal angles corresponding to the three integral companion pairs. -/
theorem rotationCompanionIntegral_iff_angle {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    rotationCompanionIntegral θ ↔
      θ = 2 * Real.pi / 3 ∨ θ = Real.pi / 2 ∨ θ = Real.pi / 3 := by
  have hθ : θ ∈ Set.Icc 0 Real.pi := ⟨hθ0.le, hθπ.le⟩
  have hthird : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hhalf : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have htwothirds : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [rotationCompanionIntegral_iff hθ0 hθπ]
  constructor
  · rintro (h | h | h)
    · left
      apply Real.injOn_cos hθ htwothirds
      rw [cos_two_pi_div_three]
      linarith
    · right; left
      apply Real.injOn_cos hθ hhalf
      rw [Real.cos_pi_div_two]
      linarith
    · right; right
      apply Real.injOn_cos hθ hthird
      rw [Real.cos_pi_div_three]
      linarith
  · rintro (rfl | rfl | rfl)
    · left
      rw [cos_two_pi_div_three]
      norm_num
    · right; left
      rw [Real.cos_pi_div_two]
      norm_num
    · right; right
      rw [Real.cos_pi_div_three]
      norm_num

def integerUnipotentSpecialLinear : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 2], by norm_num [Matrix.det_fin_two]⟩

def integerRotationSpecialLinear (m : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, m], by simp [Matrix.det_fin_two]⟩

theorem integerUnipotentSpecialLinear_cast :
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) integerUnipotentSpecialLinear =
      unipotentSpecialLinear := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.SpecialLinearGroup.map, integerUnipotentSpecialLinear,
      unipotentSpecialLinear, unipotentCompanion]

theorem integerRotationSpecialLinear_cast {θ : ℝ} {m : ℤ}
    (hm : (m : ℝ) = 2 * Real.cos θ) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (integerRotationSpecialLinear m) =
      rotationSpecialLinear θ := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.map, integerRotationSpecialLinear,
      rotationSpecialLinear, rotationCompanion, hm]

/-- Both generators, and hence their whole group, are images of literal
integer matrices of determinant one. -/
theorem rotationCompanionGroup_integral {θ : ℝ}
    (hI : rotationCompanionIntegral θ) :
    rotationCompanionGroup θ ≤
      ((Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin 2) ℝ →*
          Matrix.GeneralLinearGroup (Fin 2) ℝ).comp
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))).range := by
  obtain ⟨m, hm⟩ := (rotationCompanionIntegral_iff_trace θ).mp hI
  apply (Subgroup.closure_le _).mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · refine ⟨integerUnipotentSpecialLinear, ?_⟩
    change Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) integerUnipotentSpecialLinear) = _
    rw [integerUnipotentSpecialLinear_cast]
  · refine ⟨integerRotationSpecialLinear m, ?_⟩
    change Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (integerRotationSpecialLinear m)) = _
    rw [integerRotationSpecialLinear_cast hm]

theorem cyclotomic_four_real : cyclotomic 4 ℝ = X ^ 2 + 1 := by
  simpa [Finset.sum_range_succ, add_comm] using
    (cyclotomic_prime_pow_eq_geom_sum (R := ℝ) (p := 2) (n := 1) Nat.prime_two)

theorem rotationPolynomial_eq_cyclotomic_three_iff (θ : ℝ) :
    rotationPolynomial θ = cyclotomic 3 ℝ ↔ 2 * Real.cos θ = -1 := by
  rw [cyclotomic_three]
  constructor
  · intro h
    have hh := congrArg (fun P : ℝ[X] => P.coeff 1) h
    norm_num [rotationPolynomial, Polynomial.coeff_C_mul, Polynomial.coeff_one,
      Polynomial.coeff_X_pow] at hh
    linarith
  · intro h
    simp [rotationPolynomial, h]

theorem rotationPolynomial_eq_cyclotomic_four_iff (θ : ℝ) :
    rotationPolynomial θ = cyclotomic 4 ℝ ↔ 2 * Real.cos θ = 0 := by
  rw [cyclotomic_four_real]
  constructor
  · intro h
    have hh := congrArg (fun P : ℝ[X] => P.coeff 1) h
    norm_num [rotationPolynomial, Polynomial.coeff_C_mul, Polynomial.coeff_one,
      Polynomial.coeff_X_pow] at hh
    linarith
  · intro h
    simp [rotationPolynomial, h]

theorem rotationPolynomial_eq_cyclotomic_six_iff (θ : ℝ) :
    rotationPolynomial θ = cyclotomic 6 ℝ ↔ 2 * Real.cos θ = 1 := by
  rw [cyclotomic_six]
  constructor
  · intro h
    have hh := congrArg (fun P : ℝ[X] => P.coeff 1) h
    norm_num [rotationPolynomial, Polynomial.coeff_C_mul, Polynomial.coeff_one,
      Polynomial.coeff_X_pow] at hh
    linarith
  · intro h
    simp [rotationPolynomial, h]

theorem rotationCompanionIntegral_iff_cyclotomic {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    rotationCompanionIntegral θ ↔
      rotationPolynomial θ = cyclotomic 3 ℝ ∨
      rotationPolynomial θ = cyclotomic 4 ℝ ∨
      rotationPolynomial θ = cyclotomic 6 ℝ := by
  rw [rotationCompanionIntegral_iff hθ0 hθπ,
    rotationPolynomial_eq_cyclotomic_three_iff,
    rotationPolynomial_eq_cyclotomic_four_iff,
    rotationPolynomial_eq_cyclotomic_six_iff]

end HGM.Extras.Examples
