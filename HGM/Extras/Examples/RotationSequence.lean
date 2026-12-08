import HGM.Extras.Examples.Rotation
import HGM.Extras.Examples.RotationRecurrence
import HGM.Core.Reversible.Sequence

/-! # The actual bilateral recurrence spaces in the rotation example -/

noncomputable section
open Polynomial Finset

namespace HGM.Extras.Examples

theorem mem_rotation_space_iff (θ : ℝ) (a : ℤ → ℝ) :
    a ∈ Sequence.space 2 (rotationPolynomial θ).coeff ↔
      ∀ n, a (n + 2) = 2 * Real.cos θ * a (n + 1) - a n := by
  have hs (n : ℤ) :
      (∑ i ∈ range (2 + 1), (rotationPolynomial θ).coeff i * a (n - i)) =
        a n - 2 * Real.cos θ * a (n - 1) + a (n - 2) := by
    norm_num [Finset.sum_range_succ, rotationPolynomial, Polynomial.coeff_C_mul,
      Polynomial.coeff_one, Polynomial.coeff_X_pow]
    all_goals ring
  simp only [Sequence.mem_space, hs]
  constructor
  · intro h n
    have hn := h (n + 2)
    rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at hn
    linarith
  · intro h n
    have hn := h (n - 2)
    rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at hn
    linarith

theorem mem_rotation_space_iff_trigonometric {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (a : ℤ → ℝ) :
    a ∈ Sequence.space 2 (rotationPolynomial θ).coeff ↔
      ∃ α β : ℝ, a = trigSequenceInt θ α β := by
  rw [mem_rotation_space_iff, quadratic_recurrence_int_iff_trigonometric hθ0 hθπ]

def signedRotationPolynomial (θ : ℝ) : ℝ[X] := (rotationPolynomial θ).comp (-X)

theorem signedRotationPolynomial_eq (θ : ℝ) :
    signedRotationPolynomial θ = X ^ 2 + C (2 * Real.cos θ) * X + 1 := by
  simp [signedRotationPolynomial, rotationPolynomial]

theorem mem_signed_rotation_space_iff (θ : ℝ) (a : ℤ → ℝ) :
    a ∈ Sequence.space 2 (signedRotationPolynomial θ).coeff ↔
      ∀ n, a (n + 2) = -(2 * Real.cos θ) * a (n + 1) - a n := by
  have hs (n : ℤ) :
      (∑ i ∈ range (2 + 1), (signedRotationPolynomial θ).coeff i * a (n - i)) =
        a n + 2 * Real.cos θ * a (n - 1) + a (n - 2) := by
    norm_num [Finset.sum_range_succ, signedRotationPolynomial_eq, Polynomial.coeff_C_mul,
      Polynomial.coeff_one, Polynomial.coeff_X_pow]
  simp only [Sequence.mem_space, hs]
  constructor
  · intro h n
    have hn := h (n + 2)
    rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at hn
    linarith
  · intro h n
    have hn := h (n - 2)
    rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at hn
    linarith

/-- The canonical sequence space uses `g(-X)`, and therefore every bilateral
solution acquires exactly the factor `(-1)^n`. -/
theorem mem_signed_rotation_space_iff_trigonometric {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (a : ℤ → ℝ) :
    a ∈ Sequence.space 2 (signedRotationPolynomial θ).coeff ↔
      ∃ α β : ℝ, a = signedTrigSequenceInt θ α β := by
  rw [mem_signed_rotation_space_iff,
    signed_quadratic_recurrence_int_iff_trigonometric hθ0 hθπ]

end HGM.Extras.Examples
