import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal power-series helpers

Basic coefficientwise-nonnegativity predicates and standard rational series
(`(1 - t)⁻¹`, `(1 + t)⁻¹`, `(1 - t²)⁻¹`, `(1 - t^N)⁻¹`, and natural-coefficient
polynomial series) shared across the library.
-/

noncomputable section

namespace HGM.FormalSeries

open PowerSeries

/-- A real formal power series is coefficientwise nonnegative. -/
def CoeffNonnegative (f : ℝ⟦X⟧) : Prop := ∀ n, 0 ≤ coeff n f

theorem CoeffNonnegative.add {f g : ℝ⟦X⟧}
    (hf : CoeffNonnegative f) (hg : CoeffNonnegative g) : CoeffNonnegative (f + g) := by
  intro n
  simpa only [map_add] using add_nonneg (hf n) (hg n)

theorem CoeffNonnegative.mul {f g : ℝ⟦X⟧}
    (hf : CoeffNonnegative f) (hg : CoeffNonnegative g) : CoeffNonnegative (f * g) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (hf ij.1) (hg ij.2)

/-- The expansion of `(1 - t)⁻¹`. -/
def geometric : ℝ⟦X⟧ := mk fun _ => 1

/-- The expansion of `(1 + t)⁻¹`. -/
def alternating : ℝ⟦X⟧ := mk fun n => (-1 : ℝ) ^ n

/-- The expansion of `(1 - t²)⁻¹`. -/
def evenGeometric : ℝ⟦X⟧ := mk fun n => if Even n then 1 else 0

@[simp] theorem coeff_geometric (n : ℕ) : coeff n geometric = 1 := coeff_mk _ _
@[simp] theorem coeff_alternating (n : ℕ) : coeff n alternating = (-1 : ℝ) ^ n := coeff_mk _ _
@[simp] theorem coeff_evenGeometric (n : ℕ) :
    coeff n evenGeometric = if Even n then 1 else 0 := coeff_mk _ _

/-- The identity `1/(1 + t) + 1/(1 - t) = 2/(1 - t²)`. -/
theorem alternating_add_geometric : alternating + geometric = C 2 * evenGeometric := by
  ext n
  simp only [map_add, coeff_alternating, coeff_geometric, coeff_C_mul, coeff_evenGeometric]
  rcases Nat.even_or_odd n with hn | hn
  · norm_num [hn, hn.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr hn, hn.neg_one_pow]

/-- The geometric series has denominator `1 - X`. -/
theorem geometric_mul_one_sub_X : geometric * (1 - X) = 1 := by
  ext n
  cases n with
  | zero => simp [geometric]
  | succ n =>
    rw [mul_sub, map_sub]
    have hshift : coeff (n + 1) (geometric * X) = coeff n geometric := by
      simp
    simp only [mul_one, coeff_geometric, hshift, sub_self, coeff_one, Nat.succ_ne_zero, ↓reduceIte]

/-- The alternating series has denominator `1 + X`. -/
theorem alternating_mul_one_add_X : alternating * (1 + X) = 1 := by
  ext n
  cases n with
  | zero => simp [alternating]
  | succ n =>
    rw [mul_add, map_add]
    have hshift : coeff (n + 1) (alternating * X) = coeff n alternating := by
      simp
    simp only [mul_one, coeff_alternating, hshift, coeff_one, Nat.succ_ne_zero, ↓reduceIte]
    rw [pow_succ]
    ring

/-- The even geometric series has denominator `1 - X²`. -/
theorem evenGeometric_mul_one_sub_X_sq : evenGeometric * (1 - X ^ 2) = 1 := by
  have h : (alternating + geometric) * (1 - X ^ 2) = 2 := by
    calc
      _ = (alternating * (1 + X)) * (1 - X) +
          (geometric * (1 - X)) * (1 + X) := by ring
      _ = 2 := by rw [alternating_mul_one_add_X, geometric_mul_one_sub_X]; ring
  rw [alternating_add_geometric] at h
  have hc : (C (2 : ℝ) : ℝ⟦X⟧) ≠ 0 := by simp
  apply mul_left_cancel₀ hc
  simpa only [mul_assoc, mul_one, map_ofNat] using h

theorem geometric_eq_inv : geometric = (1 - X : ℝ⟦X⟧)⁻¹ :=
  (eq_inv_iff_mul_eq_one (by simp)).mpr geometric_mul_one_sub_X

theorem alternating_eq_inv : alternating = (1 + X : ℝ⟦X⟧)⁻¹ :=
  (eq_inv_iff_mul_eq_one (by simp)).mpr alternating_mul_one_add_X

theorem evenGeometric_eq_inv : evenGeometric = (1 - X ^ 2 : ℝ⟦X⟧)⁻¹ :=
  (eq_inv_iff_mul_eq_one (by simp)).mpr evenGeometric_mul_one_sub_X_sq

/-- The geometric series `(1 - t^N)⁻¹` with exponents divisible by `N`. -/
def geom (N : ℕ) (hN : N ≠ 0) : ℝ⟦X⟧ := expand N hN geometric

@[simp] theorem geom_mul (N : ℕ) (hN : N ≠ 0) :
    geom N hN * (1 - X ^ N) = 1 := by
  have hh := congrArg (expand N hN) geometric_mul_one_sub_X
  simpa only [map_mul, map_sub, map_one, expand_X, geom] using hh

theorem geom_nonnegative (N : ℕ) (hN : N ≠ 0) : CoeffNonnegative (geom N hN) := by
  intro n
  rw [geom, coeff_expand]
  split_ifs <;> simp

/-- A polynomial with natural coefficients, viewed as a real formal power series. -/
def natSeries (P : Polynomial ℕ) : ℝ⟦X⟧ := (P.map (Nat.castRingHom ℝ) : Polynomial ℝ)

theorem natSeries_nonnegative (P : Polynomial ℕ) : CoeffNonnegative (natSeries P) := by
  intro n
  simp only [natSeries, Polynomial.coeff_coe, Polynomial.coeff_map]
  change 0 ≤ (P.coeff n : ℝ)
  exact Nat.cast_nonneg _

end HGM.FormalSeries
