import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local square neighborhoods in the p-adic field

The roots below come from the actual integral Hensel theorem. In particular,
no square-root or squareclass-stability assertion is assumed. The final
diagonal stability theorem supplies a local input for rational approximation;
it does not assert a rational local-to-global principle.
-/

noncomputable section

namespace HGM.Core.MeyerSquare

open Polynomial
open scoped BigOperators

variable {p : ℕ} [hp : Fact p.Prime]

/-- The derivative factor two is integral at every prime. -/
theorem norm_two_le_one : ‖(2 : ℚ_[p])‖ ≤ 1 :=
  PadicInt.norm_le_one (2 : ℤ_[p])

/-- Hensel supplies a root near one for every element in the explicit
square neighborhood of one; the chosen root has norm one. -/
theorem exists_unit_square_root_near_one (u : ℚ_[p])
    (h : ‖u - 1‖ < ‖(2 : ℚ_[p])‖ ^ 2) :
    ∃ r : ℚ_[p], r ^ 2 = u ∧ ‖r - 1‖ < ‖(2 : ℚ_[p])‖ ∧ ‖r‖ = 1 := by
  have htwosq : ‖(2 : ℚ_[p])‖ ^ 2 ≤ 1 := by
    simpa only [pow_two] using mul_le_one₀
      (norm_two_le_one (p := p)) (norm_nonneg (2 : ℚ_[p])) (norm_two_le_one (p := p))
  have hsmall : ‖u - 1‖ < 1 := lt_of_lt_of_le h htwosq
  have hu : ‖u‖ ≤ 1 := by
    calc
      ‖u‖ = ‖(u - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ max ‖u - 1‖ ‖(1 : ℚ_[p])‖ := Padic.nonarchimedean _ _
      _ ≤ 1 := max_le hsmall.le (by simp)
  let U : ℤ_[p] := ⟨u, hu⟩
  let F : Polynomial ℤ_[p] := X ^ 2 - C U
  have hF1 : F.aeval (1 : ℤ_[p]) = 1 - U := by simp [F]
  have hdF1 : F.derivative.aeval (1 : ℤ_[p]) = 2 := by
    simp [F]; norm_num
  have hFNorm : ‖F.aeval (1 : ℤ_[p])‖ = ‖u - 1‖ := by
    rw [hF1]
    change ‖(1 : ℚ_[p]) - u‖ = ‖u - 1‖
    exact norm_sub_rev _ _
  have hdFNorm : ‖F.derivative.aeval (1 : ℤ_[p])‖ = ‖(2 : ℚ_[p])‖ := by
    rw [hdF1]
    rfl
  have hHensel : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rwa [hFNorm, hdFNorm]
  obtain ⟨r, hr, hrclose, _, _⟩ :=
    hensels_lemma (p := p) (F := F) (a := (1 : ℤ_[p])) hHensel
  have hrsq : r ^ 2 = U := by
    simpa only [F, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using hr
  have hrcloseQ : ‖(r : ℚ_[p]) - 1‖ < ‖(2 : ℚ_[p])‖ := by
    rw [hdFNorm] at hrclose
    exact hrclose
  have hrsmall : ‖r - 1‖ < 1 := lt_of_lt_of_le hrcloseQ (norm_two_le_one (p := p))
  have hrnorm : ‖r‖ = 1 := by
    have hh : ‖r‖ = ‖-(1 : ℤ_[p])‖ := PadicInt.norm_eq_of_norm_add_lt_right
      (by simpa only [norm_neg, norm_one, sub_eq_add_neg] using hrsmall)
    simpa only [norm_neg, norm_one] using hh
  refine ⟨r, ?_, hrcloseQ, hrnorm⟩
  exact congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hrsq

/-- The square-root existence statement without normalization data. -/
theorem exists_square_root_near_one (u : ℚ_[p])
    (h : ‖u - 1‖ < ‖(2 : ℚ_[p])‖ ^ 2) : ∃ r : ℚ_[p], r ^ 2 = u := by
  obtain ⟨r, hr, _, _⟩ := exists_unit_square_root_near_one u h
  exact ⟨r, hr⟩

/-- Explicit closeness to a nonzero coefficient puts the ratio in the
square neighborhood of one. -/
theorem exists_square_ratio_of_close (a b : ℚ_[p]) (hb : b ≠ 0)
    (h : ‖a - b‖ < ‖b‖ * ‖(2 : ℚ_[p])‖ ^ 2) :
    ∃ r : ℚ_[p], r ≠ 0 ∧ r ^ 2 = a / b ∧
      ‖r - 1‖ < ‖(2 : ℚ_[p])‖ ∧ ‖r‖ = 1 := by
  have hratio : ‖a / b - 1‖ < ‖(2 : ℚ_[p])‖ ^ 2 := by
    rw [div_sub_one hb, norm_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hb)).mpr (by simpa only [mul_comm] using h)
  obtain ⟨r, hr, hrclose, hrnorm⟩ := exists_unit_square_root_near_one (a / b) hratio
  have hrne : r ≠ 0 := by
    intro he
    rw [he, norm_zero] at hrnorm
    exact zero_ne_one hrnorm
  exact ⟨r, hrne, hr, hrclose, hrnorm⟩

/-- Equivalent multiplicative form of local squareclass stability. -/
theorem exists_square_factor_of_close (a b : ℚ_[p]) (hb : b ≠ 0)
    (h : ‖a - b‖ < ‖b‖ * ‖(2 : ℚ_[p])‖ ^ 2) :
    ∃ r : ℚ_[p], r ≠ 0 ∧ a = b * r ^ 2 := by
  obtain ⟨r, hrne, hr, _, _⟩ := exists_square_ratio_of_close a b hb h
  refine ⟨r, hrne, ?_⟩
  simpa only [mul_comm] using (div_eq_iff hb).mp hr.symm

/-- A ratio-square interface in mathlib's `IsSquare` terminology. -/
theorem isSquare_ratio_of_close (a b : ℚ_[p]) (hb : b ≠ 0)
    (h : ‖a - b‖ < ‖b‖ * ‖(2 : ℚ_[p])‖ ^ 2) : IsSquare (a / b) := by
  obtain ⟨r, _, hr, _, _⟩ := exists_square_ratio_of_close a b hb h
  exact (isSquare_iff_exists_sq (a / b)).mpr ⟨r, hr.symm⟩

/-- Every nonzero coefficient has a positive-radius neighborhood inside
its actual local squareclass. -/
theorem exists_squareclass_radius (b : ℚ_[p]) (hb : b ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℚ_[p], ‖a - b‖ < ε →
      ∃ r : ℚ_[p], r ≠ 0 ∧ a = b * r ^ 2 := by
  have htwo : (2 : ℚ_[p]) ≠ 0 := by norm_num
  refine ⟨‖b‖ * ‖(2 : ℚ_[p])‖ ^ 2,
    mul_pos (norm_pos_iff.mpr hb) (sq_pos_of_pos (norm_pos_iff.mpr htwo)), ?_⟩
  intro a ha
  exact exists_square_factor_of_close a b hb ha

/-- Coordinatewise sufficiently small coefficient perturbations preserve
isotropy of a finite diagonal form, in both directions. -/
theorem diagonal_isotropy_iff_of_close {ι : Type*} [Fintype ι]
    (a b : ι → ℚ_[p]) (hb : ∀ i, b i ≠ 0)
    (hclose : ∀ i, ‖a i - b i‖ < ‖b i‖ * ‖(2 : ℚ_[p])‖ ^ 2) :
    (∃ x : ι → ℚ_[p], x ≠ 0 ∧ (∑ i, a i * x i ^ 2) = 0) ↔
      (∃ x : ι → ℚ_[p], x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0) := by
  classical
  have hex (i : ι) : ∃ r : ℚ_[p], r ≠ 0 ∧ a i = b i * r ^ 2 :=
    exists_square_factor_of_close (a i) (b i) (hb i) (hclose i)
  choose r hrne hreq using hex
  constructor
  · rintro ⟨x, hx, hzero⟩
    refine ⟨fun i => r i * x i, ?_, ?_⟩
    · intro hy
      apply hx
      funext i
      have hh : r i * x i = 0 := by simpa only [Pi.zero_apply] using congrFun hy i
      exact (mul_eq_zero.mp hh).resolve_left (hrne i)
    · calc
        (∑ i, b i * (r i * x i) ^ 2) = ∑ i, a i * x i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hreq i]
          ring
        _ = 0 := hzero
  · rintro ⟨x, hx, hzero⟩
    refine ⟨fun i => x i / r i, ?_, ?_⟩
    · intro hy
      apply hx
      funext i
      have hh : x i / r i = 0 := by simpa only [Pi.zero_apply] using congrFun hy i
      have hm := congrArg (fun q => q * r i) hh
      simpa only [div_mul_cancel₀ _ (hrne i), zero_mul] using hm
    · calc
        (∑ i, a i * (x i / r i) ^ 2) = ∑ i, b i * x i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hreq i]
          field_simp [hrne i]
        _ = 0 := hzero

/-- At odd primes the normalized square neighborhood has radius one. -/
theorem norm_two_eq_one_of_odd_prime (hodd : p ≠ 2) : ‖(2 : ℚ_[p])‖ = 1 := by
  change ‖(2 : ℤ_[p])‖ = 1
  exact PadicInt.norm_natCast_eq_one_iff.mpr
    (Nat.coprime_two_right.mpr (hp.out.odd_of_ne_two hodd))

/-- The familiar radius-one form at an odd prime. -/
theorem exists_square_root_of_odd_prime (hodd : p ≠ 2) (u : ℚ_[p])
    (h : ‖u - 1‖ < 1) : ∃ r : ℚ_[p], r ^ 2 = u := by
  apply exists_square_root_near_one u
  simpa only [norm_two_eq_one_of_odd_prime hodd, one_pow] using h

section TwoAdic

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- At two the derivative norm is one half. -/
theorem norm_two_at_two : ‖(2 : ℚ_[2])‖ = (1 / 2 : ℝ) := by
  change ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ)
  simpa using (PadicInt.norm_p (p := 2))

/-- The explicit one-quarter square neighborhood in the two-adic field. -/
theorem exists_two_adic_square_root (u : ℚ_[2]) (h : ‖u - 1‖ < (1 / 4 : ℝ)) :
    ∃ r : ℚ_[2], r ^ 2 = u := by
  apply exists_square_root_near_one u
  simpa only [norm_two_at_two, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using h

end TwoAdic

end HGM.Core.MeyerSquare
