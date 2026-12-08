import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Odd-prime local isotropy for three unit coefficients

A residue solution with third coordinate one is lifted by Hensel's lemma,
using the unit derivative `2*c`. The conclusion is an actual integral
p-adic solution, with a unit third coordinate congruent to one.

This is not a rational local-to-global theorem, and does not treat p = 2.
-/

namespace HGM.Core.MeyerOddPrime

open Polynomial

/-- A finite field of odd cardinality represents every element as
`a*x²+b*y²`, provided both coefficients are nonzero. -/
theorem finite_field_ternary {K : Type*} [Field K] [Fintype K]
    (hodd : Fintype.card K % 2 = 1) (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : K, a * x ^ 2 + b * y ^ 2 + c = 0 := by
  let f : K[X] := C a * X ^ 2
  let g : K[X] := C b * X ^ 2 + C 0 * X + C c
  have hf : f.degree = 2 := degree_C_mul_X_pow 2 ha
  have hg : g.degree = 2 := degree_quadratic hb
  obtain ⟨x, y, hxy⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  refine ⟨x, y, ?_⟩
  simpa [f, g, add_assoc] using hxy

variable {p : ℕ} [hp : Fact p.Prime]

/-- The ternary residue solution is smooth in its third coordinate. -/
theorem residue_smooth_ternary (hodd : p ≠ 2)
    (a b c : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ x y : ZMod p, a * x ^ 2 + b * y ^ 2 + c = 0 ∧ 2 * c ≠ 0 := by
  have hcard : Fintype.card (ZMod p) % 2 = 1 := by
    simpa using (hp.out.eq_two_or_odd.resolve_left hodd)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdvd)
  obtain ⟨x, y, hxy⟩ := finite_field_ternary hcard a b c ha hb
  exact ⟨x, y, hxy, mul_ne_zero htwo hc⟩

/-- Vanishing in the actual residue map means strictly subunit norm. -/
theorem residue_eq_zero_iff_norm_lt_one (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]

/-- Units are exactly the integral p-adic elements with nonzero residue. -/
theorem residue_ne_zero_iff_isUnit (x : ℤ_[p]) :
    PadicInt.toZMod x ≠ 0 ↔ IsUnit x := by
  constructor
  · intro hx
    by_contra hunit
    exact hx ((residue_eq_zero_iff_norm_lt_one x).mpr (PadicInt.not_isUnit_iff.mp hunit))
  · intro hx
    exact (hx.map PadicInt.toZMod).ne_zero

/-- At an odd prime, the factor two in the derivative is a p-adic unit. -/
theorem norm_two_eq_one (hodd : p ≠ 2) : ‖(2 : ℤ_[p])‖ = 1 := by
  exact PadicInt.norm_natCast_eq_one_iff.mpr
    (Nat.coprime_two_right.mpr (hp.out.odd_of_ne_two hodd))

/-- Three unit coefficients over the odd-prime p-adic integers have a
nonzero isotropic vector. Its third coordinate is a unit congruent to one.
The proof uses the actual residue map and the actual Hensel lifting theorem. -/
theorem unit_ternary_isotropic (hodd : p ≠ 2)
    (a b c : ℤ_[p]) (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) :
    ∃ x y z : ℤ_[p], PadicInt.toZMod z = 1 ∧ IsUnit z ∧
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = 0 := by
  obtain ⟨xb, yb, hres, hsmooth⟩ := residue_smooth_ternary hodd
    (PadicInt.toZMod a) (PadicInt.toZMod b) (PadicInt.toZMod c)
    ((ha.map PadicInt.toZMod).ne_zero) ((hb.map PadicInt.toZMod).ne_zero)
    ((hc.map PadicInt.toZMod).ne_zero)
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective PadicInt.toZMod xb
  obtain ⟨y, hy⟩ := ZMod.ringHom_surjective PadicInt.toZMod yb
  let F : Polynomial ℤ_[p] := C c * X ^ 2 + C (a * x ^ 2 + b * y ^ 2)
  have hF1 : F.aeval (1 : ℤ_[p]) = a * x ^ 2 + b * y ^ 2 + c := by
    simp [F]
    ring
  have hdF : F.derivative = C (c * 2) * X := by
    dsimp only [F]
    rw [derivative_add, derivative_C_mul_X_sq, derivative_C, add_zero]
  have hdF1 : F.derivative.aeval (1 : ℤ_[p]) = 2 * c := by
    rw [hdF]
    simp
    ring
  have hFres : PadicInt.toZMod (F.aeval (1 : ℤ_[p])) = 0 := by
    rw [hF1]
    simpa only [map_add, map_mul, map_pow, hx, hy] using hres
  have hFsmall : ‖F.aeval (1 : ℤ_[p])‖ < 1 :=
    (residue_eq_zero_iff_norm_lt_one _).mp hFres
  have hdFnorm : ‖F.derivative.aeval (1 : ℤ_[p])‖ = 1 := by
    rw [hdF1, norm_mul, norm_two_eq_one hodd, PadicInt.isUnit_iff.mp hc, mul_one]
  have hHensel : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    simpa only [hdFnorm, one_pow] using hFsmall
  obtain ⟨z, hz, hzclose, _, _⟩ := hensels_lemma (p := p) (F := F) (a := (1 : ℤ_[p])) hHensel
  have hzsmall : ‖z - 1‖ < 1 := by simpa only [hdFnorm] using hzclose
  have hzres : PadicInt.toZMod z = 1 := by
    have hzero := (residue_eq_zero_iff_norm_lt_one _).mpr hzsmall
    simpa only [map_sub, map_one, sub_eq_zero] using hzero
  have hzunit : IsUnit z := (residue_ne_zero_iff_isUnit z).mp (by rw [hzres]; exact one_ne_zero)
  refine ⟨x, y, z, hzres, hzunit, ?_⟩
  have hzeq : c * z ^ 2 + (a * x ^ 2 + b * y ^ 2) = 0 := by simpa [F] using hz
  linear_combination hzeq

end HGM.Core.MeyerOddPrime
