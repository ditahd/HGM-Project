import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Two-adic lifting for diagonal quadratic forms

A primitive zero modulo eight with a unit coefficient at a unit coordinate
lifts to an actual primitive zero over the two-adic integers. This is a local
statement and supplies no rational local-to-global theorem.
-/

noncomputable section

namespace HGM.Core.MeyerTwoAdic

open Polynomial
open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The actual finite quotient map detects the norm bound needed by Hensel. -/
theorem toZModPow_eq_zero_iff_norm_le {p : ℕ} [Fact p.Prime]
    (n : ℕ) (x : ℤ_[p]) :
    PadicInt.toZModPow n x = 0 ↔ ‖x‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow,
    PadicInt.norm_le_pow_iff_mem_span_pow]

/-- In the two-adic norm, the derivative factor two has norm one half. -/
theorem norm_two : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by
  simpa using (PadicInt.norm_p (p := 2))

/-- Lift a diagonal zero modulo eight by varying one unit coordinate whose
coefficient is a unit. Every other coordinate is preserved. -/
theorem lift_diagonal_zero_mod8 {ι : Type*} [Fintype ι]
    (a x : ι → ℤ_[2]) (j : ι) (haj : IsUnit (a j)) (hxj : IsUnit (x j))
    (hres : PadicInt.toZModPow 3 (∑ i, a i * x i ^ 2) = 0) :
    ∃ y : ι → ℤ_[2], IsUnit (y j) ∧ (∑ i, a i * y i ^ 2) = 0 ∧
      ∀ i, i ≠ j → y i = x i := by
  classical
  let B : ℤ_[2] := ∑ i ∈ Finset.univ.erase j, a i * x i ^ 2
  let F : Polynomial ℤ_[2] := C (a j) * X ^ 2 + C B
  have hFeval (t : ℤ_[2]) : F.aeval t = a j * t ^ 2 + B := by simp [F]
  have hFderiv (t : ℤ_[2]) : F.derivative.aeval t = 2 * a j * t := by
    simp [F]
    ring
  have hFbase : F.aeval (x j) = ∑ i, a i * x i ^ 2 := by
    rw [hFeval]
    exact Finset.add_sum_erase Finset.univ (fun i => a i * x i ^ 2) (by simp)
  have hsmall : ‖F.aeval (x j)‖ ≤ (1 / 8 : ℝ) := by
    have hh := (toZModPow_eq_zero_iff_norm_le 3 (F.aeval (x j))).mp
      (by rw [hFbase]; exact hres)
    norm_num at hh
    exact hh
  have hajnorm : ‖a j‖ = 1 := PadicInt.isUnit_iff.mp haj
  have hxjnorm : ‖x j‖ = 1 := PadicInt.isUnit_iff.mp hxj
  have hdFnorm : ‖F.derivative.aeval (x j)‖ = (1 / 2 : ℝ) := by
    rw [hFderiv, norm_mul, norm_mul, norm_two, hajnorm, hxjnorm]
    norm_num
  have hHensel : ‖F.aeval (x j)‖ < ‖F.derivative.aeval (x j)‖ ^ 2 := by
    rw [hdFnorm]
    exact lt_of_le_of_lt hsmall (by norm_num)
  obtain ⟨z, hz, hzclose, _, _⟩ :=
    hensels_lemma (p := 2) (F := F) (a := x j) hHensel
  have hzclose' : ‖z - x j‖ < 1 := by
    rw [hdFnorm] at hzclose
    linarith
  have hznorm : ‖z‖ = 1 := by
    have hh : ‖z‖ = ‖-(x j)‖ := PadicInt.norm_eq_of_norm_add_lt_right
      (by simpa only [sub_eq_add_neg, norm_neg, hxjnorm] using hzclose')
    simpa only [norm_neg, hxjnorm] using hh
  refine ⟨Function.update x j z, ?_, ?_, ?_⟩
  · simpa only [Function.update_self] using PadicInt.isUnit_iff.mpr hznorm
  · have hsum : (∑ i, a i * (Function.update x j z i) ^ 2) = a j * z ^ 2 + B := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun i => a i * (Function.update x j z i) ^ 2) (a := j) (by simp)]
      simp only [Function.update_self]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsum]
    exact (hFeval z).symm.trans hz
  · intro i hij
    exact Function.update_of_ne hij z x

/-- The lifted vector is nonzero because its selected coordinate is a unit. -/
theorem nonzero_isotropic_of_zero_mod8 {ι : Type*} [Fintype ι]
    (a x : ι → ℤ_[2]) (j : ι) (haj : IsUnit (a j)) (hxj : IsUnit (x j))
    (hres : PadicInt.toZModPow 3 (∑ i, a i * x i ^ 2) = 0) :
    ∃ y : ι → ℤ_[2], y ≠ 0 ∧ (∑ i, a i * y i ^ 2) = 0 := by
  obtain ⟨y, hyunit, hyzero, _⟩ := lift_diagonal_zero_mod8 a x j haj hxj hres
  refine ⟨y, ?_, hyzero⟩
  intro hy
  exact hyunit.ne_zero (by simp only [hy, Pi.zero_apply])

end HGM.Core.MeyerTwoAdic
