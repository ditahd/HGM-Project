import HGM.Core.Meyer.TwoAdic
import HGM.Core.Meyer.TwoAdicSymbolResidues
import Mathlib.Algebra.BigOperators.Fin

/-! # Genuine Hensel lifting of normalized two-adic ternary zeros -/

noncomputable section

namespace HGM.Core.MeyerTwoAdicSymbol

open Polynomial
open scoped BigOperators
open HGM.Core.MeyerTwoAdic

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Modulus 32 covers a derivative whose norm is as small as one quarter. -/
theorem lift_diagonal_zero_mod32 {ι : Type*} [Fintype ι]
    (a x : ι → ℤ_[2]) (j : ι)
    (haj : (1 / 2 : ℝ) ≤ ‖a j‖) (hxj : IsUnit (x j))
    (hres : PadicInt.toZModPow 5 (∑ i, a i * x i ^ 2) = 0) :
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
  have hsmall : ‖F.aeval (x j)‖ ≤ (1 / 32 : ℝ) := by
    have hh := (toZModPow_eq_zero_iff_norm_le 5 (F.aeval (x j))).mp
      (by rw [hFbase]; exact hres)
    norm_num at hh
    exact hh
  have hxjnorm : ‖x j‖ = 1 := PadicInt.isUnit_iff.mp hxj
  have hdFnorm : ‖F.derivative.aeval (x j)‖ = (1 / 2 : ℝ) * ‖a j‖ := by
    rw [hFderiv, norm_mul, norm_mul, norm_two, hxjnorm, mul_one]
  have hdlo : (1 / 4 : ℝ) ≤ ‖F.derivative.aeval (x j)‖ := by
    rw [hdFnorm]
    linarith
  have hdhi : ‖F.derivative.aeval (x j)‖ ≤ (1 / 2 : ℝ) := by
    rw [hdFnorm]
    have hh := (a j).property
    change ‖a j‖ ≤ 1 at hh
    linarith
  have hHensel : ‖F.aeval (x j)‖ < ‖F.derivative.aeval (x j)‖ ^ 2 := by
    nlinarith
  obtain ⟨z, hz, hzclose, _, _⟩ :=
    hensels_lemma (p := 2) (F := F) (a := x j) hHensel
  have hzclose' : ‖z - x j‖ < 1 := by linarith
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

/-- The actual integral coefficient represented by a valuation parity and
an odd residue representative. -/
def integralCoefficient (α : Fin 2) (u : Fin 4) : ℤ_[2] :=
  2 ^ α.val * (oddRepresentative u : ℤ_[2])

theorem norm_oddRepresentative (u : Fin 4) :
    ‖(oddRepresentative u : ℤ_[2])‖ = 1 := by
  apply PadicInt.norm_natCast_eq_one_iff.mpr
  fin_cases u <;> norm_num [oddRepresentative] <;> decide

theorem norm_integralCoefficient (α : Fin 2) (u : Fin 4) :
    ‖integralCoefficient α u‖ = (1 / 2 : ℝ) ^ α.val := by
  rw [integralCoefficient, norm_mul, norm_pow, norm_two, norm_oddRepresentative, mul_one]

theorem norm_integralCoefficient_lower (α : Fin 2) (u : Fin 4) :
    (1 / 2 : ℝ) ≤ ‖integralCoefficient α u‖ := by
  rw [norm_integralCoefficient]
  fin_cases α <;> norm_num

@[simp] theorem residue_integralCoefficient (α : Fin 2) (u : Fin 4) :
    PadicInt.toZModPow 5 (integralCoefficient α u) = residueCoefficient α u := by
  simp [integralCoefficient, residueCoefficient, map_ofNat]

/-- Every classified finite zero lifts to an actual primitive integral zero. -/
theorem integral_solution_of_residue_soluble (α β : Fin 2) (u v : Fin 4)
    (h : ResidueSoluble α β u v) :
    ∃ x y z : ℤ_[2], (IsUnit x ∨ IsUnit y ∨ IsUnit z) ∧
      z ^ 2 = integralCoefficient α u * x ^ 2 + integralCoefficient β v * y ^ 2 := by
  classical
  obtain ⟨x, y, z, hone, hzero⟩ := exists_natural_zero_mod32 α β u v h
  let a : Fin 3 → ℤ_[2] := ![-integralCoefficient α u, -integralCoefficient β v, 1]
  let w : Fin 3 → ℤ_[2] := ![(x : ℤ_[2]), (y : ℤ_[2]), (z : ℤ_[2])]
  have hres : PadicInt.toZModPow 5 (∑ i, a i * w i ^ 2) = 0 := by
    simp [a, w, Fin.sum_univ_three, integralCoefficient, map_ofNat]
    simp only [residueCoefficient] at hzero
    linear_combination hzero
  have hj : ∃ j : Fin 3, w j = 1 := by
    rcases hone with h | h | h
    · exact ⟨0, by simp [w, h]⟩
    · exact ⟨1, by simp [w, h]⟩
    · exact ⟨2, by simp [w, h]⟩
  obtain ⟨j, hj⟩ := hj
  have ha : (1 / 2 : ℝ) ≤ ‖a j‖ := by
    fin_cases j
    · simpa [a] using norm_integralCoefficient_lower α u
    · simpa [a] using norm_integralCoefficient_lower β v
    · norm_num [a]
  obtain ⟨q, hqunit, hqzero, _⟩ := lift_diagonal_zero_mod32 a w j ha
    (by rw [hj]; exact isUnit_one) hres
  refine ⟨q 0, q 1, q 2, ?_, ?_⟩
  · fin_cases j
    · exact Or.inl hqunit
    · exact Or.inr (Or.inl hqunit)
    · exact Or.inr (Or.inr hqunit)
  · simp [a, Fin.sum_univ_three] at hqzero
    linear_combination hqzero

end HGM.Core.MeyerTwoAdicSymbol
