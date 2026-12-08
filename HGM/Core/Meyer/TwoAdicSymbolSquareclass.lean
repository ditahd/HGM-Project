import HGM.Core.Meyer.Square
import HGM.Core.Meyer.TwoAdicSymbolResidues
import Mathlib.Tactic

/-! # Actual square factors for odd integer representatives over the two-adic field -/

noncomputable section

namespace HGM.Core.MeyerTwoAdicSymbol

open HGM.Core.MeyerHilbert
open HGM.Core.MeyerSquare

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- An odd integer has one of the four chosen residues modulo eight. -/
theorem exists_oddRepresentative (u : ℤ) (hu : u % 2 = 1) :
    ∃ i : Fin 4, u % 8 = (oddRepresentative i : ℤ) := by
  have hlo := Int.emod_nonneg u (by norm_num : (8 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos u (by norm_num : (0 : ℤ) < 8)
  have hcases : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  rcases hcases with h | h | h | h
  · exact ⟨0, by simpa [oddRepresentative] using h⟩
  · exact ⟨1, by simpa [oddRepresentative] using h⟩
  · exact ⟨2, by simpa [oddRepresentative] using h⟩
  · exact ⟨3, by simpa [oddRepresentative] using h⟩

/-- Replacing an odd integer by its residue representative preserves the
explicit formula, including negative integers. -/
theorem twoAdicSign_eq_of_representatives (α β : ℕ) (u v : ℤ) (i j : Fin 4)
    (hu : u % 8 = (oddRepresentative i : ℤ))
    (hv : v % 8 = (oddRepresentative j : ℤ)) :
    twoAdicSign α β u v = twoAdicSign α β (oddRepresentative i) (oddRepresentative j) := by
  have hui : (oddRepresentative i : ℤ) % 8 = oddRepresentative i := by
    fin_cases i <;> norm_num [oddRepresentative]
  have hvj : (oddRepresentative j : ℤ) % 8 = oddRepresentative j := by
    fin_cases j <;> norm_num [oddRepresentative]
  have hu4 : u % 4 = (oddRepresentative i : ℤ) % 4 := by omega
  have hv4 : v % 4 = (oddRepresentative j : ℤ) % 4 := by omega
  simp only [twoAdicSign, epsilon, omega, hu4, hv4, hu, hv, hui, hvj]

/-- A congruence modulo eight yields an actual nonzero two-adic square
factor, by the checked square-neighborhood Hensel theorem. -/
theorem exists_square_factor_of_representative (u : ℤ) (i : Fin 4)
    (hu : u % 8 = (oddRepresentative i : ℤ)) :
    ∃ r : ℚ_[2], r ≠ 0 ∧ (u : ℚ_[2]) = (oddRepresentative i : ℚ_[2]) * r ^ 2 := by
  have hdvd : (8 : ℤ) ∣ u - (oddRepresentative i : ℤ) := by
    apply Int.dvd_of_emod_eq_zero
    have hi : (oddRepresentative i : ℤ) % 8 = oddRepresentative i := by
      fin_cases i <;> norm_num [oddRepresentative]
    omega
  obtain ⟨k, hk⟩ := hdvd
  have hcast : (u : ℚ_[2]) - (oddRepresentative i : ℚ_[2]) = 8 * (k : ℚ_[2]) := by
    exact_mod_cast hk
  have hkbound : ‖(k : ℚ_[2])‖ ≤ 1 := PadicInt.norm_le_one (k : ℤ_[2])
  have h8 : ‖(8 : ℚ_[2])‖ = (1 / 8 : ℝ) := by
    rw [show (8 : ℚ_[2]) = 2 ^ 3 by norm_num, norm_pow, norm_two_at_two]
    norm_num
  have hsmall : ‖(u : ℚ_[2]) - (oddRepresentative i : ℚ_[2])‖ ≤ (1 / 8 : ℝ) := by
    rw [hcast, norm_mul, h8]
    linarith
  have hrepnorm : ‖(oddRepresentative i : ℚ_[2])‖ = 1 := by
    apply PadicInt.norm_natCast_eq_one_iff.mpr
    fin_cases i <;> norm_num [oddRepresentative]
  apply exists_square_factor_of_close (u : ℚ_[2]) (oddRepresentative i : ℚ_[2])
    (by intro h; rw [h, norm_zero] at hrepnorm; norm_num at hrepnorm)
  rw [hrepnorm, norm_two_at_two]
  linarith

end HGM.Core.MeyerTwoAdicSymbol
