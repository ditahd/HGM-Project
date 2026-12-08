import HGM.Core.Meyer.OddPrime

/-! # Lifting the odd-prime binary residue criterion

A square root of the nonzero residue of `-A*B` is smooth at an odd prime.
Hensel's lemma lifts it to an actual integral p-adic square root. Multiplying
the resulting square equation by `A` supplies a binary isotropic vector.
-/

namespace HGM.Core.MeyerOddSymbol

open Polynomial HGM.Core.MeyerOddPrime

variable {p : ℕ} [hp : Fact p.Prime]

/-- For unit coefficients at an odd prime, a square residue of `-A*B`
gives an actual binary isotropic vector whose second coordinate is a unit. -/
theorem binary_isotropic_of_residue_square (hodd : p ≠ 2)
    (A B : ℤ_[p]) (ha : IsUnit A) (hb : IsUnit B)
    (hs : IsSquare (-PadicInt.toZMod A * PadicInt.toZMod B)) :
    ∃ x y : ℤ_[p], IsUnit y ∧ A * x ^ 2 + B * y ^ 2 = 0 := by
  obtain ⟨r, hr⟩ := hs.exists_sq
  have hA : PadicInt.toZMod A ≠ 0 := (ha.map PadicInt.toZMod).ne_zero
  have hB : PadicInt.toZMod B ≠ 0 := (hb.map PadicInt.toZMod).ne_zero
  have hr0 : r ≠ 0 := by
    intro hz
    apply mul_ne_zero (neg_ne_zero.mpr hA) hB
    simpa only [hz, zero_pow (by decide : 2 ≠ 0)] using hr
  obtain ⟨x0, hx0⟩ := ZMod.ringHom_surjective PadicInt.toZMod r
  have hx0unit : IsUnit x0 :=
    (residue_ne_zero_iff_isUnit x0).mp (by rwa [hx0])
  have hres : r ^ 2 + PadicInt.toZMod A * PadicInt.toZMod B = 0 := by
    rw [← hr]
    ring
  let F : Polynomial ℤ_[p] := X ^ 2 + C (A * B)
  have hF0 : F.aeval x0 = x0 ^ 2 + A * B := by simp [F]
  have hFres : PadicInt.toZMod (F.aeval x0) = 0 := by
    rw [hF0]
    simpa only [map_add, map_mul, map_pow, hx0] using hres
  have hFsmall : ‖F.aeval x0‖ < 1 :=
    (residue_eq_zero_iff_norm_lt_one _).mp hFres
  have hdF : F.derivative = C 2 * X := by
    dsimp only [F]
    rw [derivative_add, derivative_X_sq, derivative_C, add_zero]
  have hdF0 : F.derivative.aeval x0 = 2 * x0 := by
    rw [hdF]
    simp
  have hdFnorm : ‖F.derivative.aeval x0‖ = 1 := by
    rw [hdF0, norm_mul, norm_two_eq_one hodd, PadicInt.isUnit_iff.mp hx0unit, mul_one]
  have hHensel : ‖F.aeval x0‖ < ‖F.derivative.aeval x0‖ ^ 2 := by
    simpa only [hdFnorm, one_pow] using hFsmall
  obtain ⟨x, hx, _, _, _⟩ := hensels_lemma (p := p) (F := F) (a := x0) hHensel
  refine ⟨x, A, ha, ?_⟩
  have hroot : x ^ 2 + A * B = 0 := by simpa [F] using hx
  linear_combination A * hroot

end HGM.Core.MeyerOddSymbol
