import HGM.Core.Meyer.TwoAdicSymbol
import HGM.Core.Meyer.HilbertLegendre

/-! # The explicit two-adic Hilbert sign of signed squarefree integers -/

namespace HGM.Core.MeyerTwoAdicSymbol

open HGM.Core.MeyerHilbert

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- On signed squarefree integer coefficients the arithmetic formula is
equivalent to an actual nonzero solution over the two-adic field. -/
theorem integer_ternary_soluble_iff (a b : ℤ) (ha : Squarefree a) (hb : Squarefree b) :
    TernarySoluble (a : ℚ_[2]) (b : ℚ_[2]) ↔ integerTwoAdicSign a b = 1 := by
  let α : Fin 2 := ⟨parity 2 a, by have h := parity_le_one 2 a; omega⟩
  let β : Fin 2 := ⟨parity 2 b, by have h := parity_le_one 2 b; omega⟩
  have hα : (2 : ℚ_[2]) ^ α.val * (unitPart 2 a : ℚ_[2]) = (a : ℚ_[2]) := by
    exact_mod_cast pow_parity_mul_unitPart 2 a
  have hβ : (2 : ℚ_[2]) ^ β.val * (unitPart 2 b : ℚ_[2]) = (b : ℚ_[2]) := by
    exact_mod_cast pow_parity_mul_unitPart 2 b
  simpa only [hα, hβ, integerTwoAdicSign, α, β] using
    ternary_soluble_iff_sign_of_odd_integers α β (unitPart 2 a) (unitPart 2 b)
      (Int.odd_iff.mp (unitPart_two_odd a ha)) (Int.odd_iff.mp (unitPart_two_odd b hb))

end HGM.Core.MeyerTwoAdicSymbol
