import HGM.Core.Meyer.OddSymbolCases
import HGM.Core.Meyer.HilbertLegendre

/-!
# The odd-place sign formula equals actual p-adic solubility

The four proved local cases identify the explicit arithmetic sign with
an actual nonzero p-adic solution. The signed squarefree specialization
uses exact integer factorization into a prime power and its unit part.
-/

namespace HGM.Core.MeyerOddSymbol

open HGM.Core.MeyerOddPrime HGM.Core.MeyerHilbert

variable {p : ℕ} [hp : Fact p.Prime]

/-- The explicit odd-prime formula is positive exactly when the
corresponding normalized p-adic ternary equation has a nonzero solution. -/
theorem hilbertPositive_pow_iff_oddSign (hodd : p ≠ 2)
    (α β : ℕ) (hα : α ≤ 1) (hβ : β ≤ 1) (u v : ℤ)
    (hu : (u : ZMod p) ≠ 0) (hv : (v : ZMod p) ≠ 0) :
    HilbertPositive ((p : ℚ_[p]) ^ α * (u : ℚ_[p]))
      ((p : ℚ_[p]) ^ β * (v : ℚ_[p])) ↔ oddSign p α β u v = 1 := by
  have hu' : IsUnit (u : ℤ_[p]) :=
    (residue_ne_zero_iff_isUnit _).mp (by simpa only [map_intCast] using hu)
  have hv' : IsUnit (v : ℤ_[p]) :=
    (residue_ne_zero_iff_isUnit _).mp (by simpa only [map_intCast] using hv)
  have hα' : α = 0 ∨ α = 1 := by omega
  have hβ' : β = 0 ∨ β = 1 := by omega
  rcases hα' with rfl | rfl <;> rcases hβ' with rfl | rfl
  · simp only [pow_zero, one_mul, oddSign_zero_zero]
    exact iff_of_true (hilbertPositive_unit_unit hodd (u : ℤ_[p]) (v : ℤ_[p]) hu' hv') trivial
  · have hlocal := hilbertPositive_unit_uniformizer_iff hodd (u : ℤ_[p]) (v : ℤ_[p]) hu' hv'
    have harith := oddSign_zero_one_eq_one_iff p u v hu
    simp only [PadicInt.coe_intCast, map_intCast] at hlocal
    simpa only [pow_zero, pow_one, one_mul] using hlocal.trans harith.symm
  · have hlocal := hilbertPositive_uniformizer_unit_iff hodd (u : ℤ_[p]) (v : ℤ_[p]) hu' hv'
    have harith := oddSign_one_zero_eq_one_iff p u v hv
    simp only [PadicInt.coe_intCast, map_intCast] at hlocal
    simpa only [pow_zero, pow_one, one_mul] using hlocal.trans harith.symm
  · have hlocal := hilbertPositive_uniformizer_uniformizer_iff hodd
      (u : ℤ_[p]) (v : ℤ_[p]) hu' hv'
    have harith := oddSign_one_one_eq_one_iff p hodd u v hu hv
    simp only [PadicInt.coe_intCast, map_intCast] at hlocal
    simpa only [pow_one] using hlocal.trans harith.symm

/-- The explicit signed squarefree odd-place sign classifies the actual
ternary equation over the p-adic field. -/
theorem hilbertPositive_int_iff_integerOddSign (hodd : p ≠ 2)
    (a b : ℤ) (ha : Squarefree a) (hb : Squarefree b) :
    HilbertPositive (a : ℚ_[p]) (b : ℚ_[p]) ↔ integerOddSign p a b = 1 := by
  have hA : (p : ℚ_[p]) ^ parity p a * (unitPart p a : ℚ_[p]) = (a : ℚ_[p]) := by
    exact_mod_cast pow_parity_mul_unitPart p a
  have hB : (p : ℚ_[p]) ^ parity p b * (unitPart p b : ℚ_[p]) = (b : ℚ_[p]) := by
    exact_mod_cast pow_parity_mul_unitPart p b
  simpa only [hA, hB, integerOddSign] using
    (hilbertPositive_pow_iff_oddSign hodd (parity p a) (parity p b)
      (parity_le_one p a) (parity_le_one p b) (unitPart p a) (unitPart p b)
      (unitPart_zmod_ne_zero p hp.out a ha) (unitPart_zmod_ne_zero p hp.out b hb))

end HGM.Core.MeyerOddSymbol
