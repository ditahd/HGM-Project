import HGM.Core.Meyer.OddSymbol
import HGM.Core.Meyer.OddSymbolScale

/-!
# Actual odd-prime Hilbert solubility in the four parity cases

The predicate here asserts a nonzero p-adic solution, and the residue
conditions are proved using the ternary criterion and Hensel lifting.
No sign formula is used as a definition of solubility.
-/

namespace HGM.Core.MeyerOddSymbol

open HGM.Core.MeyerDescent

variable {p : ℕ} [hp : Fact p.Prime]

/-- Positive Hilbert solubility means an actual nonzero zero of
`z²-a*x²-b*y²` over the p-adic field. -/
def HilbertPositive (a b : ℚ_[p]) : Prop :=
  TernaryIsotropic (1 : ℚ_[p]) (-a) (-b)

theorem hilbertPositive_iff (a b : ℚ_[p]) :
    HilbertPositive a b ↔ ∃ x y z : ℚ_[p],
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2 := by
  constructor
  · rintro ⟨z, x, y, hne, hzero⟩
    refine ⟨x, y, z, ?_, ?_⟩
    · tauto
    · linear_combination hzero
  · rintro ⟨x, y, z, hne, hzero⟩
    refine ⟨z, x, y, ?_, ?_⟩
    · tauto
    · linear_combination hzero

theorem hilbertPositive_comm (a b : ℚ_[p]) :
    HilbertPositive a b ↔ HilbertPositive b a := by
  simp only [hilbertPositive_iff]
  constructor <;> rintro ⟨x, y, z, hne, hzero⟩
  · exact ⟨y, x, z, by tauto, by simpa only [add_comm] using hzero⟩
  · exact ⟨y, x, z, by tauto, by simpa only [add_comm] using hzero⟩

/-- Independent nonzero square factors do not change actual Hilbert
solubility. This supplies the square-class normalization step. -/
theorem hilbertPositive_square_scale_iff (a b s t : ℚ_[p])
    (hs : s ≠ 0) (ht : t ≠ 0) :
    HilbertPositive (a * s ^ 2) (b * t ^ 2) ↔ HilbertPositive a b := by
  simpa only [HilbertPositive, one_pow, mul_one, neg_mul] using
    (ternary_square_scale_iff 1 (-a) (-b) 1 s t one_ne_zero hs ht)

/-- Dividing a diagonal form by its first nonzero coefficient gives
the actual Hilbert equation with parameters `-B/A` and `-C/A`. -/
theorem ternaryIsotropic_iff_hilbertPositive (A B C : ℚ_[p]) (hA : A ≠ 0) :
    TernaryIsotropic A B C ↔ HilbertPositive (-B / A) (-C / A) := by
  simpa [HilbertPositive, div_eq_mul_inv, hA, mul_comm] using
    (ternary_common_scale_iff A B C A⁻¹ (inv_ne_zero hA)).symm

/-- Both valuation parities zero: every pair of units has a positive
Hilbert symbol at an odd prime. -/
theorem hilbertPositive_unit_unit (hodd : p ≠ 2)
    (u v : ℤ_[p]) (hu : IsUnit u) (hv : IsUnit v) :
    HilbertPositive (u : ℚ_[p]) (v : ℚ_[p]) := by
  exact three_unit_isotropic hodd 1 (-u) (-v) isUnit_one hu.neg hv.neg

/-- Valuation parities `(0,1)`: the residue of the first unit must be a square. -/
theorem hilbertPositive_unit_uniformizer_iff (hodd : p ≠ 2)
    (u v : ℤ_[p]) (hu : IsUnit u) (hv : IsUnit v) :
    HilbertPositive (u : ℚ_[p]) ((p : ℚ_[p]) * (v : ℚ_[p])) ↔
      IsSquare (PadicInt.toZMod u) := by
  simpa [HilbertPositive, mul_neg] using
    (unit_unit_uniformizer_isotropic_iff hodd 1 (-u) (-v) isUnit_one hu.neg hv.neg)

/-- Valuation parities `(1,0)`: the residue of the second unit must be a square. -/
theorem hilbertPositive_uniformizer_unit_iff (hodd : p ≠ 2)
    (u v : ℤ_[p]) (hu : IsUnit u) (hv : IsUnit v) :
    HilbertPositive ((p : ℚ_[p]) * (u : ℚ_[p])) (v : ℚ_[p]) ↔
      IsSquare (PadicInt.toZMod v) := by
  rw [hilbertPositive_comm]
  exact hilbertPositive_unit_uniformizer_iff hodd v u hv hu

/-- Valuation parities `(1,1)`: the negative product of the two unit
residues must be a square. -/
theorem hilbertPositive_uniformizer_uniformizer_iff (hodd : p ≠ 2)
    (u v : ℤ_[p]) (hu : IsUnit u) (hv : IsUnit v) :
    HilbertPositive ((p : ℚ_[p]) * (u : ℚ_[p]))
      ((p : ℚ_[p]) * (v : ℚ_[p])) ↔
      IsSquare (-PadicInt.toZMod u * PadicInt.toZMod v) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  change TernaryIsotropic 1 (-((p : ℚ_[p]) * (u : ℚ_[p])))
      (-((p : ℚ_[p]) * (v : ℚ_[p]))) ↔ _
  simp only [← mul_neg]
  rw [ternary_pair_scale_iff 1 (-(u : ℚ_[p])) (-(v : ℚ_[p])) (p : ℚ_[p]) hp0]
  simpa using
    (unit_unit_uniformizer_isotropic_iff hodd (-u) (-v) 1 hu.neg hv.neg isUnit_one)

end HGM.Core.MeyerOddSymbol
