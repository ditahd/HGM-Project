import HGM.Core.Meyer.TwoAdicSymbolLift
import HGM.Core.Meyer.TwoAdicSymbolNormalize
import HGM.Core.Meyer.TwoAdicSymbolSquareclass
import HGM.Core.Meyer.Square

/-!
# Actual two-adic ternary isotropy and the explicit symbol

The normalized criterion is proved in both directions: Hensel lifts the
finite residue zero, while a maximal coordinate normalizes any actual zero
to a primitive integral zero.
-/

noncomputable section

namespace HGM.Core.MeyerTwoAdicSymbol

open HGM.Core.MeyerHilbert

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Solubility means an actual nonzero two-adic ternary vector. -/
def TernarySoluble (a b : ℚ_[2]) : Prop :=
  ∃ x y z : ℚ_[2], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2

/-- The field coefficient belonging to a valuation parity and odd residue. -/
def localCoefficient (α : Fin 2) (u : Fin 4) : ℚ_[2] :=
  2 ^ α.val * (oddRepresentative u : ℚ_[2])

@[simp] theorem coe_integralCoefficient (α : Fin 2) (u : Fin 4) :
    (integralCoefficient α u : ℚ_[2]) = localCoefficient α u := by
  simp only [integralCoefficient, localCoefficient, PadicInt.coe_mul, PadicInt.coe_pow,
    PadicInt.coe_natCast, show ((2 : ℤ_[2]) : ℚ_[2]) = 2 from rfl]

/-- The finite residue criterion is equivalent to actual local solubility. -/
theorem normalized_ternary_soluble_iff_sign (α β : Fin 2) (u v : Fin 4) :
    TernarySoluble (localCoefficient α u) (localCoefficient β v) ↔
      twoAdicSign α.val β.val (oddRepresentative u) (oddRepresentative v) = 1 := by
  rw [← residue_soluble_iff_sign]
  constructor
  · rintro ⟨x, y, z, hnonzero, hrel⟩
    obtain ⟨x', y', z', hone, hzero⟩ := exists_integral_ternary_solution
      (integralCoefficient α u) (integralCoefficient β v) x y z hnonzero
      (by simpa only [coe_integralCoefficient] using hrel)
    apply residue_soluble_of_zero α β u v
      (PadicInt.toZModPow 5 x') (PadicInt.toZModPow 5 y') (PadicInt.toZModPow 5 z')
    · rcases hone with h | h | h
      · exact Or.inl (by rw [h, map_one])
      · exact Or.inr (Or.inl (by rw [h, map_one]))
      · exact Or.inr (Or.inr (by rw [h, map_one]))
    · simpa only [map_add, map_mul, map_pow, residue_integralCoefficient] using
        congrArg (PadicInt.toZModPow 5) hzero
  · intro h
    obtain ⟨x, y, z, hnonzero, hzero⟩ := integral_solution_of_residue_soluble α β u v h
    refine ⟨(x : ℚ_[2]), (y : ℚ_[2]), (z : ℚ_[2]), ?_, ?_⟩
    · rcases hnonzero with h | h | h
      · exact Or.inl (PadicInt.coe_ne_zero.mpr h.ne_zero)
      · exact Or.inr (Or.inl (PadicInt.coe_ne_zero.mpr h.ne_zero))
      · exact Or.inr (Or.inr (PadicInt.coe_ne_zero.mpr h.ne_zero))
    · simpa only [map_add, map_mul, map_pow, PadicInt.Coe.ringHom_apply,
        coe_integralCoefficient] using congrArg PadicInt.Coe.ringHom hzero

/-- Multiplying either coefficient by a nonzero square preserves actual
ternary solubility. -/
theorem ternary_soluble_square_mul_iff (a b r s : ℚ_[2]) (hr : r ≠ 0) (hs : s ≠ 0) :
    TernarySoluble (a * r ^ 2) (b * s ^ 2) ↔ TernarySoluble a b := by
  constructor
  · rintro ⟨x, y, z, hnonzero, hzero⟩
    refine ⟨r * x, s * y, z, ?_, ?_⟩
    · rcases hnonzero with h | h | h
      · exact Or.inl (mul_ne_zero hr h)
      · exact Or.inr (Or.inl (mul_ne_zero hs h))
      · exact Or.inr (Or.inr h)
    · calc
        z ^ 2 = (a * r ^ 2) * x ^ 2 + (b * s ^ 2) * y ^ 2 := hzero
        _ = a * (r * x) ^ 2 + b * (s * y) ^ 2 := by ring
  · rintro ⟨x, y, z, hnonzero, hzero⟩
    refine ⟨x / r, y / s, z, ?_, ?_⟩
    · rcases hnonzero with h | h | h
      · exact Or.inl (div_ne_zero h hr)
      · exact Or.inr (Or.inl (div_ne_zero h hs))
      · exact Or.inr (Or.inr h)
    · calc
        z ^ 2 = a * x ^ 2 + b * y ^ 2 := hzero
        _ = (a * r ^ 2) * (x / r) ^ 2 + (b * s ^ 2) * (y / s) ^ 2 := by
          field_simp

/-- The explicit formula is the actual ternary criterion for arbitrary odd
integer unit parts and valuation parities zero or one. -/
theorem ternary_soluble_iff_sign_of_odd_integers (α β : Fin 2) (u v : ℤ)
    (hu : u % 2 = 1) (hv : v % 2 = 1) :
    TernarySoluble ((2 : ℚ_[2]) ^ α.val * (u : ℚ_[2]))
      ((2 : ℚ_[2]) ^ β.val * (v : ℚ_[2])) ↔ twoAdicSign α.val β.val u v = 1 := by
  obtain ⟨i, hi⟩ := exists_oddRepresentative u hu
  obtain ⟨j, hj⟩ := exists_oddRepresentative v hv
  obtain ⟨r, hr, hur⟩ := exists_square_factor_of_representative u i hi
  obtain ⟨s, hs, hvs⟩ := exists_square_factor_of_representative v j hj
  have ha : (2 : ℚ_[2]) ^ α.val * (u : ℚ_[2]) = localCoefficient α i * r ^ 2 := by
    rw [hur]
    simp only [localCoefficient, mul_assoc]
  have hb : (2 : ℚ_[2]) ^ β.val * (v : ℚ_[2]) = localCoefficient β j * s ^ 2 := by
    rw [hvs]
    simp only [localCoefficient, mul_assoc]
  rw [ha, hb, ternary_soluble_square_mul_iff _ _ r s hr hs,
    normalized_ternary_soluble_iff_sign,
    twoAdicSign_eq_of_representatives α.val β.val u v i j hi hj]

end HGM.Core.MeyerTwoAdicSymbol
