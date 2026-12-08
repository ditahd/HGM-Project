import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Square rescaling of local quadratic coefficients

Multiplying coordinates by powers of the uniformizer normalizes each
nonzero coefficient to valuation zero or one. A common scalar allows either
parity to be chosen as the unit parity. This is elementary local preparation,
not a local-to-global theorem or a proof of Meyer.
-/

noncomputable section

namespace HGM.Core.MeyerValuation

variable {p : ℕ} [Fact p.Prime]

/-- The coordinate rescaling exponent for a selected common parity. -/
def scaleExponent (a : ℚ_[p]) (s : ℤ) : ℤ := -((a.valuation - s) / 2)

/-- A diagonal coefficient after square coordinate rescaling and one common
nonzero scalar multiplication of the form. -/
def normalizedCoefficient (a : ℚ_[p]) (s : ℤ) : ℚ_[p] :=
  (p : ℚ_[p]) ^ (-s) * a * ((p : ℚ_[p]) ^ scaleExponent a s) ^ 2

theorem uniformizer_ne_zero : (p : ℚ_[p]) ≠ 0 := by
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem normalizedCoefficient_ne_zero {a : ℚ_[p]} (ha : a ≠ 0) (s : ℤ) :
    normalizedCoefficient a s ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ uniformizer_ne_zero) ha)
    (pow_ne_zero _ (zpow_ne_zero _ uniformizer_ne_zero))

/-- The new valuation is precisely the original valuation's selected parity. -/
theorem valuation_normalizedCoefficient {a : ℚ_[p]} (ha : a ≠ 0) (s : ℤ) :
    (normalizedCoefficient a s).valuation = (a.valuation - s) % 2 := by
  unfold normalizedCoefficient
  rw [Padic.valuation_mul
    (mul_ne_zero (zpow_ne_zero _ uniformizer_ne_zero) ha)
    (pow_ne_zero _ (zpow_ne_zero _ uniformizer_ne_zero)),
    Padic.valuation_mul (zpow_ne_zero _ uniformizer_ne_zero) ha]
  simp only [Padic.valuation_pow, Padic.valuation_zpow, Padic.valuation_p,
    mul_one, scaleExponent]
  omega

/-- The normalized coefficient is an actual p-adic integer. -/
def integralCoefficient (a : ℚ_[p]) (ha : a ≠ 0) (s : ℤ) : ℤ_[p] :=
  ⟨normalizedCoefficient a s, (Padic.norm_le_one_iff_val_nonneg _).mpr (by
    rw [valuation_normalizedCoefficient ha]
    omega)⟩

@[simp] theorem coe_integralCoefficient (a : ℚ_[p]) (ha : a ≠ 0) (s : ℤ) :
    (integralCoefficient a ha s : ℚ_[p]) = normalizedCoefficient a s := rfl

theorem integralCoefficient_ne_zero (a : ℚ_[p]) (ha : a ≠ 0) (s : ℤ) :
    integralCoefficient a ha s ≠ 0 := by
  intro h
  exact normalizedCoefficient_ne_zero ha s (by
    exact congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) h)

/-- Coefficients of the selected parity become units. -/
theorem isUnit_integralCoefficient (a : ℚ_[p]) (ha : a ≠ 0) (s : ℤ)
    (hparity : (a.valuation - s) % 2 = 0) : IsUnit (integralCoefficient a ha s) := by
  apply PadicInt.isUnit_iff.mpr
  change ‖normalizedCoefficient a s‖ = 1
  rw [Padic.norm_eq_zpow_neg_valuation (normalizedCoefficient_ne_zero ha s),
    valuation_normalizedCoefficient ha s, hparity]
  simp

/-- Every other normalized coefficient is the uniformizer times a unit. -/
theorem integralCoefficient_eq_uniformizer_mul_unit (a : ℚ_[p]) (ha : a ≠ 0)
    (s : ℤ) (hparity : (a.valuation - s) % 2 = 1) :
    ∃ u : ℤ_[p]ˣ, integralCoefficient a ha s = (p : ℤ_[p]) * (u : ℤ_[p]) := by
  let b := integralCoefficient a ha s
  have hb : b ≠ 0 := integralCoefficient_ne_zero a ha s
  have hv : b.valuation = 1 := by
    have h := valuation_normalizedCoefficient ha s
    change (b : ℚ_[p]).valuation = _ at h
    rw [PadicInt.valuation_coe, hparity] at h
    exact_mod_cast h
  refine ⟨PadicInt.unitCoeff hb, ?_⟩
  have h := PadicInt.unitCoeff_spec hb
  simpa only [hv, pow_one, mul_comm] using h

/-- Five integers always have a parity attained at least three times. -/
theorem exists_majority_parity (v : Fin 5 → ℤ) :
    ∃ s : ℤ, (s = 0 ∨ s = 1) ∧
      3 ≤ (Finset.univ.filter fun i => (v i - s) % 2 = 0).card := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (p := fun i : Fin 5 => v i % 2 = 0)
  by_cases h : 3 ≤ (Finset.univ.filter fun i : Fin 5 => v i % 2 = 0).card
  · exact ⟨0, Or.inl rfl, by simpa using h⟩
  · refine ⟨1, Or.inr rfl, ?_⟩
    have heq : (Finset.univ.filter fun i : Fin 5 => ¬v i % 2 = 0) =
        (Finset.univ.filter fun i : Fin 5 => (v i - 1) % 2 = 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [heq] at hsum
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    omega

end HGM.Core.MeyerValuation
