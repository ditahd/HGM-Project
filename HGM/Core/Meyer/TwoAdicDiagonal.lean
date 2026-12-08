import HGM.Core.Meyer.TwoAdicNormalized
import HGM.Core.Meyer.Valuation

/-!
# Five-variable diagonal isotropy over the two-adic field

This local theorem uses square rescaling and primitive lifting modulo eight.
It is not a rational local-to-global theorem and does not prove Meyer.
-/

noncomputable section

namespace HGM.Core.MeyerTwoAdic

open scoped BigOperators Classical
open HGM.Core.MeyerValuation

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Every diagonal five-variable form with nonzero two-adic coefficients
has a nonzero two-adic isotropic vector. -/
theorem diagonal_five_isotropic (a : Fin 5 → ℚ_[2]) (ha : ∀ i, a i ≠ 0) :
    ∃ y : Fin 5 → ℚ_[2], y ≠ 0 ∧ (∑ i, a i * y i ^ 2) = 0 := by
  obtain ⟨s, _, hmajority⟩ := exists_majority_parity (fun i => (a i).valuation)
  let b : Fin 5 → ℤ_[2] := fun i => integralCoefficient (a i) (ha i) s
  have hbnorm (i : Fin 5) : IsUnit (b i) ∨
      ∃ u : ℤ_[2], IsUnit u ∧ b i = 2 * u := by
    by_cases hp : ((a i).valuation - s) % 2 = 0
    · exact Or.inl (isUnit_integralCoefficient (a i) (ha i) s hp)
    · have hp' : ((a i).valuation - s) % 2 = 1 := by omega
      obtain ⟨u, hu⟩ := integralCoefficient_eq_uniformizer_mul_unit (a i) (ha i) s hp'
      exact Or.inr ⟨u, u.isUnit, hu⟩
  have hbcount : 3 ≤ (Finset.univ.filter (fun i => IsUnit (b i))).card := by
    apply le_trans hmajority
    apply Finset.card_le_card
    intro i hi
    have hp := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isUnit_integralCoefficient (a i) (ha i) s hp⟩
  obtain ⟨z, hz, hzero⟩ := normalized_five_nonzero_isotropic b hbnorm hbcount
  let y : Fin 5 → ℚ_[2] := fun i =>
    (2 : ℚ_[2]) ^ scaleExponent (a i) s * (z i : ℚ_[2])
  have htwo : (2 : ℚ_[2]) ≠ 0 := uniformizer_ne_zero
  refine ⟨y, ?_, ?_⟩
  · intro hy
    apply hz
    funext i
    have hh : (2 : ℚ_[2]) ^ scaleExponent (a i) s * (z i : ℚ_[2]) = 0 := by
      simpa only [y, Pi.zero_apply] using congrFun hy i
    have hzi : (z i : ℚ_[2]) = 0 :=
      (mul_eq_zero.mp hh).resolve_left (zpow_ne_zero _ htwo)
    exact PadicInt.ext hzi
  · have hzeroQ : (∑ i, (b i : ℚ_[2]) * (z i : ℚ_[2]) ^ 2) = 0 := by
      have hh := congrArg (PadicInt.Coe.ringHom (p := 2)) hzero
      simpa only [map_sum, map_mul, map_pow, map_zero] using hh
    have hscaled : (2 : ℚ_[2]) ^ (-s) * (∑ i, a i * y i ^ 2) = 0 := by
      rw [Finset.mul_sum]
      calc
        (∑ i, (2 : ℚ_[2]) ^ (-s) * (a i * y i ^ 2)) =
            ∑ i, (b i : ℚ_[2]) * (z i : ℚ_[2]) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          change (2 : ℚ_[2]) ^ (-s) *
              (a i * ((2 : ℚ_[2]) ^ scaleExponent (a i) s * (z i : ℚ_[2])) ^ 2) =
            normalizedCoefficient (a i) s * (z i : ℚ_[2]) ^ 2
          unfold normalizedCoefficient
          ring
        _ = 0 := hzeroQ
    exact (mul_eq_zero.mp hscaled).resolve_left (zpow_ne_zero _ htwo)

end HGM.Core.MeyerTwoAdic
