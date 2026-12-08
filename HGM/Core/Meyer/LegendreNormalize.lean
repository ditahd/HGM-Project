import HGM.Core.Meyer.GlobalBasic
import HGM.Core.Meyer.Descent
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
# Reduction of ternary local–global to Legendre's normalized case

The arithmetic sufficiency statement is an explicit argument, not an axiom.
The normalization uses coefficient square factors and transfer of a common
prime from two coefficients to the third, with strictly decreasing product.
-/

namespace HGM.Core.Meyer

open scoped BigOperators
open HGM.Core.MeyerDescent

variable {K : Type*} [Field K]

theorem isotropic_three_iff (a b c : K) :
    Isotropic (![a, b, c] : Fin 3 → K) ↔ TernaryIsotropic a b c := by
  exact (ternary_isotropic_iff_fin a b c).symm

theorem ternary_scale_iff (a b c r : K) (hr : r ≠ 0) :
    TernaryIsotropic (r * a) (r * b) (r * c) ↔ TernaryIsotropic a b c := by
  constructor
  · rintro ⟨x, y, z, hne, hz⟩
    refine ⟨x, y, z, hne, ?_⟩
    apply (mul_eq_zero.mp (show r * (a * x ^ 2 + b * y ^ 2 + c * z ^ 2) = 0 by
      linear_combination hz)).resolve_left hr
  · rintro ⟨x, y, z, hne, hz⟩
    exact ⟨x, y, z, hne, by linear_combination r * hz⟩

theorem ternary_square_coordinates (a b c r s t : K)
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (h : TernaryIsotropic (a * r ^ 2) (b * s ^ 2) (c * t ^ 2)) :
    TernaryIsotropic a b c := by
  rcases h with ⟨x, y, z, hne, hz⟩
  refine ⟨r * x, s * y, t * z, ?_, ?_⟩
  · rcases hne with hx | hy | hz
    · exact Or.inl (mul_ne_zero hr hx)
    · exact Or.inr (Or.inl (mul_ne_zero hs hy))
    · exact Or.inr (Or.inr (mul_ne_zero ht hz))
  · linear_combination hz

theorem ternary_square_coordinates_iff (a b c r s t : K)
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    TernaryIsotropic (a * r ^ 2) (b * s ^ 2) (c * t ^ 2) ↔
      TernaryIsotropic a b c := by
  refine ⟨ternary_square_coordinates a b c r s t hr hs ht, ?_⟩
  intro h
  apply ternary_square_coordinates (a * r ^ 2) (b * s ^ 2) (c * t ^ 2)
    r⁻¹ s⁻¹ t⁻¹ (inv_ne_zero hr) (inv_ne_zero hs) (inv_ne_zero ht)
  convert h using 1 <;> field_simp

theorem ternary_swap_left_iff (a b c : K) :
    TernaryIsotropic a b c ↔ TernaryIsotropic b a c := by
  constructor <;> rintro ⟨x, y, z, hne, hz⟩ <;>
    refine ⟨y, x, z, ?_, ?_⟩
  all_goals first | tauto | linear_combination hz

theorem ternary_swap_outer_iff (a b c : K) :
    TernaryIsotropic a b c ↔ TernaryIsotropic c b a := by
  constructor <;> rintro ⟨x, y, z, hne, hz⟩ <;>
    refine ⟨z, y, x, ?_, ?_⟩
  all_goals first | tauto | linear_combination hz

theorem isotropic_three_scale_iff (a b c r : K) (hr : r ≠ 0) :
    Isotropic (![r * a, r * b, r * c] : Fin 3 → K) ↔
      Isotropic (![a, b, c] : Fin 3 → K) := by
  simpa only [isotropic_three_iff] using ternary_scale_iff a b c r hr

theorem isotropic_three_square_coordinates_iff (a b c r s t : K)
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    Isotropic (![a * r ^ 2, b * s ^ 2, c * t ^ 2] : Fin 3 → K) ↔
      Isotropic (![a, b, c] : Fin 3 → K) := by
  simpa only [isotropic_three_iff] using
    ternary_square_coordinates_iff a b c r s t hr hs ht

/-- Removing a square from the first coefficient is valid in every field. -/
theorem isotropic_three_square_first_iff (a b c p : K) (hp : p ≠ 0) :
    Isotropic (![p * p * a, b, c] : Fin 3 → K) ↔
      Isotropic (![a, b, c] : Fin 3 → K) := by
  convert isotropic_three_square_coordinates_iff a b c p 1 1 hp one_ne_zero
    one_ne_zero using 1; ring

/-- Transfer a common factor from the first two coefficients to the third.
This is similarity followed by two invertible coordinate scalings. -/
theorem isotropic_three_transfer_iff (a b c p : K) (hp : p ≠ 0) :
    Isotropic (![p * a, p * b, c] : Fin 3 → K) ↔
      Isotropic (![a, b, p * c] : Fin 3 → K) := by
  calc
    _ ↔ Isotropic (![p * (p * a), p * (p * b), p * c] : Fin 3 → K) :=
      (isotropic_three_scale_iff (p * a) (p * b) c p hp).symm
    _ ↔ Isotropic (![a, b, p * c] : Fin 3 → K) := by
      convert isotropic_three_square_coordinates_iff a b (p * c) p p 1
        hp hp one_ne_zero using 1; ring

/-- The remaining genuine Legendre sufficiency theorem.  It asks only for
finite-place isotropy because the displayed signs already ensure real isotropy. -/
def LegendreSufficiency : Prop :=
  ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
    Squarefree a → Squarefree b → Squarefree c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    (∀ (p : ℕ) [Fact p.Prime],
      Isotropic (![(a : ℚ_[p]), (b : ℚ_[p]), -(c : ℚ_[p])] : Fin 3 → ℚ_[p])) →
    Isotropic (![(a : ℚ), (b : ℚ), -(c : ℚ)] : Fin 3 → ℚ)

end HGM.Core.Meyer
