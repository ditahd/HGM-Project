import HGM.Core.Meyer.Descent
import Mathlib.Tactic

/-!
# The small-multiple step in the ternary Legendre argument

For `a,b,c > 0`, the asymmetric bound with coefficient `2c` restricts a
multiple of `abc` represented by `a x²+b y²-c z²` to zero or `abc`.
The latter case has an explicit nonzero isotropic vector as well.
The lattice construction and the existence of a vector satisfying the
bound are separate geometric obligations.
-/

namespace HGM.Core.MeyerDescent

/-- Representing minus the determinant of an indefinite diagonal ternary
form gives an explicit zero of that same form. -/
theorem legendre_identity {R : Type*} [CommRing R] (a b c x y z : R) :
    a * (b * y + x * z) ^ 2 + b * (-a * x + y * z) ^ 2 -
      c * (z ^ 2 + a * b) ^ 2 =
      (z ^ 2 + a * b) * (a * x ^ 2 + b * y ^ 2 - c * z ^ 2 - a * b * c) := by
  ring

/-- The asymmetric ellipsoid bound leaves only two multiples of `abc`. -/
theorem small_multiple_eq_zero_or_product (a b c x y z : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hdiv : a * b * c ∣ a * x ^ 2 + b * y ^ 2 - c * z ^ 2)
    (hbound : a * x ^ 2 + b * y ^ 2 + 2 * c * z ^ 2 < 2 * a * b * c) :
    a * x ^ 2 + b * y ^ 2 - c * z ^ 2 = 0 ∨
      a * x ^ 2 + b * y ^ 2 - c * z ^ 2 = a * b * c := by
  have hp : 0 < a * b * c := mul_pos (mul_pos ha hb) hc
  have hx : 0 ≤ a * x ^ 2 := mul_nonneg ha.le (sq_nonneg x)
  have hy : 0 ≤ b * y ^ 2 := mul_nonneg hb.le (sq_nonneg y)
  have hz : 0 ≤ c * z ^ 2 := mul_nonneg hc.le (sq_nonneg z)
  have hlo : -(a * b * c) < a * x ^ 2 + b * y ^ 2 - c * z ^ 2 := by
    nlinarith
  have hhi : a * x ^ 2 + b * y ^ 2 - c * z ^ 2 < 2 * (a * b * c) := by
    nlinarith
  obtain ⟨k, hk⟩ := hdiv
  have hklo : -1 < k := by nlinarith
  have hkhi : k < 2 := by nlinarith
  have hkcases : k = 0 ∨ k = 1 := by omega
  rcases hkcases with rfl | rfl
  · exact Or.inl (by simpa using hk)
  · exact Or.inr (by simpa using hk)

/-- An actual nonzero lattice vector satisfying the small-multiple bound
produces a nonzero integral zero, including the nonzero-product case. -/
theorem legendre_isotropic_of_small_multiple (a b c x y z : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hdiv : a * b * c ∣ a * x ^ 2 + b * y ^ 2 - c * z ^ 2)
    (hbound : a * x ^ 2 + b * y ^ 2 + 2 * c * z ^ 2 < 2 * a * b * c) :
    ∃ u v w : ℤ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
      a * u ^ 2 + b * v ^ 2 - c * w ^ 2 = 0 := by
  rcases small_multiple_eq_zero_or_product a b c x y z ha hb hc hdiv hbound with h0 | hp
  · exact ⟨x, y, z, hne, h0⟩
  · refine ⟨b * y + x * z, -a * x + y * z, z ^ 2 + a * b, ?_, ?_⟩
    · exact Or.inr (Or.inr (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg z) (mul_pos ha hb))))
    · rw [legendre_identity, hp, sub_self, mul_zero]

end HGM.Core.MeyerDescent
