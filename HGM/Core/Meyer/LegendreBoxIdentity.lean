import HGM.Core.Meyer.LegendreIdentity

/-!
# The arithmetic conclusion of the box-pigeonhole Legendre proof

Three strict square bounds place a represented multiple of `abc` strictly
between `-abc` and `2abc`.  Zero and `abc` both yield an actual nonzero
integral zero. The existence of the bounded vector remains separate.
-/

namespace HGM.Core.MeyerDescent

theorem legendre_isotropic_of_box_bounds (a b c x y z : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hdiv : a * b * c ∣ a * x ^ 2 + b * y ^ 2 - c * z ^ 2)
    (hxb : x ^ 2 < b * c) (hyb : y ^ 2 < a * c) (hzb : z ^ 2 < a * b) :
    ∃ u v w : ℤ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
      a * u ^ 2 + b * v ^ 2 - c * w ^ 2 = 0 := by
  have hp : 0 < a * b * c := mul_pos (mul_pos ha hb) hc
  have hx : 0 ≤ a * x ^ 2 := mul_nonneg ha.le (sq_nonneg x)
  have hy : 0 ≤ b * y ^ 2 := mul_nonneg hb.le (sq_nonneg y)
  have hz : 0 ≤ c * z ^ 2 := mul_nonneg hc.le (sq_nonneg z)
  have hax : a * x ^ 2 < a * b * c := by nlinarith
  have hby : b * y ^ 2 < a * b * c := by nlinarith
  have hcz : c * z ^ 2 < a * b * c := by nlinarith
  have hlo : -(a * b * c) < a * x ^ 2 + b * y ^ 2 - c * z ^ 2 := by nlinarith
  have hhi : a * x ^ 2 + b * y ^ 2 - c * z ^ 2 < 2 * (a * b * c) := by nlinarith
  obtain ⟨k, hk⟩ := hdiv
  have hklo : -1 < k := by nlinarith
  have hkhi : k < 2 := by nlinarith
  have hkcases : k = 0 ∨ k = 1 := by omega
  rcases hkcases with rfl | rfl
  · exact ⟨x, y, z, hne, by simpa using hk⟩
  · have hprod : a * x ^ 2 + b * y ^ 2 - c * z ^ 2 = a * b * c := by simpa using hk
    refine ⟨b * y + x * z, -a * x + y * z, z ^ 2 + a * b, ?_, ?_⟩
    · exact Or.inr (Or.inr (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg z) (mul_pos ha hb))))
    · rw [legendre_identity, hprod, sub_self, mul_zero]

end HGM.Core.MeyerDescent
