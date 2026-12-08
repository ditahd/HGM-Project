import HGM.Core.Meyer.Descent

/-! # Exact coordinate rescaling for ternary isotropy

These equivalences are algebraic and hold over every field. All witness
maps are explicit and use multiplication only, including the reverse
directions of square rescaling.
-/

namespace HGM.Core.MeyerOddSymbol

open HGM.Core.MeyerDescent

variable {K : Type*} [Field K]

private theorem mul_coordinates_nonzero (u v w x y z : K)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    u * x ≠ 0 ∨ v * y ≠ 0 ∨ w * z ≠ 0 := by
  rcases hne with hx | hy | hz
  · exact Or.inl (mul_ne_zero hu hx)
  · exact Or.inr (Or.inl (mul_ne_zero hv hy))
  · exact Or.inr (Or.inr (mul_ne_zero hw hz))

/-- Transferring a common factor from two coefficients to the remaining
coefficient preserves ternary isotropy, with a cyclic coordinate change. -/
theorem ternary_pair_scale_iff (A B C t : K) (ht : t ≠ 0) :
    TernaryIsotropic A (t * B) (t * C) ↔ TernaryIsotropic B C (t * A) := by
  constructor
  · rintro ⟨x, y, z, hne, hzero⟩
    refine ⟨t * y, t * z, x, ?_, ?_⟩
    · rcases hne with hx | hy | hz
      · exact Or.inr (Or.inr hx)
      · exact Or.inl (mul_ne_zero ht hy)
      · exact Or.inr (Or.inl (mul_ne_zero ht hz))
    · linear_combination t * hzero
  · rintro ⟨x, y, z, hne, hzero⟩
    refine ⟨t * z, x, y, ?_, ?_⟩
    · rcases hne with hx | hy | hz
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hy)
      · exact Or.inl (mul_ne_zero ht hz)
    · linear_combination t * hzero

/-- Multiplication of every coefficient by a nonzero scalar does not
change the zero set or the existence of a nonzero isotropic vector. -/
theorem ternary_common_scale_iff (A B C t : K) (ht : t ≠ 0) :
    TernaryIsotropic (t * A) (t * B) (t * C) ↔ TernaryIsotropic A B C := by
  constructor
  · rintro ⟨x, y, z, hne, hzero⟩
    refine ⟨x, y, z, hne, ?_⟩
    have hz : t * (A * x ^ 2 + B * y ^ 2 + C * z ^ 2) = 0 := by
      linear_combination hzero
    exact (mul_eq_zero.mp hz).resolve_left ht
  · rintro ⟨x, y, z, hne, hzero⟩
    exact ⟨x, y, z, hne, by linear_combination t * hzero⟩

/-- Independently multiplying the three coefficients by nonzero squares
preserves isotropy. The reverse witness map clears all denominators by
a common homogeneous scaling. -/
theorem ternary_square_scale_iff (A B C u v w : K)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    TernaryIsotropic (A * u ^ 2) (B * v ^ 2) (C * w ^ 2) ↔
      TernaryIsotropic A B C := by
  constructor
  · rintro ⟨x, y, z, hne, hzero⟩
    refine ⟨u * x, v * y, w * z,
      mul_coordinates_nonzero u v w x y z hu hv hw hne, ?_⟩
    linear_combination hzero
  · rintro ⟨x, y, z, hne, hzero⟩
    refine ⟨(v * w) * x, (u * w) * y, (u * v) * z,
      mul_coordinates_nonzero (v * w) (u * w) (u * v) x y z
        (mul_ne_zero hv hw) (mul_ne_zero hu hw) (mul_ne_zero hu hv) hne, ?_⟩
    linear_combination (u * v * w) ^ 2 * hzero

/-- A single coefficient may be multiplied by a nonzero square. -/
theorem ternary_first_square_scale_iff (A B C u : K) (hu : u ≠ 0) :
    TernaryIsotropic (A * u ^ 2) B C ↔ TernaryIsotropic A B C := by
  simpa only [one_pow, mul_one] using
    ternary_square_scale_iff A B C u 1 1 hu one_ne_zero one_ne_zero

end HGM.Core.MeyerOddSymbol
