import HGM.Monoid.OffCircle.PolesRoots

/-! The actual pole clause of `rem:off-circle`, in every dimension at
least three and on the full complex affine line. -/

noncomputable section

open Polynomial

namespace HGM.Monoid.Triples.OffCirclePoles

theorem response_eq_actual_W_div (d : ℕ) (hd : 3 ≤ d) :
    response d hd = complexify ((offCircleTriple d hd).W / (1 + RatFunc.X)) := by
  rw [response, realResponse_eq_W_div]

/-- There is no cancellation at any displayed denominator root. These
are exactly all complex poles of the actual canonical response. -/
theorem response_poles (d : ℕ) (hd : 3 ≤ d) (z : ℂ) :
    IsPole (response d hd) z ↔
      z = 1 ∨ z = (offCircleRoot : ℂ) ∨ z = (outerRoot : ℂ) := by
  have hf : response d hd =
      algebraMap ℂ[X] (RatFunc ℂ) (complexNumerator d) /
        algebraMap ℂ[X] (RatFunc ℂ) (complexDenominator d) := response_eq_fraction d hd
  constructor
  · intro hz
    exact (complexDenominator_roots d hd z).mp
      (denominator_root_of_pole_fraction _ _ _ _ hf hz)
  · intro hz
    have hD := (complexDenominator_roots d hd z).mpr hz
    exact pole_of_uncancelled_fraction _ _ _ _ hf (complexDenominator_ne_zero d) hD
      (complexNumerator_ne_zero_at_denominator_root d hd z hD)

theorem inner_root_is_pole (d : ℕ) (hd : 3 ≤ d) :
    IsPole (response d hd) (offCircleRoot : ℂ) :=
  (response_poles d hd _).mpr (Or.inr (Or.inl rfl))

/-- Reduction loses no denominator multiplicity at any complex root. -/
theorem response_order_at_denominator_root (d : ℕ) (hd : 3 ≤ d) (z : ℂ)
    (hz : (complexDenominator d).eval z = 0) :
    poleOrder (response d hd) z = (complexDenominator d).rootMultiplicity z := by
  have hf : response d hd =
      algebraMap ℂ[X] (RatFunc ℂ) (complexNumerator d) /
        algebraMap ℂ[X] (RatFunc ℂ) (complexDenominator d) := response_eq_fraction d hd
  exact poleOrder_of_uncancelled_fraction _ _ _ _ hf (complexDenominator_ne_zero d) hz
    (complexNumerator_ne_zero_at_denominator_root d hd z hz)

/-- The pole order is computed in `RatFunc.denom`, after actual reduction. -/
theorem inner_root_simple_pole (d : ℕ) (hd : 3 ≤ d) :
    poleOrder (response d hd) (offCircleRoot : ℂ) = 1 := by
  have hD : (complexDenominator d).eval (offCircleRoot : ℂ) = 0 :=
    (complexDenominator_roots d hd _).mpr (Or.inr (Or.inl rfl))
  rw [response_order_at_denominator_root d hd _ hD, complexDenominator_root_order]

theorem reduced_numerator_nonzero_at_inner_root (d : ℕ) (hd : 3 ≤ d) :
    (response d hd).num.eval (offCircleRoot : ℂ) ≠ 0 :=
  numerator_ne_zero_at_pole _ _ (inner_root_is_pole d hd)

/-- The local normal form has nonzero numerator and denominator at the
pole, multiplied by the inverse of one local linear parameter. -/
theorem inner_root_local_pole_certificate (d : ℕ) (hd : 3 ≤ d) :
    LocalPoleCertificate (response d hd) (offCircleRoot : ℂ) 1 := by
  have hh := localPoleCertificate (response d hd) (offCircleRoot : ℂ) (inner_root_is_pole d hd)
  rwa [inner_root_simple_pole d hd] at hh

/-- Every other complex pole is strictly farther from the origin. -/
theorem unique_smallest_modulus_pole (d : ℕ) (hd : 3 ≤ d) (z : ℂ)
    (hz : IsPole (response d hd) z) (hne : z ≠ (offCircleRoot : ℂ)) :
    ‖(offCircleRoot : ℂ)‖ < ‖z‖ := by
  rcases (response_poles d hd z).mp hz with h | h | h
  · rw [h, norm_one]
    exact inner_modulus_lt_one
  · exact False.elim (hne h)
  · rw [h]
    exact lt_trans inner_modulus_lt_one one_lt_outer_modulus

/-- In particular the circle in the manuscript has no other singularity:
the actual reduced denominator is nonzero at every other point on it. -/
theorem regular_at_other_points_on_inner_circle (d : ℕ) (hd : 3 ≤ d) (z : ℂ)
    (hmod : ‖z‖ = (3 - Real.sqrt 5) / 2) (hne : z ≠ (offCircleRoot : ℂ)) :
    (response d hd).denom.eval z ≠ 0 := by
  intro hzero
  have hz : IsPole (response d hd) z := hzero
  have hlt := unique_smallest_modulus_pole d hd z hz hne
  rw [inner_modulus_eq, hmod] at hlt
  exact (lt_irrefl _ hlt)

theorem pole_of_modulus_le_inner (d : ℕ) (hd : 3 ≤ d) (z : ℂ)
    (hz : IsPole (response d hd) z) (hmod : ‖z‖ ≤ ‖(offCircleRoot : ℂ)‖) :
    z = (offCircleRoot : ℂ) := by
  by_contra hne
  exact (not_lt_of_ge hmod) (unique_smallest_modulus_pole d hd z hz hne)

/-- The complete literal pole assertion, strengthened to uniqueness of
the pole of smallest modulus and an explicit local simple-pole certificate. -/
theorem offCircle_response_nearest_negative_simple_pole (d : ℕ) (hd : 3 ≤ d) :
    offCircleRoot < 0 ∧
      IsPole (response d hd) (offCircleRoot : ℂ) ∧
      poleOrder (response d hd) (offCircleRoot : ℂ) = 1 ∧
      LocalPoleCertificate (response d hd) (offCircleRoot : ℂ) 1 ∧
      ∀ z : ℂ, IsPole (response d hd) z → z ≠ (offCircleRoot : ℂ) →
        ‖(offCircleRoot : ℂ)‖ < ‖z‖ :=
  ⟨offCircleRoot_neg, inner_root_is_pole d hd, inner_root_simple_pole d hd,
    inner_root_local_pole_certificate d hd, unique_smallest_modulus_pole d hd⟩

end HGM.Monoid.Triples.OffCirclePoles
