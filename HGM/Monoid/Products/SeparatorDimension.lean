import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Data.Real.Basic
import Lean.Elab.Tactic.Omega

/-! # Dimension forced by a separating functional

A functional which vanishes on a nonzero seed and is nonzero on one
of its shifted states supplies two independent vectors.  In an odd
dimensional realization the dimension is therefore at least three.
This is used for the finite phased product construction.
-/

namespace HGM.SeparatorDimension

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A functional separating a vector from the line of a nonzero seed
certifies independence of the two vectors. -/
theorem linearIndependent_pair_of_separator (ℓ : Module.Dual ℝ V) {e x : V}
    (he : e ≠ 0) (hℓe : ℓ e = 0) (hℓx : ℓ x ≠ 0) :
    LinearIndependent ℝ ![e, x] := by
  apply (LinearIndependent.pair_iff' he).mpr
  intro a ha
  apply hℓx
  rw [← ha, map_smul, hℓe, smul_zero]

/-- A separating functional forces dimension at least two. -/
theorem finrank_two_le_of_separator [FiniteDimensional ℝ V]
    (ℓ : Module.Dual ℝ V) {e x : V}
    (he : e ≠ 0) (hℓe : ℓ e = 0) (hℓx : ℓ x ≠ 0) :
    2 ≤ Module.finrank ℝ V := by
  simpa only [Fintype.card_fin] using
    (linearIndependent_pair_of_separator ℓ he hℓe hℓx).fintype_card_le_finrank

/-- Oddness strengthens the separator's dimension bound to three. -/
theorem finrank_three_le_of_odd_of_separator [FiniteDimensional ℝ V]
    (ℓ : Module.Dual ℝ V) {e x : V}
    (hodd : Odd (Module.finrank ℝ V))
    (he : e ≠ 0) (hℓe : ℓ e = 0) (hℓx : ℓ x ≠ 0) :
    3 ≤ Module.finrank ℝ V := by
  have htwo := finrank_two_le_of_separator ℓ he hℓe hℓx
  obtain ⟨k, hk⟩ := hodd
  omega

/-- A normalized observation proves the seed is nonzero, so the
dimension test can be applied directly to rank-one-system data. -/
theorem finrank_two_le_of_observed_separator [FiniteDimensional ℝ V]
    (c ℓ : Module.Dual ℝ V) {e x : V}
    (hce : c e = 1) (hℓe : ℓ e = 0) (hℓx : ℓ x ≠ 0) :
    2 ≤ Module.finrank ℝ V := by
  apply finrank_two_le_of_separator ℓ _ hℓe hℓx
  intro he
  rw [he, map_zero] at hce
  exact zero_ne_one hce

/-- The normalized-observation version of the odd dimension bound. -/
theorem finrank_three_le_of_odd_of_observed_separator [FiniteDimensional ℝ V]
    (c ℓ : Module.Dual ℝ V) {e x : V}
    (hodd : Odd (Module.finrank ℝ V))
    (hce : c e = 1) (hℓe : ℓ e = 0) (hℓx : ℓ x ≠ 0) :
    3 ≤ Module.finrank ℝ V := by
  have htwo := finrank_two_le_of_observed_separator c ℓ hce hℓe hℓx
  obtain ⟨k, hk⟩ := hodd
  omega

end HGM.SeparatorDimension
