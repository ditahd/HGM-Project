import HGM.Core.Meyer.TwoAdic
import HGM.Core.Meyer.TwoAdicResidues

/-! Actual two-adic isotropy of five-variable diagonal forms with unit coefficients. -/

noncomputable section

namespace HGM.Core.MeyerTwoAdic

open scoped BigOperators

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Five two-adic unit coefficients admit an actual primitive integral zero. -/
theorem five_unit_coefficients_isotropic (a : Fin 5 → ℤ_[2])
    (ha : ∀ i, IsUnit (a i)) :
    ∃ y : Fin 5 → ℤ_[2], (∃ j, IsUnit (y j)) ∧ (∑ i, a i * y i ^ 2) = 0 := by
  let abar : Fin 5 → ZMod 8 := fun i => PadicInt.toZModPow 3 (a i)
  have hab : ∀ i, IsUnit (abar i) := fun i => (ha i).map (PadicInt.toZModPow 3)
  obtain ⟨n, _, ⟨j, hj⟩, hnzero⟩ :=
    HGM.Core.MeyerTwoAdicResidues.exists_primitive_zero_mod8 abar hab
  let x : Fin 5 → ℤ_[2] := fun i => (n i : ℤ_[2])
  have hxj : x j = 1 := by simp only [x, hj, Nat.cast_one]
  have hres : PadicInt.toZModPow 3 (∑ i, a i * x i ^ 2) = 0 := by
    simpa only [map_sum, map_mul, map_pow, map_natCast, x, abar] using hnzero
  obtain ⟨y, hyunit, hyzero, _⟩ :=
    lift_diagonal_zero_mod8 a x j (ha j) (hxj.symm ▸ isUnit_one) hres
  exact ⟨y, ⟨j, hyunit⟩, hyzero⟩

/-- In particular the zero of a five-unit diagonal form is nontrivial. -/
theorem five_unit_coefficients_nonzero_isotropic (a : Fin 5 → ℤ_[2])
    (ha : ∀ i, IsUnit (a i)) :
    ∃ y : Fin 5 → ℤ_[2], y ≠ 0 ∧ (∑ i, a i * y i ^ 2) = 0 := by
  obtain ⟨y, ⟨j, hj⟩, hyzero⟩ := five_unit_coefficients_isotropic a ha
  refine ⟨y, ?_, hyzero⟩
  intro hy
  exact hj.ne_zero (by simp only [hy, Pi.zero_apply])

/-- The same primitive integral zero gives a nonzero vector over `ℚ₂`. -/
theorem five_unit_coefficients_padic_isotropic (a : Fin 5 → ℤ_[2])
    (ha : ∀ i, IsUnit (a i)) :
    ∃ y : Fin 5 → ℚ_[2], y ≠ 0 ∧ (∑ i, (a i : ℚ_[2]) * y i ^ 2) = 0 := by
  obtain ⟨y, ⟨j, hj⟩, hyzero⟩ := five_unit_coefficients_isotropic a ha
  refine ⟨fun i => (y i : ℚ_[2]), ?_, ?_⟩
  · intro hy
    have hh : (y j : ℚ_[2]) = 0 := by
      simpa only [Pi.zero_apply] using congrFun hy j
    exact hj.ne_zero (PadicInt.ext hh)
  · have hh := congrArg (PadicInt.Coe.ringHom (p := 2)) hyzero
    simpa only [map_sum, map_mul, map_pow, map_zero] using hh

/-- Three unit coefficients together with a coefficient twice a unit admit
a primitive integral zero; the first coordinate is a unit. -/
theorem three_units_one_twice_unit_isotropic (a : Fin 4 → ℤ_[2])
    (ha : ∀ i : Fin 3, IsUnit (a i.castSucc))
    (heven : ∃ u : ℤ_[2], IsUnit u ∧ a 3 = 2 * u) :
    ∃ y : Fin 4 → ℤ_[2], IsUnit (y 0) ∧ (∑ i, a i * y i ^ 2) = 0 := by
  obtain ⟨u, hu, heven⟩ := heven
  let abar : Fin 4 → ZMod 8 := fun i => PadicInt.toZModPow 3 (a i)
  have hab : ∀ i : Fin 3, IsUnit (abar i.castSucc) :=
    fun i => (ha i).map (PadicInt.toZModPow 3)
  have hebar : abar 3 = 2 ∨ abar 3 = 6 := by
    have hh := HGM.Core.MeyerTwoAdicResidues.twice_unit_eq_two_or_six
      (PadicInt.toZModPow 3 u) (hu.map (PadicInt.toZModPow 3))
    simpa only [abar, heven, map_mul, map_ofNat] using hh
  obtain ⟨n, _, hn0, _, hnzero⟩ :=
    HGM.Core.MeyerTwoAdicResidues.exists_primitive_zero_three_units_even abar hab hebar
  let x : Fin 4 → ℤ_[2] := fun i => (n i : ℤ_[2])
  have hx0 : x 0 = 1 := by simp only [x, hn0, Nat.cast_one]
  have hres : PadicInt.toZModPow 3 (∑ i, a i * x i ^ 2) = 0 := by
    simpa only [map_sum, map_mul, map_pow, map_natCast, x, abar] using hnzero
  obtain ⟨y, hyunit, hyzero, _⟩ :=
    lift_diagonal_zero_mod8 a x 0 (ha 0) (hx0.symm ▸ isUnit_one) hres
  exact ⟨y, hyunit, hyzero⟩

end HGM.Core.MeyerTwoAdic
