import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Primitive integral normalization of a finite p-adic isotropic vector

Dividing by a coordinate of maximal norm puts every coordinate in the
valuation ring and makes one coordinate equal to one.  Homogeneity
preserves the actual diagonal zero.  This lemma does not use a local
classification or a rational local-to-global theorem.
-/

namespace HGM.Core.MeyerOddSymbol

open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

/-- Every nonzero zero of an integral diagonal form over the p-adic
field rescales to an integral zero with a unit coordinate. -/
theorem exists_primitive_integral_zero {ι : Type*} [Fintype ι]
    (a : ι → ℤ_[p]) (x : ι → ℚ_[p]) (hx : x ≠ 0)
    (hzero : ∑ i, (a i : ℚ_[p]) * x i ^ 2 = 0) :
    ∃ q : ι → ℤ_[p], (∃ j, IsUnit (q j)) ∧ ∑ i, a i * q i ^ 2 = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖)
    ⟨i₀, Finset.mem_univ _⟩
  have hjpos : 0 < ‖x j‖ :=
    (norm_pos_iff.mpr hi₀).trans_le (hj i₀ (Finset.mem_univ _))
  have hjne : x j ≠ 0 := norm_pos_iff.mp hjpos
  let q : ι → ℤ_[p] := fun i =>
    ⟨x i / x j, by
      rw [norm_div]
      exact (div_le_one hjpos).mpr (hj i (Finset.mem_univ _))⟩
  have hqj : q j = 1 := by
    apply Subtype.ext
    exact div_self hjne
  refine ⟨q, ⟨j, ?_⟩, ?_⟩
  · rw [hqj]
    exact isUnit_one
  · apply PadicInt.coe_eq_zero.mp
    change PadicInt.Coe.ringHom (∑ i, a i * q i ^ 2) = 0
    rw [map_sum]
    simp only [map_mul, map_pow]
    change (∑ i, (a i : ℚ_[p]) * (x i / x j) ^ 2) = 0
    calc
      (∑ i, (a i : ℚ_[p]) * (x i / x j) ^ 2) =
          (∑ i, (a i : ℚ_[p]) * x i ^ 2) / x j ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        simp only [div_pow, mul_div_assoc]
      _ = 0 := by rw [hzero, zero_div]

end HGM.Core.MeyerOddSymbol
