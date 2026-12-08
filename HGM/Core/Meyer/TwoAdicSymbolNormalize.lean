import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Primitive integral normalization of actual p-adic ternary solutions

Dividing a finite nonzero vector by a coordinate of maximal norm gives an
integral vector with one coordinate exactly one. This uses no solubility
criterion and preserves a homogeneous quadratic relation by direct scaling.
-/

namespace HGM.Core.MeyerTwoAdicSymbol

variable {p : ℕ} [Fact p.Prime]

/-- A finite nonzero p-adic vector has a common nonzero scalar multiple in the
valuation ring with one coordinate exactly one. -/
theorem exists_primitive_integral_scaling {ι : Type*} [Fintype ι]
    (v : ι → ℚ_[p]) (hv : v ≠ 0) :
    ∃ c : ℚ_[p], ∃ q : ι → ℤ_[p],
      c ≠ 0 ∧ (∃ j, q j = 1) ∧ ∀ i, (q i : ℚ_[p]) = c * v i := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖)
    ⟨i₀, Finset.mem_univ _⟩
  have hjpos : 0 < ‖v j‖ :=
    (norm_pos_iff.mpr hi₀).trans_le (hj i₀ (Finset.mem_univ _))
  have hjne : v j ≠ 0 := norm_pos_iff.mp hjpos
  let q : ι → ℤ_[p] := fun i =>
    ⟨v i / v j, by
      rw [norm_div]
      exact (div_le_one hjpos).mpr (hj i (Finset.mem_univ _))⟩
  have hqj : q j = 1 := by
    apply PadicInt.ext
    exact div_self hjne
  refine ⟨(v j)⁻¹, q, inv_ne_zero hjne, ⟨j, hqj⟩, ?_⟩
  intro i
  change v i / v j = (v j)⁻¹ * v i
  rw [div_eq_mul_inv, mul_comm]

/-- An actual nonzero ternary solution over the p-adic field rescales to an
integral solution with one coordinate exactly one. In particular this applies
to the two-adic symbol equation. -/
theorem exists_integral_ternary_solution (A B : ℤ_[p]) (x y z : ℚ_[p])
    (hnonzero : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hrel : z ^ 2 = (A : ℚ_[p]) * x ^ 2 + (B : ℚ_[p]) * y ^ 2) :
    ∃ x' y' z' : ℤ_[p],
      (x' = 1 ∨ y' = 1 ∨ z' = 1) ∧ z' ^ 2 = A * x' ^ 2 + B * y' ^ 2 := by
  classical
  let v : Fin 3 → ℚ_[p] := ![x, y, z]
  have hv : v ≠ 0 := by
    intro hvzero
    rcases hnonzero with hx | hy | hz
    · exact hx (by simpa [v] using congrFun hvzero 0)
    · exact hy (by simpa [v] using congrFun hvzero 1)
    · exact hz (by simpa [v] using congrFun hvzero 2)
  obtain ⟨c, q, _, ⟨j, hqj⟩, hscale⟩ := exists_primitive_integral_scaling v hv
  have hqx : (q 0 : ℚ_[p]) = c * x := by simpa [v] using hscale 0
  have hqy : (q 1 : ℚ_[p]) = c * y := by simpa [v] using hscale 1
  have hqz : (q 2 : ℚ_[p]) = c * z := by simpa [v] using hscale 2
  refine ⟨q 0, q 1, q 2, ?_, ?_⟩
  · fin_cases j
    · exact Or.inl hqj
    · exact Or.inr (Or.inl hqj)
    · exact Or.inr (Or.inr hqj)
  · apply PadicInt.ext
    simp only [PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_mul]
    rw [hqx, hqy, hqz]
    calc
      (c * z) ^ 2 = c ^ 2 * z ^ 2 := mul_pow c z 2
      _ = c ^ 2 * ((A : ℚ_[p]) * x ^ 2 + (B : ℚ_[p]) * y ^ 2) := by rw [hrel]
      _ = (A : ℚ_[p]) * (c * x) ^ 2 + (B : ℚ_[p]) * (c * y) ^ 2 := by ring

end HGM.Core.MeyerTwoAdicSymbol
