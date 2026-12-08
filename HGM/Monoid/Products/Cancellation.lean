import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The observation cancellation kernel

The polynomial algebra in `eq:explicit-observation-kernel` of Part I.
Here `A` and `B` are the coefficients after dividing by the common factor.
This file proves the exact syzygy, its bounded-degree version, and the
corresponding parameter-space dimension.  Identifying this polynomial kernel
with the manuscript's state-space observation kernel is a separate step.
-/

noncomputable section

namespace HGM.Cancellation

open Polynomial

/-- The elementary coprime syzygy used in the observation cancellation formula. -/
theorem coprime_syzygy {R : Type*} [CommRing R] [IsDomain R]
    {A B z w : R} (hAB : IsCoprime A B) (hB : B ≠ 0) :
    A * z + B * w = 0 ↔ ∃ k, z = B * k ∧ w = -A * k := by
  constructor
  · intro h
    have hd : B ∣ A * z := by
      use -w
      linear_combination h
    obtain ⟨k, hk⟩ := hAB.symm.dvd_of_dvd_mul_left hd
    refine ⟨k, hk, ?_⟩
    apply mul_left_cancel₀ hB
    rw [hk] at h
    linear_combination h
  · rintro ⟨k, rfl, rfl⟩
    ring

/-- The scalar-sign version of the exact reduced observation kernel formula.
For the manuscript, `A = f₂(-t)/s(t)` and `B = g₁(-t)/s(t)`. -/
theorem polynomial_syzygy {A B z w : ℝ[X]} {ν : ℝ}
    (hAB : IsCoprime A B) (hB : B ≠ 0) (hν : ν ≠ 0) :
    ν • (A * z) + B * w = 0 ↔
      ∃ k : ℝ[X], z = B * k ∧ w = -ν • (A * k) := by
  have hc : IsCoprime (C ν * A) B :=
    (isCoprime_mul_unit_left_left (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hν)) A B).mpr hAB
  simpa only [neg_smul, smul_eq_C_mul, mul_assoc, neg_mul] using
    (coprime_syzygy (z := z) (w := w) hc hB)

/-- A degree bound for a multiple, including the zero parameter. -/
theorem degree_mul_lt_iff {B k : ℝ[X]} (hB : B ≠ 0) (m : ℕ) :
    (B * k).degree < (B.natDegree + m : ℕ) ↔ k.degree < m := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [degree_mul, degree_eq_natDegree hB, degree_eq_natDegree hk,
      ← Nat.cast_add, Nat.cast_lt, Nat.cast_lt]
    omega

/-- The pair-space degree conditions are exactly the parameter degree condition.
`d₁ = deg B + m` and `d₂ = deg A + m` are the degrees after removing the
common factor of degree `m`. -/
theorem bounded_polynomial_syzygy {A B z w : ℝ[X]} {ν : ℝ}
    (hAB : IsCoprime A B) (hA : A ≠ 0) (hB : B ≠ 0) (hν : ν ≠ 0)
    (m : ℕ) :
    (z.degree < (B.natDegree + m : ℕ) ∧
      w.degree < (A.natDegree + m : ℕ) ∧ ν • (A * z) + B * w = 0) ↔
      ∃ k : ℝ[X], k.degree < m ∧ z = B * k ∧ w = -ν • (A * k) := by
  constructor
  · rintro ⟨hz, hw, h⟩
    obtain ⟨k, rfl, hwk⟩ := (polynomial_syzygy hAB hB hν).mp h
    exact ⟨k, (degree_mul_lt_iff hB m).mp hz, rfl, hwk⟩
  · rintro ⟨k, hk, rfl, rfl⟩
    refine ⟨(degree_mul_lt_iff hB m).mpr hk, ?_, ?_⟩
    · simpa only [degree_neg, smul_eq_C_mul, degree_C_mul (neg_ne_zero.mpr hν)] using (degree_mul_lt_iff hA m).mpr hk
    · exact (polynomial_syzygy hAB hB hν).mpr ⟨k, rfl, rfl⟩

/-- The numerator map on pairs of generating polynomials. -/
def numerator (A B : ℝ[X]) (ν : ℝ) : (ℝ[X] × ℝ[X]) →ₗ[ℝ] ℝ[X] where
  toFun v := ν • (A * v.1) + B * v.2
  map_add' v w := by simp [mul_add, smul_add]; abel
  map_smul' c v := by simp [smul_add, smul_smul, mul_comm]

/-- The polynomial observation kernel with the manuscript's pair-space bounds. -/
def boundedKernel (A B : ℝ[X]) (ν : ℝ) (m : ℕ) : Submodule ℝ (ℝ[X] × ℝ[X]) :=
  (degreeLT ℝ (B.natDegree + m)).prod (degreeLT ℝ (A.natDegree + m)) ⊓
    (numerator A B ν).ker

@[simp] theorem mem_boundedKernel {A B : ℝ[X]} {ν : ℝ} {m : ℕ} {v : ℝ[X] × ℝ[X]} :
    v ∈ boundedKernel A B ν m ↔
      v.1.degree < (B.natDegree + m : ℕ) ∧
      v.2.degree < (A.natDegree + m : ℕ) ∧ ν • (A * v.1) + B * v.2 = 0 := by
  simp [boundedKernel, numerator, mem_degreeLT, and_assoc]

/-- The unique polynomial parameterization of the bounded observation kernel. -/
def parameterMap (A B : ℝ[X]) (ν : ℝ) (m : ℕ)
    (hAB : IsCoprime A B) (hA : A ≠ 0) (hB : B ≠ 0) (hν : ν ≠ 0) :
    degreeLT ℝ m →ₗ[ℝ] boundedKernel A B ν m where
  toFun k := ⟨(B * (k : ℝ[X]), -ν • (A * (k : ℝ[X]))), by
    apply mem_boundedKernel.mpr
    exact (bounded_polynomial_syzygy hAB hA hB hν m).mpr
      ⟨k, mem_degreeLT.mp k.property, rfl, rfl⟩⟩
  map_add' k l := by
    apply Subtype.ext
    ext <;> simp [mul_add, smul_add]
  map_smul' c k := by
    apply Subtype.ext
    ext <;> simp [smul_smul, mul_comm]

theorem parameterMap_bijective (A B : ℝ[X]) (ν : ℝ) (m : ℕ)
    (hAB : IsCoprime A B) (hA : A ≠ 0) (hB : B ≠ 0) (hν : ν ≠ 0) :
    Function.Bijective (parameterMap A B ν m hAB hA hB hν) := by
  constructor
  · intro k l h
    apply Subtype.ext
    apply mul_left_cancel₀ hB
    exact congrArg (fun v : boundedKernel A B ν m => (v : ℝ[X] × ℝ[X]).1) h
  · intro v
    obtain ⟨k, hk, hzk, hwk⟩ := (bounded_polynomial_syzygy hAB hA hB hν m).mp
      (mem_boundedKernel.mp v.property)
    refine ⟨⟨k, mem_degreeLT.mpr hk⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext hzk.symm hwk.symm

/-- The linear isomorphism proving the polynomial-kernel dimension assertion
in `lem:two-cancellations`, after the generating-polynomial identification. -/
noncomputable def parameterEquiv (A B : ℝ[X]) (ν : ℝ) (m : ℕ)
    (hAB : IsCoprime A B) (hA : A ≠ 0) (hB : B ≠ 0) (hν : ν ≠ 0) :
    degreeLT ℝ m ≃ₗ[ℝ] boundedKernel A B ν m :=
  LinearEquiv.ofBijective _ (parameterMap_bijective A B ν m hAB hA hB hν)

/-- The bounded polynomial observation kernel has dimension equal to the degree
of the removed common factor. -/
theorem finrank_boundedKernel (A B : ℝ[X]) (ν : ℝ) (m : ℕ)
    (hAB : IsCoprime A B) (hA : A ≠ 0) (hB : B ≠ 0) (hν : ν ≠ 0) :
    Module.finrank ℝ (boundedKernel A B ν m) = m := by
  rw [← (parameterEquiv A B ν m hAB hA hB hν).finrank_eq,
    Module.finrank_eq_card_basis (degreeLT.basis ℝ m), Fintype.card_fin]

end HGM.Cancellation
