import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Integral span of a two-sided orbit

An integral annihilating polynomial with unit end coefficients gives a recurrence
that can be solved in both directions over the integers.
-/

namespace HGM.Lorentzian.RationalCore

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The initial segment of length equal to the degree spans the entire orbit
over the integers. -/
theorem orbit_span_eq (X : V ≃ₗ[ℚ] V) (a : V) (p : Polynomial ℤ) (m : ℕ)
    (hm : 0 < m) (hd : p.natDegree = m) (hp : p.Monic)
    (hc : p.coeff 0 = 1 ∨ p.coeff 0 = -1)
    (hann : Polynomial.aeval X.toLinearMap (p.map (Int.castRingHom ℚ)) = 0) :
    Submodule.span ℤ (Set.range (fun i : ℤ => (X ^ i) a)) =
      Submodule.span ℤ (Set.range (fun i : Fin m => (X ^ i.val) a)) := by
  let S := Submodule.span ℤ (Set.range (fun i : Fin m => (X ^ i.val) a))
  have hdeg : (p.map (Int.castRingHom ℚ)).natDegree < m + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (by omega)
  have hrec (k : ℤ) :
      ∑ i ∈ Finset.range (m + 1), p.coeff i • (X ^ ((i : ℤ) + k)) a = 0 := by
    have h := congrArg (fun f : V →ₗ[ℚ] V => f ((X ^ k) a)) hann
    rw [Polynomial.aeval_eq_sum_range' hdeg] at h
    simpa only [LinearMap.sum_apply, LinearMap.zero_apply, LinearMap.smul_apply, Polynomial.coeff_map,
      Int.coe_castRingHom, Int.cast_smul_eq_zsmul, zpow_add, zpow_natCast, LinearEquiv.mul_apply,
      LinearEquiv.pow_apply, Module.End.pow_apply, LinearEquiv.coe_toLinearMap] using h
  have htop : p.coeff m = 1 := hd ▸ hp.coeff_natDegree
  -- Translate the interval of m consecutive powers one step in either direction.
  have hblock (k : ℤ) : ∀ i : ℕ, i < m → (X ^ ((i : ℤ) + k)) a ∈ S := by
    induction k using Int.induction_on with
    | zero =>
      intro i hi
      rw [add_zero, zpow_natCast]
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    | succ k ih =>
      intro i hi
      rw [show (i : ℤ) + ((k : ℤ) + 1) = (↑(i + 1) : ℤ) + k by omega]
      by_cases hlt : i + 1 < m
      · exact ih (i + 1) hlt
      · have h := hrec k
        rw [Finset.sum_range_succ, htop, one_smul] at h
        rw [show i + 1 = m by omega, eq_neg_of_add_eq_zero_right h]
        exact S.neg_mem (S.sum_mem fun j hj => S.smul_mem _ (ih j (Finset.mem_range.mp hj)))
    | pred k ih =>
      intro i hi
      have hshift (j : ℕ) : (↑(j + 1) : ℤ) + (-(k : ℤ) - 1) = (j : ℤ) + -(k : ℤ) := by omega
      cases i with
      | succ j =>
        rw [hshift]
        exact ih j (by omega)
      | zero =>
        have h := hrec (-(k : ℤ) - 1)
        rw [Finset.sum_range_succ'] at h
        simp only [hshift, Nat.cast_zero, zero_add] at h
        have hmem : p.coeff 0 • (X ^ (-(k : ℤ) - 1)) a ∈ S := by
          rw [eq_neg_of_add_eq_zero_right h]
          exact S.neg_mem (S.sum_mem fun j hj => S.smul_mem _ (ih j (Finset.mem_range.mp hj)))
        rcases hc with hc | hc
        · simpa only [hc, one_smul, Nat.cast_zero, zero_add] using hmem
        · simpa only [hc, neg_one_smul, neg_neg, Nat.cast_zero, zero_add] using S.neg_mem hmem
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    simpa only [Nat.cast_zero, zero_add] using hblock k 0 hm
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨(i.val : ℤ), by simp⟩

end HGM.Lorentzian.RationalCore
