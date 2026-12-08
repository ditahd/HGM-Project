import HGM.Core.Companion.Coordinates
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! The characteristic polynomial of the concrete standard companion map. -/

noncomputable section

namespace HGM.CompanionCoordinates

open Polynomial Finset

/-- The standard coordinate vectors in the companion convention. -/
def epsilon {n : ℕ} (i : Fin (n + 1)) : Coordinates n := Pi.single i 1

@[simp] lemma epsilon_apply {n : ℕ} (i j : Fin (n + 1)) :
    epsilon i j = if j = i then 1 else 0 := by simp [epsilon, Pi.single_apply, eq_comm]

lemma companion_epsilon_castSucc {n : ℕ} (a : Coordinates n) (i : Fin n) :
    companion a (epsilon i.castSucc) = epsilon i.succ := by
  have hiLast : Fin.last n ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  have hiZero : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [epsilon_apply, hiLast, hiZero]
  · simp [epsilon_apply, hiLast]

lemma companion_epsilon_last {n : ℕ} (a : Coordinates n) :
    companion a (epsilon (Fin.last n)) = -a := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [epsilon_apply, Fin.castSucc_ne_last]

/-- Before the last column is reached, powers of a companion map simply move
through the standard coordinate vectors. -/
lemma companion_pow_epsilon_zero {n : ℕ} (a : Coordinates n) (k : ℕ) (hk : k < n + 1) :
    (companion a ^ k) (epsilon 0) = epsilon ⟨k, hk⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < n := by omega
    rw [pow_succ', Module.End.mul_apply, ih (by omega)]
    exact companion_epsilon_castSucc a ⟨k, hk'⟩

lemma companion_pow_dimension_epsilon_zero {n : ℕ} (a : Coordinates n) :
    (companion a ^ (n + 1)) (epsilon 0) = -a := by
  rw [pow_succ', Module.End.mul_apply, companion_pow_epsilon_zero a n (by omega)]
  exact companion_epsilon_last a

/-- The first vector is cyclic, and evaluation of a polynomial of degree at
most the dimension reads off its lower coefficients, with the last-column
correction. -/
lemma aeval_companion_epsilon_zero {n : ℕ} (a : Coordinates n) (P : ℝ[X])
    (hP : P.natDegree ≤ n + 1) (i : Fin (n + 1)) :
    (aeval (companion a) P) (epsilon 0) i = P.coeff i - P.coeff (n + 1) * a i := by
  rw [aeval_eq_sum_range' (by omega : P.natDegree < (n + 1) + 1), sum_range_succ]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, companion_pow_dimension_epsilon_zero,
    Pi.neg_apply]
  have hsum : (∑ k ∈ range (n + 1), P.coeff k * (companion a ^ k) (epsilon 0) i) = P.coeff i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [companion_pow_epsilon_zero a _ (Fin.is_lt _), epsilon_apply]
    simp
  rw [hsum]
  ring

/-- The standard companion map has the prescribed monic characteristic
polynomial.  The proof uses Cayley--Hamilton on the cyclic first vector. -/
theorem companion_charpoly {n : ℕ} (P : ℝ[X]) (hP : P.Monic)
    (hdeg : P.natDegree = n + 1) :
    (companion (coefficients P n)).charpoly = P := by
  let B := companion (coefficients P n)
  have hBdeg : B.charpoly.natDegree = n + 1 := by simp [LinearMap.charpoly_natDegree, Coordinates]
  have hBcoeff (i : Fin (n + 1)) : B.charpoly.coeff i = P.coeff i := by
    have hh := congrArg (fun T : Module.End ℝ (Coordinates n) => T (epsilon 0) i)
      B.aeval_self_charpoly
    change (aeval (companion (coefficients P n)) B.charpoly) (epsilon 0) i = 0 at hh
    rw [aeval_companion_epsilon_zero _ _ hBdeg.le i] at hh
    have hlead : B.charpoly.coeff (n + 1) = 1 := by
      simpa only [hBdeg] using B.charpoly_monic.coeff_natDegree
    rw [hlead, one_mul] at hh
    simpa [coefficients] using sub_eq_zero.mp hh
  ext k
  by_cases hk : k < n + 1
  · exact hBcoeff ⟨k, hk⟩
  · by_cases heq : k = n + 1
    · subst k
      change B.charpoly.coeff (n + 1) = P.coeff (n + 1)
      have hleadB : B.charpoly.coeff (n + 1) = 1 := by
        simpa only [hBdeg] using B.charpoly_monic.coeff_natDegree
      have hleadP : P.coeff (n + 1) = 1 := by
        simpa only [hdeg] using hP.coeff_natDegree
      exact hleadB.trans hleadP.symm
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : B.charpoly.natDegree < k),
        coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k)]

end HGM.CompanionCoordinates
