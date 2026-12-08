import HGM.Core.Zariski.Torus
import Mathlib.Tactic

/-!
# Algebraic uniqueness for the Euler operator on Laurent polynomials

The operator sends `a T^n` to `n a T^n`.  Vanishing at `1` of every
iterate forces a Laurent polynomial to be zero in characteristic zero.
The proof is finite: the iterates give the power moments of the finitely
many exponents, and elimination separates their distinct weights.
-/

noncomputable section

namespace HGM.Core.ZariskiEuler

open scoped BigOperators

variable {K : Type*} [Field K]

/-- Finite power moments separate distinct weights. -/
theorem coefficients_eq_zero_of_moments {ι : Type*} (s : Finset ι)
    (w : ι → K) (hw : Function.Injective w) (a : ι → K)
    (hmom : ∀ k : ℕ, ∑ i ∈ s, w i ^ k * a i = 0) :
    ∀ i ∈ s, a i = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i s hi ih =>
      have hsub : ∀ k : ℕ,
          ∑ j ∈ s, w j ^ k * ((w j - w i) * a j) = 0 := by
        intro k
        have hnext := hmom (k + 1)
        have hprev := hmom k
        simp only [Finset.sum_insert hi] at hnext hprev
        have hsum : (∑ j ∈ s, w j ^ k * ((w j - w i) * a j)) =
            (∑ j ∈ s, w j ^ (k + 1) * a j) -
              w i * ∑ j ∈ s, w j ^ k * a j := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          rw [pow_succ]
          ring
        rw [hsum]
        rw [pow_succ] at hnext
        linear_combination hnext - w i * hprev
      have hz : ∀ j ∈ s, a j = 0 := by
        intro j hj
        have hg := ih (fun j => (w j - w i) * a j) hsub j hj
        apply (mul_eq_zero.mp hg).resolve_left
        apply sub_ne_zero.mpr
        intro heq
        exact hi (hw heq ▸ hj)
      have hai : a i = 0 := by
        have h := hmom 0
        simp only [Finset.sum_insert hi, pow_zero, one_mul] at h
        have hs : ∑ j ∈ s, a j = 0 := Finset.sum_eq_zero hz
        simpa only [hs, add_zero] using h
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hai
      · exact hz j hj

/-- The algebraic Euler operator, including negative integral exponents. -/
def euler (P : LaurentPolynomial K) : LaurentPolynomial K :=
  Finsupp.onFinset P.support (fun n => (n : K) * P n) fun n hn =>
    Finsupp.mem_support_iff.mpr (fun h => hn (by
      change (n : K) * P n = 0
      rw [h, mul_zero]))

@[simp] theorem euler_apply (P : LaurentPolynomial K) (n : ℤ) :
    euler P n = (n : K) * P n :=
  Finsupp.onFinset_apply

@[simp] theorem euler_zero : euler (0 : LaurentPolynomial K) = 0 := by
  ext n
  simp

@[simp] theorem euler_add (P Q : LaurentPolynomial K) :
    euler (P + Q) = euler P + euler Q := by
  ext n
  simp [mul_add]

@[simp] theorem euler_smul (a : K) (P : LaurentPolynomial K) :
    euler (a • P) = a • euler P := by
  ext n
  simp [mul_left_comm]

@[simp] theorem euler_neg (P : LaurentPolynomial K) : euler (-P) = -euler P := by
  ext n
  simp

@[simp] theorem euler_sub (P Q : LaurentPolynomial K) :
    euler (P - Q) = euler P - euler Q := by
  ext n
  change (n : K) * (P n - Q n) = (n : K) * P n - (n : K) * Q n
  exact mul_sub _ _ _

/-- The Euler operator bundled as a linear map. -/
def eulerLinear : LaurentPolynomial K →ₗ[K] LaurentPolynomial K where
  toFun := euler
  map_add' := euler_add
  map_smul' := euler_smul

theorem euler_sum {ι : Type*} (s : Finset ι) (P : ι → LaurentPolynomial K) :
    euler (∑ i ∈ s, P i) = ∑ i ∈ s, euler (P i) :=
  map_sum (eulerLinear : LaurentPolynomial K →ₗ[K] LaurentPolynomial K) P s

@[simp] theorem euler_single (n : ℤ) (a : K) :
    euler (Finsupp.single n a) = Finsupp.single n ((n : K) * a) := by
  classical
  ext m
  change (m : K) * Finsupp.single n a m = Finsupp.single n ((n : K) * a) m
  by_cases h : n = m
  · subst m
    simp only [Finsupp.single_eq_same]
  · simp only [Finsupp.single_apply, if_neg h, mul_zero]

@[simp] theorem euler_C (a : K) : euler (LaurentPolynomial.C a) = 0 := by
  rw [← LaurentPolynomial.single_eq_C, euler_single]
  simp

@[simp] theorem euler_one : euler (1 : LaurentPolynomial K) = 0 := by
  simpa only [map_one] using (euler_C (1 : K))

@[simp] theorem euler_T (n : ℤ) :
    euler (LaurentPolynomial.T n : LaurentPolynomial K) =
      (n : K) • LaurentPolynomial.T n := by
  change euler (Finsupp.single n (1 : K)) = (n : K) • Finsupp.single n 1
  rw [euler_single, Finsupp.smul_single']

/-- The Euler operator obeys the product rule on the Laurent ring. -/
theorem euler_mul (P Q : LaurentPolynomial K) :
    euler (P * Q) = euler P * Q + P * euler Q := by
  induction P using LaurentPolynomial.induction_on' with
  | add P R hP hR => simp only [add_mul, euler_add, hP, hR]; ring
  | C_mul_T n a =>
      induction Q using LaurentPolynomial.induction_on' with
      | add Q R hQ hR => simp only [mul_add, euler_add, hQ, hR]; ring
      | C_mul_T m b =>
          simp only [← LaurentPolynomial.single_eq_C_mul_T,
            AddMonoidAlgebra.single_mul_single, euler_single, Int.cast_add]
          rw [← Finsupp.single_add]
          congr 1
          ring

/-- The support cannot grow under an Euler derivative. -/
theorem support_euler_subset (P : LaurentPolynomial K) :
    (euler P).support ⊆ P.support :=
  Finsupp.support_onFinset_subset

theorem support_iterate_euler_subset (P : LaurentPolynomial K) (k : ℕ) :
    (euler^[k] P).support ⊆ P.support := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (support_euler_subset _).trans ih

/-- Euler iteration is diagonal on the actual Laurent coefficients. -/
theorem iterate_euler_apply (P : LaurentPolynomial K) (k : ℕ) (n : ℤ) :
    euler^[k] P n = (n : K) ^ k * P n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', euler_apply, ih, pow_succ]
      ring

theorem eval_one_eq_sum (P : LaurentPolynomial K) :
    LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) P =
      ∑ n ∈ P.support, P n := by
  have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ))
    (Finsupp.sum_single P)
  simpa only [Finsupp.sum, map_sum, LaurentPolynomial.single_eq_C_mul_T,
    LaurentPolynomial.eval₂_C_mul_T, one_zpow, Units.val_one, mul_one,
    RingHom.id_apply] using h.symm

/-- The values at one of the Euler iterates are precisely the finite
power moments of the integral exponents. -/
theorem eval_one_iterate_euler (P : LaurentPolynomial K) (k : ℕ) :
    LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) (euler^[k] P) =
      ∑ n ∈ P.support, (n : K) ^ k * P n := by
  rw [eval_one_eq_sum]
  calc
    (∑ n ∈ (euler^[k] P).support, (euler^[k] P) n) =
        ∑ n ∈ P.support, (euler^[k] P) n := by
      apply Finset.sum_subset (support_iterate_euler_subset P k)
      intro n hn hnot
      exact Finsupp.notMem_support_iff.mp hnot
    _ = _ := Finset.sum_congr rfl fun n _ => iterate_euler_apply P k n

/-- Algebraic Taylor uniqueness for the Euler operator in characteristic
zero.  No convergence or analytic continuation is used. -/
theorem eq_zero_of_eval_one_iterate_euler_eq_zero [CharZero K]
    (P : LaurentPolynomial K)
    (hP : ∀ k : ℕ,
      LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) (euler^[k] P) = 0) :
    P = 0 := by
  have hz := coefficients_eq_zero_of_moments P.support (fun n : ℤ => (n : K))
    Int.cast_injective P (fun k => by rw [← eval_one_iterate_euler]; exact hP k)
  ext n
  by_cases hn : n ∈ P.support
  · exact hz n hn
  · exact Finsupp.notMem_support_iff.mp hn

end HGM.Core.ZariskiEuler
