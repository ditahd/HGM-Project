import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # The geometric family in the Dwork example

These are the actual defining polynomial and projective zero locus, not a
renaming of the companion representation. The Jacobian calculation below is
a prerequisite for the geometric monodromy theorem. Neither the cohomology of
the family nor its period/analytic-continuation identification is asserted here.
-/

noncomputable section
namespace HGM.Extras.DworkGeometry
open scoped BigOperators LinearAlgebra.Projectivization

/-- The homogeneous degree-`N` polynomial of the Dwork family. -/
def dworkPolynomial (N : ℕ) (ψ : ℂ) : MvPolynomial (Fin N) ℂ :=
  (∑ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) ℂ) ^ N) -
    MvPolynomial.C ((N : ℂ) * ψ) * ∏ i : Fin N, MvPolynomial.X i

def dworkForm (N : ℕ) (ψ : ℂ) (x : Fin N → ℂ) : ℂ :=
  (∑ i : Fin N, x i ^ N) - (N : ℂ) * ψ * ∏ i : Fin N, x i

theorem dworkPolynomial_eval (N : ℕ) (ψ : ℂ) (x : Fin N → ℂ) :
    MvPolynomial.eval x (dworkPolynomial N ψ) = dworkForm N ψ x := by
  simp [dworkPolynomial, dworkForm]

/-- The degree is the number of variables, so scalar multiplication preserves
the zero locus and gives a projective hypersurface. -/
theorem dworkForm_smul (N : ℕ) (ψ c : ℂ) (x : Fin N → ℂ) :
    dworkForm N ψ (c • x) = c ^ N * dworkForm N ψ x := by
  simp only [dworkForm, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum]
  ring

/-- The actual projective zero locus of the defining homogeneous polynomial. -/
def projectiveFiber (N : ℕ) (ψ : ℂ) : Set (ℙ ℂ (Fin N → ℂ)) :=
  {p | ∃ (x : Fin N → ℂ) (hx : x ≠ 0),
    p = Projectivization.mk ℂ x hx ∧ dworkForm N ψ x = 0}

/-- The diagonal root-of-unity symmetries used when taking the invariant
primitive cohomology preserve each fiber. -/
theorem dworkForm_diagonal_symmetry (N : ℕ) (ψ : ℂ) (ζ x : Fin N → ℂ)
    (hζ : ∀ i, ζ i ^ N = 1) (hprod : ∏ i, ζ i = 1) :
    dworkForm N ψ (fun i => ζ i * x i) = dworkForm N ψ x := by
  simp [dworkForm, mul_pow, hζ, Finset.prod_mul_distrib, hprod]

/-- The normalized components of the Jacobian are the partial derivatives
divided by `N`. -/
def dworkGradient (N : ℕ) (ψ : ℂ) (x : Fin N → ℂ) (i : Fin N) : ℂ :=
  x i ^ (N - 1) - ψ * ∏ j ∈ Finset.univ.erase i, x j

private theorem pderiv_prod_X {N : ℕ} (s : Finset (Fin N)) (i : Fin N) :
    MvPolynomial.pderiv i (∏ j ∈ s, MvPolynomial.X j : MvPolynomial (Fin N) ℂ) =
      if i ∈ s then ∏ j ∈ s.erase i, MvPolynomial.X j else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      by_cases hia : i = a
      · subst a
        simp [Finset.prod_insert, ha, ih]
      · by_cases hi : i ∈ s
        · simp [Finset.prod_insert, ha,
            MvPolynomial.pderiv_X_of_ne (Ne.symm hia), ih, hi, hia,
            Finset.erase_insert_of_ne (Ne.symm hia)]
        · simp [Finset.prod_insert, ha,
            MvPolynomial.pderiv_X_of_ne (Ne.symm hia), ih, hi, hia]

/-- These are the actual polynomial partial derivatives. -/
theorem dworkPolynomial_pderiv_eval (N : ℕ) (ψ : ℂ) (x : Fin N → ℂ) (i : Fin N) :
    MvPolynomial.eval x (MvPolynomial.pderiv i (dworkPolynomial N ψ)) =
      (N : ℂ) * dworkGradient N ψ x i := by
  classical
  have hs : MvPolynomial.pderiv i (∑ j : Fin N, MvPolynomial.X j ^ N :
      MvPolynomial (Fin N) ℂ) = (N : MvPolynomial (Fin N) ℂ) *
        MvPolynomial.X i ^ (N - 1) := by
    simp [MvPolynomial.pderiv_X, Pi.single_apply]
  have ht : MvPolynomial.pderiv i
      (MvPolynomial.C ((N : ℂ) * ψ) * ∏ j : Fin N, MvPolynomial.X j) =
      MvPolynomial.C ((N : ℂ) * ψ) * ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j := by
    rw [MvPolynomial.pderiv_C_mul, pderiv_prod_X, if_pos (Finset.mem_univ i)]
  rw [dworkPolynomial, map_sub, hs, ht]
  simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    map_natCast, map_prod, dworkGradient]
  ring

theorem dworkGradient_scaled {N : ℕ} (hN : 1 ≤ N) (ψ : ℂ)
    (x : Fin N → ℂ) (i : Fin N) :
    x i * dworkGradient N ψ x i = x i ^ N - ψ * ∏ j, x j := by
  have hp : x i * ∏ j ∈ Finset.univ.erase i, x j = ∏ j, x j :=
    Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)
  have hxpow : x i * x i ^ (N - 1) = x i ^ N := by
    rw [← pow_succ', Nat.sub_add_cancel hN]
  simp only [dworkGradient, mul_sub, hxpow]
  rw [mul_left_comm (x i) ψ, hp]

/-- Every nonzero critical vector can occur only above an `N`th root of
unity. This proves the essential Jacobian calculation for the smooth base. -/
theorem root_of_nonzero_critical_vector {N : ℕ} (hN : 1 ≤ N) (ψ : ℂ)
    (x : Fin N → ℂ) (hx : x ≠ 0)
    (hcrit : ∀ i, x i ^ N = ψ * ∏ j, x j) : ψ ^ N = 1 := by
  have hNi : N ≠ 0 := by omega
  have hxi : ∀ i, x i ≠ 0 := by
    intro i hi
    have hzero : ψ * ∏ j, x j = 0 := by
      rw [← hcrit i, hi, zero_pow hNi]
    apply hx
    funext j
    have hj : x j ^ N = 0 := by rw [hcrit j, hzero]
    exact (pow_eq_zero_iff hNi).mp hj
  have hP : (∏ j, x j) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hxi i)
  have hprod := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => hcrit i)
  have heq : (∏ j, x j) ^ N = ψ ^ N * (∏ j, x j) ^ N := by
    simpa only [Finset.prod_pow, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_pow] using hprod
  apply mul_right_cancel₀ (pow_ne_zero N hP)
  simpa only [one_mul] using heq.symm

theorem root_of_gradient_zero {N : ℕ} (hN : 1 ≤ N) (ψ : ℂ)
    (x : Fin N → ℂ) (hx : x ≠ 0)
    (hgrad : ∀ i, dworkGradient N ψ x i = 0) : ψ ^ N = 1 := by
  apply root_of_nonzero_critical_vector hN ψ x hx
  intro i
  have hi := dworkGradient_scaled hN ψ x i
  rw [hgrad i, mul_zero] at hi
  exact sub_eq_zero.mp hi.symm

/-- Over the complement of the roots of unity the projective hypersurface
has no vector where all normalized partial derivatives vanish. -/
theorem gradient_nonzero_off_roots {N : ℕ} (hN : 1 ≤ N) (ψ : ℂ)
    (hψ : ψ ^ N ≠ 1) (x : Fin N → ℂ) (hx : x ≠ 0) :
    ∃ i, dworkGradient N ψ x i ≠ 0 := by
  classical
  by_contra h
  apply hψ
  apply root_of_gradient_zero hN ψ x hx
  intro i
  by_contra hi
  exact h ⟨i, hi⟩

theorem polynomial_jacobian_nonzero_off_roots {N : ℕ} (hN : 1 ≤ N) (ψ : ℂ)
    (hψ : ψ ^ N ≠ 1) (x : Fin N → ℂ) (hx : x ≠ 0) :
    ∃ i, MvPolynomial.eval x (MvPolynomial.pderiv i (dworkPolynomial N ψ)) ≠ 0 := by
  obtain ⟨i, hi⟩ := gradient_nonzero_off_roots hN ψ hψ x hx
  refine ⟨i, ?_⟩
  rw [dworkPolynomial_pderiv_eval]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega : N ≠ 0)) hi

/-- The parameter on which the rank-`N-1` invariant system descends. -/
def descendedParameter (N : ℕ) (ψ : ℂ) : ℂ := ψ⁻¹ ^ N

@[simp] theorem descendedParameter_mul {N : ℕ} {ψ : ℂ} (hψ : ψ ≠ 0) :
    descendedParameter N ψ * ψ ^ N = 1 := by
  rw [descendedParameter, ← mul_pow, inv_mul_cancel₀ hψ, one_pow]

end HGM.Extras.DworkGeometry
