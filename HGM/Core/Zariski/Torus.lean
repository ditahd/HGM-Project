import HGM.Core.Zariski.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.OrderOfElement

/-! # Cyclic density in an explicitly parametrized split torus

The proof uses Laurent polynomials and infinitely many distinct powers;
it assumes no classification of algebraic subgroups of a torus.
-/

noncomputable section

namespace HGM.Zariski

open Polynomial

variable {K α σ : Type*} [Field K]

/-- A Laurent polynomial with infinitely many distinct nonzero roots is zero. -/
theorem laurent_eq_zero_of_infinite_unit_roots (P : LaurentPolynomial K)
    (u : ℕ → Kˣ) (hu : Function.Injective (fun k => (u k : K)))
    (hP : ∀ k, LaurentPolynomial.eval₂ (RingHom.id K) (u k) P = 0) : P = 0 := by
  obtain ⟨m, Q, hQ⟩ := LaurentPolynomial.exists_T_pow P
  have hroot (k : ℕ) : Polynomial.eval (u k : K) Q = 0 := by
    have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) (u k)) hQ
    simp only [LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id,
      map_mul, hP k, zero_mul] at h
    exact h
  have hQzero : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective hu).mono
    rintro x ⟨k, rfl⟩
    exact hroot k
  have hprod : P * LaurentPolynomial.T (m : ℤ) = 0 := by
    simpa only [hQzero, map_zero] using hQ.symm
  exact (mul_eq_zero.mp hprod).resolve_right (LaurentPolynomial.isUnit_T (m : ℤ)).ne_zero

/-- Pullback of a polynomial along a Laurent-polynomial parametrization. -/
def laurentCurvePolynomial (F : σ → LaurentPolynomial K) (P : MvPolynomial σ K) :
    LaurentPolynomial K :=
  MvPolynomial.eval₂ LaurentPolynomial.C F P

theorem eval_laurentCurvePolynomial (F : σ → LaurentPolynomial K)
    (P : MvPolynomial σ K) (u : Kˣ) :
    LaurentPolynomial.eval₂ (RingHom.id K) u (laurentCurvePolynomial F P) =
      MvPolynomial.eval (fun i => LaurentPolynomial.eval₂ (RingHom.id K) u (F i)) P := by
  rw [laurentCurvePolynomial, MvPolynomial.eval₂_comp_left]
  congr 1
  ext c
  simp [LaurentPolynomial.eval₂_C]

/-- An infinite-order parameter has pairwise distinct natural powers. -/
theorem unit_pow_values_injective (u : Kˣ) (hu : ¬ IsOfFinOrder u) :
    Function.Injective (fun k : ℕ => ((u ^ k : Kˣ) : K)) := by
  intro i j h
  exact (injective_pow_iff_not_isOfFinOrder.mpr hu) (Units.ext h)

/-- A Laurent-parametrized family is contained in the Zariski closure as
soon as it contains powers of one infinite-order parameter. This is the
one-dimensional split-torus closure argument in `prop:density`. -/
theorem laurentFamily_mem_closure_of_powers (coord : α → σ → K) (s : Set α)
    (f : Kˣ → α) (F : σ → LaurentPolynomial K)
    (hf : ∀ u i, coord (f u) i = LaurentPolynomial.eval₂ (RingHom.id K) u (F i))
    (a : Kˣ) (ha : ¬ IsOfFinOrder a)
    (hmem : ∀ k : ℕ, f (a ^ k) ∈ closure coord s) (u : Kˣ) :
    f u ∈ closure coord s := by
  intro P hP
  have hz : laurentCurvePolynomial F P = 0 := by
    apply laurent_eq_zero_of_infinite_unit_roots _ (fun k => a ^ k)
      (unit_pow_values_injective a ha)
    intro k
    rw [eval_laurentCurvePolynomial]
    simpa only [← hf] using hmem k P hP
  have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) u) hz
  rw [eval_laurentCurvePolynomial] at h
  simpa only [map_zero, ← hf] using h

end HGM.Zariski
