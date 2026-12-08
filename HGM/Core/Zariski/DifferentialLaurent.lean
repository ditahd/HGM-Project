import HGM.Core.Zariski.Differential
import HGM.Core.Zariski.Euler

/-!
# Tangents of Laurent-parametrized families

An actual Laurent-parametrized curve in a polynomial-vanishing closure has
its Euler velocity at parameter one in the actual Zariski tangent space.
This includes nontrivial split tori, which do not admit polynomial
parametrizations with polynomial inverse coordinates.
-/

noncomputable section

namespace HGM.Core.ZariskiDifferential

open HGM.Zariski HGM.Core.ZariskiEuler

variable {K α σ : Type*} [Field K]

/-- A Laurent polynomial vanishing at every nonzero point of an infinite
field is zero, by clearing its negative exponents. -/
theorem laurent_eq_zero_of_all_unit_roots [Infinite K] (P : LaurentPolynomial K)
    (hP : ∀ u : Kˣ, LaurentPolynomial.eval₂ (RingHom.id K) u P = 0) : P = 0 := by
  obtain ⟨m, Q, hQ⟩ := LaurentPolynomial.exists_T_pow P
  have hroot (x : K) (hx : x ≠ 0) : Polynomial.eval x Q = 0 := by
    have h := congrArg
      (LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 x hx)) hQ
    simpa only [LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id,
      map_mul, hP, zero_mul, Units.val_mk0] using h
  have hQzero : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ.diff (Set.finite_singleton (0 : K))).mono
    intro x hx
    exact hroot x (by simpa only [Set.mem_singleton_iff] using hx.2)
  have hprod : P * LaurentPolynomial.T (m : ℤ) = 0 := by
    simpa only [hQzero, map_zero] using hQ.symm
  exact (mul_eq_zero.mp hprod).resolve_right
    (LaurentPolynomial.isUnit_T (m : ℤ)).ne_zero

/-- The chain rule for evaluation at one of the genuine Euler derivative
of a polynomial restricted to a Laurent family. -/
theorem eval_euler_laurentCurvePolynomial (F : σ → LaurentPolynomial K)
    (P : MvPolynomial σ K) :
    LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)
      (euler (laurentCurvePolynomial F P)) =
        lineDerivative
          (fun i => LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) (F i))
          (fun i => LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) (euler (F i))) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [laurentCurvePolynomial]
  | add P Q hP hQ =>
      rw [show laurentCurvePolynomial F (P + Q) =
          laurentCurvePolynomial F P + laurentCurvePolynomial F Q by
        simp [laurentCurvePolynomial]]
      rw [euler_add, map_add, lineDerivative_add, hP, hQ]
  | mul_X P i hP =>
      rw [show laurentCurvePolynomial F (P * MvPolynomial.X i) =
          laurentCurvePolynomial F P * F i by simp [laurentCurvePolynomial]]
      rw [euler_mul, map_add, map_mul, map_mul, hP,
        eval_laurentCurvePolynomial, lineDerivative_mul, lineDerivative_X,
        MvPolynomial.eval_X]

/-- Every genuine Laurent family in a polynomial-vanishing closure supplies
its actual Euler tangent at parameter one. -/
theorem laurentFamily_direction_mem_tangentSpace [Infinite K]
    (coord : α → σ → K) (s : Set α) (f : Kˣ → α)
    (F : σ → LaurentPolynomial K)
    (hf : ∀ u i,
      coord (f u) i = LaurentPolynomial.eval₂ (RingHom.id K) u (F i))
    (hmem : ∀ u, f u ∈ closure coord s) :
    (fun i => LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) (euler (F i))) ∈
      tangentSpace coord s (f 1) := by
  intro P hP
  have hz : laurentCurvePolynomial F P = 0 := by
    apply laurent_eq_zero_of_all_unit_roots
    intro u
    rw [eval_laurentCurvePolynomial]
    simpa only [← hf] using hmem u P hP
  have hd : LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)
      (euler (laurentCurvePolynomial F P)) = 0 := by
    rw [hz, euler_zero, map_zero]
  rw [eval_euler_laurentCurvePolynomial] at hd
  change lineDerivative (coord (f 1))
    (fun i => LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) (euler (F i))) P = 0
  simpa only [← hf] using hd

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A Laurent matrix family through the identity, lying in an actual
subgroup's closure, gives an ideal-preserving invariant derivation from
its verified coordinate velocity. -/
theorem laurentFamily_mem_vanishingLieAlgebra [Infinite K]
    (Γ : Subgroup (Matrix.GeneralLinearGroup n K))
    (f : Kˣ → Matrix.GeneralLinearGroup n K)
    (F : Bool × n × n → LaurentPolynomial K)
    (hf : ∀ u i,
      matrixCoord (f u) i = LaurentPolynomial.eval₂ (RingHom.id K) u (F i))
    (hone : f 1 = 1) (hmem : ∀ u, f u ∈ matrixClosure Γ)
    (N : Matrix n n K)
    (hvelocity : (fun i => LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)
      (euler (F i))) = matrixDirection N) :
    N ∈ vanishingLieAlgebra (Γ : Set _) := by
  apply mem_vanishingLieAlgebra_of_mem_tangentSpace
  have hm (u : Kˣ) : f u ∈ closure matrixCoord
      (Γ : Set (Matrix.GeneralLinearGroup n K)) := hmem u
  have ht := laurentFamily_direction_mem_tangentSpace matrixCoord
    (Γ : Set (Matrix.GeneralLinearGroup n K)) f F hf hm
  rw [hone, hvelocity] at ht
  exact ht

end HGM.Core.ZariskiDifferential
