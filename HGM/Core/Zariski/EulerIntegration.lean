import HGM.Core.Zariski.Euler
import HGM.Core.Zariski.Differential

/-!
# Integrating invariant polynomial derivations along Laurent curves

A Laurent curve whose Euler velocity is a prescribed polynomial vector
field lies in a closed set if that vector field preserves its vanishing
ideal and the curve starts in the closed set.  This is an algebraic proof:
all Euler iterates vanish at one, so the finite Laurent uniqueness theorem
annihilates the entire pullback polynomial.

The curve equations and the ideal-preservation hypothesis are explicit.
No correspondence between Lie algebras and connected groups is assumed.
-/

noncomputable section

namespace HGM.Core.ZariskiEuler

open HGM.Zariski

variable {K σ α : Type*} [Field K]

@[simp] theorem laurentCurvePolynomial_zero (F : σ → LaurentPolynomial K) :
    laurentCurvePolynomial F (0 : MvPolynomial σ K) = 0 := by
  simp [laurentCurvePolynomial]

@[simp] theorem laurentCurvePolynomial_C (F : σ → LaurentPolynomial K) (a : K) :
    laurentCurvePolynomial F (MvPolynomial.C a) = LaurentPolynomial.C a := by
  simp [laurentCurvePolynomial]

@[simp] theorem laurentCurvePolynomial_X (F : σ → LaurentPolynomial K) (i : σ) :
    laurentCurvePolynomial F (MvPolynomial.X i) = F i := by
  simp [laurentCurvePolynomial]

@[simp] theorem laurentCurvePolynomial_add (F : σ → LaurentPolynomial K)
    (P Q : MvPolynomial σ K) :
    laurentCurvePolynomial F (P + Q) =
      laurentCurvePolynomial F P + laurentCurvePolynomial F Q := by
  simp [laurentCurvePolynomial]

@[simp] theorem laurentCurvePolynomial_mul (F : σ → LaurentPolynomial K)
    (P Q : MvPolynomial σ K) :
    laurentCurvePolynomial F (P * Q) =
      laurentCurvePolynomial F P * laurentCurvePolynomial F Q := by
  simp [laurentCurvePolynomial]

/-- Checking the Euler equation on the actual coordinate variables suffices
to intertwine the entire polynomial derivation. -/
theorem laurentCurvePolynomial_derivation (F : σ → LaurentPolynomial K)
    (D : Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    (hF : ∀ i, laurentCurvePolynomial F (D (MvPolynomial.X i)) = euler (F i))
    (P : MvPolynomial σ K) :
    laurentCurvePolynomial F (D P) = euler (laurentCurvePolynomial F P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, laurentCurvePolynomial_add, euler_add, hP, hQ]
  | mul_X P i hP =>
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, laurentCurvePolynomial_add, laurentCurvePolynomial_mul,
        laurentCurvePolynomial_X, hP, hF, euler_mul]
      ring

/-- A genuine integration lemma with explicit Laurent Euler compatibility.
`hpres` says precisely that the given operator preserves the actual
polynomials vanishing on the original set. -/
theorem laurentFamily_mem_closure_of_euler [CharZero K]
    (coord : α → σ → K) (s : Set α) (f : Kˣ → α)
    (F : σ → LaurentPolynomial K)
    (hf : ∀ t i, coord (f t) i = LaurentPolynomial.eval₂ (RingHom.id K) t (F i))
    (hbase : f 1 ∈ closure coord s)
    (D : MvPolynomial σ K → MvPolynomial σ K)
    (hpres : ∀ P, (∀ x ∈ s, MvPolynomial.eval (coord x) P = 0) →
      ∀ x ∈ s, MvPolynomial.eval (coord x) (D P) = 0)
    (hintertwine : ∀ P,
      laurentCurvePolynomial F (D P) = euler (laurentCurvePolynomial F P))
    (t : Kˣ) : f t ∈ closure coord s := by
  intro P hP
  have hiter : ∀ k : ℕ,
      ∀ x ∈ s, MvPolynomial.eval (coord x) (D^[k] P) = 0 := by
    intro k
    induction k with
    | zero => exact hP
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hpres _ ih
  have hcompat : ∀ k : ℕ,
      laurentCurvePolynomial F (D^[k] P) = euler^[k] (laurentCurvePolynomial F P) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', hintertwine, ih,
          Function.iterate_succ_apply']
  have hzero : laurentCurvePolynomial F P = 0 := by
    apply eq_zero_of_eval_one_iterate_euler_eq_zero
    intro k
    rw [← hcompat, eval_laurentCurvePolynomial]
    simpa only [← hf] using hbase (D^[k] P) (hiter k)
  have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) t) hzero
  rw [eval_laurentCurvePolynomial, map_zero] at h
  simpa only [← hf] using h

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A Laurent matrix curve integrates an ideal-preserving right-invariant
derivation when its coordinate variables satisfy the actual Euler equations.
The inverse-matrix coordinates are included in `F` and in `rightField`. -/
theorem laurentFamily_mem_matrixClosure_of_vanishingLieAlgebra [CharZero K]
    (Γ : Subgroup (Matrix.GeneralLinearGroup n K)) (N : Matrix n n K)
    (hN : N ∈ vanishingLieAlgebra (Γ : Set _))
    (f : Kˣ → Matrix.GeneralLinearGroup n K)
    (F : (Bool × n × n) → LaurentPolynomial K)
    (hf : ∀ t i, matrixCoord (f t) i =
      LaurentPolynomial.eval₂ (RingHom.id K) t (F i))
    (hf1 : f 1 = 1)
    (hF : ∀ i, laurentCurvePolynomial F (rightField N i) = euler (F i))
    (t : Kˣ) : f t ∈ matrixClosure Γ := by
  apply laurentFamily_mem_closure_of_euler matrixCoord (Γ : Set _) f F hf
    (by
      intro P hP
      rw [hf1]
      exact hP 1 Γ.one_mem)
    (rightDerivation N)
  · intro P hP
    exact hN P hP
  · apply laurentCurvePolynomial_derivation
    intro i
    simpa only [rightDerivation_X] using hF i

/-- The same algebraic integration criterion stated with the actual
identity tangent space of a matrix subgroup. -/
theorem laurentFamily_mem_matrixClosure_of_tangentSpace [CharZero K]
    (Γ : Subgroup (Matrix.GeneralLinearGroup n K)) (N : Matrix n n K)
    (hN : matrixDirection N ∈ tangentSpace matrixCoord (Γ : Set _) 1)
    (f : Kˣ → Matrix.GeneralLinearGroup n K)
    (F : (Bool × n × n) → LaurentPolynomial K)
    (hf : ∀ t i, matrixCoord (f t) i =
      LaurentPolynomial.eval₂ (RingHom.id K) t (F i))
    (hf1 : f 1 = 1)
    (hF : ∀ i, laurentCurvePolynomial F (rightField N i) = euler (F i))
    (t : Kˣ) : f t ∈ matrixClosure Γ :=
  laurentFamily_mem_matrixClosure_of_vanishingLieAlgebra Γ N
    (HGM.Core.ZariskiDifferential.mem_vanishingLieAlgebra_of_mem_tangentSpace Γ N hN)
    f F hf hf1 hF t

end HGM.Core.ZariskiEuler
