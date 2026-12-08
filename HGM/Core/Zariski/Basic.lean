import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Ring

/-!
# Polynomial-vanishing closure of matrix groups

The Zariski closure is defined by the vanishing of all polynomial functions.
For the general linear group we use both matrix and inverse-matrix entries;
this affine embedding makes inversion and translations polynomial maps.
-/

noncomputable section

namespace HGM.Zariski

open Polynomial
open scoped BigOperators

variable {K α β σ τ : Type*} [Field K]

/-- Zariski closure with respect to a specified affine coordinate map. -/
def closure (coord : α → σ → K) (s : Set α) : Set α :=
  {x | ∀ P : MvPolynomial σ K,
    (∀ y ∈ s, MvPolynomial.eval (coord y) P = 0) →
      MvPolynomial.eval (coord x) P = 0}

theorem subset_closure (coord : α → σ → K) (s : Set α) :
    s ⊆ closure coord s := by
  intro x hx P hP
  exact hP x hx

theorem closure_mono (coord : α → σ → K) {s t : Set α} (hst : s ⊆ t) :
    closure coord s ⊆ closure coord t := by
  intro x hx P hP
  exact hx P fun y hy => hP y (hst hy)

@[simp] theorem closure_closure (coord : α → σ → K) (s : Set α) :
    closure coord (closure coord s) = closure coord s := by
  apply Set.Subset.antisymm
  · intro x hx P hP
    exact hx P fun y hy => hy P hP
  · exact subset_closure coord _

/-- Pulling back a polynomial along a polynomial coordinate map. -/
def pullback (F : τ → MvPolynomial σ K) (P : MvPolynomial τ K) : MvPolynomial σ K :=
  MvPolynomial.eval₂ MvPolynomial.C F P

theorem eval_pullback (F : τ → MvPolynomial σ K) (P : MvPolynomial τ K)
    (x : σ → K) :
    MvPolynomial.eval x (pullback F P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (F i)) P := by
  exact (MvPolynomial.eval_assoc F x P).symm

/-- A map given by polynomial coordinates respects polynomial-vanishing
closure. The polynomial representation, rather than continuity, is the input. -/
theorem map_mem_closure (coord : α → σ → K) (coord' : β → τ → K)
    (f : α → β) (F : τ → MvPolynomial σ K)
    (hf : ∀ x i, coord' (f x) i = MvPolynomial.eval (coord x) (F i))
    {s : Set α} {t : Set β} (hst : Set.MapsTo f s t)
    {x : α} (hx : x ∈ closure coord s) : f x ∈ closure coord' t := by
  intro P hP
  have hvan : ∀ y ∈ s, MvPolynomial.eval (coord y) (pullback F P) = 0 := by
    intro y hy
    rw [eval_pullback]
    simpa only [← hf] using hP (f y) (hst hy)
  have h := hx (pullback F P) hvan
  rw [eval_pullback] at h
  simpa only [← hf] using h

section MatrixGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Forward and inverse matrix entries provide affine coordinates on GL. -/
def matrixCoord (g : Matrix.GeneralLinearGroup n K) : Bool × n × n → K
  | (false, i, j) => g.val i j
  | (true, i, j) => g.inv i j

/-- Coordinate polynomials for inversion. -/
def inversePolys : Bool × n × n → MvPolynomial (Bool × n × n) K
  | (b, i, j) => MvPolynomial.X (!b, i, j)

theorem matrixCoord_inv (g : Matrix.GeneralLinearGroup n K) (i : Bool × n × n) :
    matrixCoord g⁻¹ i = MvPolynomial.eval (matrixCoord g) (inversePolys i) := by
  rcases i with ⟨b, i, j⟩
  cases b <;> simp [matrixCoord, inversePolys]

/-- Coordinate polynomials for left translation. On inverse entries the
multiplication order reverses, as required by `(g*h)⁻¹=h⁻¹*g⁻¹`. -/
def leftPolys (g : Matrix.GeneralLinearGroup n K) :
    Bool × n × n → MvPolynomial (Bool × n × n) K
  | (false, i, j) => ∑ k, MvPolynomial.C (g.val i k) * MvPolynomial.X (false, k, j)
  | (true, i, j) => ∑ k, MvPolynomial.X (true, i, k) * MvPolynomial.C (g.inv k j)

/-- Coordinate polynomials for right translation. -/
def rightPolys (g : Matrix.GeneralLinearGroup n K) :
    Bool × n × n → MvPolynomial (Bool × n × n) K
  | (false, i, j) => ∑ k, MvPolynomial.X (false, i, k) * MvPolynomial.C (g.val k j)
  | (true, i, j) => ∑ k, MvPolynomial.C (g.inv i k) * MvPolynomial.X (true, k, j)

theorem matrixCoord_mul_left (g h : Matrix.GeneralLinearGroup n K)
    (i : Bool × n × n) :
    matrixCoord (g * h) i = MvPolynomial.eval (matrixCoord h) (leftPolys g i) := by
  rcases i with ⟨b, i, j⟩
  cases b <;> simp [matrixCoord, leftPolys, Matrix.mul_apply]

theorem matrixCoord_mul_right (g h : Matrix.GeneralLinearGroup n K)
    (i : Bool × n × n) :
    matrixCoord (g * h) i = MvPolynomial.eval (matrixCoord g) (rightPolys h i) := by
  rcases i with ⟨b, i, j⟩
  cases b <;> simp [matrixCoord, rightPolys, Matrix.mul_apply]

/-- The polynomial-vanishing closure of a matrix subgroup is a subgroup. -/
def matrixClosure (Γ : Subgroup (Matrix.GeneralLinearGroup n K)) :
    Subgroup (Matrix.GeneralLinearGroup n K) where
  carrier := closure matrixCoord (Γ : Set (Matrix.GeneralLinearGroup n K))
  one_mem' := subset_closure matrixCoord _ Γ.one_mem
  inv_mem' := by
    intro g hg
    exact map_mem_closure matrixCoord matrixCoord Inv.inv inversePolys
      matrixCoord_inv (fun _ h => Γ.inv_mem h) hg
  mul_mem' := by
    intro g h hg hh P hP
    have hvan : ∀ h' ∈ Γ, MvPolynomial.eval (matrixCoord h') (pullback (leftPolys g) P) = 0 := by
      intro h' hh'
      rw [eval_pullback]
      simp only [← matrixCoord_mul_left]
      have hvan' : ∀ g' ∈ Γ,
          MvPolynomial.eval (matrixCoord g') (pullback (rightPolys h') P) = 0 := by
        intro g' hg'
        rw [eval_pullback]
        simpa only [← matrixCoord_mul_right] using hP (g' * h') (Γ.mul_mem hg' hh')
      have h := hg (pullback (rightPolys h') P) hvan'
      rw [eval_pullback] at h
      simpa only [← matrixCoord_mul_right] using h
    have h := hh (pullback (leftPolys g) P) hvan
    rw [eval_pullback] at h
    simpa only [← matrixCoord_mul_left] using h

theorem le_matrixClosure (Γ : Subgroup (Matrix.GeneralLinearGroup n K)) :
    Γ ≤ matrixClosure Γ := subset_closure matrixCoord _

end MatrixGroup

/-- Restriction of a multivariate polynomial to an affine parameter line. -/
def linePolynomial (a b : σ → K) (P : MvPolynomial σ K) : K[X] :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) P

theorem eval_linePolynomial (a b : σ → K) (P : MvPolynomial σ K) (t : K) :
    Polynomial.eval t (linePolynomial a b P) =
      MvPolynomial.eval (fun i => a i + t * b i) P := by
  change (Polynomial.evalRingHom t) (linePolynomial a b P) = _
  rw [linePolynomial, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext c
    simp
  · funext i
    simp
    ring

/-- A polynomial vanishing at every natural number vanishes identically in
characteristic zero. -/
theorem polynomial_eq_zero_of_nat_roots [CharZero K] (P : K[X])
    (hP : ∀ k : ℕ, Polynomial.eval (k : K) P = 0) : P = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
  rintro x ⟨k, rfl⟩
  exact hP k

/-- Natural-number points suffice to place the entire affine line in a
polynomial-vanishing closure. This is the root-counting step in the
symplectic part of `prop:density`. -/
theorem line_mem_closure [CharZero K] (coord : α → σ → K) (s : Set α)
    (f : K → α) (a b : σ → K)
    (hf : ∀ t i, coord (f t) i = a i + t * b i)
    (hmem : ∀ k : ℕ, f (k : K) ∈ closure coord s) (t : K) :
    f t ∈ closure coord s := by
  intro P hP
  have hz : linePolynomial a b P = 0 := by
    apply polynomial_eq_zero_of_nat_roots
    intro k
    rw [eval_linePolynomial]
    simpa only [← hf] using hmem k P hP
  have h := congrArg (Polynomial.eval t) hz
  rw [eval_linePolynomial] at h
  simpa only [Polynomial.eval_zero, ← hf] using h

/-- Polynomial pullback along a one-parameter polynomial curve. -/
def curvePolynomial (F : σ → K[X]) (P : MvPolynomial σ K) : K[X] :=
  MvPolynomial.eval₂ Polynomial.C F P

theorem eval_curvePolynomial (F : σ → K[X]) (P : MvPolynomial σ K) (t : K) :
    Polynomial.eval t (curvePolynomial F P) =
      MvPolynomial.eval (fun i => Polynomial.eval t (F i)) P := by
  change (Polynomial.evalRingHom t) (curvePolynomial F P) = _
  rw [curvePolynomial, MvPolynomial.eval₂_comp_left]
  congr 1
  ext c
  simp

/-- Specializing a polynomial curve at a finite exceptional parameter set
preserves membership in a Zariski closure. -/
theorem curve_mem_closure_of_cofinite [Infinite K] (coord : α → σ → K)
    (s : Set α) (f : K → α) (F : σ → K[X])
    (hf : ∀ t i, coord (f t) i = Polynomial.eval t (F i))
    (bad : Set K) (hbad : bad.Finite)
    (hmem : ∀ t, t ∉ bad → f t ∈ closure coord s) (t : K) :
    f t ∈ closure coord s := by
  intro P hP
  have hz : curvePolynomial F P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ.diff hbad).mono
    intro c hc
    change Polynomial.eval c (curvePolynomial F P) = 0
    rw [eval_curvePolynomial]
    simpa only [← hf] using hmem c hc.2 P hP
  have h := congrArg (Polynomial.eval t) hz
  rw [eval_curvePolynomial] at h
  simpa only [Polynomial.eval_zero, ← hf] using h

/-- The actual formal directional derivative of `P` at `a` in direction `v`. -/
def lineDerivative (a v : σ → K) (P : MvPolynomial σ K) : K :=
  Polynomial.eval 0 (Polynomial.derivative (linePolynomial a v P))

@[simp] theorem linePolynomial_C (a v : σ → K) (c : K) :
    linePolynomial a v (MvPolynomial.C c) = Polynomial.C c := by
  simp [linePolynomial]

@[simp] theorem linePolynomial_X (a v : σ → K) (i : σ) :
    linePolynomial a v (MvPolynomial.X i) =
      Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i) := by
  simp [linePolynomial]

theorem linePolynomial_add (a v : σ → K) (P Q : MvPolynomial σ K) :
    linePolynomial a v (P + Q) = linePolynomial a v P + linePolynomial a v Q := by
  exact MvPolynomial.eval₂_add _ _

theorem linePolynomial_mul (a v : σ → K) (P Q : MvPolynomial σ K) :
    linePolynomial a v (P * Q) = linePolynomial a v P * linePolynomial a v Q := by
  exact MvPolynomial.eval₂_mul _ _

@[simp] theorem linePolynomial_eval_zero (a v : σ → K) (P : MvPolynomial σ K) :
    Polynomial.eval 0 (linePolynomial a v P) = MvPolynomial.eval a P := by
  rw [eval_linePolynomial]
  simp

@[simp] theorem lineDerivative_C (a v : σ → K) (c : K) :
    lineDerivative a v (MvPolynomial.C c) = 0 := by
  simp [lineDerivative]

@[simp] theorem lineDerivative_X (a v : σ → K) (i : σ) :
    lineDerivative a v (MvPolynomial.X i) = v i := by
  simp [lineDerivative, Polynomial.derivative_mul]

theorem lineDerivative_add (a v : σ → K) (P Q : MvPolynomial σ K) :
    lineDerivative a v (P + Q) = lineDerivative a v P + lineDerivative a v Q := by
  simp only [lineDerivative, linePolynomial_add, Polynomial.derivative_add,
    Polynomial.eval_add]

/-- The product rule for the actual directional derivative. -/
theorem lineDerivative_mul (a v : σ → K) (P Q : MvPolynomial σ K) :
    lineDerivative a v (P * Q) =
      lineDerivative a v P * MvPolynomial.eval a Q +
        MvPolynomial.eval a P * lineDerivative a v Q := by
  simp only [lineDerivative, linePolynomial_mul, Polynomial.derivative_mul,
    Polynomial.eval_add, Polynomial.eval_mul, linePolynomial_eval_zero]

theorem lineDerivative_add_direction (a v w : σ → K) (P : MvPolynomial σ K) :
    lineDerivative a (v + w) P = lineDerivative a v P + lineDerivative a w P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
      rw [lineDerivative_add, lineDerivative_add, lineDerivative_add, hP, hQ]
      ring
  | mul_X P i hP =>
      simp only [lineDerivative_mul, lineDerivative_X, MvPolynomial.eval_X,
        Pi.add_apply, hP]
      ring

theorem lineDerivative_smul_direction (a v : σ → K) (c : K)
    (P : MvPolynomial σ K) :
    lineDerivative a (c • v) P = c * lineDerivative a v P := by
  induction P using MvPolynomial.induction_on with
  | C d => simp
  | add P Q hP hQ =>
      rw [lineDerivative_add, lineDerivative_add, hP, hQ]
      ring
  | mul_X P i hP =>
      simp only [lineDerivative_mul, lineDerivative_X, MvPolynomial.eval_X,
        Pi.smul_apply, smul_eq_mul, hP]
      ring

/-- The differential of a polynomial is a linear functional on directions. -/
def differential (a : σ → K) (P : MvPolynomial σ K) : (σ → K) →ₗ[K] K where
  toFun v := lineDerivative a v P
  map_add' v w := lineDerivative_add_direction a v w P
  map_smul' c v := lineDerivative_smul_direction a v c P

/-- The actual Zariski tangent space cut out by derivatives of every
polynomial vanishing on the specified set. -/
def tangentSpace (coord : α → σ → K) (s : Set α) (x : α) : Submodule K (σ → K) where
  carrier := {v | ∀ P : MvPolynomial σ K,
    (∀ y ∈ s, MvPolynomial.eval (coord y) P = 0) → differential (coord x) P v = 0}
  zero_mem' := by intro P hP; exact map_zero _
  add_mem' := by
    intro v w hv hw P hP
    rw [map_add, hv P hP, hw P hP, add_zero]
  smul_mem' := by
    intro c v hv P hP
    rw [map_smul, hv P hP, smul_zero]

/-- A genuine affine parameter line in a Zariski closure has its direction
in the Zariski tangent space at parameter zero. -/
theorem lineDirection_mem_tangentSpace [CharZero K] (coord : α → σ → K)
    (s : Set α) (f : K → α) (a v : σ → K)
    (hf : ∀ t i, coord (f t) i = a i + t * v i)
    (hmem : ∀ t, f t ∈ closure coord s) :
    v ∈ tangentSpace coord s (f 0) := by
  intro P hP
  have hz : linePolynomial a v P = 0 := by
    apply polynomial_eq_zero_of_nat_roots
    intro k
    rw [eval_linePolynomial]
    simpa only [← hf] using hmem (k : K) P hP
  have ha : coord (f 0) = a := by
    funext i
    simp [hf]
  change lineDerivative (coord (f 0)) v P = 0
  rw [ha]
  simp [lineDerivative, hz]

section NilpotentLine

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The genuine matrix unit `I+tN`, with inverse `I-tN`, when `N²=0`. -/
def nilpotentLine (N : Matrix n n K) (hN : N * N = 0) (t : K) :
    Matrix.GeneralLinearGroup n K where
  val := 1 + t • N
  inv := 1 - t • N
  val_inv := by
    have hs : (t • N) * (t • N) = 0 := by
      rw [smul_mul_smul_comm, hN, smul_zero]
    simp only [mul_sub, add_mul, mul_one, one_mul, hs]
    abel
  inv_val := by
    have hs : (t • N) * (t • N) = 0 := by
      rw [smul_mul_smul_comm, hN, smul_zero]
    simp only [mul_add, sub_mul, mul_one, one_mul, hs]
    abel

@[simp] theorem nilpotentLine_zero (N : Matrix n n K) (hN : N * N = 0) :
    nilpotentLine N hN 0 = 1 := by
  apply Units.ext
  simp [nilpotentLine]

theorem nilpotentLine_mul (N : Matrix n n K) (hN : N * N = 0) (s t : K) :
    nilpotentLine N hN s * nilpotentLine N hN t = nilpotentLine N hN (s + t) := by
  apply Units.ext
  change (1 + s • N) * (1 + t • N) = 1 + (s + t) • N
  simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_smul_comm,
    hN, smul_zero, add_zero, add_smul]
  abel

theorem nilpotentLine_one_pow (N : Matrix n n K) (hN : N * N = 0) (k : ℕ) :
    nilpotentLine N hN 1 ^ k = nilpotentLine N hN (k : K) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, nilpotentLine_mul, Nat.cast_add, Nat.cast_one]

/-- Tangent coordinates for the forward/inverse affine embedding of GL. -/
def matrixDirection (N : Matrix n n K) : Bool × n × n → K
  | (false, i, j) => N i j
  | (true, i, j) => -N i j

theorem matrixCoord_nilpotentLine (N : Matrix n n K) (hN : N * N = 0)
    (t : K) (i : Bool × n × n) :
    matrixCoord (nilpotentLine N hN t) i =
      matrixCoord (1 : Matrix.GeneralLinearGroup n K) i + t * matrixDirection N i := by
  rcases i with ⟨b, i, j⟩
  cases b <;> simp [matrixCoord, nilpotentLine, matrixDirection, sub_eq_add_neg]

/-- All parameters of a square-zero unipotent belong to the Zariski closure
of any subgroup containing `I+N`. The proof uses the actual polynomial
vanishing definition and the infinitely many natural powers. -/
theorem nilpotentLine_mem_matrixClosure [CharZero K]
    (Γ : Subgroup (Matrix.GeneralLinearGroup n K)) (N : Matrix n n K)
    (hN : N * N = 0) (hgen : nilpotentLine N hN 1 ∈ Γ) (t : K) :
    nilpotentLine N hN t ∈ matrixClosure Γ := by
  apply line_mem_closure matrixCoord (Γ : Set _) (nilpotentLine N hN)
    (matrixCoord (1 : Matrix.GeneralLinearGroup n K)) (matrixDirection N)
    (matrixCoord_nilpotentLine N hN)
  intro k
  apply le_matrixClosure Γ
  rw [← nilpotentLine_one_pow]
  exact Γ.pow_mem hgen k

/-- The square-zero direction is an actual tangent vector of the Zariski
closure, obtained from polynomial derivatives and natural powers. -/
theorem nilpotentDirection_mem_tangentSpace [CharZero K]
    (Γ : Subgroup (Matrix.GeneralLinearGroup n K)) (N : Matrix n n K)
    (hN : N * N = 0) (hgen : nilpotentLine N hN 1 ∈ Γ) :
    matrixDirection N ∈ tangentSpace matrixCoord (Γ : Set _) 1 := by
  have hm (t : K) : nilpotentLine N hN t ∈
      closure matrixCoord (Γ : Set (Matrix.GeneralLinearGroup n K)) :=
    nilpotentLine_mem_matrixClosure Γ N hN hgen t
  have h := lineDirection_mem_tangentSpace matrixCoord
    (Γ : Set (Matrix.GeneralLinearGroup n K)) (nilpotentLine N hN) (matrixCoord (1 : Matrix.GeneralLinearGroup n K))
    (matrixDirection N) (matrixCoord_nilpotentLine N hN)
    hm
  simpa only [nilpotentLine_zero] using h

end NilpotentLine

end HGM.Zariski
