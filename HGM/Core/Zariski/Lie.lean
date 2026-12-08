import HGM.Core.Zariski.Basic
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Lie.Subalgebra

/-!
# Polynomial vector fields on the general linear group

Right-invariant derivations are constructed on the genuine coordinate
polynomial ring. Their action on forward coordinates is `X ↦ XN`, and on
inverse coordinates is `Y ↦ -NY`.
-/

noncomputable section

namespace HGM.Zariski

open scoped BigOperators

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

abbrev CoordinateRing (n K : Type*) [Field K] := MvPolynomial (Bool × n × n) K

/-- The forward variable matrix. -/
def forwardVariables : Matrix n n (CoordinateRing n K) :=
  fun i j => MvPolynomial.X (false, i, j)

/-- The inverse variable matrix. -/
def inverseVariables : Matrix n n (CoordinateRing n K) :=
  fun i j => MvPolynomial.X (true, i, j)

/-- A constant matrix in the coordinate polynomial ring. -/
def constantMatrix (N : Matrix n n K) : Matrix n n (CoordinateRing n K) :=
  N.map MvPolynomial.C

/-- Apply a derivation entry by entry to a polynomial matrix. -/
def entryDerivative (D : Derivation K (CoordinateRing n K) (CoordinateRing n K))
    (M : Matrix n n (CoordinateRing n K)) : Matrix n n (CoordinateRing n K) :=
  fun i j => D (M i j)

omit [DecidableEq n] in
theorem entryDerivative_mul (D : Derivation K (CoordinateRing n K) (CoordinateRing n K))
    (M N : Matrix n n (CoordinateRing n K)) :
    entryDerivative D (M * N) = entryDerivative D M * N + M * entryDerivative D N := by
  apply Matrix.ext
  intro i j
  change D (∑ k, M i k * N k j) =
    (∑ k, D (M i k) * N k j) + ∑ k, M i k * D (N k j)
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

omit [Fintype n] [DecidableEq n] in
@[simp] theorem entryDerivative_neg (D : Derivation K (CoordinateRing n K) (CoordinateRing n K))
    (M : Matrix n n (CoordinateRing n K)) :
    entryDerivative D (-M) = -entryDerivative D M := by
  apply Matrix.ext
  intro i j
  exact map_neg D _

omit [Fintype n] [DecidableEq n] in
@[simp] theorem entryDerivative_constant
    (D : Derivation K (CoordinateRing n K) (CoordinateRing n K)) (N : Matrix n n K) :
    entryDerivative D (constantMatrix N) = 0 := by
  apply Matrix.ext
  intro i j
  simp [entryDerivative, constantMatrix]

omit [DecidableEq n] in
@[simp] theorem constantMatrix_mul (N M : Matrix n n K) :
    constantMatrix (N * M) = constantMatrix N * constantMatrix M := by
  exact Matrix.map_mul (f := MvPolynomial.C)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem constantMatrix_sub (N M : Matrix n n K) :
    constantMatrix (N - M) = constantMatrix N - constantMatrix M := by
  apply Matrix.ext
  intro i j
  simp [constantMatrix]

/-- The coordinate velocity of right multiplication by `I+tN`. -/
def rightField (N : Matrix n n K) : Bool × n × n → CoordinateRing n K
  | (false, i, j) => ((forwardVariables : Matrix n n (CoordinateRing n K)) * constantMatrix N) i j
  | (true, i, j) => -(constantMatrix N * (inverseVariables : Matrix n n (CoordinateRing n K))) i j

/-- Right-invariant polynomial derivation associated to a matrix. -/
def rightDerivation (N : Matrix n n K) :
    Derivation K (CoordinateRing n K) (CoordinateRing n K) :=
  MvPolynomial.mkDerivation K (rightField N)

omit [DecidableEq n] in
@[simp] theorem rightDerivation_X (N : Matrix n n K) (i : Bool × n × n) :
    rightDerivation N (MvPolynomial.X i) = rightField N i :=
  MvPolynomial.mkDerivation_X _ _ _

omit [DecidableEq n] in
@[simp] theorem entryDerivative_forward (N : Matrix n n K) :
    entryDerivative (rightDerivation N) forwardVariables = forwardVariables * constantMatrix N := by
  apply Matrix.ext
  intro i j
  exact rightDerivation_X N (false, i, j)

omit [DecidableEq n] in
@[simp] theorem entryDerivative_inverse (N : Matrix n n K) :
    entryDerivative (rightDerivation N) inverseVariables = -(constantMatrix N * (inverseVariables : Matrix n n (CoordinateRing n K))) := by
  apply Matrix.ext
  intro i j
  exact rightDerivation_X N (true, i, j)

omit [DecidableEq n] in
/-- The right-invariant vector-field construction is linear. -/
theorem rightDerivation_add (N M : Matrix n n K) :
    rightDerivation (N + M) = rightDerivation N + rightDerivation M := by
  apply MvPolynomial.derivation_ext
  rintro ⟨b, i, j⟩
  cases b <;>
    simp [rightField, constantMatrix, Matrix.mul_apply, Finset.sum_add_distrib,
      mul_add, add_mul]
  abel

omit [DecidableEq n] in
theorem rightDerivation_smul (c : K) (N : Matrix n n K) :
    rightDerivation (c • N) = c • rightDerivation N := by
  apply MvPolynomial.derivation_ext
  rintro ⟨b, i, j⟩
  cases b <;>
    simp [rightField, constantMatrix, Matrix.mul_apply, Matrix.smul_apply,
      MvPolynomial.C_mul, MvPolynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc]
  · apply Finset.sum_congr rfl
    intro k _
    ring

/-- The bracket of the actual coordinate derivations is the matrix
commutator. This is the algebraic Lie-bracket calculation on GL. -/
theorem rightDerivation_bracket (N M : Matrix n n K) :
    rightDerivation ⁅N, M⁆ = ⁅rightDerivation N, rightDerivation M⁆ := by
  apply MvPolynomial.derivation_ext
  rintro ⟨b, i, j⟩
  simp only [Derivation.commutator_apply, rightDerivation_X]
  cases b with
  | false =>
      change ((forwardVariables : Matrix n n (CoordinateRing n K)) * constantMatrix ⁅N, M⁆) i j =
        (entryDerivative (rightDerivation N) ((forwardVariables : Matrix n n (CoordinateRing n K)) * constantMatrix M) -
          entryDerivative (rightDerivation M) ((forwardVariables : Matrix n n (CoordinateRing n K)) * constantMatrix N)) i j
      rw [LieRing.of_associative_ring_bracket, constantMatrix_sub,
        constantMatrix_mul, constantMatrix_mul,
        entryDerivative_mul, entryDerivative_mul, entryDerivative_forward,
        entryDerivative_forward, entryDerivative_constant, entryDerivative_constant]
      simp [Matrix.mul_sub, Matrix.mul_assoc]
  | true =>
      change -(constantMatrix ⁅N, M⁆ * (inverseVariables : Matrix n n (CoordinateRing n K))) i j =
        (entryDerivative (rightDerivation N) (-(constantMatrix M * inverseVariables)) -
          entryDerivative (rightDerivation M) (-(constantMatrix N * (inverseVariables : Matrix n n (CoordinateRing n K))))) i j
      rw [LieRing.of_associative_ring_bracket, constantMatrix_sub,
        constantMatrix_mul, constantMatrix_mul, entryDerivative_neg,
        entryDerivative_neg, entryDerivative_mul, entryDerivative_mul,
        entryDerivative_inverse, entryDerivative_inverse,
        entryDerivative_constant, entryDerivative_constant]
      simp [Matrix.sub_mul, Matrix.mul_assoc]

/-- Matrices act by a genuine Lie algebra homomorphism on the coordinate ring. -/
def rightDerivationHom : Matrix n n K →ₗ⁅K⁆
    Derivation K (CoordinateRing n K) (CoordinateRing n K) where
  toFun := rightDerivation
  map_add' := rightDerivation_add
  map_smul' := rightDerivation_smul
  map_lie' := fun {N M} => rightDerivation_bracket N M

/-- The actual ideal of polynomials vanishing on a set of invertible matrices. -/
def vanishingIdeal (s : Set (Matrix.GeneralLinearGroup n K)) : Ideal (CoordinateRing n K) where
  carrier := {P | ∀ g ∈ s, MvPolynomial.eval (matrixCoord g) P = 0}
  zero_mem' := by intro g hg; exact map_zero _
  add_mem' := by
    intro P Q hP hQ g hg
    rw [map_add, hP g hg, hQ g hg, add_zero]
  smul_mem' := by
    intro Q P hP g hg
    change MvPolynomial.eval (matrixCoord g) (Q * P) = 0
    rw [map_mul, hP g hg, mul_zero]

/-- Derivations preserving an actual polynomial ideal form a Lie algebra. -/
def preservingDerivations (I : Ideal (CoordinateRing n K)) :
    LieSubalgebra K (Derivation K (CoordinateRing n K) (CoordinateRing n K)) where
  carrier := {D | ∀ P ∈ I, D P ∈ I}
  zero_mem' := by intro P hP; exact I.zero_mem
  add_mem' := by
    intro D E hD hE P hP
    exact I.add_mem (hD P hP) (hE P hP)
  smul_mem' := by
    intro c D hD P hP
    change c • D P ∈ I
    rw [MvPolynomial.smul_eq_C_mul]
    exact I.mul_mem_left _ (hD P hP)
  lie_mem' := by
    intro D E hD hE P hP
    rw [Derivation.commutator_apply]
    exact I.sub_mem (hD (E P) (hE P hP)) (hE (D P) (hD P hP))

/-- The matrices whose right-invariant polynomial vector fields preserve the
vanishing ideal form a genuine Lie subalgebra. No Lie-closure correspondence
is assumed in this definition. -/
def vanishingLieAlgebra (s : Set (Matrix.GeneralLinearGroup n K)) :
    LieSubalgebra K (Matrix n n K) :=
  (preservingDerivations (vanishingIdeal s)).comap rightDerivationHom

end HGM.Zariski
