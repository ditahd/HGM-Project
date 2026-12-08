import HGM.Core.Zariski.Lie

/-!
# Tangent vectors and invariant derivations

The polynomial chain rule identifies the tangent space at the identity of a
matrix subgroup with the matrices whose right-invariant derivations preserve
its actual vanishing ideal.
-/

noncomputable section

namespace HGM.Core.ZariskiDifferential

open HGM.Zariski
open scoped BigOperators

variable {K σ τ : Type*} [Field K]

/-- Evaluation of the polynomial derivation with prescribed variable values is
the actual directional derivative in their evaluated direction. -/
theorem eval_mkDerivation_eq_lineDerivative (F : σ → MvPolynomial σ K)
    (a : σ → K) (P : MvPolynomial σ K) :
    MvPolynomial.eval a (MvPolynomial.mkDerivation K F P) =
      lineDerivative a (fun i => MvPolynomial.eval a (F i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ =>
      simp only [map_add, lineDerivative_add, hP, hQ]
  | mul_X P i hP =>
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.mkDerivation_X,
        MvPolynomial.eval_X, lineDerivative_mul, lineDerivative_X, hP]
      ring

/-- The polynomial chain rule for an arbitrary polynomial coordinate map. -/
theorem lineDerivative_pullback (F : τ → MvPolynomial σ K)
    (a v : σ → K) (P : MvPolynomial τ K) :
    lineDerivative a v (pullback F P) =
      lineDerivative (fun i => MvPolynomial.eval a (F i))
        (fun i => lineDerivative a v (F i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [pullback]
  | add P Q hP hQ =>
      simpa only [pullback, MvPolynomial.eval₂_add, lineDerivative_add] using
        congrArg₂ (· + ·) hP hQ
  | mul_X P i hP =>
      rw [show pullback F (P * MvPolynomial.X i) = pullback F P * F i by
        simp [pullback]]
      rw [lineDerivative_mul, lineDerivative_mul, lineDerivative_X,
        MvPolynomial.eval_X, hP, eval_pullback]

theorem lineDerivative_sum {ι : Type*} (s : Finset ι)
    (a v : σ → K) (P : ι → MvPolynomial σ K) :
    lineDerivative a v (∑ i ∈ s, P i) = ∑ i ∈ s, lineDerivative a v (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lineDerivative, linePolynomial]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, lineDerivative_add, ih]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The velocity at `g` of right multiplication by `I+tN`, in both the
forward and inverse coordinates of the affine embedding of GL. -/
def rightDirection (g : Matrix.GeneralLinearGroup n K) (N : Matrix n n K) :
    Bool × n × n → K
  | (false, i, j) => (g.val * N) i j
  | (true, i, j) => -(N * g.inv) i j

theorem eval_rightField (g : Matrix.GeneralLinearGroup n K) (N : Matrix n n K)
    (i : Bool × n × n) :
    MvPolynomial.eval (matrixCoord g) (rightField N i) = rightDirection g N i := by
  rcases i with ⟨b, i, j⟩
  cases b <;>
    simp [rightField, rightDirection, forwardVariables, inverseVariables,
      constantMatrix, Matrix.mul_apply, matrixCoord]

/-- The invariant vector field agrees with the actual directional derivative
at every matrix-group point. -/
theorem eval_rightDerivation (g : Matrix.GeneralLinearGroup n K)
    (N : Matrix n n K) (P : CoordinateRing n K) :
    MvPolynomial.eval (matrixCoord g) (rightDerivation N P) =
      lineDerivative (matrixCoord g) (rightDirection g N) P := by
  rw [rightDerivation, eval_mkDerivation_eq_lineDerivative]
  simp only [eval_rightField]

@[simp] theorem rightDirection_one (N : Matrix n n K) :
    rightDirection (1 : Matrix.GeneralLinearGroup n K) N = matrixDirection N := by
  funext i
  rcases i with ⟨b, i, j⟩
  cases b <;> simp [rightDirection, matrixDirection]

/-- Left translation takes the identity's matrix direction to the invariant
direction at the translating point. -/
theorem lineDerivative_leftPolys (g : Matrix.GeneralLinearGroup n K)
    (N : Matrix n n K) (i : Bool × n × n) :
    lineDerivative (matrixCoord (1 : Matrix.GeneralLinearGroup n K))
      (matrixDirection N) (leftPolys g i) = rightDirection g N i := by
  rcases i with ⟨b, i, j⟩
  cases b <;>
    simp [leftPolys, lineDerivative_sum, lineDerivative_mul, matrixDirection,
      rightDirection, Matrix.mul_apply, Finset.sum_neg_distrib]

/-- Left translation transports the identity tangent derivative to evaluation
of the actual invariant polynomial derivation. -/
theorem lineDerivative_left_pullback (g : Matrix.GeneralLinearGroup n K)
    (N : Matrix n n K) (P : CoordinateRing n K) :
    lineDerivative (matrixCoord (1 : Matrix.GeneralLinearGroup n K))
      (matrixDirection N) (pullback (leftPolys g) P) =
        MvPolynomial.eval (matrixCoord g) (rightDerivation N P) := by
  rw [lineDerivative_pullback, eval_rightDerivation]
  have hbase : (fun i => MvPolynomial.eval
      (matrixCoord (1 : Matrix.GeneralLinearGroup n K)) (leftPolys g i)) =
        matrixCoord g := by
    funext i
    simpa only [mul_one] using (matrixCoord_mul_left g 1 i).symm
  rw [hbase]
  simp only [lineDerivative_leftPolys]

/-- A genuine tangent direction at the identity preserves the subgroup's
actual polynomial vanishing ideal. -/
theorem mem_vanishingLieAlgebra_of_mem_tangentSpace
    (Γ : Subgroup (Matrix.GeneralLinearGroup n K)) (N : Matrix n n K)
    (hN : matrixDirection N ∈ tangentSpace matrixCoord (Γ : Set _) 1) :
    N ∈ vanishingLieAlgebra (Γ : Set _) := by
  intro P hP g hg
  change MvPolynomial.eval (matrixCoord g) (rightDerivation N P) = 0
  rw [← lineDerivative_left_pullback]
  apply hN
  intro h hh
  rw [eval_pullback]
  simpa only [← matrixCoord_mul_left] using hP (g * h) (Γ.mul_mem hg hh)

/-- An ideal-preserving invariant derivation supplies an actual tangent
direction at the identity, which belongs to every subgroup. -/
theorem mem_tangentSpace_of_mem_vanishingLieAlgebra
    (Γ : Subgroup (Matrix.GeneralLinearGroup n K)) (N : Matrix n n K)
    (hN : N ∈ vanishingLieAlgebra (Γ : Set _)) :
    matrixDirection N ∈ tangentSpace matrixCoord (Γ : Set _) 1 := by
  intro P hP
  change lineDerivative (matrixCoord (1 : Matrix.GeneralLinearGroup n K))
    (matrixDirection N) P = 0
  rw [← rightDirection_one N, ← eval_rightDerivation]
  exact hN P hP 1 Γ.one_mem

/-- The actual tangent space at the identity and the actual Lie algebra
defined by vanishing-ideal preservation agree for every matrix subgroup. -/
theorem mem_tangentSpace_iff_mem_vanishingLieAlgebra
    (Γ : Subgroup (Matrix.GeneralLinearGroup n K)) (N : Matrix n n K) :
    matrixDirection N ∈ tangentSpace matrixCoord (Γ : Set _) 1 ↔
      N ∈ vanishingLieAlgebra (Γ : Set _) :=
  ⟨mem_vanishingLieAlgebra_of_mem_tangentSpace Γ N,
    mem_tangentSpace_of_mem_vanishingLieAlgebra Γ N⟩

end HGM.Core.ZariskiDifferential
