import HGM.Core.Zariski.Basic

/-! # Zariski closure in a finite-dimensional linear group

A basis transports the polynomial-vanishing matrix closure to invertible
linear maps. The coordinates retain both forward and inverse entries.
-/

noncomputable section

namespace HGM.Zariski

open Module
open LinearMap (BilinForm)
open scoped BigOperators

variable {K V n : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype n] [DecidableEq n]

/-- The matrix representation of the linear automorphism group in a basis. -/
def matrixOfEquiv (b : Basis n K V) : (V ≃ₗ[K] V) →* Matrix.GeneralLinearGroup n K where
  toFun g :=
    { val := LinearMap.toMatrix b b g.toLinearMap
      inv := LinearMap.toMatrix b b g.symm.toLinearMap
      val_inv := by
        have h : g.toLinearMap * g.symm.toLinearMap = 1 := by
          ext x
          exact g.apply_symm_apply x
        rw [← LinearMap.toMatrix_mul, h, LinearMap.toMatrix_one]
      inv_val := by
        have h : g.symm.toLinearMap * g.toLinearMap = 1 := by
          ext x
          exact g.symm_apply_apply x
        rw [← LinearMap.toMatrix_mul, h, LinearMap.toMatrix_one] }
  map_one' := by
    apply Units.ext
    exact LinearMap.toMatrix_one b
  map_mul' g h := by
    apply Units.ext
    exact LinearMap.toMatrix_mul b g.toLinearMap h.toLinearMap

/-- A basis gives a faithful representation of the actual automorphism group. -/
theorem matrixOfEquiv_injective (b : Basis n K V) : Function.Injective (matrixOfEquiv b) := by
  intro g h hgh
  apply LinearEquiv.toLinearMap_injective
  apply (LinearMap.toMatrix b b).injective
  exact congrArg (fun M : Matrix.GeneralLinearGroup n K => M.val) hgh

/-- Forward and inverse matrix entries of a linear automorphism. -/
def linearCoord (b : Basis n K V) (g : V ≃ₗ[K] V) : Bool × n × n → K :=
  matrixCoord (matrixOfEquiv b g)

@[simp] theorem linearCoord_forward (b : Basis n K V) (g : V ≃ₗ[K] V) (i j : n) :
    linearCoord b g (false, i, j) = b.repr (g (b j)) i := by
  exact LinearMap.toMatrix_apply b b g.toLinearMap i j

@[simp] theorem linearCoord_inverse (b : Basis n K V) (g : V ≃ₗ[K] V) (i j : n) :
    linearCoord b g (true, i, j) = b.repr (g.symm (b j)) i := by
  exact LinearMap.toMatrix_apply b b g.symm.toLinearMap i j

/-- The actual polynomial-vanishing closure, pulled back from matrices. -/
def linearClosure (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V)) : Subgroup (V ≃ₗ[K] V) :=
  (matrixClosure (Γ.map (matrixOfEquiv b))).comap (matrixOfEquiv b)

theorem mem_linearClosure_iff (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V))
    (g : V ≃ₗ[K] V) :
    g ∈ linearClosure b Γ ↔ g ∈ closure (linearCoord b) (Γ : Set _) := by
  constructor
  · intro hg P hP
    apply hg P
    rintro M ⟨h, hh, rfl⟩
    exact hP h hh
  · intro hg P hP
    apply hg P
    intro h hh
    exact hP (matrixOfEquiv b h) ⟨h, hh, rfl⟩

theorem le_linearClosure (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V)) :
    Γ ≤ linearClosure b Γ := by
  intro g hg
  apply le_matrixClosure
  exact ⟨g, hg, rfl⟩

omit [DecidableEq n] in
/-- Expand an arbitrary bilinear form in a finite basis. -/
theorem bilinear_basis_expansion (b : Basis n K V) (B : BilinForm K V) (x y : V) :
    B x y = ∑ i, ∑ j, b.repr x i * b.repr y j * B (b i) (b j) := by
  classical
  calc
    B x y = B (∑ i, b.repr x i • b i) (∑ j, b.repr y j • b j) := by
      rw [b.sum_repr, b.sum_repr]
    _ = _ := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Polynomial equations for preserving the Gram matrix in a basis. -/
def formPolynomial (b : Basis n K V) (B : BilinForm K V) (i j : n) :
    MvPolynomial (Bool × n × n) K :=
  (∑ k, ∑ l, MvPolynomial.X (false, k, i) * MvPolynomial.X (false, l, j) *
    MvPolynomial.C (B (b k) (b l))) - MvPolynomial.C (B (b i) (b j))

theorem eval_formPolynomial (b : Basis n K V) (B : BilinForm K V)
    (g : V ≃ₗ[K] V) (i j : n) :
    MvPolynomial.eval (linearCoord b g) (formPolynomial b B i j) =
      B (g (b i)) (g (b j)) - B (b i) (b j) := by
  simp only [formPolynomial, map_sub, map_sum, map_mul,
    MvPolynomial.eval_X, MvPolynomial.eval_C, linearCoord_forward]
  rw [bilinear_basis_expansion b B (g (b i)) (g (b j))]

/-- A subgroup's preserved bilinear form is preserved by its actual Zariski
closure, because form preservation is a family of polynomial equations. -/
theorem linearClosure_preserves_bilinear (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V))
    (B : BilinForm K V)
    (hΓ : ∀ g ∈ Γ, ∀ x y, B (g x) (g y) = B x y)
    {g : V ≃ₗ[K] V} (hg : g ∈ linearClosure b Γ) :
    ∀ x y, B (g x) (g y) = B x y := by
  have hgc := (mem_linearClosure_iff b Γ g).mp hg
  have hbase (i j : n) : B (g (b i)) (g (b j)) = B (b i) (b j) := by
    have h := hgc (formPolynomial b B i j) (by
      intro h hh
      rw [eval_formPolynomial, hΓ h hh, sub_self])
    rw [eval_formPolynomial] at h
    exact sub_eq_zero.mp h
  have heq : B.compl₁₂ g.toLinearMap g.toLinearMap = B := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    exact hbase i j
  intro x y
  exact congrArg (fun F : BilinForm K V => F x y) heq

end HGM.Zariski
