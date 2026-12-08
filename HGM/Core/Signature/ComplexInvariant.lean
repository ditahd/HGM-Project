import HGM.Core.Signature.Basic
import HGM.Core.Signature.MatrixInertia
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Invariant Hermitian forms of irreducible complex pairs

These statements apply to arbitrary complex representations.  Neither real
coefficients nor reciprocal eigenvalue lists are required.
-/

noncomputable section

namespace HGM.Core.ComplexSignatureInvariant

open LinearMap Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

abbrev ComplexForm (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  HGM.Signature.ComplexForm V

/-- Invariance of a sesquilinear form under an invertible operator. -/
def Invariant (A : V ≃ₗ[ℂ] V) (F : ComplexForm V) : Prop :=
  ∀ x y, F (A x) (A y) = F x y

/-- The pair has no proper nonzero common invariant complex subspace. -/
def IrreduciblePair (A B : V ≃ₗ[ℂ] V) : Prop :=
  ∀ W : Submodule ℂ V,
    (∀ x ∈ W, A x ∈ W) → (∀ x ∈ W, B x ∈ W) → W = ⊥ ∨ W = ⊤

/-- The radical of every nonzero invariant sesquilinear form vanishes.
Hermitian symmetry is unnecessary for this part. -/
theorem separatingLeft_of_irreducible (A B : V ≃ₗ[ℂ] V)
    (hirr : IrreduciblePair A B) (F : ComplexForm V) (hF : F ≠ 0)
    (hA : Invariant A F) (hB : Invariant B F) : F.SeparatingLeft := by
  have stable (T : V ≃ₗ[ℂ] V) (hT : Invariant T F) :
      ∀ x ∈ LinearMap.ker F, T x ∈ LinearMap.ker F := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    ext y
    have h := hT x (T.symm y)
    rw [T.apply_symm_apply] at h
    exact h.trans (congrArg (fun l : V →ₗ[ℂ] ℂ => l (T.symm y))
      (LinearMap.mem_ker.mp hx))
  rcases hirr (LinearMap.ker F) (stable A hA) (stable B hB) with hker | hker
  · exact LinearMap.separatingLeft_iff_ker_eq_bot.mpr hker
  · exfalso
    apply hF
    ext x y
    have hx : x ∈ LinearMap.ker F := by rw [hker]; trivial
    exact congrArg (fun l : V →ₗ[ℂ] ℂ => l y) (LinearMap.mem_ker.mp hx)

/-- A nonzero invariant Hermitian form is nondegenerate. -/
theorem nondegenerate_of_irreducible (A B : V ≃ₗ[ℂ] V)
    (hirr : IrreduciblePair A B) (F : ComplexForm V) (hF : F ≠ 0)
    (hsym : F.IsSymm) (hA : Invariant A F) (hB : Invariant B F) :
    F.Nondegenerate := by
  have hl := separatingLeft_of_irreducible A B hirr F hF hA hB
  refine ⟨hl, fun y hy => hl y fun x => ?_⟩
  have h := hsym.eq y x
  rw [hy x] at h
  exact star_eq_zero.mp h

/-- Conjugate transpose, defined intrinsically without choosing a basis. -/
def adjoint (F : ComplexForm V) : ComplexForm V where
  toFun x :=
    { toFun := fun y => star (F y x)
      map_add' := by intro y z; simp
      map_smul' := by intro c y; simp }
  map_add' := by intro x y; ext z; simp
  map_smul' := by intro c x; ext y; simp

@[simp] theorem adjoint_apply (F : ComplexForm V) (x y : V) :
    adjoint F x y = star (F y x) := rfl

theorem invariant_adjoint (A : V ≃ₗ[ℂ] V) (F : ComplexForm V)
    (hA : Invariant A F) : Invariant A (adjoint F) := by
  intro x y
  exact congrArg star (hA y x)

theorem invariant_add (A : V ≃ₗ[ℂ] V) (F G : ComplexForm V)
    (hF : Invariant A F) (hG : Invariant A G) : Invariant A (F + G) := by
  intro x y
  change F (A x) (A y) + G (A x) (A y) = F x y + G x y
  rw [hF x y, hG x y]

theorem invariant_sub (A : V ≃ₗ[ℂ] V) (F G : ComplexForm V)
    (hF : Invariant A F) (hG : Invariant A G) : Invariant A (F - G) := by
  intro x y
  change F (A x) (A y) - G (A x) (A y) = F x y - G x y
  rw [hF x y, hG x y]

theorem invariant_smul (A : V ≃ₗ[ℂ] V) (F : ComplexForm V)
    (c : ℂ) (hF : Invariant A F) : Invariant A (c • F) := by
  intro x y
  change c • F (A x) (A y) = c • F x y
  rw [hF x y]

/-- Every nonzero invariant sesquilinear form supplies a nonzero invariant
Hermitian form, by taking its real or imaginary Hermitian part. -/
theorem exists_hermitian_of_sesquilinear (A B : V ≃ₗ[ℂ] V)
    (F : ComplexForm V) (hF : F ≠ 0) (hA : Invariant A F) (hB : Invariant B F) :
    ∃ G : ComplexForm V, G ≠ 0 ∧ G.IsSymm ∧ Invariant A G ∧ Invariant B G := by
  by_cases hsum : F + adjoint F = 0
  · refine ⟨Complex.I • (F - adjoint F), ?_, ?_, ?_, ?_⟩
    · intro hz
      have hd : F - adjoint F = 0 := (smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero
      have he : F = adjoint F := sub_eq_zero.mp hd
      apply hF
      ext x y
      have h := congrArg (fun K : ComplexForm V => K x y) hsum
      change F x y + adjoint F x y = 0 at h
      rw [← he] at h
      exact (add_self_eq_zero.mp h)
    · constructor
      intro x y
      have hI : star Complex.I = -Complex.I := Complex.conj_I
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, adjoint_apply,
        smul_eq_mul, starRingEnd_apply, star_mul, star_sub, star_star, hI]
      ring
    · exact invariant_smul A _ _ (invariant_sub A _ _ hA (invariant_adjoint A F hA))
    · exact invariant_smul B _ _ (invariant_sub B _ _ hB (invariant_adjoint B F hB))
  · refine ⟨F + adjoint F, hsum, ?_, ?_, ?_⟩
    · constructor
      intro x y
      simp only [LinearMap.add_apply, adjoint_apply, star_add, star_star,
        starRingEnd_apply]
      exact add_comm _ _
    · exact invariant_add A _ _ hA (invariant_adjoint A F hA)
    · exact invariant_add B _ _ hB (invariant_adjoint B F hB)

/-- Existence of an invariant sesquilinear form suffices for the Hermitian
existence part of the unit-circle theorem once irreducibility is known. -/
theorem exists_nondegenerate_hermitian (A B : V ≃ₗ[ℂ] V)
    (hirr : IrreduciblePair A B) (F : ComplexForm V) (hF : F ≠ 0)
    (hA : Invariant A F) (hB : Invariant B F) :
    ∃ G : ComplexForm V, G ≠ 0 ∧ G.IsSymm ∧ G.Nondegenerate ∧
      Invariant A G ∧ Invariant B G := by
  obtain ⟨G, hG, hs, hGA, hGB⟩ := exists_hermitian_of_sesquilinear A B F hF hA hB
  exact ⟨G, hG, hs, nondegenerate_of_irreducible A B hirr G hG hs hGA hGB, hGA, hGB⟩

/-- The matrix of a left-separating complex sesquilinear form is invertible.
The conjugation on the coordinate vector is made explicit here. -/
theorem matrix_det_ne_zero_of_separatingLeft {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℂ V) (F : ComplexForm V) (hF : F.SeparatingLeft) :
    (LinearMap.toMatrix₂ e e F).det ≠ 0 := by
  apply Matrix.separatingLeft_iff_det_ne_zero.mp
  apply Matrix.separatingLeft_def.mpr
  intro v hv
  have hx : e.equivFun.symm (star v) = 0 := by
    apply hF
    intro y
    have h := star_dotProduct_toMatrix₂_mulVec (B := F) e (star v) (e.equivFun y)
    rw [e.equivFun.symm_apply_apply] at h
    rw [← h]
    simpa only [star_star] using hv (e.equivFun y)
  have hs : star v = 0 := (e.equivFun.apply_symm_apply (star v)).symm.trans
    ((congrArg e.equivFun hx).trans e.equivFun.map_zero)
  apply star_injective
  simpa only [star_zero] using hs

/-- The standard matrix coordinates recover a matrix from its form. -/
theorem toMatrix_matrixForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    LinearMap.toMatrix₂ (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι)
      (HGM.SignatureMatrixInertia.matrixForm M) = M := by
  ext i j
  simp [HGM.SignatureMatrixInertia.matrixForm, Pi.basisFun_apply,
    Matrix.toLinearMap₂'Aux_single]

/-- The standard coordinate construction recovers every sesquilinear form. -/
theorem matrixForm_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ComplexForm (ι → ℂ)) :
    HGM.SignatureMatrixInertia.matrixForm
      (LinearMap.toMatrix₂ (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι) F) = F := by
  apply (LinearMap.toMatrix₂ (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι)).injective
  exact toMatrix_matrixForm _

/-- Matrix forms are equal only when their matrices are equal. -/
theorem matrixForm_injective {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Function.Injective (HGM.SignatureMatrixInertia.matrixForm (ι := ι)) := by
  intro M N h
  have h' := congrArg
    (LinearMap.toMatrix₂ (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι)) h
  simpa only [toMatrix_matrixForm] using h'

/-- Form invariance and the usual matrix congruence equation agree. -/
theorem matrixForm_invariant_iff_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A M : Matrix ι ι ℂ) :
    (∀ x y, HGM.SignatureMatrixInertia.matrixForm M (A.mulVec x) (A.mulVec y) =
      HGM.SignatureMatrixInertia.matrixForm M x y) ↔ A.conjTranspose * M * A = M := by
  constructor
  · intro h
    apply matrixForm_injective
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [← HGM.SignatureMatrixInertia.matrixForm_congruence]
    exact h x y
  · intro h x y
    rw [HGM.SignatureMatrixInertia.matrixForm_congruence, h]

/-- Hermitian symmetry is exactly conjugate-transpose symmetry in a basis. -/
theorem isHermitian_toMatrix_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℂ V) (F : ComplexForm V) (hF : F.IsSymm) :
    (LinearMap.toMatrix₂ e e F).IsHermitian :=
  (LinearMap.isSymm_iff_isHermitian_toMatrix e).mp hF

/-- A nonzero invariant matrix form of an irreducible invertible pair is
nonsingular; Hermitian symmetry is not needed for this assertion. -/
theorem invariant_matrix_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (hirr : IrreduciblePair A B)
    (M : Matrix ι ι ℂ) (hM : M ≠ 0)
    (hA : Invariant A (HGM.SignatureMatrixInertia.matrixForm M))
    (hB : Invariant B (HGM.SignatureMatrixInertia.matrixForm M)) : M.det ≠ 0 := by
  have hF : HGM.SignatureMatrixInertia.matrixForm M ≠ 0 := by
    intro hz
    apply hM
    rw [← toMatrix_matrixForm M, hz]
    simp
  rw [← toMatrix_matrixForm M]
  exact matrix_det_ne_zero_of_separatingLeft _ _
    (separatingLeft_of_irreducible A B hirr _ hF hA hB)

/-- A nonzero form rules out the zero-dimensional underlying space. -/
theorem nontrivial_of_nonzero_form (F : ComplexForm V) (hF : F ≠ 0) : Nontrivial V := by
  apply not_subsingleton_iff_nontrivial.mp
  intro h
  letI := h
  apply hF
  ext x y
  simp [Subsingleton.elim x (0 : V)]

variable [FiniteDimensional ℂ V]

/-- Over the complex numbers the space of invariant sesquilinear forms of
an irreducible pair has dimension at most one.  A singular linear combination
is obtained from a root of the characteristic polynomial of the ratio matrix. -/
theorem exists_complex_scalar (A B : V ≃ₗ[ℂ] V) (hirr : IrreduciblePair A B)
    (F G : ComplexForm V) (hF : F ≠ 0)
    (hFA : Invariant A F) (hFB : Invariant B F)
    (hGA : Invariant A G) (hGB : Invariant B G) :
    ∃ c : ℂ, G = c • F := by
  classical
  letI : Nontrivial V := nontrivial_of_nonzero_form F hF
  let e := Module.finBasis ℂ V
  let M := LinearMap.toMatrix₂ e e F
  let N := LinearMap.toMatrix₂ e e G
  have hM : M.det ≠ 0 := matrix_det_ne_zero_of_separatingLeft e F
    (separatingLeft_of_irreducible A B hirr F hF hFA hFB)
  let Q := M⁻¹ * N
  have hd : 0 < Q.charpoly.degree := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V))
  obtain ⟨c, hc⟩ := Complex.exists_root hd
  have hQ : (Matrix.scalar _ c - Q).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hc
  have hmatrix : LinearMap.toMatrix₂ e e (c • F - G) =
      M * (Matrix.scalar _ c - Q) := by
    rw [map_sub, map_smul, Matrix.mul_sub]
    have hscalar : M * Matrix.scalar _ c = c • M := by
      ext i j
      simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul, mul_comm]
    rw [hscalar]
    dsimp only [Q]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hM)]
  have hD : c • F - G = 0 := by
    by_contra hne
    have hnd := separatingLeft_of_irreducible A B hirr (c • F - G) hne
      (invariant_sub A _ _ (invariant_smul A _ c hFA) hGA)
      (invariant_sub B _ _ (invariant_smul B _ c hFB) hGB)
    have hn := matrix_det_ne_zero_of_separatingLeft e _ hnd
    rw [hmatrix, Matrix.det_mul, hQ, mul_zero] at hn
    exact hn rfl
  exact ⟨c, (sub_eq_zero.mp hD).symm⟩

/-- Hermitian symmetry makes the unique proportionality scalar real. -/
theorem exists_real_scalar (A B : V ≃ₗ[ℂ] V) (hirr : IrreduciblePair A B)
    (F G : ComplexForm V) (hF : F ≠ 0) (hG : G ≠ 0)
    (hsF : F.IsSymm) (hsG : G.IsSymm)
    (hFA : Invariant A F) (hFB : Invariant B F)
    (hGA : Invariant A G) (hGB : Invariant B G) :
    ∃ c : ℝ, c ≠ 0 ∧ G = (c : ℂ) • F := by
  obtain ⟨c, rfl⟩ := exists_complex_scalar A B hirr F G hF hFA hFB hGA hGB
  have hc : c ≠ 0 := by intro h; apply hG; simp [h]
  have hex : ∃ x y, F x y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hF (by ext x y; exact h x y)
  obtain ⟨x, y, hxy⟩ := hex
  have hr : star c = c := by
    have h := hsG.eq x y
    simp only [LinearMap.smul_apply, smul_eq_mul, starRingEnd_apply, star_mul] at h
    have hs : star (F x y) = F y x := hsF.eq x y
    rw [← hs] at h
    apply mul_right_cancel₀ (star_ne_zero.mpr hxy)
    calc
      star c * star (F x y) = star (F x y) * star c := mul_comm _ _
      _ = c * star (F x y) := h
  have him : c.im = 0 := by
    have h := congrArg Complex.im hr
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have he : (c.re : ℂ) = c := Complex.ext rfl (by simp [him])
  refine ⟨c.re, ?_, ?_⟩
  · intro h
    apply hc
    rw [← he, h, Complex.ofReal_zero]
  · rw [he]

/-- The zero form is included when uniqueness is expressed without a
nondegeneracy condition on the comparison form. -/
theorem exists_real_scalar_allow_zero (A B : V ≃ₗ[ℂ] V) (hirr : IrreduciblePair A B)
    (F G : ComplexForm V) (hF : F ≠ 0)
    (hsF : F.IsSymm) (hsG : G.IsSymm)
    (hFA : Invariant A F) (hFB : Invariant B F)
    (hGA : Invariant A G) (hGB : Invariant B G) :
    ∃ c : ℝ, G = (c : ℂ) • F := by
  by_cases hG : G = 0
  · exact ⟨0, by simp [hG]⟩
  · obtain ⟨c, _, hc⟩ := exists_real_scalar A B hirr F G hF hG hsF hsG hFA hFB hGA hGB
    exact ⟨c, hc⟩


end HGM.Core.ComplexSignatureInvariant
