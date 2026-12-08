import HGM.Core.Signature.ComplexInvariant
import HGM.Core.Signature.ComplexDualityConjugacy
import HGM.Core.Signature.ComplexCompanion
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Existence of the actual Hermitian form for a complex hypergeometric pair

Algebraic Levelt rigidity identifies a unit-circle pair with its conjugate
contragredient.  An intertwiner is an invariant sesquilinear matrix; taking
its Hermitian real or imaginary part and using irreducibility gives the
required nonsingular Hermitian matrix.
-/

noncomputable section

open scoped BigOperators

namespace HGM.Core.ComplexSignatureExistence

open Matrix Polynomial Module
open HGM.Core.ComplexSignatureInvariant
open HGM.Core.ComplexSignatureDuality
open HGM.Core.ComplexSignatureCompanion
open HGM.SignatureMatrixInertia HGM.SignaturePhases

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear equivalence represented by an invertible complex matrix. -/
def unitEquiv (A : Matrix ι ι ℂ) (hA : IsUnit A) : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
  A.toLinearEquiv' (Matrix.invertibleOfIsUnitDet A ((Matrix.isUnit_iff_isUnit_det A).mp hA))

@[simp] theorem unitEquiv_toLinearMap (A : Matrix ι ι ℂ) (hA : IsUnit A) :
    (unitEquiv A hA).toLinearMap = A.toLin' := rfl

@[simp] theorem unitEquiv_apply (A : Matrix ι ι ℂ) (hA : IsUnit A) (x : ι → ℂ) :
    unitEquiv A hA x = A *ᵥ x := rfl

theorem form_invariant_of_matrix (A H : Matrix ι ι ℂ) (hA : IsUnit A)
    (hH : Aᴴ * H * A = H) : Invariant (unitEquiv A hA) (matrixForm H) := by
  intro x y
  simp only [unitEquiv_apply, matrixForm_congruence, hH]

theorem matrix_invariant_of_form (A H : Matrix ι ι ℂ) (hA : IsUnit A)
    (hH : Invariant (unitEquiv A hA) (matrixForm H)) : Aᴴ * H * A = H := by
  apply (matrixForm_invariant_iff_congruence A H).mp
  intro x y
  simpa only [unitEquiv_apply] using hH x y

theorem irreducible_unitEquiv_pair (A B : Matrix ι ι ℂ)
    (hA : IsUnit A) (hB : IsUnit B)
    (hrank : finrank ℂ (B.toLin' - A.toLin').range = 1)
    (hcop : IsCoprime A.charpoly B.charpoly) :
    IrreduciblePair (unitEquiv A hA) (unitEquiv B hB) := by
  intro W hWA hWB
  exact HGM.LeveltTheorem.irreducible_of_rank_one A.toLin' B.toLin' hrank
    (by simpa only [Matrix.charpoly_toLin'] using hcop) W hWA hWB

/-- Actual nonsingular Hermitian existence for arbitrary complex pairs with
prescribed unit-circle roots and a rank-one difference.  Repeated roots are
permitted on both sides. -/
theorem exists_hermitian_matrix_of_unit_roots [Nonempty ι]
    (A B : Matrix ι ι ℂ) (a b : ι → ℂ)
    (hpolyA : A.charpoly = ∏ i, (X - C (a i)))
    (hpolyB : B.charpoly = ∏ i, (X - C (b i)))
    (ha : ∀ i, star (a i) * a i = 1) (hb : ∀ i, star (b i) * b i = 1)
    (hrank : finrank ℂ (B.toLin' - A.toLin').range = 1)
    (hcop : IsCoprime A.charpoly B.charpoly) :
    ∃ H : Matrix ι ι ℂ, H.IsHermitian ∧ H.det ≠ 0 ∧
      Aᴴ * H * A = H ∧ Bᴴ * H * B = H := by
  have hA := isUnit_of_unit_roots A a hpolyA ha
  have hB := isUnit_of_unit_roots B b hpolyB hb
  have hirr := irreducible_unitEquiv_pair A B hA hB hrank hcop
  have hrankmat : (B - A).rank = 1 := by
    change finrank ℂ ((B - A).toLin').range = 1
    rw [map_sub]
    exact hrank
  obtain ⟨T, hT, hTA, hTB⟩ :=
    HGM.Core.ComplexSignatureDuality.exists_invariant_matrix_of_unit_roots
      A B a b hpolyA hpolyB ha hb hrankmat hcop
  have hTform : matrixForm T ≠ 0 := by
    intro hz
    apply hT.ne_zero
    have h := congrArg
      (LinearMap.toMatrix₂ (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι)) hz
    simpa only [toMatrix_matrixForm, map_zero] using h
  obtain ⟨G, hG, hsG, _, hGA, hGB⟩ := exists_nondegenerate_hermitian
    (unitEquiv A hA) (unitEquiv B hB) hirr (matrixForm T) hTform
    (form_invariant_of_matrix A T hA hTA) (form_invariant_of_matrix B T hB hTB)
  let H := LinearMap.toMatrix₂ (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι) G
  have hFG : matrixForm H = G := matrixForm_toMatrix G
  have hHne : H ≠ 0 := by
    intro hz
    apply hG
    apply (LinearMap.toMatrix₂ (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι)).injective
    change LinearMap.toMatrix₂ (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι) G = 0 at hz
    simpa only [map_zero] using hz
  refine ⟨H, isHermitian_toMatrix_of_isSymm _ G hsG, ?_, ?_, ?_⟩
  · exact invariant_matrix_det_ne_zero _ _ hirr H hHne
      (by rwa [hFG]) (by rwa [hFG])
  · exact matrix_invariant_of_form A H hA (by rwa [hFG])
  · exact matrix_invariant_of_form B H hB (by rwa [hFG])

theorem exists_hermitian_matrix_of_angles {d : ℕ} [Nonempty (Fin d)]
    (A B : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d → ℝ)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1) (hβ : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hdisjoint : ∀ i k, β k ≠ α i)
    (hpolyA : A.charpoly = HGM.Core.ComplexSignaturePerturb.rootPolynomial α)
    (hpolyB : B.charpoly = HGM.Core.ComplexSignaturePerturb.rootPolynomial β)
    (hrank : finrank ℂ (B.toLin' - A.toLin').range = 1) :
    ∃ H : Matrix (Fin d) (Fin d) ℂ, H.IsHermitian ∧ H.det ≠ 0 ∧
      Aᴴ * H * A = H ∧ Bᴴ * H * B = H := by
  apply exists_hermitian_matrix_of_unit_roots A B
    (fun i => rootExp (α i)) (fun i => rootExp (β i)) hpolyA hpolyB
    (fun i => star_rootExp_mul_self _) (fun i => star_rootExp_mul_self _) hrank
  rw [hpolyA, hpolyB]
  exact rootPolynomial_isCoprime α β hα hβ hdisjoint

end HGM.Core.ComplexSignatureExistence
