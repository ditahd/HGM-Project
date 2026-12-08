import HGM.Core.Signature.Complex
import HGM.Core.Signature.ComplexAngles

/-! # Signature from the unqualified spectral hypotheses

The spectral parameters are constructed from the actual characteristic
polynomials.  In particular, an ordered exponential factorization is not an
input to this interface.
-/

noncomputable section

open scoped BigOperators

namespace HGM.Core.ComplexSignature

open Matrix Polynomial Module
open HGM.SignatureMatrixInertia HGM.SignatureInertia HGM.SignaturePhases
open HGM.Core.ComplexSignaturePerturb
open HGM.Core.ComplexSignatureMatrix
open HGM.Core.ComplexSignatureAngles

theorem rootPolynomial_isRoot {d : ℕ} (α : Fin d → ℝ) (i : Fin d) :
    (rootPolynomial α).IsRoot (rootExp (α i)) := by
  classical
  change (rootPolynomial α).eval (rootExp (α i)) = 0
  rw [rootPolynomial, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- The full complex BH theorem starting only from the actual pair and its
unit-circle spectra.  Sorted angles and their exact characteristic
factorizations are produced, with all multiplicities retained. -/
theorem background_signature_of_unit_circle {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hunitA : ∀ z : ℂ, A.charpoly.IsRoot z → ‖z‖ = 1)
    (hunitB : ∀ z : ℂ, B.charpoly.IsRoot z → ‖z‖ = 1)
    (hroot : ∀ z : ℂ, ¬ (A.charpoly.IsRoot z ∧ B.charpoly.IsRoot z))
    (hrank : (A⁻¹ * B - 1).rank = 1) :
    ∃ (α β : Fin (n + 1) → ℝ)
      (F : HGM.Signature.ComplexForm (Fin (n + 1) → ℂ)),
      Monotone α ∧ Monotone β ∧
      (∀ i, 0 ≤ α i ∧ α i < 1) ∧ (∀ i, 0 ≤ β i ∧ β i < 1) ∧
      rootPolynomial α = A.charpoly ∧ rootPolynomial β = B.charpoly ∧
      F.IsSymm ∧ F.Nondegenerate ∧
      (∀ x y, F (A *ᵥ x) (A *ᵥ y) = F x y) ∧
      (∀ x y, F (B *ᵥ x) (B *ᵥ y) = F x y) ∧
      |(positiveIndex F : ℝ) - negativeIndex F| = |signSum α β| ∧
      ∀ G : HGM.Signature.ComplexForm (Fin (n + 1) → ℂ),
        G.IsSymm → (∀ x y, G (A *ᵥ x) (A *ᵥ y) = G x y) →
        (∀ x y, G (B *ᵥ x) (B *ᵥ y) = G x y) →
        ∃ c : ℝ, G = (c : ℂ) • F := by
  classical
  obtain ⟨α, hmonoα, hα, hpα⟩ := exists_sorted_angles (d := n + 1)
    A.charpoly A.charpoly_monic
    (by simp) hunitA
  obtain ⟨β, hmonoβ, hβ, hpβ⟩ := exists_sorted_angles (d := n + 1)
    B.charpoly B.charpoly_monic
    (by simp) hunitB
  have hdisjoint (i k : Fin (n + 1)) : β k ≠ α i := by
    intro heq
    apply hroot (rootExp (α i))
    constructor
    · rw [← hpα]
      exact rootPolynomial_isRoot α i
    · rw [← hpβ, ← heq]
      exact rootPolynomial_isRoot β k
  obtain ⟨F, hFherm, hFnd, hFA, hFB, hFsig, huniq⟩ :=
    background_signature_form A B α β hmonoα hα hβ hdisjoint hpα.symm hpβ.symm hrank
  exact ⟨α, β, F, hmonoα, hmonoβ, hα, hβ, hpα, hpβ,
    hFherm, hFnd, hFA, hFB, hFsig, huniq⟩

end HGM.Core.ComplexSignature
