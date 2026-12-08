import HGM.Core.Signature.ComplexMatrix
import HGM.Core.Signature.ComplexPerturbSequence

/-! # The complex signature formula at repeated characteristic roots

Only the first list is split.  The invariant Hermitian matrices are
normalized on a compact sphere; a nonzero invariant limit is nonsingular by
irreducibility.  Local constancy of actual Hermitian inertia then proves the
same sign formula at the repeated roots.
-/

noncomputable section

open scoped BigOperators Matrix.Norms.Elementwise
open Filter Topology

namespace HGM.Core.ComplexSignatureRepeated

open Matrix Polynomial Module
open HGM.SignatureMatrixInertia
open HGM.Core.ComplexSignatureInvariant
open HGM.Core.ComplexSignatureExistence
open HGM.Core.ComplexSignatureCompanion
open HGM.Core.ComplexSignaturePerturb
open HGM.Core.ComplexSignatureLimit
open HGM.Core.ComplexSignatureMatrix

/-- A companion pair with arbitrary disjoint ordered unit-circle root
multisets has an actual nonsingular Hermitian form with the BH signature. -/
theorem exists_companion_hermitian_signature {n : ℕ}
    (α β : Fin (n + 1) → ℝ)
    (hmono : Monotone α)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1) (hβ : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hdisjoint : ∀ i k, β k ≠ α i) :
    ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      H.IsHermitian ∧ H.det ≠ 0 ∧
      (angleCompanion α)ᴴ * H * angleCompanion α = H ∧
      (angleCompanion β)ᴴ * H * angleCompanion β = H ∧
      absInertia H = |signSum α β| := by
  classical
  obtain ⟨a, ha, havalid⟩ := exists_simple_sequence α β hmono hα hdisjoint
  let A := fun k : ℕ => angleCompanion (a k)
  let B := fun _k : ℕ => angleCompanion β
  have hrank (k : ℕ) :
      finrank ℂ ((B k).toLin' - (A k).toLin').range = 1 :=
    angleCompanion_sub_finrank β (a k)
      (rootPolynomial_ne (a k) β (havalid k).2.1 hβ (havalid k).2.2.1).symm
  have hex (k : ℕ) : ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      H.IsHermitian ∧ H.det ≠ 0 ∧ (A k)ᴴ * H * A k = H ∧ (B k)ᴴ * H * B k = H :=
    exists_hermitian_matrix_of_angles (A k) (B k) (a k) β (havalid k).2.1 hβ
      (havalid k).2.2.1 (angleCompanion_charpoly _) (angleCompanion_charpoly _) (hrank k)
  choose H hHherm hHdet hHA hHB using hex
  have hHne (k : ℕ) : H k ≠ 0 := by
    intro hz
    apply hHdet k
    rw [hz]
    exact Matrix.det_zero ⟨0⟩
  have hsig (k : ℕ) : absInertia (H k) = |signSum α β| := by
    rw [absInertia_eq_of_simple (A k) (B k) (H k) (a k) β
      (havalid k).2.1 hβ (havalid k).1 (havalid k).2.2.1
      (angleCompanion_charpoly _) (angleCompanion_charpoly _) (hrank k)
      (hHne k) (hHherm k) (hHA k) (hHB k)]
    congr 1
    unfold signSum
    apply Finset.sum_congr rfl
    intro i _
    rw [(havalid k).2.2.2 i]
  have hA : Tendsto A atTop (𝓝 (angleCompanion α)) :=
    (continuous_angleCompanion (fun a : Fin (n + 1) → ℝ => a)
      (fun i => continuous_apply i)).continuousAt.tendsto.comp ha
  have hB : Tendsto B atTop (𝓝 (angleCompanion β)) := tendsto_const_nhds
  obtain ⟨K, hKne, _, hKherm, hKA, hKB, φ, _, hlim⟩ :=
    exists_invariant_limit A B _ _ hA hB H hHne hHherm hHA hHB
  have hcop : IsCoprime (angleCompanion α).charpoly (angleCompanion β).charpoly := by
    rw [angleCompanion_charpoly, angleCompanion_charpoly]
    exact rootPolynomial_isCoprime α β hα hβ hdisjoint
  have hrank₀ : finrank ℂ
      ((angleCompanion β).toLin' - (angleCompanion α).toLin').range = 1 :=
    angleCompanion_sub_finrank β α (rootPolynomial_ne α β hα hβ hdisjoint).symm
  have hirr := irreducible_unitEquiv_pair (angleCompanion α) (angleCompanion β)
    (angleCompanion_isUnit α) (angleCompanion_isUnit β) hrank₀ hcop
  have hKdet : K.det ≠ 0 := invariant_matrix_det_ne_zero _ _ hirr K hKne
    (form_invariant_of_matrix _ _ (angleCompanion_isUnit α) hKA)
    (form_invariant_of_matrix _ _ (angleCompanion_isUnit β) hKB)
  refine ⟨K, hKherm, hKdet, hKA, hKB, ?_⟩
  apply abs_inertia_difference_of_tendsto
    (fun k => normalize (H (φ k))) K hlim hKherm hKdet |signSum α β|
  exact Filter.Eventually.of_forall fun k => by
    obtain ⟨hp, hn⟩ := normalize_inertia (H (φ k)) (hHne (φ k))
    simpa only [hp, hn] using hsig (φ k)

end HGM.Core.ComplexSignatureRepeated
