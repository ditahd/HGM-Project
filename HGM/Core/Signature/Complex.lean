import HGM.Core.Signature.ComplexRepeated

/-! # The full complex Beukers--Heckman signature theorem

This theorem concerns arbitrary complex hypergeometric pairs.  Both root
lists may have repeated entries.  The Hermitian form is constructed from
algebraic Levelt rigidity and compact deformation, rather than included in
the hypotheses.  Its uniqueness is the proved complex Schur argument.
-/

noncomputable section

open scoped BigOperators

namespace HGM.Core.ComplexSignature

open Matrix Polynomial Module
open HGM.SignatureMatrixInertia HGM.SignatureInertia HGM.SignaturePhases
open HGM.Core.ComplexSignatureInvariant
open HGM.Core.ComplexSignatureExistence
open HGM.Core.ComplexSignatureCompanion
open HGM.Core.ComplexSignaturePerturb
open HGM.Core.ComplexSignatureLimit
open HGM.Core.ComplexSignatureMatrix
open HGM.Core.ComplexSignatureRepeated

/-- Full complex signature theorem for a positive-dimensional rank-one
pair.  All invariant Hermitian forms are real scalar multiples of the
constructed nonsingular form; the comparison form may be zero. -/
theorem hermitian_signature {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (α β : Fin (n + 1) → ℝ)
    (hmono : Monotone α)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1) (hβ : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hdisjoint : ∀ i k, β k ≠ α i)
    (hpolyA : A.charpoly = rootPolynomial α)
    (hpolyB : B.charpoly = rootPolynomial β)
    (hrank : finrank ℂ (B.toLin' - A.toLin').range = 1) :
    ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      H.IsHermitian ∧ H.det ≠ 0 ∧ Aᴴ * H * A = H ∧ Bᴴ * H * B = H ∧
      absInertia H = |signSum α β| ∧
      ∀ G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        G.IsHermitian → Aᴴ * G * A = G → Bᴴ * G * B = G →
        ∃ c : ℝ, matrixForm G = (c : ℂ) • matrixForm H := by
  classical
  have hcop : IsCoprime A.charpoly B.charpoly := by
    rw [hpolyA, hpolyB]
    exact rootPolynomial_isCoprime α β hα hβ hdisjoint
  have hrankC : finrank ℂ
      ((angleCompanion β).toLin' - (angleCompanion α).toLin').range = 1 :=
    angleCompanion_sub_finrank β α (rootPolynomial_ne α β hα hβ hdisjoint).symm
  obtain ⟨P, hP, hPA, hPB⟩ := exists_matrix_intertwiner A B
    (angleCompanion α) (angleCompanion β) hrank hrankC hcop
    (by rwa [angleCompanion_charpoly]) (by rwa [angleCompanion_charpoly])
  obtain ⟨K, hKherm, hKdet, hKA, hKB, hKsig⟩ :=
    exists_companion_hermitian_signature α β hmono hα hβ hdisjoint
  let H := Pᴴ * K * P
  have hHherm : H.IsHermitian := by
    change (Pᴴ * K * P)ᴴ = Pᴴ * K * P
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hKherm.eq, mul_assoc]
  have hPdet : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP).ne_zero
  have hHdet : H.det ≠ 0 := by
    dsimp only [H]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hPdet) hKdet) hPdet
  have hHA : Aᴴ * H * A = H := congruence_invariant A _ P K hPA hKA
  have hHB : Bᴴ * H * B = H := congruence_invariant B _ P K hPB hKB
  have hHsig : absInertia H = |signSum α β| := by
    have hind := inertia_eq_of_linearEquiv_quadratic (matrixForm H) (matrixForm K)
      (unitEquiv P hP) (fun x => by
        rw [unitEquiv_apply, matrixForm_congruence])
    simpa only [absInertia, hind.1, hind.2] using hKsig
  refine ⟨H, hHherm, hHdet, hHA, hHB, hHsig, ?_⟩
  intro G hGherm hGA hGB
  have hA := HGM.Core.ComplexSignatureDuality.isUnit_of_unit_roots A
    (fun i => rootExp (α i)) hpolyA (fun i => star_rootExp_mul_self _)
  have hB := HGM.Core.ComplexSignatureDuality.isUnit_of_unit_roots B
    (fun i => rootExp (β i)) hpolyB (fun i => star_rootExp_mul_self _)
  have hirr := irreducible_unitEquiv_pair A B hA hB hrank hcop
  have hHne : matrixForm H ≠ 0 := by
    intro hz
    have hzH : H = 0 := by
      have hh := congrArg (LinearMap.toMatrix₂ (Pi.basisFun ℂ (Fin (n + 1)))
        (Pi.basisFun ℂ (Fin (n + 1)))) hz
      simpa only [toMatrix_matrixForm, map_zero] using hh
    apply hHdet
    rw [hzH]
    exact Matrix.det_zero ⟨0⟩
  exact exists_real_scalar_allow_zero (unitEquiv A hA) (unitEquiv B hB) hirr
    (matrixForm H) (matrixForm G) hHne (matrixForm_isSymm H hHherm)
    (matrixForm_isSymm G hGherm)
    (form_invariant_of_matrix A H hA hHA) (form_invariant_of_matrix B H hB hHB)
    (form_invariant_of_matrix A G hA hGA) (form_invariant_of_matrix B G hB hGB)

/-- The manuscript's multiplicative definition of a hypergeometric pair
implies the additive rank-one hypothesis used in the proof. -/
theorem rank_difference_of_relative_rank_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : IsUnit A) (hrank : (A⁻¹ * B - 1).rank = 1) :
    finrank ℂ (B.toLin' - A.toLin').range = 1 := by
  have hAdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have heq : B - A = A * (A⁻¹ * B - 1) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAdet,
      Matrix.one_mul, Matrix.mul_one]
  have hmat : (B - A).rank = 1 := by
    rw [heq, Matrix.rank_mul_eq_right_of_isUnit_det A _ hAdet]
    exact hrank
  rw [← map_sub Matrix.toLin' B A]
  exact hmat

/-- `thm:bg-signature` in its original hypergeometric-pair convention.
No real coefficient, reciprocal-pair, or simple-root hypothesis occurs. -/
theorem background_signature {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (α β : Fin (n + 1) → ℝ)
    (hmono : Monotone α)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1) (hβ : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hdisjoint : ∀ i k, β k ≠ α i)
    (hpolyA : A.charpoly = rootPolynomial α)
    (hpolyB : B.charpoly = rootPolynomial β)
    (hrank : (A⁻¹ * B - 1).rank = 1) :
    ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      H.IsHermitian ∧ H.det ≠ 0 ∧ Aᴴ * H * A = H ∧ Bᴴ * H * B = H ∧
      absInertia H = |signSum α β| ∧
      ∀ G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        G.IsHermitian → Aᴴ * G * A = G → Bᴴ * G * B = G →
        ∃ c : ℝ, matrixForm G = (c : ℂ) • matrixForm H := by
  have hA := HGM.Core.ComplexSignatureDuality.isUnit_of_unit_roots A
    (fun i => rootExp (α i)) hpolyA (fun i => star_rootExp_mul_self _)
  exact hermitian_signature A B α β hmono hα hβ hdisjoint hpolyA hpolyB
    (rank_difference_of_relative_rank_one A B hA hrank)

/-- Common invariance under the generators is invariance under their
actual generated subgroup of complex linear equivalences. -/
theorem invariant_generated_group {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : HGM.Signature.ComplexForm V) (A B : V ≃ₗ[ℂ] V)
    (hA : Invariant A F) (hB : Invariant B F) :
    ∀ T ∈ Subgroup.closure ({A, B} : Set (V ≃ₗ[ℂ] V)), Invariant T F := by
  let S : Subgroup (V ≃ₗ[ℂ] V) :=
    { carrier := {T | Invariant T F}
      one_mem' := by intro x y; rfl
      mul_mem' := by
        intro T U hT hU x y
        exact (hT (U x) (U y)).trans (hU x y)
      inv_mem' := by
        intro T hT x y
        have h := hT (T.symm x) (T.symm y)
        simpa using h.symm }
  have hclosure : Subgroup.closure ({A, B} : Set (V ≃ₗ[ℂ] V)) ≤ S := by
    apply (Subgroup.closure_le S).mpr
    intro T hT
    rcases Set.mem_insert_iff.mp hT with rfl | hT
    · exact hA
    · have hTB : T = B := Set.mem_singleton_iff.mp hT
      subst T
      exact hB
  exact fun T hT => hclosure hT

/-- Intrinsic form version of `thm:bg-signature`, with nondegeneracy and
real-scalar uniqueness stated directly for sesquilinear forms. -/
theorem background_signature_form {n : ℕ}
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (α β : Fin (n + 1) → ℝ)
    (hmono : Monotone α)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1) (hβ : ∀ i, 0 ≤ β i ∧ β i < 1)
    (hdisjoint : ∀ i k, β k ≠ α i)
    (hpolyA : A.charpoly = rootPolynomial α)
    (hpolyB : B.charpoly = rootPolynomial β)
    (hrank : (A⁻¹ * B - 1).rank = 1) :
    ∃ F : HGM.Signature.ComplexForm (Fin (n + 1) → ℂ),
      F.IsSymm ∧ F.Nondegenerate ∧
      (∀ x y, F (A *ᵥ x) (A *ᵥ y) = F x y) ∧
      (∀ x y, F (B *ᵥ x) (B *ᵥ y) = F x y) ∧
      |(positiveIndex F : ℝ) - negativeIndex F| = |signSum α β| ∧
      ∀ G : HGM.Signature.ComplexForm (Fin (n + 1) → ℂ),
        G.IsSymm → (∀ x y, G (A *ᵥ x) (A *ᵥ y) = G x y) →
        (∀ x y, G (B *ᵥ x) (B *ᵥ y) = G x y) →
        ∃ c : ℝ, G = (c : ℂ) • F := by
  classical
  obtain ⟨H, hHherm, hHdet, hHA, hHB, hHsig, huniq⟩ :=
    background_signature A B α β hmono hα hβ hdisjoint hpolyA hpolyB hrank
  have hA := HGM.Core.ComplexSignatureDuality.isUnit_of_unit_roots A
    (fun i => rootExp (α i)) hpolyA (fun i => star_rootExp_mul_self _)
  have hB := HGM.Core.ComplexSignatureDuality.isUnit_of_unit_roots B
    (fun i => rootExp (β i)) hpolyB (fun i => star_rootExp_mul_self _)
  have hcop : IsCoprime A.charpoly B.charpoly := by
    rw [hpolyA, hpolyB]
    exact rootPolynomial_isCoprime α β hα hβ hdisjoint
  have hirr := irreducible_unitEquiv_pair A B hA hB
    (rank_difference_of_relative_rank_one A B hA hrank) hcop
  have hFne : matrixForm H ≠ 0 := by
    intro hz
    have hzH : H = 0 := by
      have hh := congrArg (LinearMap.toMatrix₂ (Pi.basisFun ℂ (Fin (n + 1)))
        (Pi.basisFun ℂ (Fin (n + 1)))) hz
      simpa only [toMatrix_matrixForm, map_zero] using hh
    apply hHdet
    rw [hzH]
    exact Matrix.det_zero ⟨0⟩
  have hFA := form_invariant_of_matrix A H hA hHA
  have hFB := form_invariant_of_matrix B H hB hHB
  refine ⟨matrixForm H, matrixForm_isSymm H hHherm,
    nondegenerate_of_irreducible _ _ hirr _ hFne (matrixForm_isSymm H hHherm) hFA hFB,
    hFA, hFB, hHsig, ?_⟩
  intro G hGherm hGA hGB
  let M := LinearMap.toMatrix₂ (Pi.basisFun ℂ _) (Pi.basisFun ℂ _) G
  have hMG : matrixForm M = G := matrixForm_toMatrix G
  have hMherm : M.IsHermitian := isHermitian_toMatrix_of_isSymm _ G hGherm
  have hMA : Aᴴ * M * A = M := matrix_invariant_of_form A M hA (by
    rw [hMG]
    exact hGA)
  have hMB : Bᴴ * M * B = M := matrix_invariant_of_form B M hB (by
    rw [hMG]
    exact hGB)
  obtain ⟨c, hc⟩ := huniq M hMherm hMA hMB
  exact ⟨c, hMG.symm.trans hc⟩

end HGM.Core.ComplexSignature
