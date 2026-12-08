import HGM.Core.Signature.Continuity
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Sequences

/-!
# Nonzero limits of invariant Hermitian matrices

Normalizing by a positive real scalar puts invariant forms on a compact unit
sphere.  A convergent subsequence then supplies an actual nonzero invariant
Hermitian matrix for the limiting pair, even if its eigenvalues coalesce.
-/

noncomputable section

namespace HGM.Core.ComplexSignatureLimit

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {ι : Type*} [Fintype ι]

/-- Positive real normalization of a matrix. -/
def normalize (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (‖H‖⁻¹ : ℝ) • H

theorem norm_normalize (H : Matrix ι ι ℂ) (hH : H ≠ 0) :
    ‖normalize H‖ = 1 := by
  exact norm_smul_inv_norm (𝕜 := ℝ) hH

theorem normalize_isHermitian (H : Matrix ι ι ℂ) (hH : H.IsHermitian) :
    (normalize H).IsHermitian := by
  change ((‖H‖⁻¹ : ℝ) • H)ᴴ = (‖H‖⁻¹ : ℝ) • H
  rw [Matrix.conjTranspose_smul, star_trivial, hH.eq]

theorem normalize_invariant (A H : Matrix ι ι ℂ)
    (hH : Aᴴ * H * A = H) :
    Aᴴ * normalize H * A = normalize H := by
  simp only [normalize, Matrix.mul_smul, Matrix.smul_mul, hH]

/-- A positive common scaling of quadratic values preserves the intrinsic
positive index. -/
theorem positiveIndex_eq_of_positive_quadratic_scalar
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F G : SignatureInertia.ComplexForm V) (c : ℝ) (hc : 0 < c)
    (hq : ∀ x, (F x x).re = c * (G x x).re) :
    SignatureInertia.positiveIndex F = SignatureInertia.positiveIndex G := by
  have hpos (W : Submodule ℂ V) :
      SignatureInertia.PositiveOn F W ↔ SignatureInertia.PositiveOn G W := by
    constructor
    · intro h x hx
      have hh := h x hx
      rw [hq] at hh
      exact (mul_pos_iff_of_pos_left hc).mp hh
    · intro h x hx
      rw [hq]
      exact mul_pos hc (h x hx)
  unfold SignatureInertia.positiveIndex
  congr 1
  ext n
  simp only [SignatureInertia.positiveDimensions, Set.mem_setOf_eq, hpos]

/-- A complex linear isomorphism transports every positive subspace, with
its dimension unchanged. Only the real quadratic values need agree. -/
theorem positiveDimensions_subset_of_linearEquiv_quadratic
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (F : SignatureInertia.ComplexForm V) (G : SignatureInertia.ComplexForm W)
    (E : V ≃ₗ[ℂ] W)
    (hq : ∀ x, (F x x).re = (G (E x) (E x)).re) :
    SignatureInertia.positiveDimensions F ⊆ SignatureInertia.positiveDimensions G := by
  rintro n ⟨U, hU, hdim⟩
  refine ⟨U.map E.toLinearMap, ?_, (LinearEquiv.finrank_map_eq E U).trans hdim⟩
  intro x hx
  rcases x.property with ⟨v, hv, hvx⟩
  have hvne : v ≠ 0 := by
    intro hz
    apply hx
    apply Subtype.ext
    rw [← hvx, hz]
    exact E.map_zero
  have hpos := hU ⟨v, hv⟩ (by
    intro hz
    exact hvne (congrArg Subtype.val hz))
  change 0 < (G (x : W) (x : W)).re
  rw [← hvx]
  change 0 < (G (E v) (E v)).re
  rw [← hq]
  exact hpos

/-- The intrinsic positive index is unchanged by a complex linear change
of coordinates. -/
theorem positiveIndex_eq_of_linearEquiv_quadratic
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (F : SignatureInertia.ComplexForm V) (G : SignatureInertia.ComplexForm W)
    (E : V ≃ₗ[ℂ] W)
    (hq : ∀ x, (F x x).re = (G (E x) (E x)).re) :
    SignatureInertia.positiveIndex F = SignatureInertia.positiveIndex G := by
  unfold SignatureInertia.positiveIndex
  congr 1
  apply Set.Subset.antisymm (positiveDimensions_subset_of_linearEquiv_quadratic F G E hq)
  apply positiveDimensions_subset_of_linearEquiv_quadratic G F E.symm
  intro x
  simpa only [E.apply_symm_apply] using (hq (E.symm x)).symm

/-- Intrinsic positive and negative inertia are invariant under an arbitrary
complex linear change of coordinates. -/
theorem inertia_eq_of_linearEquiv_quadratic
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (F : SignatureInertia.ComplexForm V) (G : SignatureInertia.ComplexForm W)
    (E : V ≃ₗ[ℂ] W)
    (hq : ∀ x, (F x x).re = (G (E x) (E x)).re) :
    SignatureInertia.positiveIndex F = SignatureInertia.positiveIndex G ∧
      SignatureInertia.negativeIndex F = SignatureInertia.negativeIndex G := by
  refine ⟨positiveIndex_eq_of_linearEquiv_quadratic F G E hq, ?_⟩
  change SignatureInertia.positiveIndex (-F) = SignatureInertia.positiveIndex (-G)
  apply positiveIndex_eq_of_linearEquiv_quadratic (-F) (-G) E
  intro x
  simp only [LinearMap.neg_apply, Complex.neg_re, hq]

/-- A nonzero real common scaling of quadratic values preserves the
absolute inertia difference. Negative scalars interchange the two indices. -/
theorem abs_inertia_difference_eq_of_nonzero_quadratic_scalar
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F G : SignatureInertia.ComplexForm V) (c : ℝ) (hc : c ≠ 0)
    (hq : ∀ x, (F x x).re = c * (G x x).re) :
    |(SignatureInertia.positiveIndex F : ℝ) - SignatureInertia.negativeIndex F| =
      |(SignatureInertia.positiveIndex G : ℝ) - SignatureInertia.negativeIndex G| := by
  rcases lt_or_gt_of_ne hc with hc | hc
  · have hp : SignatureInertia.positiveIndex F = SignatureInertia.negativeIndex G := by
      apply positiveIndex_eq_of_positive_quadratic_scalar F (-G) (-c) (neg_pos.mpr hc)
      intro x
      simp only [LinearMap.neg_apply, Complex.neg_re]
      rw [hq]
      ring
    have hn : SignatureInertia.negativeIndex F = SignatureInertia.positiveIndex G := by
      apply positiveIndex_eq_of_positive_quadratic_scalar (-F) G (-c) (neg_pos.mpr hc)
      intro x
      simp only [LinearMap.neg_apply, Complex.neg_re]
      rw [hq]
      ring
    rw [hp, hn, abs_sub_comm]
  · have hp := positiveIndex_eq_of_positive_quadratic_scalar F G c hc hq
    have hn : SignatureInertia.negativeIndex F = SignatureInertia.negativeIndex G := by
      apply positiveIndex_eq_of_positive_quadratic_scalar (-F) (-G) c hc
      intro x
      simp only [LinearMap.neg_apply, Complex.neg_re]
      rw [hq]
      ring
    rw [hp, hn]

/-- The absolute signature is independent of the chosen nonzero real scale
of a complex sesquilinear form. -/
theorem abs_inertia_difference_real_smul
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (G : SignatureInertia.ComplexForm V) (c : ℝ) (hc : c ≠ 0) :
    |(SignatureInertia.positiveIndex ((c : ℂ) • G) : ℝ) -
        SignatureInertia.negativeIndex ((c : ℂ) • G)| =
      |(SignatureInertia.positiveIndex G : ℝ) - SignatureInertia.negativeIndex G| := by
  apply abs_inertia_difference_eq_of_nonzero_quadratic_scalar _ G c hc
  intro x
  simp only [LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- The matrix version of independence under a nonzero real scale. -/
theorem abs_matrix_inertia_difference_real_smul (G : Matrix ι ι ℂ)
    (c : ℝ) (hc : c ≠ 0) :
    |(SignatureInertia.positiveIndex (SignatureMatrixInertia.matrixForm (c • G)) : ℝ) -
        SignatureInertia.negativeIndex (SignatureMatrixInertia.matrixForm (c • G))| =
      |(SignatureInertia.positiveIndex (SignatureMatrixInertia.matrixForm G) : ℝ) -
        SignatureInertia.negativeIndex (SignatureMatrixInertia.matrixForm G)| := by
  apply abs_inertia_difference_eq_of_nonzero_quadratic_scalar _ _ c hc
  intro x
  simp only [SignatureMatrixInertia.matrixForm_eq_dotProduct, Matrix.smul_mulVec,
    dotProduct_smul, Complex.smul_re, smul_eq_mul]

/-- Both intrinsic inertia indices are unchanged by positive real
normalization. -/
theorem normalize_inertia (H : Matrix ι ι ℂ) (hH : H ≠ 0) :
    SignatureInertia.positiveIndex (SignatureMatrixInertia.matrixForm (normalize H)) =
        SignatureInertia.positiveIndex (SignatureMatrixInertia.matrixForm H) ∧
    SignatureInertia.negativeIndex (SignatureMatrixInertia.matrixForm (normalize H)) =
        SignatureInertia.negativeIndex (SignatureMatrixInertia.matrixForm H) := by
  have hc : 0 < ‖H‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hH)
  have hq (x : ι → ℂ) :
      (SignatureMatrixInertia.matrixForm (normalize H) x x).re =
        ‖H‖⁻¹ * (SignatureMatrixInertia.matrixForm H x x).re := by
    simp only [SignatureMatrixInertia.matrixForm_eq_dotProduct, normalize,
      Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul]
  constructor
  · exact positiveIndex_eq_of_positive_quadratic_scalar _ _ _ hc hq
  · apply positiveIndex_eq_of_positive_quadratic_scalar _ _ _ hc
    intro x
    simp only [LinearMap.neg_apply, Complex.neg_re]
    rw [hq]
    ring

/-- A convergent family of pairs that preserve nonzero Hermitian matrices
preserves a nonzero Hermitian matrix at its limit.  The normalized forms
converge along an explicitly retained subsequence. -/
theorem exists_invariant_limit
    (A B : ℕ → Matrix ι ι ℂ) (A₀ B₀ : Matrix ι ι ℂ)
    (hA : Tendsto A atTop (𝓝 A₀)) (hB : Tendsto B atTop (𝓝 B₀))
    (H : ℕ → Matrix ι ι ℂ) (hHne : ∀ n, H n ≠ 0)
    (hHherm : ∀ n, (H n).IsHermitian)
    (hHA : ∀ n, (A n)ᴴ * H n * A n = H n)
    (hHB : ∀ n, (B n)ᴴ * H n * B n = H n) :
    ∃ K : Matrix ι ι ℂ, K ≠ 0 ∧ ‖K‖ = 1 ∧ K.IsHermitian ∧
      A₀ᴴ * K * A₀ = K ∧ B₀ᴴ * K * B₀ = K ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => normalize (H (φ n))) atTop (𝓝 K) := by
  let U : ℕ → Matrix ι ι ℂ := fun n => normalize (H n)
  have hu : ∀ n, U n ∈ Metric.sphere (0 : Matrix ι ι ℂ) 1 := by
    intro n
    simpa only [Metric.mem_sphere, dist_zero_right] using norm_normalize (H n) (hHne n)
  obtain ⟨K, hK, φ, hφ, hlim⟩ :=
    (isCompact_sphere (0 : Matrix ι ι ℂ) 1).tendsto_subseq hu
  have hnorm : ‖K‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hK
  have hne : K ≠ 0 := by
    intro hz
    simp [hz] at hnorm
  have hherm : K.IsHermitian := by
    have hs : Tendsto (fun n => (U (φ n))ᴴ) atTop (𝓝 Kᴴ) :=
      (continuous_id.matrix_conjTranspose.tendsto K).comp hlim
    have heq : (fun n => (U (φ n))ᴴ) = fun n => U (φ n) := by
      funext n
      exact (normalize_isHermitian (H (φ n)) (hHherm (φ n))).eq
    rw [heq] at hs
    exact tendsto_nhds_unique hs hlim
  have hpair (C : ℕ → Matrix ι ι ℂ) (C₀ : Matrix ι ι ℂ)
      (hC : Tendsto C atTop (𝓝 C₀))
      (hHC : ∀ n, (C n)ᴴ * H n * C n = H n) : C₀ᴴ * K * C₀ = K := by
    have hc := hC.comp hφ.tendsto_atTop
    have hs : Tendsto (fun n => (C (φ n))ᴴ * U (φ n) * C (φ n))
        atTop (𝓝 (C₀ᴴ * K * C₀)) := by
      exact ((continuous_id.matrix_conjTranspose.tendsto C₀).comp hc |>.mul hlim).mul hc
    have heq : (fun n => (C (φ n))ᴴ * U (φ n) * C (φ n)) =
        fun n => U (φ n) := by
      funext n
      exact normalize_invariant (C (φ n)) (H (φ n)) (hHC (φ n))
    rw [heq] at hs
    exact tendsto_nhds_unique hs hlim
  exact ⟨K, hne, hnorm, hherm, hpair A A₀ hA hHA, hpair B B₀ hB hHB,
    φ, hφ, hlim⟩

/-- Existential input forms suffice; no choice of scale is required from
the caller. -/
theorem exists_invariant_limit_of_exists
    (A B : ℕ → Matrix ι ι ℂ) (A₀ B₀ : Matrix ι ι ℂ)
    (hA : Tendsto A atTop (𝓝 A₀)) (hB : Tendsto B atTop (𝓝 B₀))
    (hH : ∀ n, ∃ H : Matrix ι ι ℂ, H ≠ 0 ∧ H.IsHermitian ∧
      (A n)ᴴ * H * A n = H ∧ (B n)ᴴ * H * B n = H) :
    ∃ K : Matrix ι ι ℂ, K ≠ 0 ∧ K.IsHermitian ∧
      A₀ᴴ * K * A₀ = K ∧ B₀ᴴ * K * B₀ = K := by
  choose H hHne hHherm hHA hHB using hH
  obtain ⟨K, hKne, _, hKherm, hKA, hKB, _⟩ :=
    exists_invariant_limit A B A₀ B₀ hA hB H hHne hHherm hHA hHB
  exact ⟨K, hKne, hKherm, hKA, hKB⟩

/-- An eventually fixed inertia difference passes through a nonsingular
Hermitian limit.  The family itself may have repeated eigenvalues. -/
theorem abs_inertia_difference_of_tendsto
    [DecidableEq ι]
    (H : ℕ → Matrix ι ι ℂ) (K : Matrix ι ι ℂ)
    (hlim : Tendsto H atTop (𝓝 K)) (hKherm : K.IsHermitian) (hKdet : K.det ≠ 0)
    (c : ℝ)
    (hc : ∀ᶠ n in atTop,
      |(SignatureInertia.positiveIndex (SignatureMatrixInertia.matrixForm (H n)) : ℝ) -
        SignatureInertia.negativeIndex (SignatureMatrixInertia.matrixForm (H n))| = c) :
    |(SignatureInertia.positiveIndex (SignatureMatrixInertia.matrixForm K) : ℝ) -
      SignatureInertia.negativeIndex (SignatureMatrixInertia.matrixForm K)| = c := by
  have hind : ∀ᶠ n in atTop,
      SignatureInertia.positiveIndex (SignatureMatrixInertia.matrixForm (H n)) =
          SignatureInertia.positiveIndex (SignatureMatrixInertia.matrixForm K) ∧
      SignatureInertia.negativeIndex (SignatureMatrixInertia.matrixForm (H n)) =
          SignatureInertia.negativeIndex (SignatureMatrixInertia.matrixForm K) :=
    hlim.eventually (SignatureContinuity.matrix_inertia_locally_constant
      (fun M : Matrix ι ι ℂ => M) continuous_id K hKherm hKdet)
  obtain ⟨n, hn, heq⟩ := (hind.and hc).exists
  simpa only [hn.1, hn.2] using heq

end HGM.Core.ComplexSignatureLimit
