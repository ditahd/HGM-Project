import HGM.Core.Signature.Inertia
import HGM.Core.Signature.MatrixInertia
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FunProp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Stability of intrinsic inertia

Strict positivity on a fixed finite-dimensional subspace persists under a
jointly continuous perturbation. Compactness of the unit sphere supplies a
single neighborhood for all directions, so no simple-root hypothesis is used.
-/

noncomputable section

namespace HGM.SignatureContinuity

open HGM.SignatureInertia Filter Topology

variable {S V : Type*} [TopologicalSpace S]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- Quadratic values of a complex sesquilinear form scale by the square of a
real scalar. -/
theorem real_smul_self (B : ComplexForm V) (c : ℝ) (x : V) :
    (B ((c : ℂ) • x) ((c : ℂ) • x)).re = c ^ 2 * (B x x).re := by
  rw [B.map_smulₛₗ (c : ℂ) x, LinearMap.smul_apply, (B x).map_smul (c : ℂ) x]
  change (star (c : ℂ) * ((c : ℂ) * B x x)).re = _
  rw [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

omit [FiniteDimensional ℂ V] in
/-- Checking positivity on the unit sphere suffices for positivity on all
nonzero vectors of a subspace. -/
theorem positiveOn_of_sphere (B : ComplexForm V) (W : Submodule ℂ V)
    (h : ∀ x : W, ‖x‖ = 1 → 0 < (B x x).re) : PositiveOn B W := by
  intro x hx
  let y : W := (‖x‖⁻¹ : ℂ) • x
  have hy : ‖y‖ = 1 := norm_smul_inv_norm hx
  have hp := h y hy
  change 0 < (B ((‖x‖⁻¹ : ℂ) • (x : V)) ((‖x‖⁻¹ : ℂ) • (x : V))).re at hp
  rw [← Complex.ofReal_inv, real_smul_self] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

/-- Positivity on a fixed finite-dimensional subspace is open under jointly
continuous variation of the quadratic values. -/
theorem eventually_positiveOn (B : S → ComplexForm V) (s₀ : S)
    (hc : Continuous (fun z : S × V => ((B z.1) z.2 z.2).re))
    (W : Submodule ℂ V) (hW : PositiveOn (B s₀) W) :
    ∀ᶠ s in 𝓝 s₀, PositiveOn (B s) W := by
  letI : ProperSpace W := FiniteDimensional.proper ℂ W
  have hcw : Continuous (fun z : S × W => ((B z.1) z.2 z.2).re) :=
    hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hs : ∀ᶠ s in 𝓝 s₀, ∀ x ∈ Metric.sphere (0 : W) 1, 0 < ((B s) x x).re := by
    apply (isCompact_sphere (0 : W) 1).eventually_forall_of_forall_eventually
    intro x hx
    have hne : x ≠ 0 := by
      have hn : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
      intro hz
      simp [hz] at hn
    exact (hcw.continuousAt (x := (s₀, x))).eventually (isOpen_Ioi.mem_nhds (hW x hne))
  filter_upwards [hs] with s hs
  apply positiveOn_of_sphere
  intro x hx
  exact hs x (by simpa only [Metric.mem_sphere, dist_zero_right] using hx)

/-- An intrinsic positive index in finite dimension is attained by a subspace. -/
theorem positiveIndex_attained (B : ComplexForm V) :
    ∃ W : Submodule ℂ V, PositiveOn B W ∧ Module.finrank ℂ W = positiveIndex B := by
  have hf : (positiveDimensions B).Finite :=
    (Set.finite_le_nat (Module.finrank ℂ V)).subset (by
      rintro n ⟨W, _, rfl⟩
      exact Submodule.finrank_le W)
  exact (positiveDimensions_nonempty B).csSup_mem hf

omit [FiniteDimensional ℂ V] in
/-- Positive and negative subspaces have zero intersection. -/
theorem positive_negative_disjoint (B : ComplexForm V) (P N : Submodule ℂ V)
    (hP : PositiveOn B P) (hN : PositiveOn (-B) N) : Disjoint P N := by
  apply Submodule.disjoint_def.mpr
  intro x hxP hxN
  by_contra hx
  have hp := hP ⟨x, hxP⟩ (by intro hz; exact hx (congrArg Subtype.val hz))
  have hn := hN ⟨x, hxN⟩ (by intro hz; exact hx (congrArg Subtype.val hz))
  simp only [LinearMap.neg_apply, Complex.neg_re] at hn
  linarith

/-- Positive and negative inertia never exceed the ambient dimension in total. -/
theorem indices_total_le (B : ComplexForm V) :
    positiveIndex B + negativeIndex B ≤ Module.finrank ℂ V := by
  obtain ⟨P, hP, hp⟩ := positiveIndex_attained B
  obtain ⟨N, hN, hn⟩ := positiveIndex_attained (-B)
  have hd := positive_negative_disjoint B P N hP hN
  rw [← hp, negativeIndex, ← hn]
  exact Submodule.finrank_add_finrank_le_of_disjoint hd

/-- The intrinsic positive index is lower semicontinuous. -/
theorem eventually_positiveIndex_le (B : S → ComplexForm V) (s₀ : S)
    (hc : Continuous (fun z : S × V => ((B z.1) z.2 z.2).re)) :
    ∀ᶠ s in 𝓝 s₀, positiveIndex (B s₀) ≤ positiveIndex (B s) := by
  obtain ⟨W, hW, hdim⟩ := positiveIndex_attained (B s₀)
  filter_upwards [eventually_positiveOn B s₀ hc W hW] with s hs
  rw [← hdim]
  exact finrank_le_positiveIndex (B s) W hs

/-- The intrinsic negative index is lower semicontinuous. -/
theorem eventually_negativeIndex_le (B : S → ComplexForm V) (s₀ : S)
    (hc : Continuous (fun z : S × V => ((B z.1) z.2 z.2).re)) :
    ∀ᶠ s in 𝓝 s₀, negativeIndex (B s₀) ≤ negativeIndex (B s) := by
  exact eventually_positiveIndex_le (fun s => -(B s)) s₀ (by
    simpa only [LinearMap.neg_apply, Complex.neg_re] using hc.neg)

/-- When the total nonzero inertia is fixed, both intrinsic indices are
locally constant. The preceding compactness proof supplies both lower bounds. -/
theorem eventually_indices_eq_of_total (B : S → ComplexForm V) (s₀ : S)
    (hc : Continuous (fun z : S × V => ((B z.1) z.2 z.2).re))
    (htotal : ∀ᶠ s in 𝓝 s₀,
      positiveIndex (B s) + negativeIndex (B s) =
        positiveIndex (B s₀) + negativeIndex (B s₀)) :
    ∀ᶠ s in 𝓝 s₀, positiveIndex (B s) = positiveIndex (B s₀) ∧
      negativeIndex (B s) = negativeIndex (B s₀) := by
  filter_upwards [eventually_positiveIndex_le B s₀ hc,
    eventually_negativeIndex_le B s₀ hc, htotal] with s hp hn ht
  omega


/-- A continuous family has locally constant intrinsic inertia at every point
where the positive and negative indices already exhaust the dimension. This
requires no hypothesis on eigenvalue multiplicities. -/
theorem eventually_indices_eq (B : S → ComplexForm V) (s₀ : S)
    (hc : Continuous (fun z : S × V => ((B z.1) z.2 z.2).re))
    (hfull : positiveIndex (B s₀) + negativeIndex (B s₀) = Module.finrank ℂ V) :
    ∀ᶠ s in 𝓝 s₀, positiveIndex (B s) = positiveIndex (B s₀) ∧
      negativeIndex (B s) = negativeIndex (B s₀) := by
  filter_upwards [eventually_positiveIndex_le B s₀ hc,
    eventually_negativeIndex_le B s₀ hc] with s hp hn
  have ht := indices_total_le (B s)
  omega

section matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A continuous finite matrix family has jointly continuous real quadratic values. -/
theorem continuous_matrixForm_quadratic (A : S → Matrix ι ι ℂ) (hA : Continuous A) :
    Continuous (fun z : S × (ι → ℂ) =>
      ((HGM.SignatureMatrixInertia.matrixForm (A z.1)) z.2 z.2).re) := by
  simp only [HGM.SignatureMatrixInertia.matrixForm_eq_dotProduct, Matrix.mulVec, dotProduct]
  fun_prop

/-- Intrinsic positive and negative inertia are locally constant at every
nonsingular Hermitian matrix in a continuous finite matrix family. No
assumption of distinct eigenvalues is made. -/
theorem matrix_inertia_locally_constant (A : S → Matrix ι ι ℂ) (hA : Continuous A)
    (s₀ : S) (hherm : (A s₀).IsHermitian) (hdet : (A s₀).det ≠ 0) :
    ∀ᶠ s in 𝓝 s₀,
      positiveIndex (HGM.SignatureMatrixInertia.matrixForm (A s)) =
          positiveIndex (HGM.SignatureMatrixInertia.matrixForm (A s₀)) ∧
      negativeIndex (HGM.SignatureMatrixInertia.matrixForm (A s)) =
          negativeIndex (HGM.SignatureMatrixInertia.matrixForm (A s₀)) := by
  apply eventually_indices_eq (fun s => HGM.SignatureMatrixInertia.matrixForm (A s)) s₀
    (continuous_matrixForm_quadratic A hA)
  simpa only [Module.finrank_pi, Module.finrank_self, mul_one] using
    HGM.SignatureMatrixInertia.inertia_sum_of_isHermitian (A s₀) hherm hdet

end matrices
end HGM.SignatureContinuity
