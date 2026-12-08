import HGM.Core.Model.Density
import HGM.Core.Zariski.Transport
import HGM.Core.LinearAlgebra.CyclicBasis
import HGM.Core.Zariski.ReflectionPlane
import HGM.Core.Zariski.Density
import HGM.Core.LinearAlgebra.OrthogonalGeneration

/-! # Odd density in the canonical complex model

The norm-two form is the literal scalar extension of `Q=-Ω`. All cyclic
vectors, reflections, and pairings below are constructed from the triple.
-/

noncomputable section

open scoped TensorProduct BigOperators

namespace HGM.Triple

open LinearMap (BilinForm)
open HGM.Core.ZariskiPlane

/-- The manuscript's norm-two normalization on the actual complexification. -/
def complexQ (T : HGM.Triple) : BilinForm ℂ T.ComplexModelSpace := -T.complexOmega

@[simp] theorem complexQ_apply (T : HGM.Triple) (x y : T.ComplexModelSpace) :
    T.complexQ x y = -T.complexOmega x y := rfl

@[simp] theorem complexQ_tmul (T : HGM.Triple) (a b : ℂ) (x y : T.ModelSpace) :
    T.complexQ (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) = T.orthogonalForm x y • (a * b) := by
  change -(T.omegaForm x y • (a * b)) = (-T.omegaForm x y) • (a * b)
  rw [neg_smul]

theorem complexQ_symmetric (T : HGM.Triple) (hodd : Odd T.d) : T.complexQ.IsSymm := by
  have hs := LinearMap.BilinForm.IsSymm.baseChange ℂ
    (LinearMap.BilinForm.isSymm_iff.mp (T.omegaForm_symmetric hodd))
  exact (LinearMap.BilinForm.isSymm_iff.mpr hs).neg

theorem complexQ_A (T : HGM.Triple) :
    HGM.OrthogonalGeneration.Isometry T.complexQ T.complexA := by
  intro x y
  exact congrArg Neg.neg (T.complexOmega_A x y)

theorem complexQ_B (T : HGM.Triple) :
    HGM.OrthogonalGeneration.Isometry T.complexQ T.complexB := by
  intro x y
  exact congrArg Neg.neg (T.complexOmega_B x y)

theorem complexQ_U (T : HGM.Triple) :
    HGM.OrthogonalGeneration.Isometry T.complexQ T.complexU := by
  intro x y
  exact congrArg Neg.neg (T.complexOmega_U x y)

theorem complexQ_seed_seed (T : HGM.Triple) (hodd : Odd T.d) :
    T.complexQ T.complexSeed T.complexSeed = 2 := by
  change T.complexQ ((1 : ℂ) ⊗ₜ[ℝ] T.e) ((1 : ℂ) ⊗ₜ[ℝ] T.e) = _
  rw [T.complexQ_tmul, T.orthogonalForm_e_e hodd]
  norm_num

theorem complexQ_seed_Aseed (T : HGM.Triple) (hodd : Odd T.d) :
    T.complexQ T.complexSeed (T.complexA T.complexSeed) = (T.traceDifference : ℂ) := by
  change T.complexQ ((1 : ℂ) ⊗ₜ[ℝ] T.e) ((1 : ℂ) ⊗ₜ[ℝ] T.system.A T.e) = _
  rw [T.complexQ_tmul, T.orthogonalForm_e_Ae hodd]
  simp

theorem complexGeneratedGroup_preserves_Q (T : HGM.Triple) :
    T.complexGeneratedGroup ≤ HGM.OrthogonalGeneration.orthogonalGroup T.complexQ := by
  intro g hg x y
  exact congrArg Neg.neg (T.complexGeneratedGroup_preserves_omega g hg x y)

/-- The actual odd complex form is nondegenerate; irreducibility rules out
its radical, and its value two at the seed rules out the zero form. -/
theorem complexQ_nondegenerate (T : HGM.Triple) (hodd : Odd T.d) :
    T.complexQ.Nondegenerate := by
  have hstable (f : T.ComplexModelSpace ≃ₗ[ℂ] T.ComplexModelSpace)
      (hf : HGM.OrthogonalGeneration.Isometry T.complexQ f) :
      ∀ x ∈ LinearMap.ker T.complexQ, f x ∈ LinearMap.ker T.complexQ := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    have hi := hf x (f.symm y)
    rw [f.apply_symm_apply, LinearMap.mem_ker.mp hx, LinearMap.zero_apply] at hi
    exact hi
  have hker : LinearMap.ker T.complexQ = ⊥ := by
    rcases T.model_irreducible_complex (LinearMap.ker T.complexQ)
      (hstable T.complexA T.complexQ_A) (hstable T.complexB T.complexQ_B) with hb | ht
    · exact hb
    · have he : T.complexSeed ∈ LinearMap.ker T.complexQ := by rw [ht]; trivial
      have hh : T.complexQ T.complexSeed T.complexSeed = 0 := by
        rw [LinearMap.mem_ker.mp he, LinearMap.zero_apply]
      rw [T.complexQ_seed_seed hodd] at hh
      norm_num at hh
  have hleft : ∀ x : T.ComplexModelSpace, (∀ y, T.complexQ x y = 0) → x = 0 := by
    intro x hx
    apply LinearMap.ker_eq_bot.mp hker
    apply LinearMap.ext
    intro y
    simpa only [map_zero, LinearMap.zero_apply] using hx y
  refine ⟨hleft, ?_⟩
  intro x hx
  apply hleft x
  intro y
  rw [(T.complexQ_symmetric hodd).eq, hx y]

/-- The canonical odd rank-one generator is the norm-two seed reflection. -/
theorem complexU_normTwoReflection (T : HGM.Triple) (hodd : Odd T.d) :
    T.complexU = normTwoReflection T.complexQ T.complexSeed (T.complexQ_seed_seed hodd) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  change a ⊗ₜ[ℝ] T.system.U x =
    a ⊗ₜ[ℝ] x - T.complexQ ((1 : ℂ) ⊗ₜ[ℝ] T.e) (a ⊗ₜ[ℝ] x) • ((1 : ℂ) ⊗ₜ[ℝ] T.e)
  have hφ : T.system.φ x = -T.orthogonalForm T.e x := by
    rw [T.orthogonalForm_e_left]
    rfl
  rw [RankOneSystem.U_apply, hφ, TensorProduct.tmul_add, complexQ_tmul]
  simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.tmul_neg,
    Algebra.smul_def, sub_eq_add_neg, smul_eq_mul, mul_comm]

/-- Finite dimension of the actual complex model, with the manuscript dimension. -/
theorem complex_finrank (T : HGM.Triple) : Module.finrank ℂ T.ComplexModelSpace = T.d := by
  rw [Module.finrank_eq_card_basis T.modelComplexBasis, Fintype.card_fin]

/-- The actual basis of consecutive cyclic vectors in the complexification. -/
def modelComplexCyclicBasis (T : HGM.Triple) :
    Module.Basis (Fin (Module.finrank ℂ T.ComplexModelSpace)) ℂ T.ComplexModelSpace :=
  HGM.Companion.cyclicBasis T.complexA.toLinearMap T.complexSeed T.complexCyclic_A_B.1

@[simp] theorem modelComplexCyclicBasis_apply (T : HGM.Triple)
    (i : Fin (Module.finrank ℂ T.ComplexModelSpace)) :
    T.modelComplexCyclicBasis i = (T.complexA ^ (i : ℕ)) T.complexSeed := by
  rw [modelComplexCyclicBasis, HGM.Companion.cyclicBasis_apply,
    LinearEquiv.pow_apply, Module.End.pow_apply]
  rfl

theorem complexQ_orbit_norm (T : HGM.Triple) (hodd : Odd T.d) (n : ℕ) :
    T.complexQ ((T.complexA ^ n) T.complexSeed) ((T.complexA ^ n) T.complexSeed) = 2 := by
  change -T.complexOmega ((T.complexA ^ n) T.complexSeed) ((T.complexA ^ n) T.complexSeed) = _
  rw [T.complexOmega_A_pow n]
  exact T.complexQ_seed_seed hodd

theorem complexQ_consecutive (T : HGM.Triple) (hodd : Odd T.d) (n : ℕ) :
    T.complexQ ((T.complexA ^ n) T.complexSeed)
      ((T.complexA ^ (n + 1)) T.complexSeed) = (T.traceDifference : ℂ) := by
  rw [pow_succ, LinearEquiv.mul_apply]
  change -T.complexOmega ((T.complexA ^ n) T.complexSeed)
    ((T.complexA ^ n) (T.complexA T.complexSeed)) = _
  rw [T.complexOmega_A_pow n]
  exact T.complexQ_seed_Aseed hodd

/-- Transport of a norm-two reflection under an actual form isometry. -/
theorem normTwoReflection_conjugate {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Q : BilinForm ℂ V) (g : V ≃ₗ[ℂ] V)
    (hg : HGM.OrthogonalGeneration.Isometry Q g) (u : V) (hu : Q u u = 2) :
    g * normTwoReflection Q u hu * g⁻¹ =
      normTwoReflection Q (g u) ((hg u u).trans hu) := by
  ext x
  change g (normTwoReflection Q u hu (g.symm x)) = _
  have hp : Q (g u) x = Q u (g.symm x) := by simpa using hg u (g.symm x)
  simp only [normTwoReflection_apply, map_sub, map_smul, g.apply_symm_apply, hp]

theorem complexOrbit_normTwoReflection_mem (T : HGM.Triple) (hodd : Odd T.d) (n : ℕ) :
    normTwoReflection T.complexQ ((T.complexA ^ n) T.complexSeed)
      (T.complexQ_orbit_norm hodd n) ∈ T.complexGeneratedGroup := by
  have hn := T.complexGeneratedGroup.pow_mem T.complexA_mem n
  rw [← normTwoReflection_conjugate T.complexQ (T.complexA ^ n)
    (T.complexGeneratedGroup_preserves_Q hn) T.complexSeed (T.complexQ_seed_seed hodd),
    ← T.complexU_normTwoReflection hodd]
  exact T.complexGeneratedGroup.mul_mem
    (T.complexGeneratedGroup.mul_mem hn T.complexU_mem) (T.complexGeneratedGroup.inv_mem hn)

/-- Changing the sign of the form leaves its full orthogonal group unchanged. -/
theorem orthogonalGroup_complexQ_eq (T : HGM.Triple) :
    HGM.OrthogonalGeneration.orthogonalGroup T.complexQ =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexOmega := by
  apply Subgroup.ext
  intro g
  change (∀ x y, -T.complexOmega (g x) (g y) = -T.complexOmega x y) ↔
    (∀ x y, T.complexOmega (g x) (g y) = T.complexOmega x y)
  simp only [neg_inj]

/-- Odd density first in the literal consecutive cyclic basis. -/
theorem model_density_odd_cyclic_Q (T : HGM.Triple) (hodd : Odd T.d)
    (hδ : 2 < |T.traceDifference|) :
    HGM.Zariski.linearClosure T.modelComplexCyclicBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ := by
  have hd : 0 < Module.finrank ℂ T.ComplexModelSpace := by
    rw [T.complex_finrank]
    exact T.dimension_pos
  have hnorm : ∀ i, T.complexQ (T.modelComplexCyclicBasis i) (T.modelComplexCyclicBasis i) = 2 := by
    intro i
    rw [T.modelComplexCyclicBasis_apply]
    exact T.complexQ_orbit_norm hodd i
  apply HGM.Core.ZariskiPlane.linearClosure_eq_orthogonalGroup_of_connected_basis
    hd T.modelComplexCyclicBasis T.complexGeneratedGroup T.complexQ
    (T.complexQ_symmetric hodd) (T.complexQ_nondegenerate hodd)
    T.complexGeneratedGroup_preserves_Q hnorm _ T.traceDifference hδ _
  · intro i
    simpa only [T.modelComplexCyclicBasis_apply] using T.complexOrbit_normTwoReflection_mem hodd i
  · intro i j hij
    rw [T.modelComplexCyclicBasis_apply, T.modelComplexCyclicBasis_apply, ← hij]
    exact T.complexQ_consecutive hodd i

/-- The odd assertion of `prop:density`, for the actual norm-two form and
the same initial-value Zariski coordinates used in even dimension. -/
theorem model_density_odd_Q (T : HGM.Triple) (hodd : Odd T.d)
    (hδ : 2 < |T.traceDifference|) :
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ := by
  rw [HGM.Zariski.linearClosure_basis_independent T.modelComplexBasis T.modelComplexCyclicBasis]
  exact T.model_density_odd_cyclic_Q hodd hδ

/-- Canonical odd density, expressed using Ω to match the common model
form used by the arithmetic and thinness interfaces. -/
theorem model_density_odd (T : HGM.Triple) (hodd : Odd T.d)
    (hδ : 2 < |T.traceDifference|) :
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexOmega :=
  (T.model_density_odd_Q hodd hδ).trans T.orthogonalGroup_complexQ_eq

/-- The odd assertion of `cor:positive-density`, in norm-two normalization. -/
theorem model_positive_density_odd_Q (T : HGM.Triple) (hp : T.Positive)
    (hodd : Odd T.d) (hd : 3 ≤ T.d) :
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ := by
  apply T.model_density_odd_Q hodd
  exact ((T.trace_bound hp).2 hodd).2 hd |>.trans_le (le_abs_self _)

/-- The odd assertion of `cor:positive-density`, in the arithmetic Ω interface. -/
theorem model_positive_density_odd (T : HGM.Triple) (hp : T.Positive)
    (hodd : Odd T.d) (hd : 3 ≤ T.d) :
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexOmega :=
  (T.model_positive_density_odd_Q hp hodd hd).trans T.orthogonalGroup_complexQ_eq

end HGM.Triple
