import HGM.Core.Model.Form
import HGM.Core.Reversible.Positivity
import HGM.Core.LinearAlgebra.SymplecticGeneration
import HGM.Core.Zariski.Transvections
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! # Complex Zariski density of the canonical even model

The complex space is the literal tensor-product complexification of the
recurrence space. The form and the generators are scalar extensions of
the canonical objects, rather than independently supplied data.
-/

noncomputable section

open scoped TensorProduct

namespace HGM.Triple

open LinearMap (BilinForm)
open HGM.SymplecticGeneration

/-- Scalar extension of an actual model automorphism. -/
def complexEquiv (T : HGM.Triple) (f : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace) :
    T.ComplexModelSpace ≃ₗ[ℂ] T.ComplexModelSpace :=
  f.baseChange ℝ ℂ T.ModelSpace T.ModelSpace

def complexA (T : HGM.Triple) : T.ComplexModelSpace ≃ₗ[ℂ] T.ComplexModelSpace :=
  T.complexEquiv T.system.A

def complexB (T : HGM.Triple) : T.ComplexModelSpace ≃ₗ[ℂ] T.ComplexModelSpace :=
  T.complexEquiv T.system.B

def complexU (T : HGM.Triple) : T.ComplexModelSpace ≃ₗ[ℂ] T.ComplexModelSpace :=
  T.complexEquiv T.system.U

/-- The actual cyclic vector in the complexification. -/
def complexSeed (T : HGM.Triple) : T.ComplexModelSpace := (1 : ℂ) ⊗ₜ[ℝ] T.e

/-- The complex bilinear extension of the manuscript's invariant form Ω. -/
def complexOmega (T : HGM.Triple) : BilinForm ℂ T.ComplexModelSpace :=
  T.omegaForm.baseChange ℂ

@[simp] theorem complexEquiv_tmul (T : HGM.Triple) (f : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)
    (a : ℂ) (x : T.ModelSpace) : T.complexEquiv f (a ⊗ₜ[ℝ] x) = a ⊗ₜ[ℝ] f x := rfl

@[simp] theorem complexOmega_tmul (T : HGM.Triple) (a b : ℂ) (x y : T.ModelSpace) :
    T.complexOmega (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) = T.omegaForm x y • (a * b) := rfl

/-- Scalar extension of invariance, proved on the genuine tensor product. -/
theorem complexOmega_isometry (T : HGM.Triple) (f : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)
    (hf : ∀ x y, T.omegaForm (f x) (f y) = T.omegaForm x y) :
    Isometry T.complexOmega (T.complexEquiv f) := by
  intro x y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b y => simp only [complexEquiv_tmul, complexOmega_tmul, hf]
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]

theorem complexOmega_A (T : HGM.Triple) : Isometry T.complexOmega T.complexA :=
  T.complexOmega_isometry T.system.A T.omegaForm_A

theorem complexOmega_B (T : HGM.Triple) : Isometry T.complexOmega T.complexB :=
  T.complexOmega_isometry T.system.B T.omegaForm_B

theorem complexOmega_U (T : HGM.Triple) : Isometry T.complexOmega T.complexU :=
  T.complexOmega_isometry T.system.U T.omegaForm_U

theorem complexOmega_skew (T : HGM.Triple) (heven : Even T.d)
    (x y : T.ComplexModelSpace) : T.complexOmega x y = -T.complexOmega y x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b y =>
      simp only [complexOmega_tmul]
      rw [← (T.omegaForm_alternating heven).neg_eq x y, neg_smul]
      simp only [neg_neg, mul_comm]
    | add y z hy hz => simp only [map_add, LinearMap.add_apply, hy, hz, neg_add]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, neg_add]

/-- The even-dimensional canonical form remains alternating over ℂ. -/
theorem complexOmega_alternating (T : HGM.Triple) (heven : Even T.d) : T.complexOmega.IsAlt := by
  intro x
  exact CharZero.eq_neg_self_iff.mp (T.complexOmega_skew heven x x)

/-- Consecutive cyclic vectors retain exactly the manuscript trace pairing. -/
theorem complexOmega_seed_Aseed (T : HGM.Triple) (heven : Even T.d) :
    T.complexOmega T.complexSeed (T.complexA T.complexSeed) = (T.traceDifference : ℂ) := by
  change T.omegaForm.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] T.e)
    ((1 : ℂ) ⊗ₜ[ℝ] T.system.A T.e) = _
  rw [LinearMap.BilinForm.baseChange_tmul, T.omegaForm_e_Ae heven]
  simp

/-- The model group in the complexification is literally `⟨A,B⟩`. -/
def complexGeneratedGroup (T : HGM.Triple) :
    Subgroup (T.ComplexModelSpace ≃ₗ[ℂ] T.ComplexModelSpace) :=
  Subgroup.closure {T.complexA, T.complexB}

theorem complexA_mem (T : HGM.Triple) : T.complexA ∈ T.complexGeneratedGroup :=
  Subgroup.subset_closure (by simp)

theorem complexB_mem (T : HGM.Triple) : T.complexB ∈ T.complexGeneratedGroup :=
  Subgroup.subset_closure (by simp)

theorem complexU_eq_A_mul_Binv (T : HGM.Triple) : T.complexU = T.complexA * T.complexB⁻¹ := by
  have hreal : T.system.U = T.system.A * T.system.B⁻¹ := by
    have hA : T.system.A = T.system.U * T.system.B := by
      ext x
      simp only [RankOneSystem.A_apply, RankOneSystem.B_apply, LinearEquiv.mul_apply, map_neg]
    rw [hA, mul_inv_cancel_right]
  change (T.system.U.baseChange ℝ ℂ T.ModelSpace T.ModelSpace) = _
  rw [hreal, LinearEquiv.baseChange_mul, LinearEquiv.baseChange_inv]
  rfl

theorem complexU_mem (T : HGM.Triple) : T.complexU ∈ T.complexGeneratedGroup := by
  rw [T.complexU_eq_A_mul_Binv]
  exact T.complexGeneratedGroup.mul_mem T.complexA_mem (T.complexGeneratedGroup.inv_mem T.complexB_mem)

/-- All elements of the actual model group preserve the actual complex form. -/
theorem complexGeneratedGroup_preserves_omega (T : HGM.Triple) :
    ∀ g ∈ T.complexGeneratedGroup, Isometry T.complexOmega g := by
  have hle : T.complexGeneratedGroup ≤ symplecticGroup T.complexOmega := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact T.complexOmega_A
    · have : g = T.complexB := Set.mem_singleton_iff.mp hg
      subst g
      exact T.complexOmega_B
  exact fun g hg => hle hg

/-- The even rank-one generator is precisely the vector transvection at e. -/
theorem complexU_transvection (T : HGM.Triple) (heven : Even T.d) :
    T.complexU = transvectionEquiv T.complexOmega (T.complexOmega_alternating heven) T.complexSeed 1 := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  change a ⊗ₜ[ℝ] T.system.U x =
    a ⊗ₜ[ℝ] x + (1 * T.complexOmega ((1 : ℂ) ⊗ₜ[ℝ] T.e) (a ⊗ₜ[ℝ] x)) • ((1 : ℂ) ⊗ₜ[ℝ] T.e)
  rw [RankOneSystem.U_apply, TensorProduct.tmul_add, complexOmega_tmul,
    T.omegaForm_e_left]
  simp only [one_mul, TensorProduct.tmul_smul]
  rw [TensorProduct.smul_tmul']
  congr 1
  simp [TensorProduct.smul_tmul', Algebra.smul_def, mul_comm, smul_eq_mul]

/-- Nondegeneracy of the actual complex form follows from actual complex
irreducibility and the nonzero consecutive pairing. -/
theorem complexOmega_nondegenerate (T : HGM.Triple) (heven : Even T.d)
    (hδ : T.traceDifference ≠ 0) : T.complexOmega.Nondegenerate := by
  have hstable (f : T.ComplexModelSpace ≃ₗ[ℂ] T.ComplexModelSpace)
      (hf : Isometry T.complexOmega f) :
      ∀ x ∈ LinearMap.ker T.complexOmega, f x ∈ LinearMap.ker T.complexOmega := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    have hi := hf x (f.symm y)
    rw [f.apply_symm_apply, LinearMap.mem_ker.mp hx, LinearMap.zero_apply] at hi
    exact hi
  have hker : LinearMap.ker T.complexOmega = ⊥ := by
    rcases T.model_irreducible_complex (LinearMap.ker T.complexOmega)
      (hstable T.complexA T.complexOmega_A) (hstable T.complexB T.complexOmega_B) with hb | ht
    · exact hb
    · have he : T.complexSeed ∈ LinearMap.ker T.complexOmega := by rw [ht]; trivial
      have hh : T.complexOmega T.complexSeed (T.complexA T.complexSeed) = 0 := by
        rw [LinearMap.mem_ker.mp he, LinearMap.zero_apply]
      rw [T.complexOmega_seed_Aseed heven] at hh
      exact (hδ (Complex.ofReal_eq_zero.mp hh)).elim
  have hleft : ∀ x : T.ComplexModelSpace, (∀ y, T.complexOmega x y = 0) → x = 0 := by
    intro x hx
    apply LinearMap.ker_eq_bot.mp hker
    apply LinearMap.ext
    intro y
    simpa only [map_zero, LinearMap.zero_apply] using hx y
  refine ⟨hleft, ?_⟩
  intro x hx
  apply hleft x
  intro y
  rw [T.complexOmega_skew heven, hx y, neg_zero]

/-- All `A`-powers preserve Ω, as elements of the actual model group. -/
theorem complexOmega_A_pow (T : HGM.Triple) (n : ℕ) :
    Isometry T.complexOmega (T.complexA ^ n) :=
  T.complexGeneratedGroup_preserves_omega _ (T.complexGeneratedGroup.pow_mem T.complexA_mem n)

/-- Every consecutive orbit pairing is exactly δ over ℂ. -/
theorem complexOmega_consecutive (T : HGM.Triple) (heven : Even T.d) (n : ℕ) :
    T.complexOmega ((T.complexA ^ n) T.complexSeed)
      ((T.complexA ^ (n + 1)) T.complexSeed) = (T.traceDifference : ℂ) := by
  rw [pow_succ, LinearEquiv.mul_apply, T.complexOmega_A_pow n]
  exact T.complexOmega_seed_Aseed heven

/-- Conjugates of the actual rank-one generator supply every cyclic
direction transvection with parameter one inside `⟨A,B⟩`. -/
theorem complexOrbit_transvection_mem (T : HGM.Triple) (heven : Even T.d) (n : ℕ) :
    transvectionEquiv T.complexOmega (T.complexOmega_alternating heven)
      ((T.complexA ^ n) T.complexSeed) 1 ∈ T.complexGeneratedGroup := by
  rw [← transvectionEquiv_conjugate T.complexOmega (T.complexOmega_alternating heven)
    (T.complexA ^ n) (T.complexOmega_A_pow n), ← T.complexU_transvection heven]
  have hn := T.complexGeneratedGroup.pow_mem T.complexA_mem n
  exact T.complexGeneratedGroup.mul_mem
    (T.complexGeneratedGroup.mul_mem hn T.complexU_mem)
    (T.complexGeneratedGroup.inv_mem hn)

/-- The characteristic polynomials of the actual complex generators are
scalar extensions of the spectral polynomials, without new hypotheses. -/
theorem complexA_charpoly (T : HGM.Triple) :
    T.complexA.toLinearMap.charpoly = T.f.map (algebraMap ℝ ℂ) := by
  change (T.system.A.toLinearMap.baseChange ℂ).charpoly = _
  rw [LinearMap.charpoly_baseChange, T.model_A_charpoly]

theorem complexB_charpoly (T : HGM.Triple) :
    T.complexB.toLinearMap.charpoly = T.g.map (algebraMap ℝ ℂ) := by
  change (T.system.B.toLinearMap.baseChange ℂ).charpoly = _
  rw [LinearMap.charpoly_baseChange, T.model_B_charpoly]

/-- Cyclicity is retained on the literal complexification. -/
theorem complexCyclic_A_B (T : HGM.Triple) :
    HGM.Companion.Cyclic T.complexA.toLinearMap T.complexSeed ∧
      HGM.Companion.Cyclic T.complexB.toLinearMap T.complexSeed := by
  have hcop : IsCoprime T.complexA.toLinearMap.charpoly T.complexB.toLinearMap.charpoly := by
    change IsCoprime (T.system.A.toLinearMap.baseChange ℂ).charpoly
      (T.system.B.toLinearMap.baseChange ℂ).charpoly
    simpa only [LinearMap.charpoly_baseChange] using
      T.model_charpoly_coprime.map (Polynomial.mapRingHom (algebraMap ℝ ℂ))
  obtain ⟨ha, hb, _⟩ := HGM.Companion.cyclic_and_irreducible_of_coprime_charpoly
    T.complexA.toLinearMap T.complexB.toLinearMap T.complexSeed
    (Module.Dual.baseChange ℂ (T.system.φ.comp T.system.B.toLinearMap))
    T.model_complex_rank_one hcop
  exact ⟨ha, hb⟩

/-- Complexification of the actual initial-value basis, used only as
coordinates for polynomial-vanishing Zariski closure. -/
def modelComplexBasis (T : HGM.Triple) :
    Module.Basis (Fin T.d) ℂ T.ComplexModelSpace := T.modelBasis.baseChange ℂ

/-- The full cyclic span is filled by transvection directions. Each vector
lies in a finite prefix, so only finite-prefix propagation is used. -/
theorem complex_all_transvections_available (T : HGM.Triple) (heven : Even T.d)
    (hδ : T.traceDifference ≠ 0) :
    ∀ u, HGM.Zariski.Available T.modelComplexBasis T.complexGeneratedGroup
      T.complexOmega (T.complexOmega_alternating heven) u := by
  let v : ℕ → T.ComplexModelSpace := fun n => (T.complexA ^ n) T.complexSeed
  have hcyc : Submodule.span ℂ (Set.range v) = ⊤ := by
    have h := T.complexCyclic_A_B.1
    change Submodule.span ℂ (Set.range fun n : ℕ =>
      (T.complexA.toLinearMap ^ n) T.complexSeed) = ⊤ at h
    simpa only [v, LinearEquiv.pow_apply, Module.End.pow_apply] using h
  have hmono : Monotone (HGM.Zariski.prefixSpace (K := ℂ) v) :=
    monotone_nat_of_le_succ (fun n => le_sup_left)
  intro u
  have hu : u ∈ Submodule.span ℂ (Set.range v) := by rw [hcyc]; trivial
  have hfinite : ∃ k : ℕ, u ∈ HGM.Zariski.prefixSpace (K := ℂ) v k := by
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨n, rfl⟩ := hu
      exact ⟨n + 1, HGM.Zariski.mem_prefixSpace v (by omega)⟩
    | zero => exact ⟨0, Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      exact ⟨max m n, (HGM.Zariski.prefixSpace v (max m n)).add_mem
        (hmono (le_max_left _ _) hm) (hmono (le_max_right _ _) hn)⟩
    | smul a x _ hx =>
      obtain ⟨n, hn⟩ := hx
      exact ⟨n, (HGM.Zariski.prefixSpace v n).smul_mem a hn⟩
  obtain ⟨N, hN⟩ := hfinite
  apply HGM.Zariski.available_prefixSpace T.modelComplexBasis T.complexGeneratedGroup
    T.complexOmega (T.complexOmega_alternating heven) v N _ _ N le_rfl u hN
  · intro i _
    exact HGM.Zariski.available_of_mem T.modelComplexBasis T.complexGeneratedGroup
      T.complexOmega (T.complexOmega_alternating heven) (v i)
      (T.complexOrbit_transvection_mem heven i)
  · intro i _
    change T.complexOmega ((T.complexA ^ i) T.complexSeed)
      ((T.complexA ^ (i + 1)) T.complexSeed) ≠ 0
    rw [T.complexOmega_consecutive heven i]
    exact Complex.ofReal_ne_zero.mpr hδ

/-- The even-dimensional assertion of `prop:density`, for the genuine
complexified recurrence representation of the triple and its actual group
`⟨A,B⟩`. The closure is defined by vanishing complex polynomials in forward
and inverse matrix entries. -/
theorem model_density_even (T : HGM.Triple) (heven : Even T.d)
    (hδ : T.traceDifference ≠ 0) :
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.SymplecticGeneration.symplecticGroup T.complexOmega := by
  apply le_antisymm
  · intro g hg
    exact HGM.Zariski.linearClosure_preserves_bilinear T.modelComplexBasis
      T.complexGeneratedGroup T.complexOmega T.complexGeneratedGroup_preserves_omega hg
  · intro g hg
    apply HGM.SymplecticGeneration.isometry_mem_of_transvections T.complexOmega
      (T.complexOmega_alternating heven) (T.complexOmega_nondegenerate heven hδ)
      (HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup) _ g hg
    exact T.complex_all_transvections_available heven hδ

/-- The even-dimensional case of `cor:positive-density`, including both
admissible positive triples and positive bases. -/
theorem model_positive_density_even (T : HGM.Triple) (hp : T.Positive) (heven : Even T.d) :
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.SymplecticGeneration.symplecticGroup T.complexOmega := by
  apply T.model_density_even heven
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one ((T.trace_bound hp).1 heven))

end HGM.Triple
