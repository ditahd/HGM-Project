import HGM.Core.Reversible.Positivity
import HGM.Core.Signature.UnitCircle
import HGM.Core.LinearAlgebra.Lorentz
import HGM.Core.Perron.VectorMain
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Convexity and Lorentzian positivity on the actual sequence model

The cones, operators, observations and invariant form here are those
constructed from a spectral triple. Spectral location and the absence of
unwanted endpoint eigenvalues are derived from its core polynomials.
-/

noncomputable section

open Set Polynomial HGM.UnitCircle
open scoped Pointwise Topology

namespace HGM.ModelLorentz

section Cones

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact preservation or exchange of a cone with its negative. -/
def UpToSign (L : V ≃ₗ[ℝ] V) (K : Set V) : Prop := L '' K = K ∨ L '' K = -K

/-- The opposite closed convex cone. -/
def opposite (K : ProperCone ℝ V) : ProperCone ℝ V :=
  K.comap (-ContinuousLinearMap.id ℝ V)

@[simp] theorem mem_opposite (K : ProperCone ℝ V) (v : V) : v ∈ opposite K ↔ -v ∈ K := Iff.rfl

@[simp] theorem coe_opposite (K : ProperCone ℝ V) : (opposite K : Set V) = -(K : Set V) := by
  ext v
  simp [mem_opposite]

theorem opposite_salient (K : ProperCone ℝ V)
    (hK : HGM.ConeSystems.Salient (K : Set V)) :
    HGM.ConeSystems.Salient (opposite K : Set V) := by
  intro v hv hnv
  have h := hK (-v) hv (by simpa using hnv)
  exact neg_eq_zero.mp h

theorem mem_interior_opposite_iff (K : ProperCone ℝ V) (v : V) :
    v ∈ interior (opposite K : Set V) ↔ -v ∈ interior (K : Set V) := by
  change v ∈ interior ((Homeomorph.neg V) ⁻¹' (K : Set V)) ↔ _
  rw [← (Homeomorph.neg V).preimage_interior]
  rfl

theorem opposite_solid (K : ProperCone ℝ V)
    (hK : (interior (K : Set V)).Nonempty) :
    (interior (opposite K : Set V)).Nonempty := by
  obtain ⟨v, hv⟩ := hK
  refine ⟨-v, mem_interior.mpr ?_⟩
  refine ⟨(fun w : V => -w) ⁻¹' interior (K : Set V), ?_,
    isOpen_interior.preimage continuous_neg, by simpa using hv⟩
  intro w hw
  change -w ∈ K
  exact interior_subset (show -w ∈ interior (K : Set V) from hw)

theorem mem_iff_of_image_eq (L : V ≃ₗ[ℝ] V) (K : Set V) (hL : L '' K = K) (v : V) :
    L v ∈ K ↔ v ∈ K := by
  constructor
  · intro hv
    rw [← hL] at hv
    obtain ⟨w, hw, hweq⟩ := hv
    simpa [L.injective hweq] using hw
  · intro hv
    rw [← hL]
    exact mem_image_of_mem L hv

theorem opposite_image (L : V ≃ₗ[ℝ] V) (K : ProperCone ℝ V)
    (hL : L '' (K : Set V) = K) : L '' (opposite K : Set V) = opposite K := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    change -(L w) ∈ K
    rw [← map_neg]
    exact (mem_iff_of_image_eq L K hL (-w)).mpr hw
  · intro hv
    refine ⟨L.symm v, ?_, L.apply_symm_apply v⟩
    change -(L.symm v) ∈ K
    rw [← map_neg]
    apply (mem_iff_of_image_eq L K hL (L.symm (-v))).mp
    simpa using hv

/-- The group of automorphisms preserving a cone exactly. -/
def stabilizer (K : Set V) : Subgroup (V ≃ₗ[ℝ] V) where
  carrier := {g | g '' K = K}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change g '' K = K at hg
    change h '' K = K at hh
    change (g ∘ h) '' K = K
    rw [Set.image_comp, hh, hg]
  inv_mem' := by
    intro g hg
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      apply (mem_iff_of_image_eq g K hg (g.symm w)).mp
      simpa using hw
    · intro hv
      exact ⟨g v, (mem_iff_of_image_eq g K hg v).mpr hv, g.symm_apply_apply v⟩

/-- Isometries of a Lorentz pairing preserve or exchange its two nappes,
transported through arbitrary continuous linear coordinates. -/
theorem transported_upToSign {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [InnerProductSpace ℝ E] (F : V ≃L[ℝ] (ℝ × E)) (L : V ≃ₗ[ℝ] V)
    (hL : ∀ v w, HGM.Lorentz.pairing (F (L v)) (F (L w)) = HGM.Lorentz.pairing (F v) (F w)) :
    UpToSign L (HGM.Lorentz.transportedCone F : Set V) := by
  let G := F.symm.toLinearEquiv.trans (L.trans F.toLinearEquiv)
  have hG : ∀ v w, HGM.Lorentz.pairing (G v) (G w) = HGM.Lorentz.pairing v w := by
    intro v w
    simpa only [G, LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      F.apply_symm_apply] using hL (F.symm v) (F.symm w)
  rcases HGM.Lorentz.isometry_nappe_dichotomy G hG with hp | hn
  · left
    have hm (v : V) : L v ∈ HGM.Lorentz.transportedCone F ↔ v ∈ HGM.Lorentz.transportedCone F := by
      simpa only [G, LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        F.symm_apply_apply, HGM.Lorentz.mem_transportedCone] using hp (F v)
    apply Set.Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩; exact (hm v).mpr hv
    · intro v hv; exact ⟨L.symm v, (hm (L.symm v)).mp (by simpa using hv), L.apply_symm_apply v⟩
  · right
    have hm (v : V) : -(L v) ∈ HGM.Lorentz.transportedCone F ↔ v ∈ HGM.Lorentz.transportedCone F := by
      simpa only [G, LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        F.symm_apply_apply, HGM.Lorentz.mem_transportedCone, map_neg] using hn (F v)
    apply Set.Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      simpa only [Set.mem_neg] using (hm v).mpr hv
    · intro v hv
      rw [Set.mem_neg] at hv
      exact ⟨L.symm v, (hm (L.symm v)).mp (by simpa using hv), L.apply_symm_apply v⟩

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
@[simp] theorem complexMatrix_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (L : V →L[ℝ] V) :
    HGM.Perron.complexMatrix b (-L) = -HGM.Perron.complexMatrix b L := by
  ext i j
  simp [HGM.Perron.complexMatrix, Matrix.map_apply]

/-- A unit-spectrum automorphism with no negative-one eigenvector cannot
exchange a proper cone and its negative. This uses the proved primal PF
result, applied to the negated automorphism. -/
theorem image_eq_of_upToSign [Nontrivial V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (L : V ≃ₗ[ℝ] V)
    (hspec : ∀ z ∈ spectrum ℂ (HGM.Perron.complexMatrix b L.toLinearMap.toContinuousLinearMap),
      ‖z‖ = 1)
    (hneg : ∀ v, L v = -v → v = 0) (K : ProperCone ℝ V)
    (hsal : HGM.ConeSystems.Salient (K : Set V))
    (hsolid : (interior (K : Set V)).Nonempty) (hL : UpToSign L K) : L '' (K : Set V) = K := by
  rcases hL with hL | hL
  · exact hL
  · exfalso
    let N : V →L[ℝ] V := -L.toLinearMap.toContinuousLinearMap
    have hNspec : ∀ z ∈ spectrum ℂ (HGM.Perron.complexMatrix b N), ‖z‖ = 1 := by
      intro z hz
      change z ∈ spectrum ℂ (HGM.Perron.complexMatrix b (-L.toLinearMap.toContinuousLinearMap)) at hz
      rw [complexMatrix_neg, ← spectrum.neg_eq, Set.mem_neg] at hz
      simpa using hspec (-z) hz
    have hNK : ∀ v ∈ K, N v ∈ K := by
      intro v hv
      have him : L v ∈ -(K : Set V) := by rw [← hL]; exact mem_image_of_mem L hv
      simpa only [Set.mem_neg] using him
    obtain ⟨v, hvK, hv0, hfix⟩ := HGM.Perron.exists_fixed_vector b N hNspec K hsal hsolid hNK
    apply hv0
    apply hneg
    change -(L v) = v at hfix
    exact neg_eq_iff_eq_neg.mp hfix

/-- Exclusion of a characteristic root excludes the corresponding eigenvector. -/
theorem no_eigenvector_of_eval_ne_zero (L : V →ₗ[ℝ] V) (a : ℝ)
    (ha : L.charpoly.eval a ≠ 0) (v : V) (hv : L v = a • v) : v = 0 := by
  by_contra hv0
  apply ha
  apply (Module.End.hasEigenvalue_iff_isRoot_charpoly L a).mp
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hv, hv0⟩

end Cones
end HGM.ModelLorentz

namespace HGM.Triple

open HGM.ModelLorentz

private theorem positive_odd_iff (T : HGM.Triple) (ha : T.Admissible) (ho : Odd T.d) :
    T.Positive ↔ T.system.PositiveOdd := by
  constructor
  · rintro (⟨_, h⟩ | ⟨hb, _⟩)
    · rcases h with ⟨he, _⟩ | ⟨_, hp⟩
      · exact False.elim ((Nat.not_even_iff_odd.mpr ho) he)
      · exact hp
    · change T.kappa2 = 0 at hb
      change 0 < T.kappa2 at ha
      omega
  · intro hp
    exact Or.inl ⟨ha, Or.inr ⟨ho, hp⟩⟩

/-- The original unit-circle condition for the two defects. -/
def UnitCircle (T : HGM.Triple) : Prop := UnitCircleRoots T.p.poly ∧ UnitCircleRoots T.q.poly

theorem f_unitCircle (T : HGM.Triple) (hT : T.UnitCircle) : UnitCircleRoots T.f := by
  apply HGM.UnitCircle.roots_mul
  · apply HGM.UnitCircle.roots_pow
    intro z hz
    have hz1 : z = 1 := sub_eq_zero.mp (by simpa using hz)
    simp [hz1]
  · exact hT.1

theorem g_unitCircle (T : HGM.Triple) (hT : T.UnitCircle) : UnitCircleRoots T.g := by
  apply HGM.UnitCircle.roots_mul
  · apply HGM.UnitCircle.roots_pow
    intro z hz
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_left (by simpa using hz)
    simp [hz1]
  · exact hT.2

theorem model_A_unit_spectrum (T : HGM.Triple) (hT : T.UnitCircle) :
    ∀ z ∈ spectrum ℂ (HGM.Perron.complexMatrix T.modelBasis
      T.system.A.toLinearMap.toContinuousLinearMap), ‖z‖ = 1 := by
  intro z hz
  have hr := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
  rw [HGM.Perron.complexMatrix_charpoly, LinearMap.coe_toContinuousLinearMap, T.model_A_charpoly] at hr
  exact T.f_unitCircle hT z (by simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hr)

theorem model_B_unit_spectrum (T : HGM.Triple) (hT : T.UnitCircle) :
    ∀ z ∈ spectrum ℂ (HGM.Perron.complexMatrix T.modelBasis
      T.system.B.toLinearMap.toContinuousLinearMap), ‖z‖ = 1 := by
  intro z hz
  have hr := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
  rw [HGM.Perron.complexMatrix_charpoly, LinearMap.coe_toContinuousLinearMap, T.model_B_charpoly] at hr
  exact T.g_unitCircle hT z (by simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hr)

theorem model_X_unit_spectrum (T : HGM.Triple) (hT : T.UnitCircle) :
    ∀ z ∈ spectrum ℂ (HGM.Perron.complexMatrix T.modelBasis
      T.system.X.toLinearMap.toContinuousLinearMap), ‖z‖ = 1 := by
  intro z hz
  have hXB : T.system.X.toLinearMap.toContinuousLinearMap =
      -T.system.B.toLinearMap.toContinuousLinearMap := by
    ext1 v
    simp only [LinearMap.coe_toContinuousLinearMap']
    change T.system.X v = -(T.system.B v)
    rw [RankOneSystem.B_apply, neg_neg]
  rw [hXB, complexMatrix_neg, ← spectrum.neg_eq, Set.mem_neg] at hz
  simpa using T.model_B_unit_spectrum hT (-z) hz

theorem model_A_no_neg_one (T : HGM.Triple) :
    ∀ v : T.ModelSpace, T.system.A v = -v → v = 0 := by
  intro v hv
  apply no_eigenvector_of_eval_ne_zero T.system.A.toLinearMap (-1) ?_ v (by simpa using hv)
  rw [T.model_A_charpoly]
  have hp := T.p.at_neg_one_ne_zero
  simpa [Triple.f] using mul_ne_zero (pow_ne_zero T.kappa1 (by norm_num : (-1 : ℝ) - 1 ≠ 0)) hp

theorem model_X_no_neg_one (T : HGM.Triple) :
    ∀ v : T.ModelSpace, T.system.X v = -v → v = 0 := by
  intro v hv
  apply no_eigenvector_of_eval_ne_zero T.system.B.toLinearMap 1 ?_ v ?_
  · rw [T.model_B_charpoly]
    have hp := T.q.at_one_ne_zero
    simpa [Triple.g] using mul_ne_zero (pow_ne_zero T.kappa2 (by norm_num : (1 : ℝ) + 1 ≠ 0)) hp
  · change T.system.B v = (1 : ℝ) • v
    rw [RankOneSystem.B_apply, hv, neg_neg, one_smul]

/-- Every `A`-invariant linear observation is a scalar multiple of the
canonical observation. Cyclicity of the actual model supplies the proof. -/
theorem model_invariant_form_eq_scale (T : HGM.Triple) (l : T.ModelSpace →ₗ[ℝ] ℝ)
    (hl : l.comp T.system.A.toLinearMap = l) : l = l T.e • T.system.c := by
  have hlA (v : T.ModelSpace) : l (T.system.A v) = l v := LinearMap.congr_fun hl v
  have hlpow (n : ℕ) : l ((T.system.A.toLinearMap ^ n) T.e) = l T.e := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      change l (T.system.A ((T.system.A.toLinearMap ^ n) T.e)) = l T.e
      rw [hlA]
      exact ih
  have hcpow (n : ℕ) : T.system.c ((T.system.A.toLinearMap ^ n) T.e) = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      change T.system.c (T.system.A ((T.system.A.toLinearMap ^ n) T.e)) = 1
      rw [T.system.c_A]
      exact ih
  let D := l - l T.e • T.system.c
  have hspan : Submodule.span ℝ (Set.range fun n : ℕ => (T.system.A.toLinearMap ^ n) T.e) ≤ D.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change l ((T.system.A.toLinearMap ^ n) T.e) -
      l T.e * T.system.c ((T.system.A.toLinearMap ^ n) T.e) = 0
    rw [hlpow, hcpow, mul_one, sub_self]
  have hcyc : Submodule.span ℝ (Set.range fun n : ℕ => (T.system.A.toLinearMap ^ n) T.e) = ⊤ :=
    T.model_cyclic_A_B.1
  ext v
  have hv : v ∈ D.ker := hspan (by rw [hcyc]; trivial)
  change l v - l T.e * T.system.c v = 0 at hv
  exact sub_eq_zero.mp hv

/-- The orientation and output signs recovered from a proper cone. -/
structure NormalizedCone (T : HGM.Triple) (K : ProperCone ℝ T.ModelSpace) : Prop where
  seed_interior : T.e ∈ interior (K : Set T.ModelSpace)
  X_image : T.system.X '' (K : Set T.ModelSpace) = K
  negU_image : T.system.signedReflection '' (K : Set T.ModelSpace) = K
  c_nonneg : ∀ v ∈ K, 0 ≤ T.system.c v
  h_nonneg : ∀ v ∈ K, 0 ≤ T.system.h v

/-- Once the canonical observation is nonnegative, the rank-one reflection
places the seed in the interior. No seed-in-cone hypothesis is assumed. -/
theorem normalize_of_c_nonneg (T : HGM.Triple) (ho : Odd T.d)
    (K : ProperCone ℝ T.ModelSpace) (_hsal : HGM.ConeSystems.Salient (K : Set T.ModelSpace))
    (hsolid : (interior (K : Set T.ModelSpace)).Nonempty)
    (hA : T.system.A '' (K : Set T.ModelSpace) = K)
    (hX : T.system.X '' (K : Set T.ModelSpace) = K)
    (hc : ∀ v ∈ K, 0 ≤ T.system.c v) : T.NormalizedCone K := by
  have hJmem : ∀ v ∈ K, T.system.signedReflection v ∈ K := by
    intro v hv
    have hinv : T.system.X.symm v ∈ K := by
      apply (mem_iff_of_image_eq T.system.X K hX (T.system.X.symm v)).mp
      simpa using hv
    have h := (mem_iff_of_image_eq T.system.A K hA (T.system.X.symm v)).mpr hinv
    simpa only [RankOneSystem.A_apply, T.system.X.apply_symm_apply,
      RankOneSystem.signedReflection_apply] using h
  have hJinv : Function.Involutive T.system.signedReflection := by
    intro v
    simp only [RankOneSystem.signedReflection_apply, map_neg, neg_neg]
    exact T.system.U_involutive_of_odd (T.system_sign_odd ho) v
  have hJ : T.system.signedReflection '' (K : Set T.ModelSpace) = K := by
    apply Set.Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩; exact hJmem v hv
    · intro v hv; exact ⟨_, hJmem v hv, hJinv v⟩
  have hh : ∀ v ∈ K, 0 ≤ T.system.h v := by
    intro v hv
    exact hc (T.system.X.symm v) ((mem_iff_of_image_eq T.system.X K hX (T.system.X.symm v)).mp
      (by simpa using hv))
  obtain ⟨k, hk⟩ := hsolid
  have hc0 : T.system.c.toContinuousLinearMap ≠ 0 := by
    intro hz
    have hh := congrArg (fun f : T.ModelSpace →L[ℝ] ℝ => f T.e) hz
    have he := T.system.c_e
    change T.system.c T.e = 0 at hh
    rw [T.system_e] at he
    linarith
  have hcdual : T.system.c.toContinuousLinearMap ∈ HGM.Perron.nonnegativeDual (K : Set T.ModelSpace) := by
    intro v hv
    simpa only [LinearMap.coe_toContinuousLinearMap'] using hc v hv
  have hck : 0 < T.system.c k := by
    have h := HGM.Perron.evaluation_pos_of_nonzero (K : Set T.ModelSpace) hk hcdual hc0
    simpa only [LinearMap.coe_toContinuousLinearMap'] using h
  have hμk : 0 < T.system.μ k := by
    rw [RankOneSystem.μ_apply]
    linarith [hh k (interior_subset hk)]
  have heint : T.e ∈ interior (K : Set T.ModelSpace) := by
    apply HGM.OddOrbitCone.smul_mem_interior K.toSubmodule hμk
    have hsum := HGM.OddOrbitCone.add_mem_interior K.toSubmodule hk
      (hJmem k (interior_subset hk))
    have heq : k + T.system.signedReflection k = T.system.μ k • T.e := by
      rw [T.system.signedReflection_formula, T.system_e]
      abel
    rwa [heq] at hsum
  exact ⟨heint, hX, hJ, hc, hh⟩

/-- `lem:convex`, including its orientation clause. Perron--Frobenius and
cyclicity derive all output signs from the original spectral hypotheses. -/
theorem convex_normalization (T : HGM.Triple) (ho : Odd T.d) (hT : T.UnitCircle)
    (K : ProperCone ℝ T.ModelSpace) (hsal : HGM.ConeSystems.Salient (K : Set T.ModelSpace))
    (hsolid : (interior (K : Set T.ModelSpace)).Nonempty)
    (hA : UpToSign T.system.A K) (hX : UpToSign T.system.X K) :
    ∃ K' : ProperCone ℝ T.ModelSpace, (K' = K ∨ K' = opposite K) ∧ T.NormalizedCone K' := by
  letI : Nontrivial T.ModelSpace := nontrivial_of_ne T.system.e 0 T.system.e_ne_zero
  have hAe := image_eq_of_upToSign T.modelBasis T.system.A
    (T.model_A_unit_spectrum hT) T.model_A_no_neg_one K hsal hsolid hA
  have hXe := image_eq_of_upToSign T.modelBasis T.system.X
    (T.model_X_unit_spectrum hT) T.model_X_no_neg_one K hsal hsolid hX
  obtain ⟨l, hl0, hlK, hlA⟩ := HGM.Perron.exists_nonnegative_invariant_linear_form
    T.system.A.toLinearMap (fun z hz => T.f_unitCircle hT z
      (by simpa [T.model_A_charpoly, Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hz))
    K hsal hsolid (fun v hv => (mem_iff_of_image_eq T.system.A K hAe v).mpr hv)
  have hscale := T.model_invariant_form_eq_scale l hlA
  have hle0 : l T.e ≠ 0 := by
    intro hz
    apply hl0
    rw [hscale, hz, zero_smul]
  rcases lt_or_gt_of_ne hle0 with hneg | hpos
  · refine ⟨opposite K, Or.inr rfl, ?_⟩
    apply T.normalize_of_c_nonneg ho (opposite K) (opposite_salient K hsal)
      (opposite_solid K hsolid) (opposite_image T.system.A K hAe) (opposite_image T.system.X K hXe)
    intro v hv
    have hh := hlK (-v) hv
    rw [hscale] at hh
    simp only [LinearMap.smul_apply, map_neg, smul_eq_mul] at hh
    nlinarith
  · refine ⟨K, Or.inl rfl, ?_⟩
    apply T.normalize_of_c_nonneg ho K hsal hsolid hAe hXe
    intro v hv
    have hh := hlK v hv
    rw [hscale] at hh
    change 0 ≤ l T.e * T.system.c v at hh
    nlinarith

/-- A normalized cone contains the signed group orbit, so it proves positivity. -/
theorem NormalizedCone.positiveOdd {T : HGM.Triple} {K : ProperCone ℝ T.ModelSpace}
    (hK : T.NormalizedCone K) : T.system.PositiveOdd := by
  have hG : T.system.signedGroup ≤ HGM.ModelLorentz.stabilizer (K : Set T.ModelSpace) := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact hK.X_image
    · have : g = T.system.signedReflection := Set.mem_singleton_iff.mp hg
      subst g
      exact hK.negU_image
  intro g hg
  exact hK.c_nonneg (g T.e) ((mem_iff_of_image_eq g K (hG hg) T.e).mpr
    (interior_subset hK.seed_interior))

/-- Full equivalence in `lem:convex`, on the actual sequence model. -/
theorem convex (T : HGM.Triple) (ha : T.Admissible) (ho : Odd T.d) (hT : T.UnitCircle) :
    T.Positive ↔ ∃ K : ProperCone ℝ T.ModelSpace,
      HGM.ConeSystems.Salient (K : Set T.ModelSpace) ∧
      (interior (K : Set T.ModelSpace)).Nonempty ∧
      UpToSign T.system.A K ∧ UpToSign T.system.X K := by
  constructor
  · intro hp
    have hpodd := (positive_odd_iff T ha ho).mp hp
    have hf := T.normalOdd ho hpodd
    let K : ProperCone ℝ T.ModelSpace :=
      { toSubmodule := T.system.oddOrbitCone, isClosed' := hf.closed }
    refine ⟨K, hf.salient, hf.interior_nonempty, Or.inl ?_, Or.inl hf.X_image⟩
    exact HGM.OddOrbitCone.groupCone_image_eq T.system.signedGroup T.e T.system.A T.system.A_mem_signedGroup
  · rintro ⟨K, hsal, hsolid, hA, hX⟩
    obtain ⟨K', _, hK'⟩ := T.convex_normalization ho hT K hsal hsolid hA hX
    exact (positive_odd_iff T ha ho).mpr hK'.positiveOdd

/-- The spatial coordinate space of a form of Lorentzian signature. -/
abbrev LorentzSpatial (T : HGM.Triple) := EuclideanSpace ℝ (Fin (T.d - 1))

/-- Signature `(1,d-1)` for `s=1`, and `(d-1,1)` for `s=-1`, expressed by
the defining real normal form of that signature. There is no chosen time
orientation and no cone-preservation hypothesis in this definition. -/
def HasLorentzSignature (T : HGM.Triple) (s : ℝ) : Prop :=
  ∃ F : T.ModelSpace ≃ₗ[ℝ] (ℝ × T.LorentzSpatial),
    ∀ v w, T.orthogonalForm v w = s * HGM.Lorentz.pairing (F v) (F w)

/-- The normalized signature of a Lorentzian triple in the manuscript (odd dimension `d ≥ 3`). -/
def Lorentzian (T : HGM.Triple) : Prop :=
  T.Admissible ∧ Odd T.d ∧ T.HasLorentzSignature 1 ∧ 3 ≤ T.d

/-- The intrinsic half light cone appearing literally in `prop:lorentz`. -/
def lightCone (T : HGM.Triple) : Set T.ModelSpace :=
  {v | 0 ≤ T.orthogonalForm v v ∧ 0 ≤ T.orthogonalForm v T.e}

/-- Lorentz coordinates with the time orientation derived from the seed. -/
structure LorentzCoordinates (T : HGM.Triple) where
  coords : T.ModelSpace ≃ₗ[ℝ] (ℝ × T.LorentzSpatial)
  form : ∀ v w, T.orthogonalForm v w = HGM.Lorentz.pairing (coords v) (coords w)
  seed_future : ‖(coords T.e).2‖ < (coords T.e).1

namespace LorentzCoordinates

/-- The closed convex half cone in these coordinates. -/
def cone {T : HGM.Triple} (F : T.LorentzCoordinates) : ProperCone ℝ T.ModelSpace where
  toSubmodule := HGM.Lorentz.transportedCone F.coords.toContinuousLinearEquiv
  isClosed' := HGM.Lorentz.transportedCone_closed _

theorem cone_eq_lightCone {T : HGM.Triple} (F : T.LorentzCoordinates) :
    (F.cone : Set T.ModelSpace) = T.lightCone := by
  ext v
  change F.coords v ∈ HGM.Lorentz.futureCone ↔ _
  rw [HGM.Lorentz.mem_futureCone_iff_pairing F.seed_future]
  simp only [lightCone, Set.mem_setOf_eq, HGM.Lorentz.quadratic, ← F.form]

theorem cone_salient {T : HGM.Triple} (F : T.LorentzCoordinates) :
    HGM.ConeSystems.Salient (F.cone : Set T.ModelSpace) := by
  intro v hv hnv
  exact HGM.Lorentz.transportedCone_salient F.coords.toContinuousLinearEquiv hv hnv

theorem cone_solid {T : HGM.Triple} (F : T.LorentzCoordinates) :
    (interior (F.cone : Set T.ModelSpace)).Nonempty :=
  HGM.Lorentz.transportedCone_interior_nonempty _

theorem seed_interior {T : HGM.Triple} (F : T.LorentzCoordinates) :
    T.e ∈ interior (F.cone : Set T.ModelSpace) :=
  (HGM.Lorentz.mem_interior_transportedCone_iff F.coords.toContinuousLinearEquiv).mpr F.seed_future

theorem pairing_nonneg {T : HGM.Triple} (F : T.LorentzCoordinates) {v w : T.ModelSpace}
    (hv : v ∈ F.cone) (hw : w ∈ F.cone) : 0 ≤ T.orthogonalForm v w := by
  rw [F.form]
  exact HGM.Lorentz.pairing_nonneg hv hw

end LorentzCoordinates

theorem orthogonalForm_X (T : HGM.Triple) (v w : T.ModelSpace) :
    T.orthogonalForm (T.system.X v) (T.system.X w) = T.orthogonalForm v w := by
  have h := T.system.orthogonalForm_B T.modelLaurentCyclic v w
  simpa only [orthogonalForm, RankOneSystem.B_apply, map_neg,
    LinearMap.neg_apply, neg_neg] using h

theorem orthogonalForm_E (T : HGM.Triple) (ho : Odd T.d) (v w : T.ModelSpace) :
    T.orthogonalForm (T.system.E v) (T.system.E w) = T.orthogonalForm v w := by
  change -T.omegaForm (T.system.E v) (T.system.E w) = -T.omegaForm v w
  rw [T.omegaForm_E ho]

/-- The signature sign is forced by the normalized seed square once a nappe
contains that seed in its interior. -/
theorem signature_sign_of_timelike_seed (T : HGM.Triple) (ho : Odd T.d)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (F : T.ModelSpace ≃ₗ[ℝ] (ℝ × T.LorentzSpatial))
    (hF : ∀ v w, T.orthogonalForm v w = s * HGM.Lorentz.pairing (F v) (F w))
    (he : ‖(F T.e).2‖ < (F T.e).1 ∨ ‖(F T.e).2‖ < -(F T.e).1) : s = 1 := by
  have hq : 0 < HGM.Lorentz.quadratic (F T.e) := by
    rw [HGM.Lorentz.quadratic_eq]
    rcases he with he | he <;> nlinarith [norm_nonneg (F T.e).2]
  have hee := T.orthogonalForm_e_e ho
  rw [hF] at hee
  rcases hs with rfl | rfl
  · rfl
  · change -1 * HGM.Lorentz.quadratic (F T.e) = 2 at hee
    linarith

/-- The normalization and time orientation in `prop:lorentz`, derived from
its two allowed signature orientations and the original spectral condition. -/
theorem lorentz_normalized_data (T : HGM.Triple) (ho : Odd T.d) (hT : T.UnitCircle)
    (hsig : T.HasLorentzSignature 1 ∨ T.HasLorentzSignature (-1)) :
    ∃ F : T.LorentzCoordinates, T.NormalizedCone F.cone := by
  obtain ⟨s, hs, F, hF⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∃ F : T.ModelSpace ≃ₗ[ℝ] (ℝ × T.LorentzSpatial),
        ∀ v w, T.orthogonalForm v w = s * HGM.Lorentz.pairing (F v) (F w) := by
    rcases hsig with ⟨F, hF⟩ | ⟨F, hF⟩
    · exact ⟨1, Or.inl rfl, F, hF⟩
    · exact ⟨-1, Or.inr rfl, F, hF⟩
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let Fc := F.toContinuousLinearEquiv
  let K : ProperCone ℝ T.ModelSpace :=
    { toSubmodule := HGM.Lorentz.transportedCone Fc,
      isClosed' := HGM.Lorentz.transportedCone_closed Fc }
  have hA : UpToSign T.system.A K := by
    apply transported_upToSign Fc T.system.A
    intro v w
    apply mul_left_cancel₀ hs0
    simp only [Fc, LinearEquiv.coe_toContinuousLinearEquiv']
    rw [← hF, ← hF]
    exact T.system.orthogonalForm_A T.modelLaurentCyclic v w
  have hX : UpToSign T.system.X K := by
    apply transported_upToSign Fc T.system.X
    intro v w
    apply mul_left_cancel₀ hs0
    simp only [Fc, LinearEquiv.coe_toContinuousLinearEquiv']
    rw [← hF, ← hF]
    exact T.orthogonalForm_X v w
  obtain ⟨K', horient, hK'⟩ := T.convex_normalization ho hT K
    (fun v hv hnv => HGM.Lorentz.transportedCone_salient Fc hv hnv)
    (HGM.Lorentz.transportedCone_interior_nonempty Fc) hA hX
  rcases horient with rfl | rfl
  · have he : ‖(F T.e).2‖ < (F T.e).1 :=
      (HGM.Lorentz.mem_interior_transportedCone_iff Fc).mp hK'.seed_interior
    have hs1 := T.signature_sign_of_timelike_seed ho s hs F hF (Or.inl he)
    let C : T.LorentzCoordinates := ⟨F, by simpa [hs1] using hF, he⟩
    exact ⟨C, hK'⟩
  · have hei : -T.e ∈ interior (K : Set T.ModelSpace) :=
      (mem_interior_opposite_iff K T.e).mp hK'.seed_interior
    have he : ‖(F T.e).2‖ < -(F T.e).1 := by
      have hh := (HGM.Lorentz.mem_interior_transportedCone_iff Fc).mp hei
      simpa only [map_neg, Prod.fst_neg, Prod.snd_neg, norm_neg] using hh
    have hs1 := T.signature_sign_of_timelike_seed ho s hs F hF (Or.inr he)
    let G := F.trans (LinearEquiv.neg ℝ)
    have hG : ∀ v w, T.orthogonalForm v w = HGM.Lorentz.pairing (G v) (G w) := by
      intro v w
      rw [hF, hs1, one_mul]
      change HGM.Lorentz.pairing (F v) (F w) = HGM.Lorentz.pairing (-(F v)) (-(F w))
      simp
    have heG : ‖(G T.e).2‖ < (G T.e).1 := by
      change ‖(-(F T.e)).2‖ < (-(F T.e)).1
      simpa only [Prod.fst_neg, Prod.snd_neg, norm_neg] using he
    let C : T.LorentzCoordinates := ⟨G, hG, heG⟩
    have hCK : C.cone = opposite K := by
      ext v
      change (-(F v)) ∈ HGM.Lorentz.futureCone ↔ F (-v) ∈ HGM.Lorentz.futureCone
      rw [map_neg]
    exact ⟨C, by rw [hCK]; exact hK'⟩

/-- The negative reverser fixes the intrinsic half light cone exactly. -/
theorem lightCone_negE_image (T : HGM.Triple) (ho : Odd T.d) :
    T.system.negativeReverser '' T.lightCone = T.lightCone := by
  have he : T.system.negativeReverser T.e = T.e := by
    simpa only [T.system_e] using T.system.negativeReverser_e (T.system_sign_odd ho)
  have hQ (v w : T.ModelSpace) :
      T.orthogonalForm (T.system.negativeReverser v) (T.system.negativeReverser w) =
        T.orthogonalForm v w := by
    simp only [RankOneSystem.negativeReverser_apply, map_neg, LinearMap.neg_apply, neg_neg]
    exact T.orthogonalForm_E ho v w
  have hm : ∀ v ∈ T.lightCone, T.system.negativeReverser v ∈ T.lightCone := by
    intro v hv
    refine ⟨?_, ?_⟩
    · rw [hQ]
      exact hv.1
    · have hh := hQ v T.e
      rw [he] at hh
      rw [hh]
      exact hv.2
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩; exact hm v hv
  · intro v hv
    exact ⟨T.system.negativeReverser v, hm v hv, T.system.negativeReverser_involutive v⟩

/-- All geometric and positivity conclusions of `prop:lorentz`, with the
canonical light cone defined by the manuscript's two quadratic inequalities. -/
theorem lorentz (T : HGM.Triple) (ha : T.Admissible) (ho : Odd T.d)
    (hd : 3 ≤ T.d) (hT : T.UnitCircle)
    (hsig : T.HasLorentzSignature 1 ∨ T.HasLorentzSignature (-1)) :
    T.Lorentzian ∧ T.Positive ∧
    (∃ K : ProperCone ℝ T.ModelSpace, (K : Set T.ModelSpace) = T.lightCone ∧
      HGM.ConeSystems.Salient (K : Set T.ModelSpace) ∧
      T.e ∈ interior (K : Set T.ModelSpace)) ∧
    T.system.X '' T.lightCone = T.lightCone ∧
    T.system.signedReflection '' T.lightCone = T.lightCone ∧
    T.system.negativeReverser '' T.lightCone = T.lightCone ∧
    (∀ v ∈ T.lightCone, 0 ≤ T.system.c v ∧ 0 ≤ T.system.h v) ∧
    (∀ v ∈ T.lightCone, ∀ w ∈ T.lightCone, 0 ≤ T.orthogonalForm v w) ∧
    (∃ P : T.OddPairedSystem, (P.C : Set T.ModelSpace) = T.lightCone ∧
      (P.Y : Set T.ModelSpace) = T.lightCone) := by
  obtain ⟨F, hF⟩ := T.lorentz_normalized_data ho hT hsig
  have hcone := F.cone_eq_lightCone
  have hpos : T.Positive := (positive_odd_iff T ha ho).mpr hF.positiveOdd
  refine ⟨⟨ha, ho, ⟨F.coords, by simpa using F.form⟩, hd⟩, hpos,
    ⟨F.cone, hcone, F.cone_salient, hF.seed_interior⟩,
    ?_, ?_, T.lightCone_negE_image ho, ?_, ?_, ?_⟩
  · simpa only [← hcone] using hF.X_image
  · simpa only [← hcone] using hF.negU_image
  · intro v hv
    rw [← hcone] at hv
    exact ⟨hF.c_nonneg v hv, hF.h_nonneg v hv⟩
  · intro v hv w hw
    rw [← hcone] at hv hw
    exact F.pairing_nonneg hv hw
  · let I : HGM.ConeSystems.OddInvariant T.system.X.toLinearMap T.system.U.toLinearMap
        T.system.E.toLinearMap T.system.e T.system.c T.system.h :=
      { Z := F.cone.toSubmodule
        seed := by rw [T.system_e]; exact interior_subset hF.seed_interior
        c_Z := hF.c_nonneg
        h_Z := hF.h_nonneg
        X_Z := fun v hv => (mem_iff_of_image_eq T.system.X F.cone hF.X_image v).mpr hv
        negU_Z := fun v hv => (mem_iff_of_image_eq T.system.signedReflection F.cone hF.negU_image v).mpr hv
        negE_Z := by
          intro v hv
          change v ∈ (F.cone : Set T.ModelSpace) at hv
          change -T.system.E v ∈ (F.cone : Set T.ModelSpace)
          rw [hcone] at hv ⊢
          rw [← T.lightCone_negE_image ho]
          exact mem_image_of_mem T.system.negativeReverser hv }
    exact ⟨I.paired T.system.E_involutive, hcone, hcone⟩

end HGM.Triple
