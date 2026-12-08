import HGM.Core.LinearAlgebra.CyclicModule
import HGM.Monoid.Products.FirstLift

/-! # Polynomial quotient and the dimension tower of the canonical model

The assertions immediately following Proposition `prop:pair` in Part I:
the cyclic polynomial quotient, the inclusion of consecutive dimensions as
actual bilateral sequences, and the relation between their distinguished
sequences. The checked first-lift realization supplies the coordinates.
-/

noncomputable section
open Polynomial

namespace HGM.Triple

/-- The manuscript's map `[p] ↦ p(B)e`, with bijectivity proved from the
actual cyclicity and characteristic polynomial of the canonical model. -/
def modelPolynomialEquiv (T : Triple) : AdjoinRoot T.g ≃ₗ[ℝ] T.ModelSpace :=
  CyclicModule.equiv T.system.B.toLinearMap T.e T.g T.model_B_aeval_g T.g_monic
    (by rw [T.g_natDegree, T.model_finrank]) (T.model_cyclic_A_B).2

@[simp] theorem modelPolynomialEquiv_mk (T : Triple) (p : ℝ[X]) :
    T.modelPolynomialEquiv (AdjoinRoot.mk T.g p) = aeval T.system.B.toLinearMap p T.e := by
  exact CyclicModule.equiv_mk _ _ _ _ _ _ _ _

@[simp] theorem modelPolynomialEquiv_one (T : Triple) : T.modelPolynomialEquiv 1 = T.e := by
  exact CyclicModule.equiv_one _ _ _ _ _ _ _

/-- Multiplication by `x` in `ℝ[x]/(g)` is the actual operator `B`. -/
theorem modelPolynomialEquiv_root_mul (T : Triple) (v : AdjoinRoot T.g) :
    T.modelPolynomialEquiv (AdjoinRoot.root T.g * v) =
      T.system.B (T.modelPolynomialEquiv v) := by
  exact CyclicModule.equiv_root_mul _ _ _ _ _ _ _ _

/-- The lower-dimensional states inside the next canonical model. The
pointwise identity below shows that this is literally inclusion of the same
bilateral sequences. -/
def modelLiftInclusion (T : Triple) : T.ModelSpace →ₗ[ℝ] T.lift.ModelSpace :=
  T.firstLiftEquiv.toLinearMap.comp (LinearMap.inr ℝ ℝ T.ModelSpace)

@[simp] theorem modelLiftInclusion_coordinates (T : Triple) (a : T.ModelSpace) :
    T.modelLiftInclusion a = T.firstLiftEquiv (0, a) := rfl

theorem modelLiftInclusion_injective (T : Triple) : Function.Injective T.modelLiftInclusion := by
  intro a b hab
  have hh := T.firstLiftEquiv.injective hab
  exact congrArg Prod.snd hh

/-- The inclusion intertwines the two actual shifts. -/
theorem modelLiftInclusion_X (T : Triple) (a : T.ModelSpace) :
    T.modelLiftInclusion (T.system.X a) = T.lift.system.X (T.modelLiftInclusion a) := by
  simpa only [zero_smul, add_zero, modelLiftInclusion_coordinates] using T.firstLiftEquiv_X 0 a

/-- It also intertwines the inverse shifts. -/
theorem modelLiftInclusion_X_symm (T : Triple) (a : T.ModelSpace) :
    T.modelLiftInclusion (T.system.X.symm a) = T.lift.system.X.symm (T.modelLiftInclusion a) := by
  apply T.lift.system.X.injective
  rw [← T.modelLiftInclusion_X, T.system.X.apply_symm_apply,
    T.lift.system.X.apply_symm_apply]

/-- Every integer translate is preserved by the tower inclusion. -/
theorem modelLiftInclusion_zpow (T : Triple) (n : ℤ) (a : T.ModelSpace) :
    T.modelLiftInclusion ((T.system.X ^ n) a) =
      (T.lift.system.X ^ n) (T.modelLiftInclusion a) := by
  induction n using Int.induction_on generalizing a with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
      ih, T.modelLiftInclusion_X]
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih]
    simpa only [LinearEquiv.coe_inv] using congrArg
      (fun w => (T.lift.system.X ^ (-(n : ℤ))) w) (T.modelLiftInclusion_X_symm a)

/-- The inclusion preserves each term of the bilateral sequence, including
negative indices. No new coordinates are added to a state. -/
@[simp] theorem modelLiftInclusion_apply (T : Triple) (a : T.ModelSpace) (n : ℤ) :
    T.modelLiftInclusion a n = a n := by
  have hc := T.firstLiftEquiv_c 0 ((T.system.X ^ n) a)
  change T.lift.system.c (T.modelLiftInclusion ((T.system.X ^ n) a)) =
    0 + T.system.c ((T.system.X ^ n) a) at hc
  rw [T.modelLiftInclusion_zpow, zero_add] at hc
  have hl := congrFun (T.lift.system_observation (T.modelLiftInclusion a)) n
  have hr := congrFun (T.system_observation a) n
  change T.lift.system.c ((T.lift.system.X ^ n) (T.modelLiftInclusion a)) =
    T.modelLiftInclusion a n at hl
  change T.system.c ((T.system.X ^ n) a) = a n at hr
  exact hl.symm.trans (hc.trans hr)

/-- The lower model as a genuine subspace of the lifted model. -/
def modelLiftHyperplane (T : Triple) : Submodule ℝ T.lift.ModelSpace :=
  T.modelLiftInclusion.range

/-- Its vectors are exactly the old bilateral recurrence sequences. -/
theorem mem_modelLiftHyperplane (T : Triple) (a : T.lift.ModelSpace) :
    a ∈ T.modelLiftHyperplane ↔ ∃ b : T.ModelSpace, ∀ n : ℤ, a n = b n := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, T.modelLiftInclusion_apply b⟩
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    ext n
    rw [T.modelLiftInclusion_apply, hb n]


/-- Equivalently, the hyperplane is cut out by the old recurrence on the
same underlying bilateral function. -/
theorem mem_modelLiftHyperplane_iff_recurrence (T : Triple) (a : T.lift.ModelSpace) :
    a ∈ T.modelLiftHyperplane ↔ (a : ℤ → ℝ) ∈ Sequence.space T.d T.delta.coeff := by
  rw [T.mem_modelLiftHyperplane]
  constructor
  · rintro ⟨b, hb⟩
    have hf : (a : ℤ → ℝ) = (b : ℤ → ℝ) := funext hb
    rw [hf]
    exact b.property
  · intro ha
    exact ⟨⟨(a : ℤ → ℝ), ha⟩, fun _ => rfl⟩

/-- The actual lower model is shift invariant in the next dimension. -/
theorem modelLiftHyperplane_X (T : Triple) (a : T.lift.ModelSpace)
    (ha : a ∈ T.modelLiftHyperplane) : T.lift.system.X a ∈ T.modelLiftHyperplane := by
  obtain ⟨b, rfl⟩ := ha
  exact ⟨T.system.X b, T.modelLiftInclusion_X b⟩

/-- Inverse shift invariance is retained as well. -/
theorem modelLiftHyperplane_X_symm (T : Triple) (a : T.lift.ModelSpace)
    (ha : a ∈ T.modelLiftHyperplane) : T.lift.system.X.symm a ∈ T.modelLiftHyperplane := by
  obtain ⟨b, rfl⟩ := ha
  exact ⟨T.system.X.symm b, T.modelLiftInclusion_X_symm b⟩

@[simp] theorem modelLiftHyperplane_finrank (T : Triple) :
    Module.finrank ℝ T.modelLiftHyperplane = T.d := by
  rw [modelLiftHyperplane, LinearMap.finrank_range_of_inj T.modelLiftInclusion_injective,
    T.model_finrank]

/-- The inclusion has codimension exactly one: it is the hyperplane asserted
in the dimension-tower paragraph after `prop:pair`. -/
theorem modelLiftHyperplane_codimension (T : Triple) :
    Module.finrank ℝ (T.lift.ModelSpace ⧸ T.modelLiftHyperplane) = 1 := by
  have hh := T.modelLiftHyperplane.finrank_quotient_add_finrank
  rw [T.modelLiftHyperplane_finrank, T.lift.model_finrank] at hh
  change Module.finrank ℝ (T.lift.ModelSpace ⧸ T.modelLiftHyperplane) + T.d = T.d + 1 at hh
  omega

/-- The positive-shift form of the relation between consecutive distinguished
sequences follows from the first-lift shift at `(1,0)`. -/
theorem lift_e_shift_relation (T : Triple) :
    T.lift.system.X T.lift.e - T.lift.e = T.modelLiftInclusion (T.system.X T.e + T.e) := by
  have hx := T.firstLiftEquiv_X 1 0
  simp only [map_zero, one_smul, zero_add, T.firstLiftEquiv_e] at hx
  calc
    _ = T.firstLiftEquiv (1, T.system.X T.e + T.e) - T.firstLiftEquiv (1, 0) := by
      rw [hx, T.firstLiftEquiv_e]
    _ = T.firstLiftEquiv ((1, T.system.X T.e + T.e) - (1, 0)) := (map_sub _ _ _).symm
    _ = _ := by simp

/-- The exact manuscript identity
`(I-X⁻¹)e^(d+1)=(I+X⁻¹)e^d`, with the old state interpreted through the
actual inclusion into the lifted recurrence space. -/
theorem lift_e_inverse_shift_relation (T : Triple) :
    T.lift.e - T.lift.system.X.symm T.lift.e =
      T.modelLiftInclusion (T.e + T.system.X.symm T.e) := by
  apply T.lift.system.X.injective
  rw [map_sub, T.lift.system.X.apply_symm_apply, ← T.modelLiftInclusion_X,
    map_add, T.system.X.apply_symm_apply]
  exact T.lift_e_shift_relation

end HGM.Triple
