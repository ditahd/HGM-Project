import HGM.Monoid.Systems.Duality
import HGM.Monoid.Systems.SequencesCyclicity

/-! # Signed groups, reduction, and the spectral exclusions under duality -/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (S : System V) (hred : Reduced S)
  (h1 : Module.End.HasEigenvalue S.X.toLinearMap 1)

/-- Both types have the same signed group after dualizing. -/
theorem dual_signedGroup :
    HGM.Duality.signedGroup (dual S hred h1) = HGM.Duality.signedGroup S := by
  have hU : HGM.Duality.signedU (dual S hred h1) =
      (HGM.Duality.signedU S)⁻¹ := by
    apply LinearEquiv.ext
    intro v
    change -(dual S hred h1).U v = S.U.symm (-v)
    rw [dual_U, map_neg]
  have hA : HGM.Duality.signedU S * S.X = S.A := by
    apply LinearEquiv.ext
    intro v
    rfl
  have hinv (a b : V ≃ₗ[ℝ] V) :
      Subgroup.closure ({a, b⁻¹} : Set (V ≃ₗ[ℝ] V)) = Subgroup.closure ({a, b} : Set (V ≃ₗ[ℝ] V)) := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact Subgroup.subset_closure (by simp)
      · have hg' : g = b⁻¹ := Set.mem_singleton_iff.mp hg
        rw [hg']
        exact (Subgroup.closure ({a, b} : Set (V ≃ₗ[ℝ] V))).inv_mem
          (Subgroup.subset_closure (by simp))
    · apply (Subgroup.closure_le _).mpr
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact Subgroup.subset_closure (by simp)
      · have hg' : g = b := Set.mem_singleton_iff.mp hg
        rw [hg']
        simpa using (Subgroup.closure ({a, b⁻¹} : Set (V ≃ₗ[ℝ] V))).inv_mem
          (Subgroup.subset_closure (by simp) : b⁻¹ ∈ Subgroup.closure ({a, b⁻¹} : Set (V ≃ₗ[ℝ] V)))
  unfold HGM.Duality.signedGroup
  rw [dual_X, hU, hinv, ← hA, ← HGM.Duality.closure_pair_mul]

/-- The original shift preserves the dual invisible space. -/
theorem dual_invisible_shift {v : V} (hv : v ∈ (dual S hred h1).invisible) :
    S.X v ∈ (dual S hred h1).invisible := by
  let D := dual S hred h1
  have h := D.invisible.neg_mem (D.U_mem_invisible (D.X_mem_invisible hv))
  change D.A v ∈ D.invisible at h
  simpa only [D, dual_A] using h

/-- On the dual invisible space the two original generators agree up to sign. -/
theorem dual_invisible_generator {v : V} (hv : v ∈ (dual S hred h1).invisible) :
    S.A v = -S.X v := by
  have h := (dual S hred h1).U_eq_self_of_invisible
    (dual_invisible_shift S hred h1 hv)
  rw [dual_U] at h
  have hU : S.U (S.X v) = S.X v := by
    simpa only [S.U.apply_symm_apply] using (congrArg S.U h).symm
  rw [S.A_apply, hU]

/-- The `-1` exclusion alone ensures that the dual observation remains
observable. The restriction of `I+X` to its invisible subspace is surjective. -/
theorem dual_observable_of_shift_add_injective
    (hinj : Function.Injective (fun v : V => v + S.X v)) :
    (dual S hred h1).invisible = ⊥ := by
  let D := dual S hred h1
  let P := D.invisible
  have hXP : ∀ v ∈ P, S.X v ∈ P := by
    intro v hv
    exact dual_invisible_shift S hred h1 hv
  have hneg : ∀ v ∈ P, S.c (S.X v) = -S.c v := by
    intro v hv
    have h := S.c_A v
    rw [dual_invisible_generator S hred h1 hv, map_neg] at h
    linarith
  let f : P →ₗ[ℝ] P :=
    ((LinearMap.id : V →ₗ[ℝ] V) + S.X.toLinearMap).restrict
      (fun v hv => P.add_mem hv (hXP v hv))
  have hf : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    exact hinj (congrArg Subtype.val h)
  have hcP : ∀ v ∈ P, S.c v = 0 := by
    intro v hv
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hf ⟨v, hv⟩
    have hw' : (w : V) + S.X w = v := congrArg Subtype.val hw
    rw [← hw', map_add, hneg w w.property]
    exact add_neg_cancel _
  apply P.eq_bot_iff.mpr
  intro v hv
  have hvS : v ∈ S.invisible := by
    apply (S.mem_invisible_iff_forward v).mpr
    intro n
    apply hcP
    induction n with
    | zero => exact hv
    | succ n ih =>
        rw [pow_succ', LinearEquiv.mul_apply]
        exact hXP _ ih
  rw [hred.observable] at hvS
  exact hvS

/-- The dual is reduced whenever `-1` is absent from the original shift. -/
theorem dual_reduced_of_shift_add_injective
    (hinj : Function.Injective (fun v : V => v + S.X v)) :
    Reduced (dual S hred h1) := by
  constructor
  · change HGM.Observation.reachable S.A S.e = ⊤
    rw [HGM.TransferMinimality.reachable_eq_forward]
    exact hred.cyclic_A
  · exact dual_observable_of_shift_add_injective S hred h1 hinj

/-- Duality exchanges the two exclusions in the Standing Hypothesis. -/
theorem dual_standing (hstanding : Standing S) : Standing (dual S hred h1) := by
  refine ⟨dual_reduced_of_shift_add_injective S hred h1
    hstanding.shift_add_bijective.injective, ?_, ?_⟩
  · simpa only [dual_X] using hstanding.generator_add_bijective
  · simpa only [dual_A] using hstanding.shift_add_bijective

/-- A normalized invariant covector forces eigenvalue one in finite dimension. -/
theorem hasEigenvalue_one_of_normalized_invariant (X : Module.End ℝ V) (e : V)
    (l : Module.Dual ℝ V) (hinv : l.comp X = l) (he : l e = 1) :
    X.HasEigenvalue 1 := by
  apply Module.End.hasEigenvalue_iff.mpr
  intro hzero
  have hk : LinearMap.ker (X - LinearMap.id) = ⊥ := by
    simpa only [Module.End.eigenspace_def, one_smul] using hzero
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp
    (LinearMap.ker_eq_bot.mp hk) e
  have hlinv : l (X v) = l v := LinearMap.congr_fun hinv v
  have hz : l ((X - LinearMap.id : Module.End ℝ V) v) = 0 := by
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hlinv, sub_self]
  rw [hv, he] at hz
  exact one_ne_zero hz

theorem dual_hasEigenvalue_one : Module.End.HasEigenvalue (dual S hred h1).X.toLinearMap 1 := by
  rw [dual_X]
  exact hasEigenvalue_one_of_normalized_invariant S.A.toLinearMap S.e S.c
    (LinearMap.ext S.c_A) S.c_e

/-- The observation of the second dual is the original observation. -/
theorem dual_dualObservation (hdual : Reduced (dual S hred h1)) :
    dualObservation (dual S hred h1) hdual (dual_hasEigenvalue_one S hred h1) = S.c := by
  have h := HGM.Duality.invariant_observation_unique
    (dual S hred h1).X.toLinearMap (dual S hred h1).e
    (reduced_shift_cyclic _ hdual)
    (dualObservation (dual S hred h1) hdual (dual_hasEigenvalue_one S hred h1)) S.c
    (dualObservation_e _ _ _)
    (LinearMap.ext (dualObservation_X _ _ _)) (LinearMap.ext S.c_A)
  simpa only [dual_e, S.c_e, one_smul] using h.symm

/-- Dualizing twice recovers all primitive data on the same vector space. -/
def dualInvolutionIso (hdual : Reduced (dual S hred h1)) :
    Iso (dual (dual S hred h1) hdual (dual_hasEigenvalue_one S hred h1)) S where
  toLinearEquiv := LinearEquiv.refl ℝ V
  map_X := by
    intro v
    change (dual (dual S hred h1) hdual (dual_hasEigenvalue_one S hred h1)).X v = S.X v
    rw [dual_X, dual_A]
  map_E := by
    intro v
    change (dual (dual S hred h1) hdual (dual_hasEigenvalue_one S hred h1)).E v = S.E v
    rw [dual_E, dual_type, dual_U, dual_E]
    simp only [map_smul, S.U.symm_apply_apply, smul_smul, S.ν_sq, one_smul]
  map_e := rfl
  map_c := by
    intro v
    change S.c v = dualObservation (dual S hred h1) hdual (dual_hasEigenvalue_one S hred h1) v
    rw [dual_dualObservation]

end HGM.Reversible
