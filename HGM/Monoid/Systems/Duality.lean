import HGM.Monoid.Systems.Core
import HGM.Core.Reversible.Duality
import HGM.Core.Reversible.TransferMinimality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The dual of an arbitrary reduced reversible linear system

The invariant observation is obtained from the eigenspace hypothesis and
cyclicity, without choosing a polynomial presentation of the system.
-/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem reduced_shift_cyclic [FiniteDimensional ℝ V] (S : System V)
    (hred : Reduced S) :
    Submodule.span ℝ (Set.range fun n : ℕ => (S.X.toLinearMap ^ n) S.e) = ⊤ := by
  change HGM.Companion.cyclicSpan S.X.toLinearMap S.e = ⊤
  rw [← HGM.TransferMinimality.reachable_eq_forward]
  exact hred.reachable

/-- An invariant covector which vanishes on a cyclic vector vanishes everywhere. -/
theorem invariant_eq_zero_of_cyclic (X : Module.End ℝ V) (e : V)
    (hcyc : Submodule.span ℝ (Set.range fun n : ℕ => (X ^ n) e) = ⊤)
    (l : Module.Dual ℝ V) (hl : l.comp X = l) (he : l e = 0) : l = 0 := by
  have hle : Submodule.span ℝ (Set.range fun n : ℕ => (X ^ n) e) ≤ l.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact (HGM.Duality.invariant_on_powers X l hl e n).trans he
  rw [hcyc] at hle
  ext v
  exact hle (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ V))

/-- The eigenvalue hypothesis gives a nonzero invariant covector. -/
theorem exists_invariant_covector [FiniteDimensional ℝ V]
    (X : Module.End ℝ V) (h1 : X.HasEigenvalue 1) :
    ∃ l : Module.Dual ℝ V, l ≠ 0 ∧ l.comp X = l := by
  let f : Module.End ℝ V := X - LinearMap.id
  have hn : ¬ Function.Injective f := by
    obtain ⟨v, hv⟩ := h1.exists_hasEigenvector
    intro hi
    apply hv.2
    apply hi
    have h := hv.apply_eq_smul
    simp [f, h]
  have hr : LinearMap.range f ≠ ⊤ := by
    intro hr
    exact hn (LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp hr))
  obtain ⟨l, hl, hzero⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hr) inferInstance
  refine ⟨l, hl, ?_⟩
  ext v
  have hz : l (f v) = 0 := by
    apply (Submodule.mem_bot ℝ).mp
    rw [← hzero]
    exact Submodule.mem_map.mpr ⟨f v, LinearMap.mem_range_self f v, rfl⟩
  simpa only [f, LinearMap.sub_apply, LinearMap.id_apply, map_sub, sub_eq_zero] using hz

/-- The normalized fixed covector exists and is unique for a cyclic shift. -/
theorem exists_unique_normalized_invariant [FiniteDimensional ℝ V]
    (X : Module.End ℝ V) (e : V)
    (hcyc : Submodule.span ℝ (Set.range fun n : ℕ => (X ^ n) e) = ⊤)
    (h1 : X.HasEigenvalue 1) :
    ∃! l : Module.Dual ℝ V, l.comp X = l ∧ l e = 1 := by
  obtain ⟨l, hl, hinv⟩ := exists_invariant_covector X h1
  have he : l e ≠ 0 := fun he => hl (invariant_eq_zero_of_cyclic X e hcyc l hinv he)
  let cstar : Module.Dual ℝ V := (l e)⁻¹ • l
  have hce : cstar e = 1 := by simp [cstar, he]
  have hci : cstar.comp X = cstar := by
    ext v
    exact congrArg (fun a : ℝ => (l e)⁻¹ * a) (LinearMap.congr_fun hinv v)
  refine ⟨cstar, ⟨hci, hce⟩, ?_⟩
  rintro m ⟨hmi, hme⟩
  simpa [hme] using HGM.Duality.invariant_observation_unique X e hcyc cstar m hce hci hmi

/-- `prop:levelt-dual`: existence and uniqueness of the normalized invariant
observation, including its reversal identity. -/
theorem exists_unique_dualObservation [FiniteDimensional ℝ V]
    (S : System V) (hred : Reduced S) (h1 : Module.End.HasEigenvalue S.X.toLinearMap 1) :
    ∃! l : Module.Dual ℝ V,
      (∀ v, l (S.X v) = l v) ∧ l S.e = 1 ∧
      (∀ v, l (S.E v) = S.ν * l v) := by
  obtain ⟨l, ⟨hli, hle⟩, huniq⟩ :=
    exists_unique_normalized_invariant S.X.toLinearMap S.e (reduced_shift_cyclic S hred) h1
  have hEi : (l.comp S.E.toLinearMap).comp S.X.toLinearMap = l.comp S.E.toLinearMap := by
    ext v
    change l (S.E (S.X v)) = l (S.E v)
    rw [S.E_X]
    have hi := LinearMap.congr_fun hli (S.X.symm (S.E v))
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, S.X.apply_symm_apply] using hi.symm
  have hEeq := HGM.Duality.invariant_observation_unique S.X.toLinearMap S.e
    (reduced_shift_cyclic S hred) l (l.comp S.E.toLinearMap) hle hli hEi
  have hE : ∀ v, l (S.E v) = S.ν * l v := by
    intro v
    have h := LinearMap.congr_fun hEeq v
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
      S.E_e, map_smul, smul_eq_mul, hle, mul_one] using h
  refine ⟨l, ⟨fun v => LinearMap.congr_fun hli v, hle, hE⟩, ?_⟩
  rintro m ⟨hmi, hme, _⟩
  apply huniq m
  exact ⟨LinearMap.ext hmi, hme⟩

variable [FiniteDimensional ℝ V] (S : System V) (hred : Reduced S)
  (h1 : Module.End.HasEigenvalue S.X.toLinearMap 1)

/-- The uniquely normalized invariant observation of a reduced system. -/
def dualObservation : Module.Dual ℝ V :=
  (exists_unique_dualObservation S hred h1).choose

theorem dualObservation_spec :
    (∀ v, dualObservation S hred h1 (S.X v) = dualObservation S hred h1 v) ∧
    dualObservation S hred h1 S.e = 1 ∧
    (∀ v, dualObservation S hred h1 (S.E v) = S.ν * dualObservation S hred h1 v) :=
  (exists_unique_dualObservation S hred h1).choose_spec.1

@[simp] theorem dualObservation_X (v : V) :
    dualObservation S hred h1 (S.X v) = dualObservation S hred h1 v :=
  (dualObservation_spec S hred h1).1 v

@[simp] theorem dualObservation_e : dualObservation S hred h1 S.e = 1 :=
  (dualObservation_spec S hred h1).2.1

@[simp] theorem dualObservation_E (v : V) :
    dualObservation S hred h1 (S.E v) = S.ν * dualObservation S hred h1 v :=
  (dualObservation_spec S hred h1).2.2 v

/-- The starred primitive data on the original vector space. -/
def dual : System V :=
  HGM.Duality.dualSystem S (dualObservation S hred h1)
    (dualObservation_X S hred h1) (dualObservation_e S hred h1)
    (dualObservation_E S hred h1)

@[simp] theorem dual_X : (dual S hred h1).X = S.A := rfl
@[simp] theorem dual_e : (dual S hred h1).e = S.e := rfl
@[simp] theorem dual_type : (dual S hred h1).ν = S.ν := rfl
@[simp] theorem dual_c : (dual S hred h1).c = dualObservation S hred h1 := rfl

@[simp] theorem dual_E (v : V) :
    (dual S hred h1).E v = S.ν • S.U (S.E v) := rfl

@[simp] theorem dual_phi (v : V) :
    (dual S hred h1).φ v = -S.ν * S.φ v :=
  HGM.Duality.dualSystem_φ S _ _ _ _ v

@[simp] theorem dual_U (v : V) : (dual S hred h1).U v = S.U.symm v :=
  HGM.Duality.dualSystem_U S _ _ _ _ v

@[simp] theorem dual_A (v : V) : (dual S hred h1).A v = S.X v :=
  HGM.Duality.dualSystem_A S _ _ _ _ v

@[simp] theorem dual_B (v : V) : (dual S hred h1).B v = -S.A v := rfl

@[simp] theorem dual_h (v : V) :
    (dual S hred h1).h v = -dualObservation S hred h1 v + S.ν * S.φ v :=
  HGM.Duality.dualSystem_h S _ _ _ _ v

end HGM.Reversible
