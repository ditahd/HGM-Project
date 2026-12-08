import HGM.Monoid.Systems.Core
import HGM.Core.Reversible.TransferMinimality
import HGM.Core.Reversible.Realization

/-! # The literal one-dimensional lifts

The two lifts are the full coupled systems, before any reduction.  Under the
standing hypotheses their reachability and observability are proved below.
-/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

@[simp] theorem liftingSystem_h (z : ℝ) : liftingSystem.h z = z := rfl

@[simp] theorem liftingSystem_U (z : ℝ) : liftingSystem.U z = -z := by
  simp only [RankOneSystem.U_apply, RankOneSystem.φ_apply, liftingSystem_c,
    liftingSystem_h, liftingSystem_e, smul_eq_mul, mul_one]
  ring

@[simp] theorem liftingSystem_A (z : ℝ) : liftingSystem.A z = z := by
  rw [RankOneSystem.A_apply, liftingSystem_X, liftingSystem_U, neg_neg]

theorem liftingSystem_reduced : Reduced liftingSystem := by
  constructor
  · apply top_unique
    intro z _
    have hz := liftingSystem.reachable.smul_mem z liftingSystem.e_mem_reachable
    simpa using hz
  · apply eq_bot_iff.mpr
    intro z hz
    exact liftingSystem.c_eq_zero_of_invisible hz

theorem liftingSystem_standing : Standing liftingSystem := by
  refine ⟨liftingSystem_reduced, ?_, ?_⟩
  all_goals
    constructor
    · intro x y h; simp only [liftingSystem_X, liftingSystem_A] at h; linarith
    · intro y; refine ⟨y/2, ?_⟩; simp only [liftingSystem_X, liftingSystem_A]; ring

theorem unitSystem_reduced_direct : Reduced unitSystem := by
  constructor
  · apply top_unique
    intro z _
    have hz := unitSystem.reachable.smul_mem z unitSystem.e_mem_reachable
    simpa using hz
  · apply eq_bot_iff.mpr
    intro z hz
    exact unitSystem.c_eq_zero_of_invisible hz

@[simp] theorem liftingSystem_coeff_response (n : ℕ) :
    PowerSeries.coeff n liftingSystem.response = 1 := by
  rw [RankOneSystem.coeff_response]
  change ((1 : ℝ ≃ₗ[ℝ] ℝ) ^ n) 1 = 1
  simp

theorem liftingSystem_response_identity :
    (1 - PowerSeries.X) * liftingSystem.response = (1 : PowerSeries ℝ) := by
  ext n
  cases n with
  | zero => simp [sub_mul, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        liftingSystem_coeff_response, sub_self, PowerSeries.coeff_one,
        Nat.succ_ne_zero, ↓reduceIte]

/-- The lift with the scalar factor first, in the coordinates of `eq:lift`. -/
def leftLift (S : System V) : System (ℝ × V) := Coupled.coupled liftingSystem S

/-- The other ordered lift. -/
def rightLift (S : System V) : System (V × ℝ) := Coupled.coupled S liftingSystem

@[simp] theorem leftLift_X (S : System V) (z : ℝ) (w : V) :
    (leftLift S).X (z,w) = (z, S.X w + z • (S.e + S.X S.e)) := rfl

@[simp] theorem leftLift_E (S : System V) (z : ℝ) (w : V) :
    (leftLift S).E (z,w) = (-S.ν * z, S.E w) := by
  simp [leftLift, smul_eq_mul]

@[simp] theorem leftLift_e (S : System V) : (leftLift S).e = (1,0) := rfl

@[simp] theorem leftLift_c (S : System V) (z : ℝ) (w : V) :
    (leftLift S).c (z,w) = z + S.c w := rfl

@[simp] theorem leftLift_h (S : System V) (z : ℝ) (w : V) :
    (leftLift S).h (z,w) = S.ν * z + S.h w := by
  rw [leftLift, Coupled.coupled_h_apply]
  rfl

@[simp] theorem leftLift_U (S : System V) (z : ℝ) (w : V) :
    (leftLift S).U (z,w) = (-S.ν * z + S.φ w, w) := by
  rw [RankOneSystem.U_apply]
  ext <;> simp only [RankOneSystem.φ_apply, leftLift_c, leftLift_h,
    leftLift_e, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_one, smul_zero, add_zero]
  ring

@[simp] theorem leftLift_type (S : System V) : (leftLift S).ν = -S.ν := by
  simp [leftLift]

@[simp] theorem rightLift_X (S : System V) (v : V) (z : ℝ) :
    (rightLift S).X (v,z) = (S.X v, z + 2 * S.c v) := by
  simp [rightLift, smul_eq_mul]
  ring

@[simp] theorem rightLift_E (S : System V) (v : V) (z : ℝ) :
    (rightLift S).E (v,z) = (-S.E v, -z) := by simp [rightLift]

@[simp] theorem rightLift_e (S : System V) : (rightLift S).e = (S.e,0) := rfl

@[simp] theorem rightLift_c (S : System V) (v : V) (z : ℝ) :
    (rightLift S).c (v,z) = S.c v + z := rfl

@[simp] theorem rightLift_h (S : System V) (v : V) (z : ℝ) :
    (rightLift S).h (v,z) = -S.h v + z := by
  rw [rightLift, Coupled.coupled_h_apply, liftingSystem_type, liftingSystem_h]
  ring

@[simp] theorem rightLift_type (S : System V) : (rightLift S).ν = -S.ν := by
  simp [rightLift]

private theorem leftLift_pow_vertical (S : System V) (w : V) (n : ℕ) :
    ((leftLift S).X ^ n) (0,w) = (0,(S.X ^ n) w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, leftLift_X]
    simp [pow_succ', LinearEquiv.mul_apply]

theorem leftLift_reachable [FiniteDimensional ℝ V] (S : System V)
    (hS : Standing S) : (leftLift S).reachable = ⊤ := by
  let P : Submodule ℝ V := (leftLift S).reachable.comap (LinearMap.inr ℝ ℝ V)
  have he : S.e + S.X S.e ∈ P := by
    have h := (leftLift S).reachable.sub_mem
      ((leftLift S).X_mem_reachable (leftLift S).e_mem_reachable)
      (leftLift S).e_mem_reachable
    simpa [P, leftLift_X, leftLift_e] using h
  have hX : ∀ w ∈ P, S.X w ∈ P := by
    intro w hw
    have h := (leftLift S).X_mem_reachable hw
    simpa [P] using h
  have hp := Observation.reachable_le_of_shift_mem S.X (S.e + S.X S.e) P he hX
  have hi : Function.Injective ((LinearMap.id : V →ₗ[ℝ] V) + S.X.toLinearMap) :=
    hS.shift_add_bijective.injective
  rw [TransferMinimality.reachable_add_input S.X S.e hi] at hp
  change S.reachable ≤ P at hp
  rw [hS.reduced.reachable] at hp
  apply top_unique
  rintro ⟨z,w⟩ _
  have hv : (0,w) ∈ (leftLift S).reachable := hp (show w ∈ (⊤ : Submodule ℝ V) by trivial)
  have hz := (leftLift S).reachable.smul_mem z (leftLift S).e_mem_reachable
  simpa [leftLift_e] using (leftLift S).reachable.add_mem hz hv

private theorem leftLift_vertical_invisible [FiniteDimensional ℝ V] (S : System V)
    (hS : Reduced S) {w : V} (hw : (0,w) ∈ (leftLift S).invisible) : w = 0 := by
  have hwi : w ∈ S.invisible := by
    rw [S.mem_invisible_iff_forward]
    intro n
    have hn := ((leftLift S).mem_invisible_iff_forward (0,w)).mp hw n
    simpa [leftLift_pow_vertical] using hn
  simpa [hS.observable] using hwi

theorem leftLift_observable [FiniteDimensional ℝ V] (S : System V)
    (hS : Standing S) : (leftLift S).invisible = ⊥ := by
  apply eq_bot_iff.mpr
  rintro ⟨z,w⟩ hv
  have hdiff := (leftLift S).invisible.sub_mem ((leftLift S).X_mem_invisible hv) hv
  have hw : S.X w + z • (S.e + S.X S.e) - w = 0 := by
    apply leftLift_vertical_invisible S hS.reduced
    simpa using hdiff
  have hfix : S.X w + z • (S.e + S.X S.e) = w := sub_eq_zero.mp hw
  have hc : z + S.c w = 0 := (leftLift S).c_eq_zero_of_invisible hv
  let y := w + z • S.e
  have hcy : S.c y = 0 := by simp [y, map_add, map_smul, S.c_e]; linarith
  have hxy : S.X y = y - (2*z) • S.e := by
    dsimp [y]
    rw [map_add, map_smul]
    rw [show S.X w = w - z • (S.e + S.X S.e) from eq_sub_iff_add_eq.mpr hfix]
    rw [show 2*z = z+z by ring, add_smul, smul_add]
    abel
  have hhxy : S.h (S.X y) = 0 := by rw [S.h_X, hcy]
  have hcxy : S.c (S.X y) = -(2*z) := by
    rw [hxy, map_sub, map_smul, S.c_e, hcy]
    simp
  have hφ : S.φ (S.X y) = 2*z := by rw [S.φ_apply, hcxy, hhxy]; ring
  have hau : S.U (S.X y) = y := by
    rw [S.U_apply, hφ, hxy]
    abel
  have hay : y + S.A y = 0 := by rw [S.A_apply, hau]; exact add_neg_cancel y
  have hy : y = 0 := hS.generator_add_bijective.injective (by simpa using hay)
  have hzw : w = -z • S.e := by
    have := hy
    dsimp [y] at this
    simpa using eq_neg_of_add_eq_zero_left this
  have hz : z = 0 := by
    rw [hzw, map_smul] at hfix
    have heq := congrArg S.c hfix
    simp [map_smul, S.c_e] at heq
    linarith
  simp only [Submodule.mem_bot]
  simp [hz, hzw]

theorem leftLift_reduced [FiniteDimensional ℝ V] (S : System V)
    (hS : Standing S) : Reduced (leftLift S) :=
  ⟨leftLift_reachable S hS, leftLift_observable S hS⟩

@[simp] theorem leftLift_finrank [FiniteDimensional ℝ V] :
    Module.finrank ℝ (ℝ × V) = Module.finrank ℝ V + 1 := by
  rw [Module.finrank_prod, Module.finrank_self]
  omega

@[simp] theorem rightLift_finrank [FiniteDimensional ℝ V] :
    Module.finrank ℝ (V × ℝ) = Module.finrank ℝ V + 1 := by
  rw [Module.finrank_prod, Module.finrank_self]

theorem rightLift_response (S : System V) :
    (rightLift S).response = (leftLift S).response := by
  rw [rightLift, leftLift, Coupled.coupled_response, Coupled.coupled_response]
  unfold RankOneSystem.transfer
  ring

/-- Equality of responses gives an actual isomorphism between the two full
lifting orders; no reduction of either state space is inserted. -/
def rightLiftIso [FiniteDimensional ℝ V] (S : System V) (hS : Standing S) :
    Iso (rightLift S) (leftLift S) where
  toLinearEquiv := Realization.equivOfFinrankEq _ _
    (leftLift_reduced S hS).reachable (leftLift_reduced S hS).observable
    (by simp [rightLift]) (rightLift_response S) (by
      simp only [leftLift_finrank, rightLift_finrank])
  map_X := Realization.equivOfFinrankEq_X _ _ _ _ _ _ _
  map_E := Realization.equivOfFinrankEq_E _ _ _ _ _ _ _
  map_e := Realization.equivOfFinrankEq_e _ _ _ _ _ _ _
  map_c := Realization.equivOfFinrankEq_c _ _ _ _ _ _ _

theorem rightLift_reduced [FiniteDimensional ℝ V] (S : System V)
    (hS : Standing S) : Reduced (rightLift S) := by
  have hl := leftLift_reduced S hS
  have hν : (rightLift S).ν = (leftLift S).ν := by simp [rightLift]
  have hd : Module.finrank ℝ (V × ℝ) = Module.finrank ℝ (ℝ × V) := by
    simp only [leftLift_finrank, rightLift_finrank]
  constructor
  · exact Realization.reachable_eq_top_of_finrank_eq _ _ hl.reachable hl.observable
      hν (rightLift_response S) hd
  · let f := Realization.equivOfFinrankEq _ _ hl.reachable hl.observable
        hν (rightLift_response S) hd
    apply eq_bot_iff.mpr
    intro v hv
    have hf : f v = 0 := by
      have hm : f v ∈ (leftLift S).invisible := by
        change (leftLift S).observation (f v) = 0
        rw [Realization.equivOfFinrankEq_observation]
        exact hv
      simpa [hl.observable] using hm
    simpa only [Submodule.mem_bot] using f.injective (by simpa using hf)

theorem leftLift_shift_add_bijective [FiniteDimensional ℝ V] (S : System V)
    (hS : Standing S) : Function.Bijective (fun v : ℝ × V => v + (leftLift S).X v) := by
  let f := (LinearMap.id : (ℝ × V) →ₗ[ℝ] (ℝ × V)) + (leftLift S).X.toLinearMap
  change Function.Bijective f
  suffices hi : Function.Injective f from ⟨hi, LinearMap.surjective_of_injective hi⟩
  apply (LinearMap.ker_eq_bot).mp
  apply eq_bot_iff.mpr
  rintro ⟨z,w⟩ hv
  change (z,w) + (leftLift S).X (z,w) = 0 at hv
  have hz : z = 0 := by
    have h := congrArg Prod.fst hv
    simp at h
    linarith
  have hw : w = 0 := by
    apply hS.shift_add_bijective.injective
    have h := congrArg Prod.snd hv
    simpa [hz] using h
  simp [hz, hw]

theorem leftLift_generator_add_bijective [FiniteDimensional ℝ V] (S : System V)
    (hS : Standing S) : Function.Bijective (fun v : ℝ × V => v + (leftLift S).A v) := by
  let f := (LinearMap.id : (ℝ × V) →ₗ[ℝ] (ℝ × V)) + (leftLift S).A.toLinearMap
  change Function.Bijective f
  suffices hi : Function.Injective f from ⟨hi, LinearMap.surjective_of_injective hi⟩
  apply (LinearMap.ker_eq_bot).mp
  apply eq_bot_iff.mpr
  rintro ⟨z,w⟩ hv
  change (z,w) + (leftLift S).A (z,w) = 0 at hv
  have ha : (leftLift S).A (z,w) = -(z,w) := eq_neg_of_add_eq_zero_right hv
  have hc : (leftLift S).c (z,w) = 0 := by
    have hh := (leftLift S).c_A (z,w)
    rw [ha, map_neg] at hh
    linarith
  have hx : (leftLift S).X (z,w) = (z,w) := by
    have hh := congrArg Prod.snd ha
    simp only [RankOneSystem.A_apply, leftLift_X, leftLift_U] at hh
    change -(S.X w + z • (S.e + S.X S.e)) = -w at hh
    apply Prod.ext
    · rfl
    · exact neg_injective hh
  have hm : (z,w) ∈ (leftLift S).invisible := by
    rw [(leftLift S).mem_invisible_iff_forward]
    intro n
    have hn : ((leftLift S).X ^ n) (z,w) = (z,w) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', LinearEquiv.mul_apply, ih, hx]
    rw [hn, hc]
  simpa [leftLift_observable S hS] using hm

theorem leftLift_standing [FiniteDimensional ℝ V] (S : System V)
    (hS : Standing S) : Standing (leftLift S) :=
  ⟨leftLift_reduced S hS, leftLift_shift_add_bijective S hS,
    leftLift_generator_add_bijective S hS⟩

/-- Terminology for the first ordered lift used in the manuscript. -/
abbrev firstLift (S : System V) := leftLift S

/-- Terminology for the second ordered lift used in the manuscript. -/
abbrev secondLift (S : System V) := rightLift S

theorem firstLift_reduced [FiniteDimensional ℝ V] (S : System V) (hS : Standing S) :
    Reduced (firstLift S) := leftLift_reduced S hS

theorem secondLift_reduced [FiniteDimensional ℝ V] (S : System V) (hS : Standing S) :
    Reduced (secondLift S) := rightLift_reduced S hS

theorem firstLift_standing [FiniteDimensional ℝ V] (S : System V) (hS : Standing S) :
    Standing (firstLift S) := leftLift_standing S hS

theorem firstLift_finrank [FiniteDimensional ℝ V] :
    Module.finrank ℝ (ℝ × V) = Module.finrank ℝ V + 1 := leftLift_finrank

theorem secondLift_finrank [FiniteDimensional ℝ V] :
    Module.finrank ℝ (V × ℝ) = Module.finrank ℝ V + 1 := rightLift_finrank

end HGM.Reversible
