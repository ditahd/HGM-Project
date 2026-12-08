import HGM.Core.Reversible.Positivity
import HGM.Core.Reversible.ConeCertificates
import HGM.Core.Model.Response
import HGM.Core.Model.Companion
import HGM.Core.Model.Form

/-!
# Cone systems on the canonical recurrence model

The orbit criteria, nondegeneracy and odd certificates of
`lem:orbit-systems`, `lem:even-proper` and `cor:odd-certificates` are
specialized here to the actual sequence space of a spectral triple.
-/

noncomputable section

namespace HGM.Triple
open Set HGM.ConeSystems
open scoped Pointwise

/-- The generated distinguished/auxiliary states in design (a). -/
abbrev EvenState (T : HGM.Triple) (b : Bool) (v : T.ModelSpace) : Prop :=
  EvenGenerated T.system.X.toLinearMap T.system.U.toLinearMap
    T.system.E.toLinearMap T.e b v

/-- The generated distinguished/auxiliary states in design (c). -/
abbrev OddState (T : HGM.Triple) (b : Bool) (v : T.ModelSpace) : Prop :=
  OddGenerated T.system.X.toLinearMap T.system.U.toLinearMap
    T.system.E.toLinearMap T.e b v

/-- The generated distinguished states in design (b). -/
abbrev PhasedState (T : HGM.Triple) (n : ℕ) (v : T.ModelSpace) : Prop :=
  PhasedGenerated T.system.X.toLinearMap T.system.U.toLinearMap
    T.system.E.toLinearMap T.e n v

 theorem evenState_mem (T : HGM.Triple) (P : T.EvenPairedSystem)
    {b : Bool} {v : T.ModelSpace} (hv : T.EvenState b v) :
    v ∈ if b then P.Y else P.C := even_generated_minimal P hv

 theorem oddState_mem (T : HGM.Triple) (P : T.OddPairedSystem)
    {b : Bool} {v : T.ModelSpace} (hv : T.OddState b v) :
    v ∈ if b then P.Y else P.C := odd_generated_minimal P hv

 theorem phasedState_mem (T : HGM.Triple) {n : ℕ} (P : T.EvenPhasedSystem n)
    {v : T.ModelSpace} (hv : T.PhasedState n v) : v ∈ P.C :=
  phased_generated_minimal P hv

 theorem evenState_A (T : HGM.Triple) {v : T.ModelSpace}
    (hv : T.EvenState false v) : T.EvenState false (T.system.A v) :=
  even_generated_A hv

 theorem oddState_A (T : HGM.Triple) {v : T.ModelSpace}
    (hv : T.OddState false v) : T.OddState false (T.system.A v) :=
  odd_generated_A hv

 theorem phasedState_A (T : HGM.Triple) {n : ℕ}
    (hn : 0 < n) (ha : T.system.X.toLinearMap ^ n = -LinearMap.id)
    {v : T.ModelSpace} (hv : T.PhasedState n v) :
    T.PhasedState n (T.system.A v) :=
  phased_generated_A_of_antiperiod hn ha hv

/-- The cyclicity input to the closed-hull constructions is a theorem of
this triple, rather than a separate cone-system assumption. -/
 theorem model_cyclic_generated (T : HGM.Triple) :
    Submodule.span ℝ (Set.range fun j : ℕ =>
      ((-T.system.U.toLinearMap.comp T.system.X.toLinearMap) ^ j) T.e) = ⊤ :=
  T.model_cyclic_A_B.1

/-- `lem:orbit-systems`(b), design (a), on actual sequence states. -/
 theorem even_orbit_criterion (T : HGM.Triple) :
    Nonempty T.EvenPairedSystem ↔
      (∀ v, T.EvenState false v → 0 ≤ T.system.c v) ∧
      (∀ v, T.EvenState false v → 0 ≤ T.system.φ v) ∧
      (∀ v, T.EvenState true v → 0 ≤ T.system.c v) ∧
      (∀ v, T.EvenState true v → 0 ≤ T.system.h v) :=
  ConeSystems.even_orbit_criterion
    T.system.X.toLinearMap.continuous_of_finiteDimensional
    T.system.U.toLinearMap.continuous_of_finiteDimensional
    T.system.E.toLinearMap.continuous_of_finiteDimensional
    T.system.c.continuous_of_finiteDimensional
    T.system.h.continuous_of_finiteDimensional
    T.system.φ.continuous_of_finiteDimensional

/-- `lem:orbit-systems`(b), design (c): only `c` needs to be tested. -/
 theorem odd_orbit_criterion (T : HGM.Triple) :
    Nonempty T.OddPairedSystem ↔
      (∀ v, T.OddState false v → 0 ≤ T.system.c v) ∧
      (∀ v, T.OddState true v → 0 ≤ T.system.c v) := by
  apply ConeSystems.odd_orbit_criterion
    T.system.X.toLinearMap.continuous_of_finiteDimensional
    T.system.U.toLinearMap.continuous_of_finiteDimensional
    T.system.E.toLinearMap.continuous_of_finiteDimensional
    T.system.c.continuous_of_finiteDimensional
    T.system.h.continuous_of_finiteDimensional T.system.E_involutive
  · intro v
    rw [map_neg]
    exact T.system.h_eq_neg_c_E v
  · exact T.system.h_apply

 theorem positiveAdmissible_even_iff (T : HGM.Triple) (ha : T.Admissible)
    (he : Even T.d) : T.PositiveAdmissible ↔ Nonempty T.EvenPairedSystem := by
  constructor
  · intro hp
    rcases hp.2 with h | h
    · exact h.2
    · exact False.elim ((Nat.not_even_iff_odd.mpr h.1) he)
  · intro P
    exact ⟨ha, Or.inl ⟨he, P⟩⟩

 theorem positiveAdmissible_odd_iff (T : HGM.Triple) (ha : T.Admissible)
    (ho : Odd T.d) : T.PositiveAdmissible ↔ T.system.PositiveOdd := by
  constructor
  · intro hp
    rcases hp.2 with h | h
    · exact False.elim ((Nat.not_even_iff_odd.mpr ho) h.1)
    · exact h.2
  · intro hp
    exact ⟨ha, Or.inr ⟨ho, hp⟩⟩

/-- `cor:odd-certificates`: an odd admissible triple is positive exactly
when an odd paired certificate exists. -/
 theorem positiveAdmissible_iff_oddPaired (T : HGM.Triple) (ha : T.Admissible)
    (ho : Odd T.d) : T.PositiveAdmissible ↔ Nonempty T.OddPairedSystem :=
  (T.positiveAdmissible_odd_iff ha ho).trans
    (T.system.positiveOdd_iff_paired (T.system_sign_odd ho))

 theorem positiveAdmissible_even_orbit_criterion (T : HGM.Triple)
    (ha : T.Admissible) (he : Even T.d) :
    T.PositiveAdmissible ↔
      (∀ v, T.EvenState false v → 0 ≤ T.system.c v) ∧
      (∀ v, T.EvenState false v → 0 ≤ T.system.φ v) ∧
      (∀ v, T.EvenState true v → 0 ≤ T.system.c v) ∧
      (∀ v, T.EvenState true v → 0 ≤ T.system.h v) :=
  (T.positiveAdmissible_even_iff ha he).trans T.even_orbit_criterion

 theorem positiveAdmissible_odd_orbit_criterion (T : HGM.Triple)
    (ha : T.Admissible) (ho : Odd T.d) :
    T.PositiveAdmissible ↔
      (∀ v, T.OddState false v → 0 ≤ T.system.c v) ∧
      (∀ v, T.OddState true v → 0 ≤ T.system.c v) :=
  (T.positiveAdmissible_iff_oddPaired ha ho).trans T.odd_orbit_criterion

/-- The closed generated cones of design (a). -/
def evenOrbitSystem (T : HGM.Triple) (P : T.EvenPairedSystem) : T.EvenPairedSystem :=
  evenCanonical
    T.system.X.toLinearMap.continuous_of_finiteDimensional
    T.system.U.toLinearMap.continuous_of_finiteDimensional
    T.system.E.toLinearMap.continuous_of_finiteDimensional
    T.system.c.continuous_of_finiteDimensional
    T.system.h.continuous_of_finiteDimensional
    T.system.φ.continuous_of_finiteDimensional
    (fun v hv => P.c_C v (even_generated_minimal P hv))
    (fun v hv => P.phi_C v (even_generated_minimal P hv))
    (fun v hv => P.c_Y v (even_generated_minimal P hv))
    (fun v hv => P.h_Y v (even_generated_minimal P hv))

/-- The closed generated cones of design (c). -/
def oddOrbitSystem (T : HGM.Triple) (P : T.OddPairedSystem) : T.OddPairedSystem :=
  oddCanonical
    T.system.X.toLinearMap.continuous_of_finiteDimensional
    T.system.U.toLinearMap.continuous_of_finiteDimensional
    T.system.E.toLinearMap.continuous_of_finiteDimensional
    T.system.c.continuous_of_finiteDimensional
    T.system.h.continuous_of_finiteDimensional T.system.E_involutive
    (fun v hv => P.c_C v (odd_generated_minimal P hv))
    (fun v hv => P.h_C v (odd_generated_minimal P hv))
    (fun v hv => P.c_Y v (odd_generated_minimal P hv))
    (fun v hv => P.h_Y v (odd_generated_minimal P hv))

@[simp] theorem evenOrbitSystem_C (T : HGM.Triple) (P : T.EvenPairedSystem) :
    (T.evenOrbitSystem P).C = closedHull {v | T.EvenState false v} := rfl
@[simp] theorem evenOrbitSystem_Y (T : HGM.Triple) (P : T.EvenPairedSystem) :
    (T.evenOrbitSystem P).Y = closedHull {v | T.EvenState true v} := rfl
@[simp] theorem oddOrbitSystem_C (T : HGM.Triple) (P : T.OddPairedSystem) :
    (T.oddOrbitSystem P).C = T.system.distinguishedStateCone := rfl
@[simp] theorem oddOrbitSystem_Y (T : HGM.Triple) (P : T.OddPairedSystem) :
    (T.oddOrbitSystem P).Y = T.system.auxiliaryStateCone := rfl

/-- `lem:even-proper`: every actual design (a) has pointed, full-dimensional cones. -/
 theorem evenPaired_nondegenerate (T : HGM.Triple) (P : T.EvenPairedSystem) :
    Salient (P.C : Set T.ModelSpace) ∧ Salient (P.Y : Set T.ModelSpace) ∧
      (interior (P.C : Set T.ModelSpace)).Nonempty ∧
      (interior (P.Y : Set T.ModelSpace)).Nonempty :=
  T.system.evenPaired_nondegenerate P T.model_charpoly_coprime

/-- The closed orbit system in design (a) consists of proper cones. -/
 theorem evenOrbitSystem_proper (T : HGM.Triple) (P : T.EvenPairedSystem) :
    Proper (T.evenOrbitSystem P).C ∧ Proper (T.evenOrbitSystem P).Y := by
  obtain ⟨hc, hy, hci, hyi⟩ := T.evenPaired_nondegenerate (T.evenOrbitSystem P)
  exact ⟨⟨closedHull_isClosed _, hc, hci⟩, ⟨closedHull_isClosed _, hy, hyi⟩⟩

/-- The closed orbit paired system retains separation of any given paired system. -/
 theorem oddOrbitSystem_separated (T : HGM.Triple) (P : T.OddPairedSystem)
    (hs : P.Separated) : (T.oddOrbitSystem P).Separated :=
  oddCanonical_separated
    T.system.X.toLinearMap.continuous_of_finiteDimensional
    T.system.U.toLinearMap.continuous_of_finiteDimensional
    T.system.E.toLinearMap.continuous_of_finiteDimensional
    T.system.c.continuous_of_finiteDimensional
    T.system.h.continuous_of_finiteDimensional T.system.E_involutive
    (fun v hv => P.c_C v (odd_generated_minimal P hv))
    (fun v hv => P.h_C v (odd_generated_minimal P hv))
    (fun v hv => P.c_Y v (odd_generated_minimal P hv))
    (fun v hv => P.h_Y v (odd_generated_minimal P hv))
    T.system.X.toContinuousLinearEquiv.isOpenMap T.model_cyclic_generated P hs

/-- `cor:odd-certificates`: finite shift order yields an odd finite-order cone certificate. -/
 theorem positiveAdmissible_iff_oddPhased (T : HGM.Triple) (ha : T.Admissible)
    (ho : Odd T.d) (hd : 3 ≤ T.d)
    (hfinite : ∃ m : ℕ, 0 < m ∧ T.system.X.toLinearMap ^ m = LinearMap.id) :
    T.PositiveAdmissible ↔ ∃ m : ℕ, Nonempty (T.OddPhasedSystem m) :=
  (T.positiveAdmissible_odd_iff ha ho).trans
    (T.system.positiveOdd_iff_exists_phased (T.system_sign_odd ho) hd ho hfinite)

/-- `lem:odd-orbit-states`, as membership in the actual signed group orbit. -/
 theorem odd_orbit_states (T : HGM.Triple) (ho : Odd T.d) (v : T.ModelSpace) :
    HGM.OddOrbitCone.groupOrbit T.system.signedGroup T.e v ↔
      T.OddState false v ∨ T.OddState true v ∨
        ∃ y, T.OddState true y ∧ -(T.system.E y) = v := by
  change HGM.OddOrbitCone.groupOrbit T.system.signedGroup T.system.e v ↔
    ConeSystems.OddStateUnion T.system.X T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e v
  rw [← T.system.signedOrbit_iff_orbit (T.system_sign_odd ho) v]
  exact ConeSystems.odd_orbit_states T.system.E_involutive
    (T.system.U_involutive_of_odd (T.system_sign_odd ho))
    (by
      change T.system.E T.system.e = -T.system.e
      rw [T.system.E_e, T.system_sign_odd ho, neg_one_smul])
    (by
      change T.system.U T.system.e = -T.system.e
      rw [T.system.U_e, T.system_sign_odd ho, neg_one_smul])
    (T.system.E_U_commute_of_odd (T.system_sign_odd ho))
    (fun y => (T.system.E_X_symm y).symm) T.system.E_X


/-- The actual canonical odd cone is the closed sum of the retained states. -/
 theorem oddOrbitCone_eq_state_sum (T : HGM.Triple) (ho : Odd T.d)
    (hp : T.system.PositiveOdd) :
    (T.system.oddOrbitCone : Set T.ModelSpace) =
      (T.system.distinguishedStateCone : Set T.ModelSpace) +
      (T.system.auxiliaryStateCone : Set T.ModelSpace) +
      (fun v => -(T.system.E v)) '' (T.system.auxiliaryStateCone : Set T.ModelSpace) :=
  T.system.oddOrbitCone_eq_state_sum_of_coprime (T.system_sign_odd ho) hp
    T.model_charpoly_coprime

/-- The paired system `(Z,Z)` forgets separation. -/
 theorem invariantOddPair_not_separated (T : HGM.Triple) (ho : Odd T.d)
    (hp : T.system.PositiveOdd) :
    ¬ (T.system.oddPairedOrbitCone (T.system_sign_odd ho) hp).Separated := by
  apply T.system.invariantOddPair_not_separated (T.system_sign_odd ho) hp
  simpa only [Companion.Cyclic, Companion.cyclicSpan, LinearEquiv.pow_apply,
    Module.End.pow_apply] using T.model_cyclic_A_B.1

/-- The design (b) orbit criterion on actual sequence states. -/
 theorem phased_orbit_criterion (T : HGM.Triple) {n : ℕ}
    (hn : 0 < n) (ha : T.system.X.toLinearMap ^ n = -LinearMap.id)
    (hleast : ∀ k, 0 < k → T.system.X.toLinearMap ^ k = -LinearMap.id → n ≤ k) :
    Nonempty (T.EvenPhasedSystem n) ↔
      PhasedSigns T.system.X.toLinearMap T.system.U.toLinearMap
        T.system.E.toLinearMap T.e T.system.c T.system.h T.system.φ n :=
  ConeSystems.phased_orbit_criterion hn ha hleast T.model_cyclic_generated

/-- The prescribed closed generated cone in design (b). -/
def phasedOrbitSystem (T : HGM.Triple) {n : ℕ} (P : T.EvenPhasedSystem n) :
    T.EvenPhasedSystem n :=
  phasedCanonical P.antiperiod_pos P.antiperiod P.least_antiperiod
    T.model_cyclic_generated P.generated_signs

@[simp] theorem phasedOrbitSystem_C (T : HGM.Triple) {n : ℕ} (P : T.EvenPhasedSystem n) :
    (T.phasedOrbitSystem P).C = closedHull {v | T.PhasedState n v} := rfl

/-- The observation of any bilateral shift is the corresponding actual term. -/
 theorem system_c_zpow (T : HGM.Triple) (a : T.ModelSpace) (k : ℤ) :
    T.system.c ((T.system.X ^ k) a) = a k := by
  change Sequence.c ((Sequence.shift T.d T.delta.coeff ^ k) a) = _
  rw [Sequence.shift_zpow]
  exact Sequence.c_translate _ _ _ _

 theorem system_h_zpow (T : HGM.Triple) (a : T.ModelSpace) (k : ℤ) :
    T.system.h ((T.system.X ^ k) a) = a (k - 1) := by
  change Sequence.h ((Sequence.shift T.d T.delta.coeff ^ k) a) = _
  rw [Sequence.shift_zpow]
  exact Sequence.h_translate _ _ _ _

/-- Passing from linear-map powers to automorphism powers preserves evaluation. -/
 theorem system_X_pow_apply (T : HGM.Triple) (a : T.ModelSpace) (n : ℕ) :
    (T.system.X.toLinearMap ^ n) a = (T.system.X ^ n) a := by
  simp only [Module.End.pow_apply, LinearEquiv.pow_apply, LinearEquiv.coe_coe]

/-- Operator antiperiodicity is actual antiperiodicity of every recurrence sequence. -/
 theorem sequence_antiperiodic (T : HGM.Triple) {n : ℕ}
    (ha : T.system.X.toLinearMap ^ n = -LinearMap.id) (a : T.ModelSpace) (j : ℤ) :
    a (j + n) = -a j := by
  have hh := congrArg (fun f : Module.End ℝ T.ModelSpace => f a) ha
  have h := congrArg (fun b : T.ModelSpace => b j) hh
  change ((T.system.X.toLinearMap ^ n) a) j = -a j at h
  rw [T.system_X_pow_apply] at h
  change ((T.modelX ^ n) a) j = -a j at h
  rw [T.modelX_pow_apply] at h
  exact h

/-- The reversed `c` observation in `lem:S-terms`. -/
 theorem system_c_zpow_E (T : HGM.Triple) {n : ℕ}
    (ha : T.system.X.toLinearMap ^ n = -LinearMap.id) (a : T.ModelSpace) (k : ℤ) :
    T.system.c ((T.system.X ^ k) (T.system.E a)) = a ((n : ℤ) - 1 - k) := by
  change Sequence.c ((Sequence.shift T.d T.delta.coeff ^ k)
    (Sequence.reversal T.d T.delta.coeff T.nu
      (fun _ hi => T.delta_coeff_reciprocity hi) a)) = _
  rw [Sequence.shift_zpow]
  exact Sequence.c_translate_reversal_antiperiodic _ _ _ _ _ _ _
    (T.sequence_antiperiodic ha a)

/-- The reversed `h` observation in `lem:S-terms`. -/
 theorem system_h_zpow_E (T : HGM.Triple) {n : ℕ}
    (ha : T.system.X.toLinearMap ^ n = -LinearMap.id) (a : T.ModelSpace) (k : ℤ) :
    T.system.h ((T.system.X ^ k) (T.system.E a)) = a ((n : ℤ) - k) := by
  change Sequence.h ((Sequence.shift T.d T.delta.coeff ^ k)
    (Sequence.reversal T.d T.delta.coeff T.nu
      (fun _ hi => T.delta_coeff_reciprocity hi) a)) = _
  rw [Sequence.shift_zpow]
  exact Sequence.h_translate_reversal_antiperiodic _ _ _ _ _ _ _
    (T.sequence_antiperiodic ha a)

/-- All four exact formulas of `lem:S-terms`, including negative shifts. -/
 theorem finite_phase_terms (T : HGM.Triple) {n : ℕ}
    (ha : T.system.X.toLinearMap ^ n = -LinearMap.id) (a : T.ModelSpace) (k : ℤ) :
    T.system.c ((T.system.X ^ k) a) = a k ∧
    T.system.h ((T.system.X ^ k) a) = a (k - 1) ∧
    T.system.c ((T.system.X ^ k) (T.system.E a)) = a ((n : ℤ) - 1 - k) ∧
    T.system.h ((T.system.X ^ k) (T.system.E a)) = a ((n : ℤ) - k) :=
  ⟨T.system_c_zpow a k, T.system_h_zpow a k,
    T.system_c_zpow_E ha a k, T.system_h_zpow_E ha a k⟩

/-- The four observation signs at the nontrivial phases are exactly the
finite list of sequence signs, the second assertion of `lem:S-terms`. -/
 theorem finite_phase_observations (T : HGM.Triple) {n : ℕ} (hn : 0 < n)
    (ha : T.system.X.toLinearMap ^ n = -LinearMap.id) (a : T.ModelSpace) :
    (0 ≤ T.system.c a ∧ ∀ k : ℤ, 0 < k → k < n →
      0 ≤ T.system.c ((T.system.X ^ k) a) ∧
      0 ≤ T.system.h ((T.system.X ^ k) a) ∧
      0 ≤ T.system.c ((T.system.X ^ k) (T.system.E a)) ∧
      0 ≤ T.system.h ((T.system.X ^ k) (T.system.E a))) ↔
    ∀ j : ℤ, 0 ≤ j → j < n → 0 ≤ a j := by
  simp_rw [T.system_c_zpow_E ha, T.system_h_zpow_E ha,
    T.system_c_zpow, T.system_h_zpow]
  exact finite_phase_signs a n (by exact_mod_cast hn)

 theorem system_h_pow (T : HGM.Triple) (a : T.ModelSpace) (k : ℕ) :
    T.system.h ((T.system.X.toLinearMap ^ k) a) = a ((k : ℤ) - 1) := by
  simpa only [zpow_natCast, LinearEquiv.pow_apply, Module.End.pow_apply]
    using T.system_h_zpow a k

 theorem system_c_pow_E (T : HGM.Triple) {n : ℕ}
    (ha : T.system.X.toLinearMap ^ n = -LinearMap.id) (a : T.ModelSpace) (k : ℕ) :
    T.system.c ((T.system.X.toLinearMap ^ k) (T.system.E a)) =
      a ((n : ℤ) - 1 - k) := by
  simpa only [zpow_natCast, LinearEquiv.pow_apply, Module.End.pow_apply]
    using T.system_c_zpow_E ha a k

 theorem system_h_pow_E (T : HGM.Triple) {n : ℕ}
    (ha : T.system.X.toLinearMap ^ n = -LinearMap.id) (a : T.ModelSpace) (k : ℕ) :
    T.system.h ((T.system.X.toLinearMap ^ k) (T.system.E a)) = a ((n : ℤ) - k) := by
  simpa only [zpow_natCast, LinearEquiv.pow_apply, Module.End.pow_apply]
    using T.system_h_zpow_E ha a k

/-- The literal finite coefficient list of `lem:S-terms`, on generated states. -/
 theorem finiteOrderSigns_iff_finite_list (T : HGM.Triple) {n : ℕ}
    (hn : 0 < n) (ha : T.system.X.toLinearMap ^ n = -LinearMap.id) :
    PhasedSigns T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.e T.system.c T.system.h T.system.φ n ↔
    ∀ a, T.PhasedState n a →
      (∀ j : ℤ, 0 ≤ j → j < n → 0 ≤ a j) ∧ 0 ≤ T.system.φ a := by
  constructor
  · intro hs a hstate
    refine ⟨?_, hs.phi_C a hstate⟩
    intro j hj hjn
    by_cases hz : j = 0
    · subst j
      exact hs.c_C a hstate
    · have hjpos : 0 < j.toNat := by omega
      have hjlt : j.toNat < n := by omega
      have h := (hs.c_phase j.toNat hjpos hjlt a hstate).1
      rw [T.system_X_pow_apply, T.system_c_pow] at h
      simpa only [Int.toNat_of_nonneg hj] using h
  · intro hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a hstate
      exact (hs a hstate).1 0 (by omega) (by omega)
    · intro a hstate
      exact (hs a hstate).2
    · intro k hk hkn a hstate
      constructor
      · rw [T.system_X_pow_apply, T.system_c_pow]
        exact (hs a hstate).1 k (by omega) (by omega)
      · change 0 ≤ T.system.c ((T.system.X.toLinearMap ^ k) (T.system.E a))
        rw [T.system_c_pow_E ha]
        exact (hs a hstate).1 _ (by omega) (by omega)
    · intro k hk hkn a hstate
      constructor
      · rw [T.system_h_pow]
        exact (hs a hstate).1 _ (by omega) (by omega)
      · change 0 ≤ T.system.h ((T.system.X.toLinearMap ^ k) (T.system.E a))
        rw [T.system_h_pow_E ha]
        exact (hs a hstate).1 _ (by omega) (by omega)

/-- Design (b)'s orbit criterion in exactly the finite-list form in the manuscript. -/
 theorem phased_finite_orbit_criterion (T : HGM.Triple) {n : ℕ}
    (hn : 0 < n) (ha : T.system.X.toLinearMap ^ n = -LinearMap.id)
    (hleast : ∀ k, 0 < k → T.system.X.toLinearMap ^ k = -LinearMap.id → n ≤ k) :
    Nonempty (T.EvenPhasedSystem n) ↔
      ∀ a, T.PhasedState n a →
        (∀ j : ℤ, 0 ≤ j → j < n → 0 ≤ a j) ∧ 0 ≤ T.system.φ a :=
  (T.phased_orbit_criterion hn ha hleast).trans (T.finiteOrderSigns_iff_finite_list hn ha)

 theorem positive_iff_positiveAdmissible (T : HGM.Triple) (ha : T.Admissible) :
    T.Positive ↔ T.PositiveAdmissible := by
  constructor
  · rintro (hp | hp)
    · exact hp
    · have hb := hp.1
      unfold Base at hb
      unfold Admissible at ha
      omega
  · exact Or.inl

 theorem positive_iff_positiveBase (T : HGM.Triple) (hb : T.Base) :
    T.Positive ↔ T.PositiveBase := by
  constructor
  · rintro (hp | hp)
    · have ha := hp.1
      unfold Base at hb
      unfold Admissible at ha
      omega
    · exact hp
  · exact Or.inr

/-- The least antiperiod appearing in design (b) is unique, so the
positivity criterion can be stated at any chosen least antiperiod. -/
 theorem positiveBase_iff_phased (T : HGM.Triple) (hb : T.Base) {n : ℕ}
    (hn : 0 < n) (ha : T.system.X.toLinearMap ^ n = -LinearMap.id)
    (hleast : ∀ k, 0 < k → T.system.X.toLinearMap ^ k = -LinearMap.id → n ≤ k) :
    T.PositiveBase ↔ Nonempty (T.EvenPhasedSystem n) := by
  constructor
  · rintro ⟨_, m, ⟨P⟩⟩
    have hnm := hleast m P.antiperiod_pos P.antiperiod
    have hmn := P.least_antiperiod n hn ha
    have heq : m = n := Nat.le_antisymm hmn hnm
    subst m
    exact ⟨P⟩
  · intro P
    exact ⟨hb, n, P⟩

/-- The base case of `lem:orbit-systems`, with the manuscript's finite list of signs. -/
 theorem positiveBase_finite_orbit_criterion (T : HGM.Triple) (hb : T.Base) {n : ℕ}
    (hn : 0 < n) (ha : T.system.X.toLinearMap ^ n = -LinearMap.id)
    (hleast : ∀ k, 0 < k → T.system.X.toLinearMap ^ k = -LinearMap.id → n ≤ k) :
    T.PositiveBase ↔ ∀ a, T.PhasedState n a →
      (∀ j : ℤ, 0 ≤ j → j < n → 0 ≤ a j) ∧ 0 ≤ T.system.φ a :=
  (T.positiveBase_iff_phased hb hn ha hleast).trans
    (T.phased_finite_orbit_criterion hn ha hleast)

 theorem positive_iff_oddPaired (T : HGM.Triple) (ha : T.Admissible) (ho : Odd T.d) :
    T.Positive ↔ Nonempty T.OddPairedSystem :=
  (T.positive_iff_positiveAdmissible ha).trans (T.positiveAdmissible_iff_oddPaired ha ho)

 theorem positive_iff_oddPhased (T : HGM.Triple) (ha : T.Admissible)
    (ho : Odd T.d) (hd : 3 ≤ T.d)
    (hfinite : ∃ m : ℕ, 0 < m ∧ T.system.X.toLinearMap ^ m = LinearMap.id) :
    T.Positive ↔ ∃ m : ℕ, Nonempty (T.OddPhasedSystem m) :=
  (T.positive_iff_positiveAdmissible ha).trans
    (T.positiveAdmissible_iff_oddPhased ha ho hd hfinite)

end HGM.Triple
