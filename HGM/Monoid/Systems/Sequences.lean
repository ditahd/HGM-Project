import HGM.Monoid.Systems.Core
import HGM.Monoid.Systems.SequencesBasic

/-!
# Arbitrary reversible recurrence sequences and their reduced systems

The observation map is the actual isomorphism in `thm:sequence-model`.
Its target is the finite dimensional span of all translates of the given
bilateral response, without spectral exclusions.
-/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The response shift span is exactly the observable image of reachability. -/
theorem shiftSpan_response (S : System V) :
    shiftSpan (S.observation S.e) = S.observedReachable := by
  change Submodule.span ℝ (Set.range (shifted (S.observation S.e))) =
    LinearMap.range (Observation.reachableObservation S.X S.e S.c)
  rw [Observation.range_reachableObservation]
  congr 1
  congr 1
  funext k n
  exact (Observation.observation_zpow S.X S.c S.e k n).symm

/-- All integer-indexed reciprocal identities follow directly from reversal. -/
theorem response_reciprocal (S : System V) (n : ℤ) :
    S.observation S.e (-1 - n) = -S.ν * S.observation S.e n := by
  have h := S.observation_E S.e n
  rw [S.E_e] at h
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at h
  linarith

/-- The distinguished sequence of an arbitrary finite dimensional system. -/
def distinguishedSequence [FiniteDimensional ℝ V] (S : System V) : Sequence S.ν where
  coeff := S.observation S.e
  type_sq := S.ν_sq
  normalized := by simpa using S.c_e
  reciprocal := S |> response_reciprocal
  finite := by
    rw [shiftSpan_response]
    change FiniteDimensional ℝ
      (LinearMap.range (Observation.reachableObservation S.X S.e S.c))
    infer_instance

@[simp] theorem distinguishedSequence_coeff [FiniteDimensional ℝ V]
    (S : System V) : (distinguishedSequence S).coeff = S.observation S.e := rfl

namespace Sequence

@[ext] theorem ext {ν : ℝ} {s t : Sequence ν} (h : s.coeff = t.coeff) : s = t := by
  cases s
  cases t
  cases h
  rfl

/-- The literal shift-span model is reachable and observable. -/
theorem reduced {ν : ℝ} (s : Sequence ν) : Reduced s.system :=
  ⟨s.system_reachable, s.system_observable⟩

/-- Passing from a sequence to its system and back recovers every coefficient. -/
@[simp] theorem distinguishedSequence_system_coeff {ν : ℝ} (s : Sequence ν) :
    (distinguishedSequence s.system).coeff = s.coeff := s.system_response

/-- The sequence construction and taking distinguished coefficients are inverse. -/
@[simp] theorem distinguishedSequence_system {ν : ℝ} (s : Sequence ν) :
    distinguishedSequence s.system = s := ext s.system_response

end Sequence

/-- The observation map with its actual sequence-model codomain. -/
def observationMap [FiniteDimensional ℝ V] (S : System V) (h : Reduced S) :
    V →ₗ[ℝ] shiftSpan (distinguishedSequence S).coeff :=
  S.observation.codRestrict _ fun v => by
    rw [distinguishedSequence_coeff, shiftSpan_response]
    exact (S.mem_observedReachable _).mpr ⟨v, by rw [h.reachable]; trivial, rfl⟩

@[simp] theorem observationMap_apply [FiniteDimensional ℝ V]
    (S : System V) (h : Reduced S) (v : V) (n : ℤ) :
    observationMap S h v n = S.observation v n := rfl

theorem observationMap_bijective [FiniteDimensional ℝ V]
    (S : System V) (h : Reduced S) : Function.Bijective (observationMap S h) := by
  constructor
  · intro v w hvw
    have hobs : S.observation v = S.observation w := congrArg Subtype.val hvw
    have hz : v - w ∈ S.invisible := by
      change S.observation (v - w) = 0
      rw [map_sub, hobs, sub_self]
    rw [h.observable] at hz
    exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hz)
  · intro a
    have ha : (a : ℤ → ℝ) ∈ S.observedReachable := by
      rw [← shiftSpan_response]
      exact a.property
    obtain ⟨v, _, hv⟩ := (S.mem_observedReachable _).mp ha
    exact ⟨v, Subtype.ext hv⟩

/-- The concrete observation isomorphism to the sequence model. -/
def observationIso [FiniteDimensional ℝ V] (S : System V) (h : Reduced S) :
    Iso S (distinguishedSequence S).system where
  toLinearEquiv := LinearEquiv.ofBijective (observationMap S h)
    (observationMap_bijective S h)
  map_X v := by
    apply Subtype.ext
    funext n
    exact S.observation_X v n
  map_E v := by
    apply Subtype.ext
    funext n
    exact S.observation_E v n
  map_e := by apply Subtype.ext; rfl
  map_c v := by
    change S.observation v 0 = S.c v
    simp

@[simp] theorem observationIso_apply [FiniteDimensional ℝ V]
    (S : System V) (h : Reduced S) (v : V) (n : ℤ) :
    observationIso S h v n = S.observation v n := rfl

/-- Every finite dimensional reduced system has its prescribed sequence model. -/
theorem sequence_model [FiniteDimensional ℝ V] (S : System V) (h : Reduced S) :
    Nonempty (Iso S (distinguishedSequence S).system) := ⟨observationIso S h⟩

end HGM.Reversible
