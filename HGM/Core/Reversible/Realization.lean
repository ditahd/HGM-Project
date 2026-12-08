import HGM.Core.Reversible.CoupledResponse
import HGM.Core.Reversible.Observation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Recognition of a minimal realization from its response

The map is constructed from actual observations.  Its target is any reachable
and observable rank-one system of the same sign and response.
-/

noncomputable section

namespace HGM.Realization

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Equality of formal response series determines the whole bilateral response. -/
theorem bilateral_response (S : RankOneSystem V) (T : RankOneSystem W)
    (hν : S.ν = T.ν) (hF : S.response = T.response) :
    S.observation S.e = T.observation T.e := by
  apply S.response_ext T hν
  intro n
  have hn := congrArg (PowerSeries.coeff n) hF
  simpa only [RankOneSystem.coeff_response, RankOneSystem.observation_apply,
    zpow_natCast] using hn

/-- Equal response series determine the observed reachable image. -/
theorem observedReachable_eq (S : RankOneSystem V) (T : RankOneSystem W)
    (hν : S.ν = T.ν) (hF : S.response = T.response) :
    S.observedReachable = T.observedReachable := by
  apply S.observed_reachable_eq_of_response T hν
  intro n
  exact congrFun (bilateral_response S T hν hF) (n : ℤ)

/-- Observation identifies a minimal system with its observed reachable image. -/
def minimalObservationMap (T : RankOneSystem W) (hreach : T.reachable = ⊤) :
    W →ₗ[ℝ] T.observedReachable where
  toFun w := ⟨T.observation w, (T.mem_observedReachable _).mpr
    ⟨w, by rw [hreach]; trivial, rfl⟩⟩
  map_add' v w := by apply Subtype.ext; exact T.observation.map_add v w
  map_smul' r w := by apply Subtype.ext; exact T.observation.map_smul r w

@[simp] theorem minimalObservationMap_apply (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (w : W) :
    (minimalObservationMap T hreach w : ℤ → ℝ) = T.observation w := rfl

/-- The observation equivalence for a minimal system. -/
def minimalObservationEquiv (T : RankOneSystem W) (hreach : T.reachable = ⊤)
    (hobs : T.invisible = ⊥) : W ≃ₗ[ℝ] T.observedReachable :=
  LinearEquiv.ofBijective (minimalObservationMap T hreach) (by
    constructor
    · intro v w h
      have hinj : Function.Injective T.observation := LinearMap.ker_eq_bot.mp hobs
      exact hinj (congrArg (fun a : T.observedReachable => (a : ℤ → ℝ)) h)
    · intro a
      obtain ⟨v,hv,ha⟩ := (T.mem_observedReachable _).mp a.property
      exact ⟨v, Subtype.ext ha⟩)

@[simp] theorem minimalObservationEquiv_apply (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥) (w : W) :
    (minimalObservationEquiv T hreach hobs w : ℤ → ℝ) = T.observation w := rfl

/-- The response-induced realization map, defined on the reachable subspace. -/
def map (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) : S.reachable →ₗ[ℝ] W :=
  (minimalObservationEquiv T hreach hobs).symm.toLinearMap.comp
    ((LinearEquiv.ofEq S.observedReachable T.observedReachable
      (observedReachable_eq S T hν hF)).toLinearMap.comp S.toReduced)

/-- The constructed map preserves every term of the observed sequence. -/
theorem map_observation (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) (v : S.reachable) :
    T.observation (map S T hreach hobs hν hF v) = S.observation v := by
  change (minimalObservationEquiv T hreach hobs
    ((minimalObservationEquiv T hreach hobs).symm
      (LinearEquiv.ofEq S.observedReachable T.observedReachable
        (observedReachable_eq S T hν hF) (S.toReduced v))) : ℤ → ℝ) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Every state of the minimal target is obtained from a reachable source state. -/
theorem map_surjective (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) :
    Function.Surjective (map S T hreach hobs hν hF) := by
  exact (minimalObservationEquiv T hreach hobs).symm.surjective.comp
    ((LinearEquiv.ofEq S.observedReachable T.observedReachable
      (observedReachable_eq S T hν hF)).surjective.comp
        (LinearMap.surjective_rangeRestrict _))

/-- The only states identified by the realization map are invisible states. -/
theorem map_ker (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) :
    (map S T hreach hobs hν hF).ker = S.invisible.comap S.reachable.subtype := by
  ext v
  change map S T hreach hobs hν hF v = 0 ↔ S.observation v = 0
  constructor
  · intro hv
    rw [← map_observation S T hreach hobs hν hF v, hv, map_zero]
  · intro hv
    apply (LinearMap.ker_eq_bot.mp hobs : Function.Injective T.observation)
    rw [map_observation S T hreach hobs hν hF, hv, map_zero]

/-- The exact reachable/invisible quotient description of a minimal realization. -/
def quotientEquiv (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) :
    (S.reachable ⧸ S.invisible.comap S.reachable.subtype) ≃ₗ[ℝ] W := by
  rw [← map_ker S T hreach hobs hν hF]
  exact LinearMap.quotKerEquivOfSurjective _ (map_surjective S T hreach hobs hν hF)

/-- The distinguished source state maps to the distinguished target state. -/
theorem map_e (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) :
    map S T hreach hobs hν hF ⟨S.e,S.e_mem_reachable⟩ = T.e := by
  apply (LinearMap.ker_eq_bot.mp hobs : Function.Injective T.observation)
  rw [map_observation]
  exact bilateral_response S T hν hF

/-- Compatibility with the shift. -/
theorem map_X (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) (v : S.reachable) :
    map S T hreach hobs hν hF ⟨S.X v,S.X_mem_reachable v.property⟩ =
      T.X (map S T hreach hobs hν hF v) := by
  apply (LinearMap.ker_eq_bot.mp hobs : Function.Injective T.observation)
  ext n
  rw [map_observation, S.observation_X, T.observation_X, map_observation]

/-- Compatibility with reversal. -/
theorem map_E (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) (v : S.reachable) :
    map S T hreach hobs hν hF ⟨S.E v,S.E_mem_reachable v.property⟩ =
      T.E (map S T hreach hobs hν hF v) := by
  apply (LinearMap.ker_eq_bot.mp hobs : Function.Injective T.observation)
  ext n
  rw [map_observation, S.observation_E, T.observation_E, map_observation]

/-- Compatibility with the current observation. -/
theorem map_c (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) (v : S.reachable) :
    T.c (map S T hreach hobs hν hF v) = S.c v := by
  simpa only [RankOneSystem.observation_at_zero] using
    congrFun (map_observation S T hreach hobs hν hF v) 0

/-- Compatibility with the previous observation. -/
theorem map_h (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) (v : S.reachable) :
    T.h (map S T hreach hobs hν hF v) = S.h v := by
  simpa only [RankOneSystem.observation_at_neg_one] using
    congrFun (map_observation S T hreach hobs hν hF v) (-1)

/-- Compatibility with the correction functional. -/
theorem map_φ (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) (v : S.reachable) :
    T.φ (map S T hreach hobs hν hF v) = S.φ v := by
  rw [RankOneSystem.φ_apply, RankOneSystem.φ_apply, map_c, map_h]

/-- Compatibility with the rank-one operator. -/
theorem map_U (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) (v : S.reachable) :
    map S T hreach hobs hν hF ⟨S.U v,S.U_mem_reachable v.property⟩ =
      T.U (map S T hreach hobs hν hF v) := by
  have hsub : (⟨S.U v,S.U_mem_reachable v.property⟩ : S.reachable) =
      v + S.φ v • ⟨S.e,S.e_mem_reachable⟩ := Subtype.ext (S.U_apply v)
  rw [hsub, map_add, map_smul, map_e, RankOneSystem.U_apply, map_φ]

/-- Equal total dimensions force reachability of any realization of a minimal
target.  This derives reachability rather than postulating it. -/
theorem reachable_eq_top_of_finrank_eq [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W) : S.reachable = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have hrank := (map S T hreach hobs hν hF).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (map_surjective S T hreach hobs hν hF),
    finrank_top] at hrank
  have hle := S.reachable.finrank_le
  omega

/-- The realization map on the entire source space when every state is reachable. -/
def fullMap (S : RankOneSystem V) (T : RankOneSystem W)
    (hSreach : S.reachable = ⊤) (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) : V →ₗ[ℝ] W :=
  (map S T hreach hobs hν hF).comp (LinearEquiv.ofTop S.reachable hSreach).symm.toLinearMap

/-- The full realization map preserves observed sequences. -/
theorem fullMap_observation (S : RankOneSystem V) (T : RankOneSystem W)
    (hSreach : S.reachable = ⊤) (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) (v : V) :
    T.observation (fullMap S T hSreach hreach hobs hν hF v) = S.observation v := by
  exact map_observation S T hreach hobs hν hF
    ((LinearEquiv.ofTop S.reachable hSreach).symm v)

/-- The full map remains surjective. -/
theorem fullMap_surjective (S : RankOneSystem V) (T : RankOneSystem W)
    (hSreach : S.reachable = ⊤) (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) :
    Function.Surjective (fullMap S T hSreach hreach hobs hν hF) :=
  (map_surjective S T hreach hobs hν hF).comp
    (LinearEquiv.ofTop S.reachable hSreach).symm.surjective

/-- A realization of the same dimension as a minimal target is isomorphic to it.
No source reachability or observability assumption is needed. -/
def equivOfFinrankEq [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W) : V ≃ₗ[ℝ] W :=
  let hs := reachable_eq_top_of_finrank_eq S T hreach hobs hν hF hdim
  let f := fullMap S T hs hreach hobs hν hF
  LinearEquiv.ofBijective f ⟨
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr
      (fullMap_surjective S T hs hreach hobs hν hF),
    fullMap_surjective S T hs hreach hobs hν hF⟩

/-- The isomorphism is exactly the map preserving the observed sequence. -/
theorem equivOfFinrankEq_observation [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W) (v : V) :
    T.observation (equivOfFinrankEq S T hreach hobs hν hF hdim v) = S.observation v :=
  fullMap_observation S T _ hreach hobs hν hF v

/-- Compatibility with the inverse shift. -/
theorem map_X_symm (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) (v : S.reachable) :
    map S T hreach hobs hν hF ⟨S.X.symm v,S.X_symm_mem_reachable v.property⟩ =
      T.X.symm (map S T hreach hobs hν hF v) := by
  apply T.X.injective
  rw [T.X.apply_symm_apply]
  have h := map_X S T hreach hobs hν hF
    ⟨S.X.symm v,S.X_symm_mem_reachable v.property⟩
  simpa only [S.X.apply_symm_apply] using h.symm

/-- Compatibility with the inverse rank-one operator. -/
theorem map_U_symm (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) (v : S.reachable) :
    map S T hreach hobs hν hF ⟨S.U.symm v,S.U_symm_mem_reachable v.property⟩ =
      T.U.symm (map S T hreach hobs hν hF v) := by
  apply T.U.injective
  rw [T.U.apply_symm_apply]
  have h := map_U S T hreach hobs hν hF
    ⟨S.U.symm v,S.U_symm_mem_reachable v.property⟩
  simpa only [S.U.apply_symm_apply] using h.symm

/-- The generators allowed in the word consequence of `lem:observability`. -/
inductive Generator where
  | X | Xinv | U | Uinv | E

def Generator.act {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (S : RankOneSystem Z) : Generator → Z → Z
  | .X => S.X
  | .Xinv => S.X.symm
  | .U => S.U
  | .Uinv => S.U.symm
  | .E => S.E

theorem Generator.act_mem_reachable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (S : RankOneSystem Z) (g : Generator) {v : Z} (hv : v ∈ S.reachable) :
    g.act S v ∈ S.reachable := by
  cases g with
  | X => exact S.X_mem_reachable hv
  | Xinv => exact S.X_symm_mem_reachable hv
  | U => exact S.U_mem_reachable hv
  | Uinv => exact S.U_symm_mem_reachable hv
  | E => exact S.E_mem_reachable hv

/-- Every permitted generator intertwines under the realization map. -/
theorem map_generator (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) (g : Generator) (v : S.reachable) :
    map S T hreach hobs hν hF ⟨g.act S v,g.act_mem_reachable S v.property⟩ =
      g.act T (map S T hreach hobs hν hF v) := by
  cases g with
  | X => exact map_X S T hreach hobs hν hF v
  | Xinv => exact map_X_symm S T hreach hobs hν hF v
  | U => exact map_U S T hreach hobs hν hF v
  | Uinv => exact map_U_symm S T hreach hobs hν hF v
  | E => exact map_E S T hreach hobs hν hF v

/-- Evaluation of an arbitrary word at the distinguished state. -/
def wordState {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (S : RankOneSystem Z) : List Generator → Z
  | [] => S.e
  | g :: gs => g.act S (wordState S gs)

theorem wordState_mem_reachable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (S : RankOneSystem Z) (gs : List Generator) : wordState S gs ∈ S.reachable := by
  induction gs with
  | nil => exact S.e_mem_reachable
  | cons g gs ih => exact g.act_mem_reachable S ih

/-- Every word in `X±¹,U±¹,E` commutes with passage to the minimal model. -/
theorem map_wordState (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) (gs : List Generator) :
    map S T hreach hobs hν hF ⟨wordState S gs,wordState_mem_reachable S gs⟩ =
      wordState T gs := by
  induction gs with
  | nil => exact map_e S T hreach hobs hν hF
  | cons g gs ih =>
    exact (map_generator S T hreach hobs hν hF g
      ⟨wordState S gs,wordState_mem_reachable S gs⟩).trans (congrArg (g.act T) ih)

/-- The exact word-observation consequence of `lem:observability`. -/
theorem word_observation (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) (gs : List Generator) :
    S.c (wordState S gs) = T.c (wordState T gs) := by
  rw [← map_c S T hreach hobs hν hF ⟨wordState S gs,wordState_mem_reachable S gs⟩,
    map_wordState]

section EqualDimension

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W)

/-- The isomorphism carries the distinguished state to the target state. -/
theorem equivOfFinrankEq_e :
    equivOfFinrankEq S T hreach hobs hν hF hdim S.e = T.e := by
  apply (LinearMap.ker_eq_bot.mp hobs : Function.Injective T.observation)
  rw [equivOfFinrankEq_observation]
  exact bilateral_response S T hν hF

/-- The isomorphism intertwines the shifts. -/
theorem equivOfFinrankEq_X (v : V) :
    equivOfFinrankEq S T hreach hobs hν hF hdim (S.X v) =
      T.X (equivOfFinrankEq S T hreach hobs hν hF hdim v) := by
  apply (LinearMap.ker_eq_bot.mp hobs : Function.Injective T.observation)
  ext n
  rw [equivOfFinrankEq_observation, S.observation_X, T.observation_X,
    equivOfFinrankEq_observation]

/-- The isomorphism intertwines reversal. -/
theorem equivOfFinrankEq_E (v : V) :
    equivOfFinrankEq S T hreach hobs hν hF hdim (S.E v) =
      T.E (equivOfFinrankEq S T hreach hobs hν hF hdim v) := by
  apply (LinearMap.ker_eq_bot.mp hobs : Function.Injective T.observation)
  ext n
  rw [equivOfFinrankEq_observation, S.observation_E, T.observation_E,
    equivOfFinrankEq_observation]

/-- The isomorphism preserves the current observation. -/
theorem equivOfFinrankEq_c (v : V) :
    T.c (equivOfFinrankEq S T hreach hobs hν hF hdim v) = S.c v := by
  simpa only [RankOneSystem.observation_at_zero] using
    congrFun (equivOfFinrankEq_observation S T hreach hobs hν hF hdim v) 0

/-- The isomorphism preserves the previous observation. -/
theorem equivOfFinrankEq_h (v : V) :
    T.h (equivOfFinrankEq S T hreach hobs hν hF hdim v) = S.h v := by
  simpa only [RankOneSystem.observation_at_neg_one] using
    congrFun (equivOfFinrankEq_observation S T hreach hobs hν hF hdim v) (-1)

/-- The isomorphism preserves the correction functional. -/
theorem equivOfFinrankEq_φ (v : V) :
    T.φ (equivOfFinrankEq S T hreach hobs hν hF hdim v) = S.φ v := by
  rw [RankOneSystem.φ_apply, RankOneSystem.φ_apply, equivOfFinrankEq_c,
    equivOfFinrankEq_h]

/-- The isomorphism intertwines the rank-one operators. -/
theorem equivOfFinrankEq_U (v : V) :
    equivOfFinrankEq S T hreach hobs hν hF hdim (S.U v) =
      T.U (equivOfFinrankEq S T hreach hobs hν hF hdim v) := by
  rw [RankOneSystem.U_apply, RankOneSystem.U_apply, map_add, map_smul,
    equivOfFinrankEq_e, equivOfFinrankEq_φ]

/-- The isomorphism intertwines `A=-UX`. -/
theorem equivOfFinrankEq_A (v : V) :
    equivOfFinrankEq S T hreach hobs hν hF hdim (S.A v) =
      T.A (equivOfFinrankEq S T hreach hobs hν hF hdim v) := by
  rw [RankOneSystem.A_apply, RankOneSystem.A_apply, map_neg,
    equivOfFinrankEq_U, equivOfFinrankEq_X]

/-- The isomorphism intertwines `B=-X`. -/
theorem equivOfFinrankEq_B (v : V) :
    equivOfFinrankEq S T hreach hobs hν hF hdim (S.B v) =
      T.B (equivOfFinrankEq S T hreach hobs hν hF hdim v) := by
  rw [RankOneSystem.B_apply, RankOneSystem.B_apply, map_neg, equivOfFinrankEq_X]

end EqualDimension

end HGM.Realization
