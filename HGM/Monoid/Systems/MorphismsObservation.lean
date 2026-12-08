import HGM.Monoid.Systems.Morphisms

/-! # Observation classification and functorial reduction -/

noncomputable section
namespace HGM.Reversible

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] {S : System V} {T : System W}

theorem observedReachable_eq_of_observation
    (h : S.observation S.e = T.observation T.e) :
    S.observedReachable = T.observedReachable := by
  change LinearMap.range (Observation.reachableObservation S.X S.e S.c) =
    LinearMap.range (Observation.reachableObservation T.X T.e T.c)
  rw [Observation.range_reachableObservation, Observation.range_reachableObservation]
  congr 1
  apply congrArg Set.range
  funext n k
  rw [Observation.observation_zpow, Observation.observation_zpow]
  exact congrFun h (k+n)

/-- Two equal distinguished observations give literally the same reduced
sequence states, with the identity map on those sequences. -/
def reducedObservationIso (h : S.observation S.e = T.observation T.e) :
    Iso S.reduced T.reduced where
  toLinearEquiv :=
    { toFun := fun a => ⟨a, by rw [← observedReachable_eq_of_observation h]; exact a.property⟩
      invFun := fun a => ⟨a, by rw [observedReachable_eq_of_observation h]; exact a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_X _ := rfl
  map_E _ := rfl
  map_e := Subtype.ext h
  map_c _ := rfl

@[simp] theorem reducedObservationIso_apply
    (h : S.observation S.e = T.observation T.e) (a : S.observedReachable) :
    (reducedObservationIso h a : ℤ → ℝ) = a := rfl

/-- The observation map of a reduced system is an actual Levelt isomorphism
onto its reduction. -/
def observationReductionIso (S : System V) (hS : Reduced S) : Iso S S.reduced where
  toLinearEquiv := Realization.minimalObservationEquiv S hS.reachable hS.observable
  map_X v := by
    apply Subtype.ext
    ext n
    exact S.observation_X v n
  map_E v := by
    apply Subtype.ext
    ext n
    exact S.observation_E v n
  map_e := rfl
  map_c v := by change S.observation v 0 = S.c v; exact S.observation_at_zero v

@[simp] theorem observationReductionIso_apply (S : System V) (hS : Reduced S) (v : V) :
    (observationReductionIso S hS v : ℤ → ℝ) = S.observation v := rfl

/-- Equality of all distinguished coefficients classifies arbitrary reduced
systems, without either spectral exclusion. -/
def Iso.ofObservation (hS : Reduced S) (hT : Reduced T)
    (h : S.observation S.e = T.observation T.e) : Iso S T :=
  ((observationReductionIso S hS).trans (reducedObservationIso h)).trans
    (observationReductionIso T hT).symm

theorem nonempty_iso_iff_observation_eq (hS : Reduced S) (hT : Reduced T) :
    Nonempty (Iso S T) ↔ S.observation S.e = T.observation T.e := by
  constructor
  · rintro ⟨f⟩
    exact f.toHom.map_distinguished_observation
  · intro h
    exact ⟨Iso.ofObservation hS hT h⟩

/-- Every primitive-data morphism induces an isomorphism of the reductions. -/
def Hom.reductionIso (f : Hom S T) : Iso S.reduced T.reduced :=
  reducedObservationIso f.map_distinguished_observation

@[simp] theorem Hom.reductionIso_apply (f : Hom S T) (a : S.observedReachable) :
    (f.reductionIso a : ℤ → ℝ) = a := rfl

/-- Reduction preserves the observations of every generated state. -/
theorem reduction_observed_coeff (S : System V) (v : S.reachable) (n : ℤ) :
    S.reduced.c ((S.reduced.X ^ n) (S.toReduced v)) = S.c ((S.X ^ n) v) := by
  change S.reduced.observation (S.toReduced v) n = S.observation v n
  rw [S.reduced_observation]
  rfl

end HGM.Reversible
