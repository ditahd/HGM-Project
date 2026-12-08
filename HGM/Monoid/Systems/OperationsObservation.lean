import HGM.Monoid.Systems.Operations
import HGM.Core.Reversible.ObservationCones

/-! # The observation maps in a reduced product

These are primitive-data morphisms. If the reachable and invisible spaces
intersect trivially, restriction of observation itself is a system isomorphism.
-/

noncomputable section
namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev reachableSystem (S : System V) : System S.reachable :=
  HGM.ObservationCones.reachableSystem S

def reachableInclusion (S : System V) : Hom (reachableSystem S) S where
  toLinearMap := S.reachable.subtype
  map_X := (HGM.ObservationCones.reachableInclusion S).map_X
  map_E := (HGM.ObservationCones.reachableInclusion S).map_E
  map_e := (HGM.ObservationCones.reachableInclusion S).map_e
  map_c := (HGM.ObservationCones.reachableInclusion S).pull_c

def observationHom (S : System V) : Hom (reachableSystem S) S.reduced where
  toLinearMap := S.toReduced
  map_X := (HGM.ObservationCones.observationHom S).map_X
  map_E := (HGM.ObservationCones.observationHom S).map_E
  map_e := (HGM.ObservationCones.observationHom S).map_e
  map_c := (HGM.ObservationCones.observationHom S).pull_c

@[simp] theorem reachableInclusion_apply (S : System V) (v : S.reachable) :
    reachableInclusion S v = (v : V) := rfl

@[simp] theorem observationHom_apply (S : System V) (v : S.reachable) :
    (observationHom S v : ℤ → ℝ) = S.observation v := rfl

/-- This is the actual observation restriction, not a separately chosen
equivalence of vector spaces. -/
def reachableReductionIso (S : System V) (h : Disjoint S.reachable S.invisible) :
    Iso (reachableSystem S) S.reduced where
  toLinearEquiv := reachableReductionEquiv S h
  map_X := (observationHom S).map_X
  map_E := (observationHom S).map_E
  map_e := (observationHom S).map_e
  map_c := (observationHom S).map_c

@[simp] theorem reachableReductionIso_apply (S : System V)
    (h : Disjoint S.reachable S.invisible) (v : S.reachable) :
    (reachableReductionIso S h v : ℤ → ℝ) = S.observation v := rfl

theorem reachableSystem_reachable (S : System V) :
    (reachableSystem S).reachable = ⊤ :=
  HGM.ObservationCones.reachableSystem_reachable S

theorem reduced_finrank_le [FiniteDimensional ℝ V] (S : System V) :
    Module.finrank ℝ S.observedReachable ≤ Module.finrank ℝ V := by
  have hsurj : Function.Surjective S.toReduced := by
    intro a
    obtain ⟨v, hv⟩ := a.property
    exact ⟨v, Subtype.ext hv⟩
  have hdim := S.toReduced.finrank_range_le
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hdim
  exact hdim.trans S.reachable.finrank_le

end HGM.Reversible
