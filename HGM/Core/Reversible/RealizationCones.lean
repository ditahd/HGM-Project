import HGM.Core.Reversible.Realization
import HGM.Core.Reversible.ObservationCones
import HGM.Core.Reversible.RankOnePositivity

/-!
# Cone certificates in a response-equivalent minimal realization

The realization map is defined by observations in `Realization.map`.
Here it is bundled as a primitive system homomorphism and applied to the
literal restricted/image cones of `cor:table-descent`.
-/

noncomputable section

namespace HGM.Realization

open HGM.ConeSystems HGM.ObservationCones

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- The response-induced map respects every primitive rank-one datum. -/
def mapHom (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response) :
    SystemHom (reachableSystem S) T where
  toLinearMap := map S T hreach hobs hν hF
  map_X := map_X S T hreach hobs hν hF
  map_E := map_E S T hreach hobs hν hF
  map_e := map_e S T hreach hobs hν hF
  pull_c := map_c S T hreach hobs hν hF

/-- An even product table gives an even table in any minimal realization
with the same response, including cancellations. -/
def evenTo (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response)
    (P : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ) :
    EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ :=
  (mapHom S T hreach hobs hν hF).evenMap (evenRestrict S P)

/-- The odd paired table is transported by the same genuine
restriction-and-image construction. -/
def oddTo (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response)
    (P : OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) :
    OddPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h :=
  (mapHom S T hreach hobs hν hF).oddMap (oddRestrict S P)

end HGM.Realization

namespace HGM.Realization

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Full signed-group positivity survives passage to a minimal realization
with the same response. -/
theorem positiveOddTo (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response)
    (hS : S.ν = -1) (hpos : S.PositiveOdd) : T.PositiveOdd :=
  T.positiveOdd_of_oddPaired (hν ▸ hS)
    (oddTo S T hreach hobs hν hF (S.oddPairedOrbitCone hS hpos))

end HGM.Realization

namespace HGM.Realization

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] in
/-- If observation is injective on reachable states, a nonzero separating
form on that subspace gives a separated odd certificate on the minimal
target.  The target interior follows from its actual cyclic seed. -/
theorem oddTo_separated (S : RankOneSystem V) (T : RankOneSystem W)
    (hreach : T.reachable = ⊤) (hobs : T.invisible = ⊥)
    (hν : S.ν = T.ν) (hF : S.response = T.response)
    (P : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h)
    (hinj : Function.Injective (map S T hreach hobs hν hF))
    (ell : Module.Dual ℝ S.reachable) (hell : ell ≠ 0)
    (hC : ∀ v ∈ (ObservationCones.oddRestrict S P).C, 0 ≤ ell v)
    (hY : ∀ v ∈ (ObservationCones.oddRestrict S P).Y, ell v ≤ 0) :
    (oddTo S T hreach hobs hν hF P).Separated := by
  let f : S.reachable ≃ₗ[ℝ] W := LinearEquiv.ofBijective
    (map S T hreach hobs hν hF) ⟨hinj, map_surjective S T hreach hobs hν hF⟩
  let ell' : Module.Dual ℝ W := ell.comp f.symm.toLinearMap
  have hn : ell' ≠ 0 := by
    intro hz
    apply hell
    ext v
    have hh := LinearMap.congr_fun hz (f v)
    change ell (f.symm (f v)) = 0 at hh
    rw [f.symm_apply_apply] at hh
    exact hh
  let Q := oddTo S T hreach hobs hν hF P
  have hc : ∀ v ∈ Q.C, 0 ≤ ell' v := by
    rintro _ ⟨v,hv,rfl⟩
    change 0 ≤ ell (f.symm (f v))
    rw [f.symm_apply_apply]
    exact hC v hv
  have hy : ∀ v ∈ Q.Y, ell' v ≤ 0 := by
    rintro _ ⟨v,hv,rfl⟩
    change ell (f.symm (f v)) ≤ 0
    rw [f.symm_apply_apply]
    exact hY v hv
  constructor
  · apply Separation.interior_nonempty_of_cyclic Q.C T.A.toLinearMap T.e Q.seed
    · intro v hv
      exact Q.negU_Y _ (Q.X_C _ hv)
    · exact ObservationCones.A_cyclic_of_reachable_top T hreach
  · exact Separation.disjoint_interiors ell' hn hc hy

end HGM.Realization
