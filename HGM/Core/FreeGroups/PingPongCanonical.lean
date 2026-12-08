import HGM.Core.Model.Topology
import HGM.Core.FreeGroups.PingPongEven
import HGM.Core.FreeGroups.PingPongFiniteOrder
import HGM.Core.FreeGroups.PingPongModel
import HGM.Core.Reversible.FiniteOrder

/-! # The four ping-pong designs in the canonical model

These corollaries discharge the cyclicity, scalar-order, fixed-vector and
period-size inputs using the actual triple and its recurrence model.
-/

noncomputable section

namespace HGM.Triple

open PingPong

/-- The projective conclusion of `prop:pingpong` (a), for the actual model. -/
theorem evenPaired_projective_pingpong (T : Triple)
    (C : ConeSystems.EvenPaired T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ) :
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
      ¬ IsOfFinOrder (projectiveAction T.system.U) ∧
      ¬ IsOfFinOrder (projectiveAction T.system.B) :=
  PingPong.evenPaired_isFreePair T.system C
    (by simpa only [T.system_e] using T.model_cyclic_A_B.1)

/-- The projective conclusion of `prop:pingpong` (b), for an actual base. -/
theorem evenFiniteOrder_projective_pingpong (T : Triple) (hbase : T.Base) {n : ℕ}
    (C : ConeSystems.EvenFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ n) :
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
      ¬ IsOfFinOrder (projectiveAction T.system.U) ∧
      orderOf (projectiveAction T.system.B) = n :=
  PingPong.evenPhased_isFreePair T.system C
    (T.model_antiperiod_gt_one (T.base_dimension_gt_one hbase) n C.antiperiod_pos C.antiperiod)

/-- The projective conclusion of `prop:pingpong` (c), for the actual model. -/
theorem oddPaired_projective_pingpong (T : Triple) (hodd : Odd T.d)
    (C : ConeSystems.OddPaired T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h) (hsep : C.Separated) :
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
      projectiveAction T.system.U ≠ 1 ∧ ¬ IsOfFinOrder (projectiveAction T.system.B) :=
  PingPong.oddPaired_isFreePair T.system
    (by simpa [Triple.nu] using hodd.neg_one_pow (α := ℝ)) C hsep

/-- The projective conclusion of `prop:pingpong` (d), for the actual model. -/
theorem oddFiniteOrder_projective_pingpong (T : Triple) {m : ℕ}
    (C : ConeSystems.OddFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.d m)
    (hsep : C.Separated) :
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
      orderOf (projectiveAction T.system.U) = 2 ∧
      orderOf (projectiveAction T.system.B) = m := by
  exact PingPong.oddPhased_isFreePair T.system
    (by simpa [Triple.nu] using C.dimension_odd.neg_one_pow (α := ℝ)) C hsep
    (T.model_period_ge_three C.dimension_at_least_three m C.period_pos C.period)

/-- The displayed projective `ℤ*ℤ` isomorphism in `prop:pingpong` (a). -/
def evenPaired_projective_Z_Z (T : Triple)
    (C : ConeSystems.EvenPaired T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ) :
    Monoid.CoprodI (Factors (Multiplicative ℤ) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B)) := by
  have h := T.evenPaired_projective_pingpong C
  let eU : Multiplicative ℤ ≃* Subgroup.zpowers (projectiveAction T.system.U) := by
    change Multiplicative (ZMod 0) ≃* Subgroup.zpowers (projectiveAction T.system.U)
    exact (orderOf_eq_zero h.2.1) ▸ cyclicFactorZModEquiv (projectiveAction T.system.U)
  let eB : Multiplicative ℤ ≃* Subgroup.zpowers (projectiveAction T.system.B) := by
    change Multiplicative (ZMod 0) ≃* Subgroup.zpowers (projectiveAction T.system.B)
    exact (orderOf_eq_zero h.2.2) ▸ cyclicFactorZModEquiv (projectiveAction T.system.B)
  exact (factorsFreeProductEquiv eU eB).trans (freeProductEquiv _ _ h.1)

/-- The displayed projective `ℤ*ℤ/nℤ` isomorphism in `prop:pingpong` (b). -/
def evenPhased_projective_Z_ZMod (T : Triple) (hbase : T.Base) {n : ℕ}
    (C : ConeSystems.EvenFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ n) :
    Monoid.CoprodI (Factors (Multiplicative ℤ) (Multiplicative (ZMod n))) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B)) := by
  have h := T.evenFiniteOrder_projective_pingpong hbase C
  let eU : Multiplicative ℤ ≃* Subgroup.zpowers (projectiveAction T.system.U) := by
    change Multiplicative (ZMod 0) ≃* Subgroup.zpowers (projectiveAction T.system.U)
    exact (orderOf_eq_zero h.2.1) ▸ cyclicFactorZModEquiv (projectiveAction T.system.U)
  let eB : Multiplicative (ZMod n) ≃* Subgroup.zpowers (projectiveAction T.system.B) := by
    exact h.2.2 ▸ cyclicFactorZModEquiv (projectiveAction T.system.B)
  exact (factorsFreeProductEquiv eU eB).trans (freeProductEquiv _ _ h.1)

/-- The displayed projective `ℤ/2ℤ*ℤ/mℤ` isomorphism in `prop:pingpong` (d). -/
def oddPhased_projective_ZMod_ZMod (T : Triple) {m : ℕ}
    (C : ConeSystems.OddFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.d m)
    (hsep : C.Separated) :
    Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod m))) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B)) := by
  have h := T.oddFiniteOrder_projective_pingpong C hsep
  let eU : Multiplicative (ZMod 2) ≃* Subgroup.zpowers (projectiveAction T.system.U) := by
    exact h.2.1 ▸ cyclicFactorZModEquiv (projectiveAction T.system.U)
  let eB : Multiplicative (ZMod m) ≃* Subgroup.zpowers (projectiveAction T.system.B) := by
    exact h.2.2 ▸ cyclicFactorZModEquiv (projectiveAction T.system.B)
  exact (factorsFreeProductEquiv eU eB).trans (freeProductEquiv _ _ h.1)

/-- The separated odd-paired-system exclusion in `lem:finite-order` (a). -/
theorem finite_order_A_no_separated_odd_paired (T : Triple) (hd : 3 ≤ T.d)
    (hodd : Odd T.d) (hA : IsOfFinOrder T.system.A)
    (C : ConeSystems.OddPaired T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h) : ¬ C.Separated := by
  intro hsep
  exact T.finite_order_A_not_free_pair hd hodd hA
    (T.oddPaired_projective_pingpong hodd C hsep).1

/-- The separated odd-phased-system exclusion in `lem:finite-order` (a). -/
theorem finite_order_A_no_separated_odd_phased (T : Triple) {m : ℕ}
    (hA : IsOfFinOrder T.system.A)
    (C : ConeSystems.OddFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.d m) : ¬ C.Separated := by
  intro hsep
  exact T.finite_order_A_not_free_pair C.dimension_at_least_three C.dimension_odd hA
    (T.oddFiniteOrder_projective_pingpong C hsep).1

/-- A finite-order shift excludes separation of an odd paired cone system,
 as observed immediately before `prop:pingpong`. -/
theorem finite_order_X_no_separated_odd_paired (T : Triple) (hodd : Odd T.d)
    (hX : IsOfFinOrder T.system.X)
    (C : ConeSystems.OddPaired T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h) : ¬ C.Separated := by
  intro hsep
  apply (T.oddPaired_projective_pingpong hodd C hsep).2.2
  exact projectiveAction.isOfFinOrder ((PingPong.B_finite_order_iff_X T.system).mpr hX)

end HGM.Triple
