import HGM.Monoid.Systems.Iterates
import HGM.Core.FreeGroups.PingPongLinear

/-!
# The group conclusion from a disjoint table and its period

The phased-product and first-lift constructions supply a disjoint orthogonal
table of period `2n`. These consequences need only the resulting period
bound; no separate Standing proof for the target system is required.
-/

noncomputable section

namespace HGM.Reversible

open HGM.PingPong

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The geometric orthogonal ping-pong argument, with the period bound
given explicitly. -/
theorem orthogonalPhased_projective_pingpong_of_period_ge_three
    (S : System V) (hν : S.ν = -1) {m : ℕ}
    (C : OrthogonalFiniteOrderTable S m) (hsep : C.Disjoint) (hm : 3 ≤ m) :
    IsFreePair (projectiveAction S.U) (projectiveAction S.B) ∧
      orderOf (projectiveAction S.U) = 2 ∧
      orderOf (projectiveAction S.B) = m :=
  oddPhased_isFreePair S hν C.toLegacy (C.toLegacy_separated hsep) hm

/-- Equal linear and projective factor orders give faithful projection,
using only a disjoint table of even period at least three. -/
theorem orthogonalPhased_linear_projective_faithful_of_period_ge_three
    (S : System V) (hν : S.ν = -1) {m : ℕ}
    (C : OrthogonalFiniteOrderTable S m) (hsep : C.Disjoint)
    (hm : 3 ≤ m) (heven : Even m) :
    IsFreePair S.U S.B ∧
      Function.Injective (projectiveAction.comp
        (Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B).subtype) ∧
      orderOf S.U = 2 ∧ orderOf S.B = m := by
  have hp := orthogonalPhased_projective_pingpong_of_period_ge_three S hν C hsep hm
  have hu2 : S.U ^ 2 = 1 := by
    ext v
    change S.U (S.U v) = v
    exact S.U_involutive_of_odd hν v
  have hu := order_eq_of_image_order_and_power projectiveAction S.U 2 (by decide)
    hp.2.1 hu2
  have hBpow : S.B ^ m = 1 := S.B_pow_eq_one_of_even_linearPeriod heven C.period
  have hb := order_eq_of_image_order_and_power projectiveAction S.B m C.period_pos hp.2.2 hBpow
  have hcomp := injective_comp_cyclicLift_of_orders_eq projectiveAction S.U S.B
    hp.1 (hu.trans hp.2.1.symm) (hb.trans hp.2.2.symm)
  refine ⟨injective_of_projective_injective _ _ hcomp, ?_, hu, hb⟩
  rw [generated_A_B_eq_generated_U_B S]
  exact injective_on_generated_of_comp_cyclicLift_injective _ _ _ hcomp

/-- The original linear group is `C₂ * Cₘ` whenever the resulting
orthogonal table is disjoint and its even period is at least three. -/
def orthogonalPhased_linear_group_of_period_ge_three
    (S : System V) (hν : S.ν = -1) {m : ℕ}
    (C : OrthogonalFiniteOrderTable S m) (hsep : C.Disjoint)
    (hm : 3 ≤ m) (heven : Even m) :
    Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod m))) ≃*
      ↥(Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B) := by
  have h := orthogonalPhased_linear_projective_faithful_of_period_ge_three
    S hν C hsep hm heven
  let eU : Multiplicative (ZMod 2) ≃* Subgroup.zpowers S.U :=
    h.2.2.1 ▸ cyclicFactorZModEquiv S.U
  let eB : Multiplicative (ZMod m) ≃* Subgroup.zpowers S.B :=
    h.2.2.2 ▸ cyclicFactorZModEquiv S.B
  exact ((factorsFreeProductEquiv eU eB).trans (freeProductEquiv _ _ h.1)).trans
    (MulEquiv.subgroupCongr (generated_A_B_eq_generated_U_B S).symm)

/-- The common product/lift conclusion `C₂ * C₂ₙ`, deriving the target
period bound directly from the phased factor's antiperiod bound `n>1`. -/
def phasedProduct_linear_group_of_antiperiod_gt_one
    (S : System V) (hν : S.ν = -1) {n : ℕ}
    (C : OrthogonalFiniteOrderTable S (2 * n)) (hsep : C.Disjoint) (hn : 1 < n) :
    Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n)))) ≃*
      ↥(Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B) :=
  orthogonalPhased_linear_group_of_period_ge_three S hν C hsep
    (by omega) (even_two_mul n)

end HGM.Reversible
