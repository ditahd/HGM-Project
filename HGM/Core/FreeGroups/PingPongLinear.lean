import HGM.Core.FreeGroups.Nielsen
import HGM.Core.FreeGroups.PingPongCanonical
import HGM.Core.LinearAlgebra.SignedPowers

/-! # Linear consequences of the four ping-pong designs

Equal cyclic orders permit lifting the faithful projective free product to the
linear group. This proves the linear claims in the even paired and odd phased
cases of `prop:pingpong`.
-/

noncomputable section

namespace HGM.PingPong

/-- An infinite-order projective image has exactly the same (infinite) order
as its linear lift. -/
theorem order_eq_of_image_infinite {G P : Type*} [Group G] [Group P]
    (π : G →* P) (g : G) (hg : ¬ IsOfFinOrder (π g)) :
    orderOf g = orderOf (π g) := by
  have hginf : ¬ IsOfFinOrder g := fun h => hg (π.isOfFinOrder h)
  rw [orderOf_eq_zero hginf, orderOf_eq_zero hg]

/-- A linear relation of the same length as the projective order is the
least positive relation of the linear lift. -/
theorem order_eq_of_image_order_and_power {G P : Type*} [Group G] [Group P]
    (π : G →* P) (g : G) (n : ℕ) (hn : 0 < n)
    (hπ : orderOf (π g) = n) (hg : g ^ n = 1) : orderOf g = n := by
  apply (orderOf_eq_iff hn).mpr
  refine ⟨hg, ?_⟩
  intro k hkn hk0 hk
  apply ((orderOf_eq_iff hn).mp hπ).2 k hkn hk0
  rw [← map_pow, hk, map_one]

/-- Package the central-scalar identity together with the generic amalgam
isomorphism before specializing the ambient group. This keeps the proof of
the identity independent of a concrete sequence-space realization. -/
private def evenAntiperiod_linearEquiv_certified
    {G P : Type*} [Group G] [Group P] (π : G →* P) (u b z : G) (n : ℕ)
    (hfree : IsFreePair (π u) (π b)) (hu : ¬ IsOfFinOrder (π u))
    (hb : orderOf (π b) = n) (hbn : b ^ n = z)
    (hz2 : z ^ 2 = 1) (hz : z ≠ 1) (hzc : z ∈ Subgroup.center G)
    (K : Subgroup G) (hK : Subgroup.zpowers u ⊔ Subgroup.zpowers b = K) :
    { E : EvenAmalgam n ≃* K //
      ((E (Monoid.PushoutI.base (evenAmalgamMaps n)
        (Multiplicative.ofAdd (1 : ZMod 2)))) : G) = z } := by
  refine ⟨(evenAntiperiod_linearEquiv π u b z n hfree hu hb hbn hz2 hz hzc).trans
    (MulEquiv.subgroupCongr hK), ?_⟩
  change ((evenAntiperiod_linearEquiv π u b z n hfree hu hb hbn hz2 hz hzc
    (Monoid.PushoutI.base (evenAmalgamMaps n)
      (Multiplicative.ofAdd (1 : ZMod 2)))) : G) = z
  exact evenAntiperiod_linearEquiv_scalar π u b z n hfree hu hb hbn hz2 hz hzc

end HGM.PingPong

namespace HGM.Triple

open PingPong

/-- The actual-model linear and projective faithfulness conclusion of
`prop:pingpong` (c). -/
theorem oddPaired_linear_projective_faithful (T : Triple) (hodd : Odd T.d)
    (C : ConeSystems.OddPaired T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h) (hsep : C.Separated) :
    IsFreePair T.system.U T.system.B ∧
      Function.Injective (projectiveAction.comp
        (Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B).subtype) := by
  have hν : T.system.ν = -1 := by simpa [Triple.nu] using hodd.neg_one_pow (α := ℝ)
  exact ⟨(PingPong.oddPaired_linear_and_projective_faithful T.system hν C hsep).1,
    PingPong.oddPaired_A_B_projective_faithful T.system hν C hsep⟩

/-- The displayed linear isomorphism in `prop:pingpong` (c), in the actual model. -/
def oddPaired_linear_Z2_Z (T : Triple) (hodd : Odd T.d)
    (C : ConeSystems.OddPaired T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h) (hsep : C.Separated) :
    Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B) :=
  PingPong.oddPaired_Z2_Z_linearEquiv T.system
    (by simpa [Triple.nu] using hodd.neg_one_pow (α := ℝ)) C hsep

/-- The displayed projective isomorphism in `prop:pingpong` (c), in the actual model. -/
def oddPaired_projective_Z2_Z (T : Triple) (hodd : Odd T.d)
    (C : ConeSystems.OddPaired T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h) (hsep : C.Separated) :
    Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B)) :=
  PingPong.oddPaired_Z2_Z_projectiveEquiv T.system
    (by simpa [Triple.nu] using hodd.neg_one_pow (α := ℝ)) C hsep

/-- The linear and projective faithfulness assertion in `prop:pingpong` (a). -/
theorem evenPaired_linear_projective_faithful (T : Triple)
    (C : ConeSystems.EvenPaired T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ) :
    IsFreePair T.system.U T.system.B ∧
      Function.Injective (projectiveAction.comp
        (Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B).subtype) := by
  have h := T.evenPaired_projective_pingpong C
  have hcomp := injective_comp_cyclicLift_of_orders_eq projectiveAction T.system.U T.system.B
    h.1 (order_eq_of_image_infinite projectiveAction T.system.U h.2.1)
    (order_eq_of_image_infinite projectiveAction T.system.B h.2.2)
  refine ⟨injective_of_projective_injective _ _ hcomp, ?_⟩
  rw [generated_A_B_eq_generated_U_B T.system]
  exact injective_on_generated_of_comp_cyclicLift_injective _ _ _ hcomp

/-- The marked free-basis claim in `prop:pingpong` (a): the original pair
`A=UB,B` is itself a free pair of infinite-order generators. -/
theorem evenPaired_A_B_free (T : Triple)
    (C : ConeSystems.EvenPaired T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ) :
    IsFreePair T.system.A T.system.B ∧
      ¬ IsOfFinOrder T.system.A ∧ ¬ IsOfFinOrder T.system.B := by
  have hp := T.evenPaired_projective_pingpong C
  have hlin := (T.evenPaired_linear_projective_faithful C).1
  have hu : ¬ IsOfFinOrder T.system.U := fun h => hp.2.1 (projectiveAction.isOfFinOrder h)
  have hb : ¬ IsOfFinOrder T.system.B := fun h => hp.2.2 (projectiveAction.isOfFinOrder h)
  have hune : T.system.U ≠ 1 := by intro h; apply hu; rw [h]; exact IsOfFinOrder.one
  have hbne : T.system.B ≠ 1 := by intro h; apply hb; rw [h]; exact IsOfFinOrder.one
  rw [A_eq_U_mul_B T.system]
  refine ⟨freePair_mul_right T.system.U T.system.B hlin hu hb, ?_, hb⟩
  intro hfin
  exact not_isFreePair_of_finite_order_mul T.system.U T.system.B hune hbne hfin hlin

/-- The displayed linear `ℤ*ℤ` isomorphism in `prop:pingpong` (a). -/
def evenPaired_linear_Z_Z (T : Triple)
    (C : ConeSystems.EvenPaired T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ) :
    Monoid.CoprodI (Factors (Multiplicative ℤ) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B) := by
  have h := T.evenPaired_projective_pingpong C
  have hu := order_eq_of_image_infinite projectiveAction T.system.U h.2.1
  have hb := order_eq_of_image_infinite projectiveAction T.system.B h.2.2
  let eU : Multiplicative ℤ ≃* Subgroup.zpowers T.system.U := by
    change Multiplicative (ZMod 0) ≃* Subgroup.zpowers T.system.U
    exact (hu.trans (orderOf_eq_zero h.2.1)) ▸ cyclicFactorZModEquiv T.system.U
  let eB : Multiplicative ℤ ≃* Subgroup.zpowers T.system.B := by
    change Multiplicative (ZMod 0) ≃* Subgroup.zpowers T.system.B
    exact (hb.trans (orderOf_eq_zero h.2.2)) ▸ cyclicFactorZModEquiv T.system.B
  exact ((factorsFreeProductEquiv eU eB).trans
    (freeProductEquiv _ _ (T.evenPaired_linear_projective_faithful C).1)).trans
      (MulEquiv.subgroupCongr (generated_A_B_eq_generated_U_B T.system).symm)

/-- The linear claims in `prop:pingpong` (d), including the exact factor
orders and faithful projection, when the least shift period is even. -/
theorem oddFiniteOrder_linear_projective_faithful (T : Triple) {m : ℕ}
    (C : ConeSystems.OddFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.d m)
    (hsep : C.Separated) (heven : Even m) :
    IsFreePair T.system.U T.system.B ∧
      Function.Injective (projectiveAction.comp
        (Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B).subtype) ∧
      orderOf T.system.U = 2 ∧ orderOf T.system.B = m := by
  have hp := T.oddFiniteOrder_projective_pingpong C hsep
  have hν : T.system.ν = -1 := by simpa [Triple.nu] using C.dimension_odd.neg_one_pow (α := ℝ)
  have hu2 : T.system.U ^ 2 = 1 := by
    apply LinearEquiv.ext
    intro v
    change T.system.U (T.system.U v) = v
    exact T.system.U_involutive_of_odd hν v
  have hu := order_eq_of_image_order_and_power projectiveAction T.system.U 2 (by decide)
    hp.2.1 hu2
  have hBpow : T.system.B ^ m = 1 :=
    T.system.B_pow_eq_one_of_even_linearPeriod heven C.period
  have hb := order_eq_of_image_order_and_power projectiveAction T.system.B m C.period_pos hp.2.2 hBpow
  have hcomp := injective_comp_cyclicLift_of_orders_eq projectiveAction T.system.U T.system.B
    hp.1 (hu.trans hp.2.1.symm) (hb.trans hp.2.2.symm)
  refine ⟨injective_of_projective_injective _ _ hcomp, ?_, hu, hb⟩
  rw [generated_A_B_eq_generated_U_B T.system]
  exact injective_on_generated_of_comp_cyclicLift_injective _ _ _ hcomp

/-- The displayed linear `ℤ/2ℤ*ℤ/mℤ` isomorphism in `prop:pingpong` (d). -/
def oddFiniteOrder_linear_Z2_ZMod (T : Triple) {m : ℕ}
    (C : ConeSystems.OddFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.d m)
    (hsep : C.Separated) (heven : Even m) :
    Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod m))) ≃*
      ↥(Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B) := by
  have h := T.oddFiniteOrder_linear_projective_faithful C hsep heven
  let eU : Multiplicative (ZMod 2) ≃* Subgroup.zpowers T.system.U := by
    exact h.2.2.1 ▸ cyclicFactorZModEquiv T.system.U
  let eB : Multiplicative (ZMod m) ≃* Subgroup.zpowers T.system.B := by
    exact h.2.2.2 ▸ cyclicFactorZModEquiv T.system.B
  exact ((factorsFreeProductEquiv eU eB).trans (freeProductEquiv _ _ h.1)).trans
    (MulEquiv.subgroupCongr (generated_A_B_eq_generated_U_B T.system).symm)

/-- Powers of the signed shift lift an odd least antiperiod to a genuine
linear period. -/
theorem base_B_pow_of_odd_antiperiod (T : Triple) {n : ℕ}
    (C : ConeSystems.EvenFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ n)
    (hn : Odd n) : T.system.B ^ n = 1 :=
  T.system.B_pow_eq_one_of_odd_linearAntiperiod hn C.antiperiod

/-- An even antiperiod lifts to the central scalar `-I` in the linear group. -/
theorem base_B_pow_of_even_antiperiod (T : Triple) {n : ℕ}
    (C : ConeSystems.EvenFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ n)
    (hn : Even n) : T.system.B ^ n = LinearEquiv.neg ℝ :=
  T.system.B_pow_eq_neg_of_even_linearAntiperiod hn C.antiperiod

/-- The odd-antiperiod displayed isomorphism in `prop:base-group`. -/
def base_odd_antiperiod_linear_group (T : Triple) (hbase : T.Base) {n : ℕ}
    (C : ConeSystems.EvenFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ n) (hn : Odd n) :
    Monoid.CoprodI (Factors (Multiplicative ℤ) (Multiplicative (ZMod n))) ≃*
      ↥(Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B) := by
  have h := T.evenFiniteOrder_projective_pingpong hbase C
  exact (oddAntiperiod_linearEquiv projectiveAction T.system.U T.system.B n
    h.1 h.2.1 h.2.2 (T.base_B_pow_of_odd_antiperiod C hn)).trans
      (MulEquiv.subgroupCongr (generated_A_B_eq_generated_U_B T.system).symm)

/-- The concrete even-antiperiod equivalence with its scalar identity
retained as a certificate, specialized from the generic group statement. -/
private def base_even_antiperiod_linear_group_certified (T : Triple) (hbase : T.Base) {n : ℕ}
    (C : ConeSystems.EvenFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ n) (hn : Even n) :
    { E : EvenAmalgam n ≃* ↥(Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B) //
      ((E (Monoid.PushoutI.base (evenAmalgamMaps n)
        (Multiplicative.ofAdd (1 : ZMod 2)))) :
        (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)) = LinearEquiv.neg ℝ } := by
  have h := T.evenFiniteOrder_projective_pingpong hbase C
  let z : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace := LinearEquiv.neg ℝ
  have hz2 : z ^ 2 = 1 := SignedPowers.negEquiv_sq
  have hz : z ≠ 1 :=
    SignedPowers.negEquiv_ne_one_of_observation T.system.e T.system.c T.system.c_e
  have hzc : z ∈ Subgroup.center (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace) :=
    SignedPowers.negEquiv_mem_center
  exact PingPong.evenAntiperiod_linearEquiv_certified
    projectiveAction T.system.U T.system.B z n h.1 h.2.1 h.2.2
    (T.base_B_pow_of_even_antiperiod C hn) hz2 hz hzc _
    (generated_A_B_eq_generated_U_B T.system).symm

/-- The even-antiperiod displayed amalgamated-product isomorphism in
`prop:base-group`, with the common central element represented by `-I`. -/
def base_even_antiperiod_linear_group (T : Triple) (hbase : T.Base) {n : ℕ}
    (C : ConeSystems.EvenFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ n) (hn : Even n) :
    EvenAmalgam n ≃* ↥(Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B) :=
  (T.base_even_antiperiod_linear_group_certified hbase C hn).val

/-- Under the even-base isomorphism, the amalgamated involution is exactly
 the central linear scalar `-I`. -/
@[simp] theorem base_even_antiperiod_linear_group_scalar (T : Triple) (hbase : T.Base) {n : ℕ}
    (C : ConeSystems.EvenFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.system.φ n) (hn : Even n) :
    ((T.base_even_antiperiod_linear_group hbase C hn
      (Monoid.PushoutI.base (evenAmalgamMaps n) (Multiplicative.ofAdd (1 : ZMod 2)))) :
      (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)) = LinearEquiv.neg ℝ := by
  exact (T.base_even_antiperiod_linear_group_certified hbase C hn).property

end HGM.Triple
