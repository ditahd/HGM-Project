import HGM.Monoid.Systems.Iterates
import HGM.Monoid.Systems.SequencesCyclicity
import HGM.Core.FreeGroups.PingPongLinear
import HGM.Core.Reversible.BaseGroup
import HGM.Core.Reversible.Consequences

/-!
# Groups of phased tables for arbitrary Standing reversible linear systems

These are the generic statements `prop:phased-pingpong`, `prop:base-group`,
and the common group conclusion of `cor:phased-groups` in Part I.
The parity of the system is stated by its type `ν`; no parity assumption
on an independently supplied dimension index is used.
-/

noncomputable section

namespace HGM.Reversible

open HGM.PingPong

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The spectral exclusion in Standing rules out antiperiod one. -/
theorem Standing.antiperiod_gt_one {S : System V} (hS : Standing S)
    {n : ℕ} (hn : 0 < n)
    (hanti : S.X.toLinearMap ^ n = -LinearMap.id) : 1 < n := by
  by_contra hnot
  have hn1 : n = 1 := by omega
  have hXe : S.X S.e = -S.e := by
    have he := congrArg (fun F : V →ₗ[ℝ] V => F S.e) hanti
    simpa only [hn1, pow_one, LinearMap.neg_apply, LinearMap.id_apply] using he
  apply S.e_ne_zero
  apply hS.shift_add_bijective.1
  simp only [hXe, add_neg_cancel, map_zero, add_zero]

/-- For orthogonal Standing systems of dimension greater than one, any
positive shift period is at least three. -/
theorem Standing.orthogonal_period_ge_three {S : System V} (hS : Standing S)
    (hν : S.ν = -1) (hd : 1 < Module.finrank ℝ V)
    {m : ℕ} (hm : 0 < m)
    (hperiod : S.X.toLinearMap ^ m = LinearMap.id) : 3 ≤ m := by
  by_contra hn
  have hm12 : m = 1 ∨ m = 2 := by omega
  have hX2 : ∀ v : V, S.X (S.X v) = v := by
    rcases hm12 with hm1 | hm2
    · have hX : ∀ v : V, S.X v = v := by
        intro v
        have hv := congrArg (fun F : V →ₗ[ℝ] V => F v) hperiod
        simpa only [hm1, pow_one, LinearMap.id_apply] using hv
      intro v
      rw [hX, hX]
    · intro v
      have hv := congrArg (fun F : V →ₗ[ℝ] V => F v) hperiod
      simpa only [hm2, pow_two, Module.End.mul_apply, LinearMap.id_apply] using hv
  have hX : ∀ v : V, S.X v = v := by
    intro v
    apply Eq.symm
    apply hS.shift_add_bijective.1
    change v + S.X v = S.X v + S.X (S.X v)
    rw [hX2]
    exact add_comm v (S.X v)
  have hAe : S.A S.e = S.e := by
    rw [S.A_apply, hX, S.U_e, hν, neg_one_smul, neg_neg]
  have hdim := S.finrank_eq_one_of_cyclic_fixed hS.reduced.cyclic_A hAe
  omega

/-- Projective phased ping-pong in symplectic type, with exact cyclic orders. -/
theorem symplecticPhased_projective_pingpong (S : System V) (hS : Standing S)
    {n : ℕ} (C : SymplecticPhasedTable S n) :
    IsFreePair (projectiveAction S.U) (projectiveAction S.B) ∧
      ¬ IsOfFinOrder (projectiveAction S.U) ∧
      orderOf (projectiveAction S.B) = n :=
  evenPhased_isFreePair S C (hS.antiperiod_gt_one C.antiperiod_pos C.antiperiod)

/-- Projective phased ping-pong in orthogonal type. -/
theorem orthogonalPhased_projective_pingpong (S : System V) (hS : Standing S)
    (hν : S.ν = -1) (hd : 1 < Module.finrank ℝ V)
    {m : ℕ} (C : OrthogonalFiniteOrderTable S m) (hsep : C.Disjoint) :
    IsFreePair (projectiveAction S.U) (projectiveAction S.B) ∧
      orderOf (projectiveAction S.U) = 2 ∧
      orderOf (projectiveAction S.B) = m :=
  oddPhased_isFreePair S hν C.toLegacy (C.toLegacy_separated hsep)
    (hS.orthogonal_period_ge_three hν hd C.period_pos C.period)

/-- The projective group in symplectic type is `ℤ * ℤ/nℤ`. -/
def symplecticPhased_projective_group (S : System V) (hS : Standing S)
    {n : ℕ} (C : SymplecticPhasedTable S n) :
    Monoid.CoprodI (Factors (Multiplicative ℤ) (Multiplicative (ZMod n))) ≃*
      ↥(Subgroup.zpowers (projectiveAction S.U) ⊔
        Subgroup.zpowers (projectiveAction S.B)) := by
  have h := symplecticPhased_projective_pingpong S hS C
  let eU : Multiplicative ℤ ≃* Subgroup.zpowers (projectiveAction S.U) := by
    change Multiplicative (ZMod 0) ≃* Subgroup.zpowers (projectiveAction S.U)
    exact (orderOf_eq_zero h.2.1) ▸ cyclicFactorZModEquiv (projectiveAction S.U)
  let eB : Multiplicative (ZMod n) ≃* Subgroup.zpowers (projectiveAction S.B) :=
    h.2.2 ▸ cyclicFactorZModEquiv (projectiveAction S.B)
  exact (factorsFreeProductEquiv eU eB).trans (freeProductEquiv _ _ h.1)

/-- The projective group in orthogonal type is `ℤ/2ℤ * ℤ/mℤ`. -/
def orthogonalPhased_projective_group (S : System V) (hS : Standing S)
    (hν : S.ν = -1) (hd : 1 < Module.finrank ℝ V)
    {m : ℕ} (C : OrthogonalFiniteOrderTable S m) (hsep : C.Disjoint) :
    Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod m))) ≃*
      ↥(Subgroup.zpowers (projectiveAction S.U) ⊔
        Subgroup.zpowers (projectiveAction S.B)) := by
  have h := orthogonalPhased_projective_pingpong S hS hν hd C hsep
  let eU : Multiplicative (ZMod 2) ≃* Subgroup.zpowers (projectiveAction S.U) :=
    h.2.1 ▸ cyclicFactorZModEquiv (projectiveAction S.U)
  let eB : Multiplicative (ZMod m) ≃* Subgroup.zpowers (projectiveAction S.B) :=
    h.2.2 ▸ cyclicFactorZModEquiv (projectiveAction S.B)
  exact (factorsFreeProductEquiv eU eB).trans (freeProductEquiv _ _ h.1)

/-- An even orthogonal period gives the same free product in the linear
group, and the projection of the actual `A,B` group is faithful. -/
theorem orthogonalPhased_linear_projective_faithful (S : System V) (hS : Standing S)
    (hν : S.ν = -1) (hd : 1 < Module.finrank ℝ V)
    {m : ℕ} (C : OrthogonalFiniteOrderTable S m) (hsep : C.Disjoint) (heven : Even m) :
    IsFreePair S.U S.B ∧
      Function.Injective (projectiveAction.comp
        (Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B).subtype) ∧
      orderOf S.U = 2 ∧ orderOf S.B = m := by
  have hp := orthogonalPhased_projective_pingpong S hS hν hd C hsep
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

/-- The linear group for an even orthogonal period is `ℤ/2ℤ * ℤ/mℤ`. -/
def orthogonalPhased_linear_group (S : System V) (hS : Standing S)
    (hν : S.ν = -1) (hd : 1 < Module.finrank ℝ V)
    {m : ℕ} (C : OrthogonalFiniteOrderTable S m) (hsep : C.Disjoint) (heven : Even m) :
    Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod m))) ≃*
      ↥(Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B) := by
  have h := orthogonalPhased_linear_projective_faithful S hS hν hd C hsep heven
  let eU : Multiplicative (ZMod 2) ≃* Subgroup.zpowers S.U :=
    h.2.2.1 ▸ cyclicFactorZModEquiv S.U
  let eB : Multiplicative (ZMod m) ≃* Subgroup.zpowers S.B :=
    h.2.2.2 ▸ cyclicFactorZModEquiv S.B
  exact ((factorsFreeProductEquiv eU eB).trans (freeProductEquiv _ _ h.1)).trans
    (MulEquiv.subgroupCongr (generated_A_B_eq_generated_U_B S).symm)

/-- The odd-antiperiod branch of the symplectic linear group classification. -/
def symplecticPhased_oddAntiperiod_group (S : System V) (hS : Standing S)
    {n : ℕ} (C : SymplecticPhasedTable S n) (hn : Odd n) :
    Monoid.CoprodI (Factors (Multiplicative ℤ) (Multiplicative (ZMod n))) ≃*
      ↥(Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B) := by
  have h := symplecticPhased_projective_pingpong S hS C
  exact (oddAntiperiod_linearEquiv projectiveAction S.U S.B n
    h.1 h.2.1 h.2.2 (S.B_pow_eq_one_of_odd_linearAntiperiod hn C.antiperiod)).trans
      (MulEquiv.subgroupCongr (generated_A_B_eq_generated_U_B S).symm)

/-- The even-antiperiod branch is the genuine central amalgam
`(ℤ × C₂) *_{C₂} C₂ₙ`. -/
def symplecticPhased_evenAntiperiod_group (S : System V) (hS : Standing S)
    {n : ℕ} (C : SymplecticPhasedTable S n) (hn : Even n) :
    EvenAmalgam n ≃* ↥(Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B) := by
  have h := symplecticPhased_projective_pingpong S hS C
  let z : V ≃ₗ[ℝ] V := LinearEquiv.neg ℝ
  have hz2 : z ^ 2 = 1 := SignedPowers.negEquiv_sq
  have hz : z ≠ 1 := SignedPowers.negEquiv_ne_one_of_observation S.e S.c S.c_e
  have hzc : z ∈ Subgroup.center (V ≃ₗ[ℝ] V) := SignedPowers.negEquiv_mem_center
  exact (evenAntiperiod_linearEquiv projectiveAction S.U S.B z n
    h.1 h.2.1 h.2.2 (S.B_pow_eq_neg_of_even_linearAntiperiod hn C.antiperiod)
      hz2 hz hzc).trans
      (MulEquiv.subgroupCongr (generated_A_B_eq_generated_U_B S).symm)

/-- The common involution of the amalgam is the actual central scalar `-I`. -/
@[simp] theorem symplecticPhased_evenAntiperiod_group_scalar
    (S : System V) (hS : Standing S) {n : ℕ}
    (C : SymplecticPhasedTable S n) (hn : Even n) :
    ((symplecticPhased_evenAntiperiod_group S hS C hn
      (Monoid.PushoutI.base (evenAmalgamMaps n) (Multiplicative.ofAdd (1 : ZMod 2)))) :
      (V ≃ₗ[ℝ] V)) = LinearEquiv.neg ℝ := by
  simp only [symplecticPhased_evenAntiperiod_group, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, evenAntiperiod_linearEquiv_scalar]

omit [FiniteDimensional ℝ V] in
/-- Standing excludes a vanishing rank-one correction. -/
theorem Standing.correction_ne_zero {S : System V} (hS : Standing S) : S.φ ≠ 0 := by
  intro hφ
  obtain ⟨v, hv⟩ := hS.shift_add_bijective.2 S.e
  change v + S.X v = S.e at hv
  have hzero : S.c (v + S.X v) = 0 := by
    have h := congrArg (fun F : V →ₗ[ℝ] ℝ => F (S.X v)) hφ
    simp only [S.φ_apply, S.h_X, LinearMap.zero_apply] at h
    rw [map_add]
    linarith
  rw [hv, S.c_e] at hzero
  norm_num at hzero

/-- The projective kernel of the actual `A,B` group has at most two
elements. In particular this supplies the last assertion of `prop:base-group`. -/
theorem Standing.projective_kernel_card_le_two {S : System V} (hS : Standing S) :
    let H := Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B
    Finite (projectiveAction.comp H.subtype).ker ∧
      Nat.card (projectiveAction.comp H.subtype).ker ≤ 2 := by
  dsimp only
  rw [generated_A_B_eq_generated_U_B S]
  apply rankOne_projective_kernel_card_le_two S hS.reduced.laurentCyclic
  intro hΩ
  apply hS.correction_ne_zero
  ext v
  have he := S.invariantForm_e_left hS.reduced.laurentCyclic v
  simpa only [hΩ, LinearMap.zero_apply] using he.symm

/-- The common conclusion of the product and first-lift cases of
`cor:phased-groups`: a disjoint table of least period `2n` gives exactly
`C₂ * C₂ₙ` in the original linear generators. -/
def phasedProduct_linear_group (S : System V) (hS : Standing S)
    (hν : S.ν = -1) (hd : 1 < Module.finrank ℝ V)
    {n : ℕ} (C : OrthogonalFiniteOrderTable S (2 * n)) (hsep : C.Disjoint) :
    Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n)))) ≃*
      ↥(Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B) :=
  orthogonalPhased_linear_group S hS hν hd C hsep (even_two_mul n)

end HGM.Reversible
