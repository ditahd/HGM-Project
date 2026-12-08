import HGM.Core.FreeGroups.PingPong
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The odd paired ping-pong realization

The geometric part of `prop:pingpong`(c). Positive shift powers use the
auxiliary interior, and negative powers use its reversal. In particular,
the proof does not require the union of those interiors to be shift invariant.
-/

noncomputable section

namespace HGM.PingPong

universe u v

open scoped Pointwise

/-- Forward transfers into a stable core, together with reversal, give all
nonzero powers into the union of that core and its reversal. -/
theorem reversible_split_zpow_transfer {G Ω : Type*} [Group G] [MulAction G Ω]
    (b e : G) {C Y : Set Ω}
    (hee : ∀ x : Ω, e • (e • x) = x)
    (heC : ∀ x ∈ C, e • x ∈ C)
    (hrb : ∀ x : Ω, e • (b • (e • x)) = b⁻¹ • x)
    (hbC : ∀ x ∈ C, b • x ∈ Y) (hbY : ∀ y ∈ Y, b • y ∈ Y)
    (k : ℤ) (hk : k ≠ 0) :
    ∀ x ∈ C, b ^ k • x ∈ Y ∪ e • Y := by
  have hiC : ∀ x ∈ C, b⁻¹ • x ∈ e • Y := by
    intro x hx
    rw [← hrb]
    exact ⟨b • (e • x), hbC _ (heC _ hx), rfl⟩
  have hiY : ∀ x ∈ e • Y, b⁻¹ • x ∈ e • Y := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← hrb, hee]
    exact ⟨b • y, hbY _ hy, rfl⟩
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact (hk rfl).elim
    | succ n =>
      intro x hx
      left
      change b ^ ((n + 1 : ℕ) : ℤ) • x ∈ Y
      rw [zpow_natCast]
      exact positive_power_transfer b hbC hbY n x hx
  | negSucc n =>
    intro x hx
    right
    simpa only [zpow_negSucc, ← inv_pow] using
      positive_power_transfer b⁻¹ hiC hiY n x hx

/-- Reversing an auxiliary domain preserves its disjointness from an
invariant central domain. -/
theorem disjoint_reversed_union {G Ω : Type*} [Group G] [MulAction G Ω]
    (e : G) {C Y : Set Ω} (hdis : Disjoint C Y)
    (hee : ∀ x : Ω, e • (e • x) = x)
    (heC : ∀ x ∈ C, e • x ∈ C) : Disjoint C (Y ∪ e • Y) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases hy with hy | ⟨y, hy, hxy⟩
  · exact Set.disjoint_left.mp hdis hx hy
  · have hc := heC x hx
    rw [← hxy, hee] at hc
    exact Set.disjoint_left.mp hdis hc hy

/-- The odd paired abstract action argument with a forward stable auxiliary
core. Its reversed part is needed only for inverse shift powers. -/
theorem odd_split_domains_isFreePair {G Ω : Type*} [Group G] [MulAction G Ω]
    (u b e : G) (C Y : Set Ω) (hC : C.Nonempty) (hY : Y.Nonempty)
    (hdis : Disjoint C Y) (hu2 : u ^ 2 = 1)
    (hee : ∀ x : Ω, e • (e • x) = x)
    (heC : ∀ x ∈ C, e • x ∈ C)
    (hrb : ∀ x : Ω, e • (b • (e • x)) = b⁻¹ • x)
    (hue : ∀ x : Ω, u • (e • x) = e • (u • x))
    (huY : ∀ y ∈ Y, u • y ∈ C)
    (hbC : ∀ x ∈ C, b • x ∈ Y) (hbY : ∀ y ∈ Y, b • y ∈ Y) :
    IsFreePair u b ∧ u ≠ 1 ∧ ¬ IsOfFinOrder b := by
  have hbinf := not_isOfFinOrder_of_positive_transfers b hC hdis hbC hbY
  have hune : u ≠ 1 := by
    intro hu
    obtain ⟨y, hy⟩ := hY
    have hc := huY y hy
    rw [hu, one_smul] at hc
    exact Set.disjoint_left.mp hdis hc hy
  refine ⟨?_, hune, hbinf⟩
  apply isFreePair_of_zpow_domains u b C (Y ∪ e • Y) hC
    (hY.mono Set.subset_union_left) (disjoint_reversed_union e hdis hee heC)
    (Or.inr (three_le_card_zpowers_of_infinite_order b hbinf))
  · intro k hk y hy
    rcases zpow_eq_one_or_self_of_square_one u hu2 k with h | h
    · exact (hk h).elim
    · rw [h]
      rcases hy with hy | ⟨z, hz, rfl⟩
      · exact huY y hy
      · rw [hue]
        exact heC _ (huY _ hz)
  · intro k hk
    apply reversible_split_zpow_transfer b e hee heC hrb hbC hbY k
    intro he
    exact hk (by simp [he])

/-- The same ping-pong action proves injectivity before passing to a
quotient, provided the rank-one generator is already an involution there.
This proves faithfulness of the passage from the generated linear group to
its projective image. -/
theorem injective_comp_cyclicLift_of_odd_split_domains
    {G P Ω : Type*} [Group G] [Group P] [MulAction P Ω]
    (π : G →* P) (u b : G) (e : P) (C Y : Set Ω)
    (hC : C.Nonempty) (hY : Y.Nonempty) (hdis : Disjoint C Y)
    (hu2 : u ^ 2 = 1)
    (hee : ∀ x : Ω, e • (e • x) = x)
    (heC : ∀ x ∈ C, e • x ∈ C)
    (hrb : ∀ x : Ω, e • (π b • (e • x)) = (π b)⁻¹ • x)
    (hue : ∀ x : Ω, π u • (e • x) = e • (π u • x))
    (huY : ∀ y ∈ Y, π u • y ∈ C)
    (hbC : ∀ x ∈ C, π b • x ∈ Y) (hbY : ∀ y ∈ Y, π b • y ∈ Y) :
    Function.Injective (π.comp (cyclicLift u b)) := by
  have hbinf : ¬ IsOfFinOrder b := by
    intro hb
    exact not_isOfFinOrder_of_positive_transfers (π b) hC hdis hbC hbY
      (π.isOfFinOrder hb)
  have hlift := injective_lift_of_two_domains
    (π.comp (Subgroup.zpowers u).subtype) (π.comp (Subgroup.zpowers b).subtype)
    C (Y ∪ e • Y) hC (hY.mono Set.subset_union_left)
    (disjoint_reversed_union e hdis hee heC)
    (Or.inr (three_le_card_zpowers_of_infinite_order b hbinf))
  have huY' : ∀ y ∈ Y ∪ e • Y, π u • y ∈ C := by
    intro y hy
    rcases hy with hy | ⟨z, hz, rfl⟩
    · exact huY y hy
    · rw [hue]
      exact heC _ (huY _ hz)
  have hinj := hlift (by
      rintro ⟨a, k, rfl⟩ ha _ ⟨y, hy, rfl⟩
      rcases zpow_eq_one_or_self_of_square_one u hu2 k with h | h
      · exact (ha (Subtype.ext h)).elim
      · simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, h] using huY' y hy)
    (by
      rintro ⟨a, k, rfl⟩ ha _ ⟨x, hx, rfl⟩
      have hk : k ≠ 0 := by
        intro hk
        exact ha (Subtype.ext (by simp [hk]))
      simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, map_zpow] using
        reversible_split_zpow_transfer (π b) e hee heC hrb hbC hbY k hk x hx)
  have heq : π.comp (cyclicLift u b) = Monoid.CoprodI.lift
      (factorMaps (π.comp (Subgroup.zpowers u).subtype)
        (π.comp (Subgroup.zpowers b).subtype)) := by
    apply Monoid.CoprodI.ext_hom
    intro i
    ext x
    cases i <;> simp [cyclicLift, factorMaps]
  rw [heq]
  exact hinj

/-- An injective composite with the canonical free-product map is
injective on its generated subgroup. -/
theorem injective_on_generated_of_comp_cyclicLift_injective
    {G P : Type*} [Group G] [Group P] (π : G →* P) (u b : G)
    (h : Function.Injective (π.comp (cyclicLift u b))) :
    Function.Injective (π.comp (Subgroup.zpowers u ⊔ Subgroup.zpowers b).subtype) := by
  intro x y hxy
  have hx : (x : G) ∈ (cyclicLift u b).range := by
    rw [cyclicLift_range]
    exact x.property
  have hy : (y : G) ∈ (cyclicLift u b).range := by
    rw [cyclicLift_range]
    exact y.property
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b', hb⟩ := hy
  have hab : a = b' := h (by simpa only [MonoidHom.comp_apply, ha, hb] using hxy)
  exact Subtype.ext (ha.symm.trans ((congrArg (cyclicLift u b) hab).trans hb))

/-- Replacing each free factor by an isomorphic group gives an isomorphic
free product. -/
def factorsFreeProductEquiv {H K : Type u} {H' K' : Type v}
    [Group H] [Group K] [Group H'] [Group K']
    (eH : H ≃* H') (eK : K ≃* K') :
    Monoid.CoprodI (Factors H K) ≃* Monoid.CoprodI (Factors H' K') := by
  let e : ∀ i, Factors H K i ≃* Factors H' K' i
    | false => eH
    | true => eK
  let f : Monoid.CoprodI (Factors H K) →* Monoid.CoprodI (Factors H' K') :=
    Monoid.CoprodI.lift (fun i => Monoid.CoprodI.of.comp (e i).toMonoidHom)
  let g : Monoid.CoprodI (Factors H' K') →* Monoid.CoprodI (Factors H K) :=
    Monoid.CoprodI.lift (fun i => Monoid.CoprodI.of.comp (e i).symm.toMonoidHom)
  have hgf : g.comp f = MonoidHom.id _ := by
    apply Monoid.CoprodI.ext_hom
    intro i
    ext x
    simp [f, g]
  have hfg : f.comp g = MonoidHom.id _ := by
    apply Monoid.CoprodI.ext_hom
    intro i
    ext x
    simp [f, g]
  exact
    { toFun := f
      invFun := g
      left_inv := fun x => DFunLike.congr_fun hgf x
      right_inv := fun x => DFunLike.congr_fun hfg x
      map_mul' := f.map_mul }

/-- A cyclic subgroup has the standard cyclic group of the generator's
order as its isomorphism type, including the infinite-order case `ZMod 0`. -/
def cyclicFactorZModEquiv {G : Type*} [Group G] (g : G) :
    Multiplicative (ZMod (orderOf g)) ≃* Subgroup.zpowers g := by
  exact (Nat.card_zpowers g) ▸
    (zmodCyclicMulEquiv (G := Subgroup.zpowers g) inferInstance)

section InteriorRealization

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

/-- An invertible linear map carries interior transfer inclusions to
interior transfer inclusions. -/
theorem linearEquiv_interior_transfer (T : V ≃ₗ[ℝ] V) {C D : Set V}
    (h : ∀ v ∈ C, T v ∈ D) :
    ∀ v ∈ interior C, T v ∈ interior D :=
  T.toContinuousLinearEquiv.toHomeomorph.isOpenMap.mapsTo_interior h

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [T2Space V] [FiniteDimensional ℝ V] in
/-- Changing the sign of a linear representative leaves its projective
permutation unchanged. -/
theorem projectiveAction_neg (T : V ≃ₗ[ℝ] V) :
    projectiveAction (T.trans (LinearEquiv.neg ℝ)) = projectiveAction T := by
  ext p
  induction p using Projectivization.ind with
  | h v hv =>
    change Projectivization.mk ℝ (-(T v)) _ = Projectivization.mk ℝ (T v) _
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
    exact ⟨-1, by simp⟩

/-- Interior transfer, allowing the harmless sign of a linear lift. -/
theorem projectiveAction_interior_transfer (T : V ≃ₗ[ℝ] V) {C D : Set V}
    (h : ∀ v ∈ C, T v ∈ D) :
    ∀ p ∈ projectivize (interior C),
      projectiveAction T • p ∈ projectivize (interior D) := by
  intro p hp
  exact projectivize_smul_subset T (linearEquiv_interior_transfer T h) ⟨p, hp, rfl⟩

/-- A transfer up to a minus sign is an ordinary projective transfer. -/
theorem projectiveAction_interior_transfer_neg (T : V ≃ₗ[ℝ] V) {C D : Set V}
    (h : ∀ v ∈ C, -(T v) ∈ D) :
    ∀ p ∈ projectivize (interior C),
      projectiveAction T • p ∈ projectivize (interior D) := by
  simpa only [projectiveAction_neg] using
    projectiveAction_interior_transfer (T.trans (LinearEquiv.neg ℝ)) h

/-- `prop:pingpong`(c) for a separated odd paired cone system in its
finite-dimensional rank-one realization. The canonical map from the free
product of the actual projective cyclic subgroups is injective; the first
generator is nontrivial involutive and the second has infinite order. -/
theorem oddPaired_pingpong (S : RankOneSystem V) (hν : S.ν = -1)
    (T : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) (hsep : T.Separated) :
    (IsFreePair (projectiveAction S.U) (projectiveAction S.B) ∧
      projectiveAction S.U ≠ 1 ∧ ¬ IsOfFinOrder (projectiveAction S.B)) ∧
      Function.Injective (projectiveAction.comp (cyclicLift S.U S.B)) := by
  have hB : projectiveAction S.B = projectiveAction S.X := projectiveAction_neg S.X
  rw [hB]
  let C := projectivize (interior (T.C : Set V))
  let Y := projectivize (interior (T.Y : Set V))
  have hC : C.Nonempty :=
    projectivize_interior_nonempty T.C S.c (observation_ne_zero S) T.c_C hsep.1
  have hbC : ∀ p ∈ C, projectiveAction S.X • p ∈ Y :=
    projectiveAction_interior_transfer S.X T.X_C
  have hY : Y.Nonempty := by
    obtain ⟨p, hp⟩ := hC
    exact ⟨_, hbC p hp⟩
  have hee : ∀ p : Projectivization ℝ V,
      projectiveAction S.E • (projectiveAction S.E • p) = p := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk ℝ (S.E (S.E v)) _ = Projectivization.mk ℝ v hv
      simp only [S.E_involutive]
  have hrb : ∀ p : Projectivization ℝ V,
      projectiveAction S.E • (projectiveAction S.X • (projectiveAction S.E • p)) =
        (projectiveAction S.X)⁻¹ • p := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk ℝ (S.E (S.X (S.E v))) _ =
        Projectivization.mk ℝ (S.X.symm v) _
      simp only [S.reverse]
  have hue : ∀ p : Projectivization ℝ V,
      projectiveAction S.U • (projectiveAction S.E • p) =
        projectiveAction S.E • (projectiveAction S.U • p) := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk ℝ (S.U (S.E v)) _ =
        Projectivization.mk ℝ (S.E (S.U v)) _
      simp only [S.E_U_commute_of_odd hν]
  have hu : S.U ^ 2 = 1 := by
    ext v
    change S.U (S.U v) = v
    exact S.U_involutive_of_odd hν v
  have hu2 : (projectiveAction S.U) ^ 2 = 1 := by rw [← map_pow, hu, map_one]
  have heC : ∀ p ∈ C, projectiveAction S.E • p ∈ C :=
    projectiveAction_interior_transfer_neg S.E (fun v hv => T.negE_C hv)
  have huY : ∀ p ∈ Y, projectiveAction S.U • p ∈ C :=
    projectiveAction_interior_transfer_neg S.U T.negU_Y
  have hbY : ∀ p ∈ Y, projectiveAction S.X • p ∈ Y :=
    projectiveAction_interior_transfer S.X T.X_Y
  refine ⟨odd_split_domains_isFreePair (projectiveAction S.U) (projectiveAction S.X)
    (projectiveAction S.E) C Y hC hY (oddPaired_projective_domains_disjoint S T hsep)
    hu2 hee heC hrb hue huY hbC hbY, ?_⟩
  apply injective_comp_cyclicLift_of_odd_split_domains projectiveAction S.U S.B
    (projectiveAction S.E) C Y hC hY (oddPaired_projective_domains_disjoint S T hsep)
    hu hee heC
  · simpa only [hB] using hrb
  · exact hue
  · exact huY
  · simpa only [hB] using hbC
  · simpa only [hB] using hbY

/-- The projective free product in `prop:pingpong`(c). -/
theorem oddPaired_isFreePair (S : RankOneSystem V) (hν : S.ν = -1)
    (T : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) (hsep : T.Separated) :
    IsFreePair (projectiveAction S.U) (projectiveAction S.B) ∧
      projectiveAction S.U ≠ 1 ∧ ¬ IsOfFinOrder (projectiveAction S.B) :=
  (oddPaired_pingpong S hν T hsep).1

/-- The linear free product and faithful projective action in
`prop:pingpong`(c), together with the orders of both cyclic factors. -/
theorem oddPaired_linear_and_projective_faithful (S : RankOneSystem V) (hν : S.ν = -1)
    (T : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) (hsep : T.Separated) :
    IsFreePair S.U S.B ∧
      Function.Injective
        (projectiveAction.comp (Subgroup.zpowers S.U ⊔ Subgroup.zpowers S.B).subtype) ∧
      orderOf S.U = 2 ∧ orderOf (projectiveAction S.U) = 2 ∧
      ¬ IsOfFinOrder S.B ∧ ¬ IsOfFinOrder (projectiveAction S.B) := by
  have h := oddPaired_pingpong S hν T hsep
  have hu : S.U ^ 2 = 1 := by
    ext v
    change S.U (S.U v) = v
    exact S.U_involutive_of_odd hν v
  have huπ : (projectiveAction S.U) ^ 2 = 1 := by rw [← map_pow, hu, map_one]
  refine ⟨injective_of_projective_injective _ _ h.2,
    injective_on_generated_of_comp_cyclicLift_injective _ _ _ h.2,
    orderOf_eq_prime hu ?_, orderOf_eq_prime huπ h.1.2.1, ?_, h.1.2.2⟩
  · intro huone
    exact h.1.2.1 (by rw [huone, map_one])
  · intro hbfin
    exact h.1.2.2 (projectiveAction.isOfFinOrder hbfin)

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [T2Space V] [FiniteDimensional ℝ V] in
/-- The two generating pairs in `prop:pingpong` generate the same linear
subgroup, by the rank-one relation `A=UB`. -/
theorem generated_A_B_eq_generated_U_B (S : RankOneSystem V) :
    Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B =
      Subgroup.zpowers S.U ⊔ Subgroup.zpowers S.B := by
  have hU : S.U = S.A * S.B⁻¹ := by rw [A_eq_U_mul_B S, mul_inv_cancel_right]
  apply le_antisymm
  · apply sup_le
    · apply Subgroup.zpowers_le.mpr
      rw [A_eq_U_mul_B S]
      exact (Subgroup.zpowers S.U ⊔ Subgroup.zpowers S.B).mul_mem
        (Subgroup.mem_sup_left (Subgroup.mem_zpowers S.U))
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers S.B))
    · exact le_sup_right
  · apply sup_le
    · apply Subgroup.zpowers_le.mpr
      rw [hU]
      exact (Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B).mul_mem
        (Subgroup.mem_sup_left (Subgroup.mem_zpowers S.A))
        ((Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B).inv_mem
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers S.B)))
    · exact le_sup_right

/-- The subgroup generated by the manuscript pair `A,B` embeds into the
projective group in the separated odd paired case. -/
theorem oddPaired_A_B_projective_faithful (S : RankOneSystem V) (hν : S.ν = -1)
    (T : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) (hsep : T.Separated) :
    Function.Injective
      (projectiveAction.comp (Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B).subtype) := by
  rw [generated_A_B_eq_generated_U_B S]
  exact (oddPaired_linear_and_projective_faithful S hν T hsep).2.1

/-- The explicit free-product isomorphism onto the linear subgroup
generated by `A,B`, with factors the actual cyclic groups of `U,B`.
Their orders are two and infinity by
`oddPaired_linear_and_projective_faithful`. -/
def oddPaired_linearFreeProductEquiv (S : RankOneSystem V) (hν : S.ν = -1)
    (T : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) (hsep : T.Separated) :
    Monoid.CoprodI (Factors (Subgroup.zpowers S.U) (Subgroup.zpowers S.B)) ≃*
      ↥(Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B) :=
  (freeProductEquiv S.U S.B
    (oddPaired_linear_and_projective_faithful S hν T hsep).1).trans
      (MulEquiv.subgroupCongr (generated_A_B_eq_generated_U_B S).symm)

/-- The displayed `ℤ/2ℤ * ℤ` isomorphism in `prop:pingpong`(c) for the
linear subgroup generated by `A,B`. -/
def oddPaired_Z2_Z_linearEquiv (S : RankOneSystem V) (hν : S.ν = -1)
    (T : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) (hsep : T.Separated) :
    Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B) := by
  have h := oddPaired_linear_and_projective_faithful S hν T hsep
  let eU : Multiplicative (ZMod 2) ≃* Subgroup.zpowers S.U := by
    exact h.2.2.1 ▸ cyclicFactorZModEquiv S.U
  let eB : Multiplicative ℤ ≃* Subgroup.zpowers S.B := by
    change Multiplicative (ZMod 0) ≃* Subgroup.zpowers S.B
    exact (orderOf_eq_zero h.2.2.2.2.1) ▸ cyclicFactorZModEquiv S.B
  exact (factorsFreeProductEquiv eU eB).trans (oddPaired_linearFreeProductEquiv S hν T hsep)

/-- The displayed `ℤ/2ℤ * ℤ` isomorphism for the projective subgroup
generated by the two marked projective generators. -/
def oddPaired_Z2_Z_projectiveEquiv (S : RankOneSystem V) (hν : S.ν = -1)
    (T : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) (hsep : T.Separated) :
    Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers (projectiveAction S.U) ⊔
        Subgroup.zpowers (projectiveAction S.B)) := by
  have h := oddPaired_linear_and_projective_faithful S hν T hsep
  let eU : Multiplicative (ZMod 2) ≃* Subgroup.zpowers (projectiveAction S.U) := by
    exact h.2.2.2.1 ▸ cyclicFactorZModEquiv (projectiveAction S.U)
  let eB : Multiplicative ℤ ≃* Subgroup.zpowers (projectiveAction S.B) := by
    change Multiplicative (ZMod 0) ≃* Subgroup.zpowers (projectiveAction S.B)
    exact (orderOf_eq_zero h.2.2.2.2.2) ▸ cyclicFactorZModEquiv (projectiveAction S.B)
  exact (factorsFreeProductEquiv eU eB).trans
    (freeProductEquiv _ _ (oddPaired_isFreePair S hν T hsep).1)

end InteriorRealization

end HGM.PingPong
