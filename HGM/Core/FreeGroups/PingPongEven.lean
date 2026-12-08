import HGM.Core.FreeGroups.PingPongOdd

/-! # The even paired ping-pong realization

The stable cores of the two projective domains establish all positive powers;
reversal supplies all negative powers. This is the geometric argument of
`prop:pingpong` (a), with cyclicity stated explicitly for an abstract realization.
-/

noncomputable section

namespace HGM.PingPong

open scoped Pointwise

/-- The even design with stable central and auxiliary cores. -/
theorem even_split_domains_isFreePair {G Ω : Type*} [Group G] [MulAction G Ω]
    (u b e : G) (C Y : Set Ω) (hC : C.Nonempty) (hY : Y.Nonempty)
    (hdis : Disjoint (C ∪ e • C) (Y ∪ e • Y))
    (hee : ∀ x : Ω, e • (e • x) = x)
    (hru : ∀ x : Ω, e • (u • (e • x)) = u⁻¹ • x)
    (hrb : ∀ x : Ω, e • (b • (e • x)) = b⁻¹ • x)
    (huY : ∀ y ∈ Y, u • y ∈ C) (huEY : ∀ y ∈ Y, u • (e • y) ∈ C)
    (huC : ∀ x ∈ C, u • x ∈ C)
    (hbC : ∀ x ∈ C, b • x ∈ Y) (hbEC : ∀ x ∈ C, b • (e • x) ∈ Y)
    (hbY : ∀ y ∈ Y, b • y ∈ Y) :
    IsFreePair u b ∧ ¬ IsOfFinOrder u ∧ ¬ IsOfFinOrder b := by
  have hcore : Disjoint C Y := hdis.mono Set.subset_union_left Set.subset_union_left
  have huinf := not_isOfFinOrder_of_positive_transfers u hY hcore.symm huY huC
  have hbinf := not_isOfFinOrder_of_positive_transfers b hC hcore hbC hbY
  have heD (D : Set Ω) : ∀ x ∈ D ∪ e • D, e • x ∈ D ∪ e • D := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact Or.inr ⟨x, hx, rfl⟩
    · exact Or.inl (by simpa only [hee] using hy)
  refine ⟨?_, huinf, hbinf⟩
  apply isFreePair_of_zpow_domains u b (C ∪ e • C) (Y ∪ e • Y)
    (hC.mono Set.subset_union_left) (hY.mono Set.subset_union_left) hdis
    (Or.inl (three_le_card_zpowers_of_infinite_order u huinf))
  · intro k hk
    have hk0 : k ≠ 0 := by intro hz; exact hk (by simp [hz])
    have hf : ∀ y ∈ Y ∪ e • Y, u • y ∈ C := by
      rintro y (hy | ⟨z, hz, rfl⟩)
      · exact huY y hy
      · exact huEY z hz
    exact reversible_split_zpow_transfer u e hee (heD Y) hru hf huC k hk0
  · intro k hk
    have hk0 : k ≠ 0 := by intro hz; exact hk (by simp [hz])
    have hf : ∀ x ∈ C ∪ e • C, b • x ∈ Y := by
      rintro x (hx | ⟨z, hz, rfl⟩)
      · exact hbC x hx
      · exact hbEC z hz
    exact reversible_split_zpow_transfer b e hee (heD C) hrb hf hbY k hk0

section ProjectiveImages

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Projectivization commutes with unions. -/
theorem projectivize_union (C D : Set V) :
    projectivize (C ∪ D) = projectivize C ∪ projectivize D := by
  ext p
  constructor
  · rintro ⟨v, hv, hvC | hvD, hp⟩
    · exact Or.inl ⟨v, hv, hvC, hp⟩
    · exact Or.inr ⟨v, hv, hvD, hp⟩
  · rintro (⟨v, hv, hvC, hp⟩ | ⟨v, hv, hvD, hp⟩)
    · exact ⟨v, hv, Or.inl hvC, hp⟩
    · exact ⟨v, hv, Or.inr hvD, hp⟩

/-- A linear automorphism commutes with projective image formation. -/
theorem projectivize_image (T : V ≃ₗ[ℝ] V) (C : Set V) :
    projectivize (T '' C) = projectiveAction T • projectivize C := by
  ext p
  constructor
  · rintro ⟨_, hv, ⟨v, hvC, rfl⟩, hp⟩
    have hv0 : v ≠ 0 := T.map_ne_zero_iff.mp hv
    refine ⟨Projectivization.mk ℝ v hv0, ⟨v, hv0, hvC, rfl⟩, ?_⟩
    exact hp
  · rintro ⟨_, ⟨v, hv0, hvC, rfl⟩, rfl⟩
    exact ⟨T v, T.map_ne_zero_iff.mpr hv0, ⟨v, hvC, rfl⟩, rfl⟩

end ProjectiveImages

section InteriorRealization

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- `prop:pingpong` (a), in an abstract cyclic rank-one realization.
Both projective generators have infinite order and their marked free-product
map is injective. -/
theorem evenPaired_isFreePair (S : RankOneSystem V)
    (T : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ) (hcyc : Companion.Cyclic S.A.toLinearMap S.e) :
    IsFreePair (projectiveAction S.U) (projectiveAction S.B) ∧
      ¬ IsOfFinOrder (projectiveAction S.U) ∧ ¬ IsOfFinOrder (projectiveAction S.B) := by
  have hB : projectiveAction S.B = projectiveAction S.X := projectiveAction_neg S.X
  rw [hB]
  let C := projectivize (interior (T.C : Set V))
  let Y := projectivize (interior (T.Y : Set V))
  have hA : S.A.toLinearMap = -S.U.toLinearMap.comp S.X.toLinearMap := by
    ext v
    rfl
  have hints := T.interior_nonempty
    S.X.toContinuousLinearEquiv.toHomeomorph.isOpenMap (by
      rw [← hA]
      exact hcyc)
  have hC : C.Nonempty := projectivize_interior_nonempty T.C S.c
    (observation_ne_zero S) T.c_C hints.1
  have hY : Y.Nonempty := projectivize_interior_nonempty T.Y S.c
    (observation_ne_zero S) T.c_Y hints.2
  have hdis : Disjoint (C ∪ projectiveAction S.E • C)
      (Y ∪ projectiveAction S.E • Y) := by
    simpa only [reversedInterior, projectivize_union, projectivize_image] using
      evenPaired_projective_domains_disjoint S T
  have hee : ∀ p : Projectivization ℝ V,
      projectiveAction S.E • (projectiveAction S.E • p) = p := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk ℝ (S.E (S.E v)) _ = Projectivization.mk ℝ v hv
      simp only [S.E_involutive]
  have hru : ∀ p : Projectivization ℝ V,
      projectiveAction S.E • (projectiveAction S.U • (projectiveAction S.E • p)) =
        (projectiveAction S.U)⁻¹ • p := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk ℝ (S.E (S.U (S.E v))) _ =
        Projectivization.mk ℝ (S.U.symm v) _
      simp only [S.E_U_E]
  have hrb : ∀ p : Projectivization ℝ V,
      projectiveAction S.E • (projectiveAction S.X • (projectiveAction S.E • p)) =
        (projectiveAction S.X)⁻¹ • p := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk ℝ (S.E (S.X (S.E v))) _ =
        Projectivization.mk ℝ (S.X.symm v) _
      simp only [S.reverse]
  apply even_split_domains_isFreePair (projectiveAction S.U) (projectiveAction S.X)
    (projectiveAction S.E) C Y hC hY hdis hee hru hrb
  · exact projectiveAction_interior_transfer_neg S.U T.negU_Y
  · intro p hp
    have hm : S.E.trans S.U = S.U * S.E := rfl
    have ht := projectiveAction_interior_transfer (S.E.trans S.U) T.UE_Y p hp
    rw [hm, map_mul, mul_smul] at ht
    exact ht
  · exact projectiveAction_interior_transfer S.U T.U_C
  · exact projectiveAction_interior_transfer S.X T.X_C
  · intro p hp
    have hm : S.E.trans S.X = S.X * S.E := rfl
    have ht := projectiveAction_interior_transfer (S.E.trans S.X) T.XE_C p hp
    rw [hm, map_mul, mul_smul] at ht
    exact ht
  · exact projectiveAction_interior_transfer S.X T.X_Y

end InteriorRealization

end HGM.PingPong
