import HGM.Extras.PuncturedSphere.ProjectiveRepresentation

/-! # Faithfulness on the actual order-two cone-point quotient -/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Projective

open HGM.PingPong

variable {G : Type*} [Group G]

def twoPowerCyclicHom (u : G) (hsq : u ^ 2 = 1) :
    Multiplicative (ZMod 2) →* Subgroup.zpowers u :=
  (cyclicPowerHom u 2 hsq).codRestrict _ (by
    intro x
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
    have hx : x = Multiplicative.ofAdd (k : ZMod 2) :=
      congrArg Multiplicative.ofAdd hk.symm
    rw [hx, cyclicPowerHom_int]
    exact ⟨k, rfl⟩)

def twoPowerCyclicEquiv (u : G) (hsq : u ^ 2 = 1) (ho : orderOf u = 2) :
    Multiplicative (ZMod 2) ≃* Subgroup.zpowers u :=
  MulEquiv.ofBijective (twoPowerCyclicHom u hsq) ⟨by
    intro x y hxy
    exact cyclicPowerHom_injective u 2 hsq ho (congrArg Subtype.val hxy), by
    rintro ⟨g, k, rfl⟩
    exact ⟨Multiplicative.ofAdd (k : ZMod 2),
      Subtype.ext (cyclicPowerHom_int u 2 hsq k)⟩⟩

def infinitePowerCyclicEquiv (b : G) (hb : ¬ IsOfFinOrder b) :
    Multiplicative ℤ ≃* Subgroup.zpowers b :=
  MulEquiv.ofBijective (intPowerCyclicHom b)
    ⟨intPowerCyclicHom_injective b hb, intPowerCyclicHom_surjective b⟩

def pairedProductHom (u b : G) (hsq : u ^ 2 = 1)
    (ho : orderOf u = 2) (hb : ¬ IsOfFinOrder b) :
    Generation.OrbifoldPresentation.Product →* G :=
  (cyclicLift u b).comp
    (factorsFreeProductEquiv (twoPowerCyclicEquiv u hsq ho)
      (infinitePowerCyclicEquiv b hb)).toMonoidHom

@[simp] theorem pairedProductHom_cone (u b : G) (hsq : u ^ 2 = 1)
    (ho : orderOf u = 2) (hb : ¬ IsOfFinOrder b) :
    pairedProductHom u b hsq ho hb Generation.OrbifoldPresentation.coneGenerator = u := by
  change cyclicPowerHom u 2 hsq (Multiplicative.ofAdd (1 : ZMod 2)) = u
  exact cyclicPowerHom_one u 2 hsq

@[simp] theorem pairedProductHom_infinity (u b : G) (hsq : u ^ 2 = 1)
    (ho : orderOf u = 2) (hb : ¬ IsOfFinOrder b) :
    pairedProductHom u b hsq ho hb Generation.OrbifoldPresentation.punctureGenerator = b := by
  change b ^ (1 : ℤ) = b
  exact zpow_one b

theorem pairedProductHom_injective (u b : G) (hsq : u ^ 2 = 1)
    (ho : orderOf u = 2) (hb : ¬ IsOfFinOrder b) (hfree : IsFreePair u b) :
    Function.Injective (pairedProductHom u b hsq ho hb) :=
  hfree.comp (factorsFreeProductEquiv (twoPowerCyclicEquiv u hsq ho)
    (infinitePowerCyclicEquiv b hb)).injective

theorem coneProduct_hom_ext (f g : Generation.OrbifoldPresentation.Product →* G)
    (hc : f Generation.OrbifoldPresentation.coneGenerator =
      g Generation.OrbifoldPresentation.coneGenerator)
    (hInf : f Generation.OrbifoldPresentation.punctureGenerator =
      g Generation.OrbifoldPresentation.punctureGenerator) : f = g := by
  apply Monoid.CoprodI.ext_hom
  intro i
  cases i with
  | false =>
      apply MonoidHom.ext
      intro x
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
      have hx : x = (Multiplicative.ofAdd (1 : ZMod 2)) ^ k := by
        apply Multiplicative.toAdd.injective
        change x.toAdd = k • (1 : ZMod 2)
        simpa only [zsmul_eq_mul, mul_one] using hk.symm
      change f (Monoid.CoprodI.of x) = g (Monoid.CoprodI.of x)
      rw [hx]
      simp only [map_zpow]
      exact congrArg (fun y : G => y ^ k) hc
  | true =>
      exact MonoidHom.ext_mint hInf

/-- The representation of the genuine native cone-point group is faithful
when its reflection and infinity monodromies satisfy the paper's marked
free-product theorem, with exact orders two and infinity. -/
theorem coneRepresentationFromAB_injective_of_freePair (A B : G)
    (hsq : (A * B⁻¹) ^ 2 = 1) (ho : orderOf (A * B⁻¹) = 2)
    (hB : ¬ IsOfFinOrder B) (hfree : IsFreePair (A * B⁻¹) B) :
    Function.Injective (coneRepresentationFromAB A B hsq) := by
  let ψ := pairedProductHom (A * B⁻¹) B hsq ho hB
  have heq : (coneRepresentationFromAB A B hsq).comp coneQuotientEquiv.symm.toMonoidHom = ψ := by
    apply coneProduct_hom_ext
    · change coneRepresentationFromAB A B hsq
        (coneQuotientEquiv.symm Generation.OrbifoldPresentation.coneGenerator) = _
      have hc : coneQuotientEquiv.symm Generation.OrbifoldPresentation.coneGenerator =
          coneMeridian := by
        apply coneQuotientEquiv.injective
        rw [coneQuotientEquiv.apply_symm_apply, coneQuotientEquiv_meridian]
      rw [hc, coneRepresentationFromAB_meridian]
      exact (pairedProductHom_cone (A * B⁻¹) B hsq ho hB).symm
    · change coneRepresentationFromAB A B hsq
        (coneQuotientEquiv.symm Generation.OrbifoldPresentation.punctureGenerator) = _
      have hc : coneQuotientEquiv.symm Generation.OrbifoldPresentation.punctureGenerator =
          coneInfinity := by
        apply coneQuotientEquiv.injective
        rw [coneQuotientEquiv.apply_symm_apply, coneQuotientEquiv_infinity]
      rw [hc, coneRepresentationFromAB_infinity]
      exact (pairedProductHom_infinity (A * B⁻¹) B hsq ho hB).symm
  have hψ : Function.Injective ψ := pairedProductHom_injective _ _ _ _ _ hfree
  intro x y hxy
  apply coneQuotientEquiv.injective
  apply hψ
  have hx := DFunLike.congr_fun heq (coneQuotientEquiv x)
  have hy := DFunLike.congr_fun heq (coneQuotientEquiv y)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply] at hx hy
  exact hx.symm.trans (hxy.trans hy)

section Reversible

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {S : Reversible.System V}

/-- The paper's odd separated paired-table conclusion, with its actual
native marked orbifold source. The order-two relation is derived from
the checked reflection order, rather than assumed. -/
theorem oddPaired_cone_representation_faithful (hν : S.ν = -1)
    (C : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h) (hsep : C.Separated) :
    ∃ hsq : (S.A * S.B⁻¹) ^ 2 = 1,
      Function.Injective (coneRepresentationFromAB S.A S.B hsq) := by
  have h := Reversible.oddPaired_linear_projective_faithful S hν C hsep
  have hu : S.A * S.B⁻¹ = S.U := by rw [A_eq_U_mul_B S, mul_inv_cancel_right]
  have ho : orderOf (S.A * S.B⁻¹) = 2 := by
    rw [hu]
    exact h.2.2.1
  have hsq : (S.A * S.B⁻¹) ^ 2 = 1 := by
    rw [← ho]
    exact pow_orderOf_eq_one _
  refine ⟨hsq, coneRepresentationFromAB_injective_of_freePair _ _ hsq ho h.2.2.2 ?_⟩
  rw [hu]
  exact h.1

end Reversible

end HGM.Extras.PuncturedSphere.Projective
