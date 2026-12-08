import HGM.Core.Reversible.BasePresentation

/-! # The Nielsen change from `(U,B)` to `(UB,B)`

The change of free basis used in `prop:pingpong` (a) is an explicit
automorphism of the free product of two infinite cyclic groups.
-/

noncomputable section

namespace HGM.PingPong

open Monoid

abbrev IntFreeProduct := CoprodI (Factors (Multiplicative ℤ) (Multiplicative ℤ))

def intPairLift {G : Type*} [Group G] (u b : G) : IntFreeProduct →* G :=
  CoprodI.lift (factorMaps (zpowersHom G u) (zpowersHom G b))

def intFreeU : IntFreeProduct := CoprodI.of (i := false) (Multiplicative.ofAdd (1 : ℤ))
def intFreeB : IntFreeProduct := CoprodI.of (i := true) (Multiplicative.ofAdd (1 : ℤ))

@[simp] theorem intPairLift_U {G : Type*} [Group G] (u b : G) : intPairLift u b intFreeU = u := by
  simp only [intPairLift, intFreeU, CoprodI.lift_of, factorMaps]
  change u ^ (1 : ℤ) = u
  exact zpow_one u

@[simp] theorem intPairLift_B {G : Type*} [Group G] (u b : G) : intPairLift u b intFreeB = b := by
  simp only [intPairLift, intFreeB, CoprodI.lift_of, factorMaps]
  change b ^ (1 : ℤ) = b
  exact zpow_one b

/-- Homomorphisms from the two infinite cyclic free factors are determined
by the two marked generators. -/
theorem intFreeProduct_hom_ext {G : Type*} [Group G] (f g : IntFreeProduct →* G)
    (hu : f intFreeU = g intFreeU) (hb : f intFreeB = g intFreeB) : f = g := by
  apply CoprodI.ext_hom
  intro i
  cases i
  · exact MonoidHom.ext_mint hu
  · exact MonoidHom.ext_mint hb

/-- An explicit Nielsen automorphism, sending `(u,b)` to `(ub,b)`. -/
def nielsen : IntFreeProduct ≃* IntFreeProduct := by
  let f := intPairLift (intFreeU * intFreeB) intFreeB
  let g := intPairLift (intFreeU * intFreeB⁻¹) intFreeB
  have hgf : g.comp f = MonoidHom.id _ := by
    apply intFreeProduct_hom_ext
    · simp [f, g]
    · simp [f, g]
  have hfg : f.comp g = MonoidHom.id _ := by
    apply intFreeProduct_hom_ext
    · simp [f, g]
    · simp [f, g]
  exact
    { toFun := f
      invFun := g
      left_inv := fun x => DFunLike.congr_fun hgf x
      right_inv := fun x => DFunLike.congr_fun hfg x
      map_mul' := f.map_mul }

 theorem intPairLift_mul {G : Type*} [Group G] (u b : G) :
    intPairLift (u * b) b = (intPairLift u b).comp nielsen.toMonoidHom := by
  apply intFreeProduct_hom_ext
  · simp [nielsen]
  · simp [nielsen]

/-- The standard marked map from the two copies of `ℤ` is faithful when the
cyclic factors are free and both generators have infinite order. -/
theorem intPairLift_injective_of_freePair {G : Type*} [Group G] (u b : G)
    (hfree : IsFreePair u b) (hu : ¬ IsOfFinOrder u) (hb : ¬ IsOfFinOrder b) :
    Function.Injective (intPairLift u b) := by
  let eU : Multiplicative ℤ ≃* Subgroup.zpowers u := MulEquiv.ofBijective (intPowerCyclicHom u)
    ⟨intPowerCyclicHom_injective u hu, intPowerCyclicHom_surjective u⟩
  let eB : Multiplicative ℤ ≃* Subgroup.zpowers b := MulEquiv.ofBijective (intPowerCyclicHom b)
    ⟨intPowerCyclicHom_injective b hb, intPowerCyclicHom_surjective b⟩
  let E := factorsFreeProductEquiv eU eB
  have heq : intPairLift u b = (cyclicLift u b).comp E.toMonoidHom := by
    apply intFreeProduct_hom_ext
    · simp only [intPairLift, E, factorsFreeProductEquiv, eU, eB, intFreeU,
        intPowerCyclicHom, cyclicLift, factorMaps, MonoidHom.comp_apply, CoprodI.lift_of]
      rfl
    · simp only [intPairLift, E, factorsFreeProductEquiv, eU, eB, intFreeB,
        intPowerCyclicHom, cyclicLift, factorMaps, MonoidHom.comp_apply, CoprodI.lift_of]
      rfl
  rw [heq]
  exact hfree.comp E.injective

/-- Faithfulness of the marked `ℤ*ℤ` map implies faithfulness of the canonical
free product of its actual cyclic images. -/
theorem freePair_of_intPairLift_injective {G : Type*} [Group G] (u b : G)
    (h : Function.Injective (intPairLift u b)) : IsFreePair u b := by
  let q : IntFreeProduct →* CoprodI (Factors (Subgroup.zpowers u) (Subgroup.zpowers b)) :=
    CoprodI.lift (factorMaps ((CoprodI.of (i := false)).comp (intPowerCyclicHom u))
      ((CoprodI.of (i := true)).comp (intPowerCyclicHom b)))
  have hq : Function.Surjective q := by
    intro w
    induction w using CoprodI.induction_on with
    | one => exact ⟨1, q.map_one⟩
    | of i x =>
      cases i
      · obtain ⟨k, hk⟩ := intPowerCyclicHom_surjective u x
        refine ⟨CoprodI.of (i := false) k, ?_⟩
        simp only [q, CoprodI.lift_of, factorMaps, MonoidHom.comp_apply]
        exact congrArg (CoprodI.of (i := false)) hk
      · obtain ⟨k, hk⟩ := intPowerCyclicHom_surjective b x
        refine ⟨CoprodI.of (i := true) k, ?_⟩
        simp only [q, CoprodI.lift_of, factorMaps, MonoidHom.comp_apply]
        exact congrArg (CoprodI.of (i := true)) hk
    | mul x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨c, hc⟩ := hy
      exact ⟨a * c, by rw [q.map_mul, ha, hc]⟩
  have heq : (cyclicLift u b).comp q = intPairLift u b := by
    apply intFreeProduct_hom_ext
    · simp only [q, intFreeU, intPairLift, cyclicLift, factorMaps, intPowerCyclicHom,
        MonoidHom.comp_apply, CoprodI.lift_of]
      rfl
    · simp only [q, intFreeB, intPairLift, cyclicLift, factorMaps, intPowerCyclicHom,
        MonoidHom.comp_apply, CoprodI.lift_of]
      rfl
  intro x y hxy
  obtain ⟨a, ha⟩ := hq x
  obtain ⟨c, hc⟩ := hq y
  have hac : a = c := by
    apply h
    rw [← heq]
    simpa only [MonoidHom.comp_apply, ha, hc] using hxy
  exact ha.symm.trans ((congrArg q hac).trans hc)

/-- The precise change-of-basis assertion from `(U,B)` to `(A,B)=(UB,B)`. -/
theorem freePair_mul_right {G : Type*} [Group G] (u b : G)
    (hfree : IsFreePair u b) (hu : ¬ IsOfFinOrder u) (hb : ¬ IsOfFinOrder b) :
    IsFreePair (u * b) b := by
  apply freePair_of_intPairLift_injective
  rw [intPairLift_mul]
  exact (intPairLift_injective_of_freePair u b hfree hu hb).comp nielsen.injective

end HGM.PingPong
