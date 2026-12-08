import HGM.Core.FreeGroups.VirtuallyFree
import HGM.Monoid.Systems.GroupsPaired
import HGM.Monoid.Triples.FamiliesData
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.SemidirectProduct

/-! # The explicit index-two free kernel of C₂ * ℤ

The free generators are the two conjugates of the infinite generator.
An explicit swap semidirect product proves their independence and that
they exhaust the kernel; no free-subgroup witness is assumed.
-/

noncomputable section
namespace HGM.Core.VirtuallyFree

open HGM.PingPong Monoid.CoprodI

abbrev CTwo := Multiplicative (ZMod 2)
abbrev TwoFree := FreeGroup CTwo
abbrev CTwoInt := Monoid.CoprodI (Factors CTwo (Multiplicative ℤ))

def regularAut (b : CTwo) : MulAut TwoFree :=
  FreeGroup.freeGroupCongr (Equiv.mulLeft b)

@[simp] theorem regularAut_of (b x : CTwo) :
    regularAut b (FreeGroup.of x) = FreeGroup.of (b*x) := by
  simp [regularAut, FreeGroup.freeGroupCongr]

def swapAction : CTwo →* MulAut TwoFree where
  toFun := regularAut
  map_one' := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro x
    simp
  map_mul' b c := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro x
    simp [mul_assoc]

@[simp] theorem swapAction_of (b x : CTwo) :
    swapAction b (FreeGroup.of x) = FreeGroup.of (b*x) := regularAut_of b x

abbrev TwoCover := TwoFree ⋊[swapAction] CTwo

def finiteFactor : CTwo →* CTwoInt :=
  Monoid.CoprodI.of (M := Factors CTwo (Multiplicative ℤ)) (i := false)
def infiniteFactor : Multiplicative ℤ →* CTwoInt :=
  Monoid.CoprodI.of (M := Factors CTwo (Multiplicative ℤ)) (i := true)
def infiniteGenerator : CTwoInt := infiniteFactor (Multiplicative.ofAdd 1)

def coverFactorMaps : ∀ i, Factors CTwo (Multiplicative ℤ) i →* TwoCover :=
  factorMaps (SemidirectProduct.inr : CTwo →* TwoCover)
    ((SemidirectProduct.inl : TwoFree →* TwoCover).comp
      (zpowersHom TwoFree (FreeGroup.of 1)))

def toCover : CTwoInt →* TwoCover := Monoid.CoprodI.lift coverFactorMaps

@[simp] theorem toCover_finite (b : CTwo) :
    toCover (finiteFactor b) = SemidirectProduct.inr b := by
  exact Monoid.CoprodI.lift_of (M := Factors CTwo (Multiplicative ℤ))
    (i := false) coverFactorMaps b

@[simp] theorem toCover_infinite (z : Multiplicative ℤ) :
    toCover (infiniteFactor z) =
      SemidirectProduct.inl ((FreeGroup.of 1 : TwoFree)^z.toAdd) := by
  exact Monoid.CoprodI.lift_of (M := Factors CTwo (Multiplicative ℤ))
    (i := true) coverFactorMaps z

@[simp] theorem toCover_generator :
    toCover infiniteGenerator = SemidirectProduct.inl (FreeGroup.of 1) := by
  simp [infiniteGenerator]

def conjugateGenerator (b : CTwo) : CTwoInt :=
  finiteFactor b * infiniteGenerator * (finiteFactor b)⁻¹

def freeKernelMap : TwoFree →* CTwoInt := FreeGroup.lift conjugateGenerator

@[simp] theorem freeKernelMap_of (b : CTwo) :
    freeKernelMap (FreeGroup.of b) = conjugateGenerator b :=
  FreeGroup.lift_apply_of

theorem freeKernelMap_equivariant (b : CTwo) :
    freeKernelMap.comp (swapAction b).toMonoidHom =
      (MulAut.conj (finiteFactor b)).toMonoidHom.comp freeKernelMap := by
  apply FreeGroup.ext_hom
  intro x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    swapAction_of, freeKernelMap_of, MulAut.conj_apply]
  simp only [conjugateGenerator, map_mul, mul_inv_rev]
  group

def fromCover : TwoCover →* CTwoInt :=
  SemidirectProduct.lift freeKernelMap finiteFactor freeKernelMap_equivariant

@[simp] theorem fromCover_inl (w : TwoFree) :
    fromCover (SemidirectProduct.inl w) = freeKernelMap w :=
  SemidirectProduct.lift_inl _ _ _ _

@[simp] theorem fromCover_inr (b : CTwo) :
    fromCover (SemidirectProduct.inr b) = finiteFactor b :=
  SemidirectProduct.lift_inr _ _ _ _

theorem fromCover_toCover : fromCover.comp toCover = MonoidHom.id CTwoInt := by
  apply Monoid.CoprodI.ext_hom
  intro i
  cases i
  · ext b
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    change fromCover (toCover (finiteFactor b)) = finiteFactor b
    simp
  · apply (zpowersHom CTwoInt).symm.injective
    simp only [zpowersHom_symm_apply, MonoidHom.comp_apply, MonoidHom.id_apply]
    change fromCover (toCover infiniteGenerator) = infiniteGenerator
    simp [conjugateGenerator]

theorem toCover_fromCover : toCover.comp fromCover = MonoidHom.id TwoCover := by
  apply SemidirectProduct.hom_ext
  · apply FreeGroup.ext_hom
    intro b
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromCover_inl, freeKernelMap_of]
    simp only [conjugateGenerator, map_mul, map_inv, toCover_finite, toCover_generator]
    simpa only [swapAction_of, mul_one, map_inv] using
      (SemidirectProduct.inl_aut (φ := swapAction) b (FreeGroup.of 1)).symm
  · apply DFunLike.ext
    intro b
    change toCover (fromCover (SemidirectProduct.inr b)) = SemidirectProduct.inr b
    rw [fromCover_inr, toCover_finite]

def swapCoverEquiv : CTwoInt ≃* TwoCover :=
  MonoidHom.toMulEquiv toCover fromCover fromCover_toCover toCover_fromCover

def parity : CTwoInt →* CTwo := SemidirectProduct.rightHom.comp toCover
def indexTwoFreeKernel : Subgroup CTwoInt := parity.ker

theorem parity_finite (b : CTwo) : parity (finiteFactor b) = b := by
  simp [parity]

theorem parity_infinite (z : Multiplicative ℤ) : parity (infiniteFactor z) = 1 := by
  change SemidirectProduct.rightHom (toCover (infiniteFactor z)) = 1
  rw [toCover_infinite]
  exact SemidirectProduct.rightHom_inl _

theorem parity_surjective : Function.Surjective parity :=
  fun b => ⟨finiteFactor b, parity_finite b⟩

theorem indexTwoFreeKernel_index : indexTwoFreeKernel.index = 2 := by
  change parity.ker.index = 2
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr parity_surjective]
  calc
    Nat.card (⊤ : Subgroup CTwo) = Nat.card CTwo :=
      Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup CTwo) ≃* CTwo).toEquiv
    _ = 2 := by simp [CTwo, Nat.card_eq_fintype_card]

theorem indexTwoFreeKernel_finiteIndex : indexTwoFreeKernel.FiniteIndex := by
  change parity.ker.FiniteIndex
  infer_instance

def coverKernelEquiv : TwoFree ≃* (SemidirectProduct.rightHom : TwoCover →* CTwo).ker :=
  (MonoidHom.ofInjective SemidirectProduct.inl_injective).trans
    (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom)

def indexTwoFreeKernelEquiv : TwoFree ≃* indexTwoFreeKernel :=
  coverKernelEquiv.trans
    { toFun := fun x => ⟨fromCover (x : TwoCover), by
        change SemidirectProduct.rightHom (toCover (fromCover (x : TwoCover))) = 1
        have h := DFunLike.congr_fun toCover_fromCover (x : TwoCover)
        rw [show toCover (fromCover (x : TwoCover)) = (x : TwoCover) from h]
        exact x.property⟩
      invFun := fun x => ⟨toCover (x : CTwoInt), x.property⟩
      left_inv := by intro x; apply Subtype.ext; exact DFunLike.congr_fun toCover_fromCover (x : TwoCover)
      right_inv := by intro x; apply Subtype.ext; exact DFunLike.congr_fun fromCover_toCover (x : CTwoInt)
      map_mul' := by intro x y; apply Subtype.ext; exact map_mul fromCover (x : TwoCover) (y : TwoCover) }

theorem indexTwoFreeKernelEquiv_of (b : CTwo) :
    (indexTwoFreeKernelEquiv (FreeGroup.of b) : CTwoInt) = conjugateGenerator b := by
  change fromCover (SemidirectProduct.inl (FreeGroup.of b)) = conjugateGenerator b
  rw [fromCover_inl, freeKernelMap_of]

theorem indexTwoFreeKernel_isFree : IsFreeGroup indexTwoFreeKernel :=
  IsFreeGroup.ofMulEquiv indexTwoFreeKernelEquiv

theorem cTwoInt_hasFiniteIndexFreeSubgroup : HasFiniteIndexFreeSubgroup CTwoInt :=
  ⟨indexTwoFreeKernel, indexTwoFreeKernel_finiteIndex, indexTwoFreeKernel_isFree⟩

end HGM.Core.VirtuallyFree

namespace HGM.Reversible

open HGM.Core.VirtuallyFree HGM.PingPong

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {S : System V}

/-- The actual even paired linear group has a finite-index free subgroup. -/
theorem Reduced.evenPaired_hasFiniteIndexFreeSubgroup (hred : Reduced S)
    (C : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h S.φ) :
    HasFiniteIndexFreeSubgroup ↥(Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B) :=
  of_mulEquiv (hred.evenPaired_linear_Z_Z C)
    intFreeProduct_hasFiniteIndexFreeSubgroup

/-- The actual separated odd paired linear group has the transported
index-two free subgroup, without a reducedness assumption. -/
theorem oddPaired_hasFiniteIndexFreeSubgroup (S : System V) (hν : S.ν = -1)
    (C : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h) (hsep : C.Separated) :
    HasFiniteIndexFreeSubgroup ↥(Subgroup.zpowers S.A ⊔ Subgroup.zpowers S.B) :=
  of_mulEquiv (oddPaired_linear_Z2_Z S hν C hsep)
    cTwoInt_hasFiniteIndexFreeSubgroup

theorem Reduced.evenPaired_projective_hasFiniteIndexFreeSubgroup (hred : Reduced S)
    (C : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h S.φ) :
    HasFiniteIndexFreeSubgroup ↥(Subgroup.zpowers (projectiveAction S.U) ⊔
      Subgroup.zpowers (projectiveAction S.B)) :=
  of_mulEquiv (hred.evenPaired_projective_Z_Z C)
    intFreeProduct_hasFiniteIndexFreeSubgroup

theorem oddPaired_projective_hasFiniteIndexFreeSubgroup (S : System V) (hν : S.ν = -1)
    (C : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h) (hsep : C.Separated) :
    HasFiniteIndexFreeSubgroup ↥(Subgroup.zpowers (projectiveAction S.U) ⊔
      Subgroup.zpowers (projectiveAction S.B)) :=
  of_mulEquiv (oddPaired_projective_Z2_Z S hν C hsep)
    cTwoInt_hasFiniteIndexFreeSubgroup

end HGM.Reversible

namespace HGM.Monoid.Triples

open HGM.Core.VirtuallyFree

/-- Literal companion-coordinate form of the introductory virtual-freeness
assertion in the even paired case. -/
theorem EvenCompanionStructure.hasFiniteIndexFreeSubgroup {T : HGM.Triple}
    (h : EvenCompanionStructure T) : HasFiniteIndexFreeSubgroup T.companionRealGroup := by
  obtain ⟨e⟩ := h.group_iso
  exact of_mulEquiv e intFreeProduct_hasFiniteIndexFreeSubgroup

/-- Literal companion-coordinate form of the introductory virtual-freeness
assertion in the odd paired case. -/
theorem OddCompanionStructure.hasFiniteIndexFreeSubgroup {T : HGM.Triple}
    (h : OddCompanionStructure T) : HasFiniteIndexFreeSubgroup T.companionRealGroup := by
  obtain ⟨e⟩ := h.group_iso
  exact of_mulEquiv e cTwoInt_hasFiniteIndexFreeSubgroup

theorem CompanionFamilyStructure.hasFiniteIndexFreeSubgroup {T : HGM.Triple}
    (h : CompanionFamilyStructure T) : HasFiniteIndexFreeSubgroup T.companionRealGroup := by
  rcases h with h | h
  · exact h.hasFiniteIndexFreeSubgroup
  · exact h.hasFiniteIndexFreeSubgroup

end HGM.Monoid.Triples
