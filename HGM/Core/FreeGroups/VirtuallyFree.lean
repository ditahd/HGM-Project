import HGM.Core.FreeGroups.FreeProduct
import Mathlib.GroupTheory.Index

/-! # Actual finite-index free subgroups

This is the literal meaning of virtual freeness used in the introduction.
The witness is a subgroup of the displayed group, with both finite index
and a proved free-group structure.
-/

noncomputable section

namespace HGM.Core.VirtuallyFree

open HGM.PingPong

def HasFiniteIndexFreeSubgroup (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H

theorem of_free (G : Type*) [Group G] [IsFreeGroup G] :
    HasFiniteIndexFreeSubgroup G := by
  refine ⟨⊤, inferInstance, ?_⟩
  exact IsFreeGroup.ofMulEquiv (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).symm

theorem of_mulEquiv {G : Type*} {K : Type*} [Group G] [Group K]
    (e : G ≃* K) (h : HasFiniteIndexFreeSubgroup G) :
    HasFiniteIndexFreeSubgroup K := by
  obtain ⟨H, hindex, hfree⟩ := h
  letI : H.FiniteIndex := hindex
  letI : IsFreeGroup H := hfree
  refine ⟨H.map e.toMonoidHom, ?_, ?_⟩
  · constructor
    rw [Subgroup.index_map_of_bijective (f := e.toMonoidHom) e.bijective H]
    exact hindex.index_ne_zero
  · exact IsFreeGroup.ofMulEquiv (H.equivMapOfInjective e.toMonoidHom e.injective)

theorem iff_mulEquiv {G : Type*} {K : Type*} [Group G] [Group K] (e : G ≃* K) :
    HasFiniteIndexFreeSubgroup G ↔ HasFiniteIndexFreeSubgroup K :=
  ⟨of_mulEquiv e, of_mulEquiv e.symm⟩

abbrev IntFreeProduct :=
  Monoid.CoprodI (Factors (Multiplicative ℤ) (Multiplicative ℤ))

theorem intFreeProduct_isFree : IsFreeGroup IntFreeProduct := by
  letI := HGM.Core.FreeProduct.int_isFreeGroup
  letI (i : Bool) : IsFreeGroup
      (Factors (Multiplicative ℤ) (Multiplicative ℤ) i) := by
    cases i <;> exact HGM.Core.FreeProduct.int_isFreeGroup
  infer_instance

theorem intFreeProduct_hasFiniteIndexFreeSubgroup :
    HasFiniteIndexFreeSubgroup IntFreeProduct := by
  letI := intFreeProduct_isFree
  exact of_free _

end HGM.Core.VirtuallyFree
