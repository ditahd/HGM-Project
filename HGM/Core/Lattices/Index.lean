import Mathlib.GroupTheory.Commensurable

/-!
# Index transfer between commensurable ambient groups

For an arithmetic group, replacing a rational full lattice changes its
stabilizer to a commensurable subgroup.  This file supplies the group-theoretic
part of the resulting index transfer.  The lattice comparison itself is a
separate obligation.

`Subgroup.relIndex Γ A` is the index of `Γ ∩ A` in `A`; it is zero when that
index is infinite.  Thus the main results do not need containment hypotheses.
When `Γ ≤ A` and `Γ ≤ B`, they compare the indices of the same subgroup `Γ`.
-/

namespace HGM.Core.LatticeIndex

variable {G K : Type*} [Group G] [Group K]
variable {A B Γ : Subgroup G}

/-- Finite relative index is unchanged on replacing the ambient subgroup by
a commensurable subgroup. -/
theorem relIndex_ne_zero_iff_of_commensurable (hAB : A.Commensurable B) :
    Γ.relIndex A ≠ 0 ↔ Γ.relIndex B ≠ 0 :=
  ⟨fun h => Subgroup.relIndex_ne_zero_trans h hAB.1,
    fun h => Subgroup.relIndex_ne_zero_trans h hAB.2⟩

/-- Infinite relative index is unchanged on replacing the ambient subgroup by
a commensurable subgroup. -/
theorem relIndex_eq_zero_iff_of_commensurable (hAB : A.Commensurable B) :
    Γ.relIndex A = 0 ↔ Γ.relIndex B = 0 := by
  constructor
  · intro hA
    by_contra hB
    exact (Subgroup.relIndex_ne_zero_trans hB hAB.2) hA
  · intro hB
    by_contra hA
    exact (Subgroup.relIndex_ne_zero_trans hA hAB.1) hB

/-- The explicit two-index interface, usable without constructing a named
commensurability hypothesis. -/
theorem relIndex_eq_zero_iff (hAB : A.relIndex B ≠ 0) (hBA : B.relIndex A ≠ 0) :
    Γ.relIndex A = 0 ↔ Γ.relIndex B = 0 :=
  relIndex_eq_zero_iff_of_commensurable ⟨hAB, hBA⟩

/-- Equivalent formulation using the finite-index typeclass on the actual
subgroups of the two ambient groups. -/
theorem finiteIndex_subgroupOf_iff_of_commensurable (hAB : A.Commensurable B) :
    (Γ.subgroupOf A).FiniteIndex ↔ (Γ.subgroupOf B).FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, Subgroup.finiteIndex_iff]
  exact relIndex_ne_zero_iff_of_commensurable hAB

/-- Failure of the finite-index typeclass also transfers. -/
theorem not_finiteIndex_subgroupOf_iff_of_commensurable (hAB : A.Commensurable B) :
    ¬ (Γ.subgroupOf A).FiniteIndex ↔ ¬ (Γ.subgroupOf B).FiniteIndex :=
  not_congr (finiteIndex_subgroupOf_iff_of_commensurable hAB)

/-- Restricting two commensurable groups to any common ambient subgroup
preserves commensurability. -/
theorem commensurable_inf_right (hAB : A.Commensurable B) (C : Subgroup G) :
    (A ⊓ C).Commensurable (B ⊓ C) :=
  ⟨Subgroup.relIndex_inter_ne_zero hAB.1 C,
    Subgroup.relIndex_inter_ne_zero hAB.2 C⟩

/-- In particular one may intersect two lattice stabilizers with a fixed
rational algebraic group before comparing indices. -/
theorem relIndex_inf_eq_zero_iff_of_commensurable
    (hAB : A.Commensurable B) (C : Subgroup G) :
    Γ.relIndex (A ⊓ C) = 0 ↔ Γ.relIndex (B ⊓ C) = 0 :=
  relIndex_eq_zero_iff_of_commensurable (commensurable_inf_right hAB C)

/-- Preimages of commensurable subgroups are commensurable under any group
homomorphism; no surjectivity assumption is required. -/
theorem commensurable_comap (hAB : A.Commensurable B) (f : K →* G) :
    (A.comap f).Commensurable (B.comap f) :=
  ⟨Subgroup.relIndex_comap_ne_zero f hAB.1,
    Subgroup.relIndex_comap_ne_zero f hAB.2⟩

/-- Index transfer after restriction along an arbitrary representation. -/
theorem relIndex_comap_eq_zero_iff_of_commensurable
    (hAB : A.Commensurable B) (f : K →* G) (Δ : Subgroup K) :
    Δ.relIndex (A.comap f) = 0 ↔ Δ.relIndex (B.comap f) = 0 :=
  relIndex_eq_zero_iff_of_commensurable (commensurable_comap hAB f)

end HGM.Core.LatticeIndex
