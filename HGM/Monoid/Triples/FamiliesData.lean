import HGM.Monoid.Triples.CyclotomicThinFamilies
import HGM.Core.Model.MeyerThinness

/-! # Companion-coordinate conclusions for Part I

The structures in this file spell out the group presentations and full
Zariski closures in the original companion representation.  The infinite-order
and finite-order positivity hypotheses are supplied in `HGM.Monoid.Triples.Families`.
-/

noncomputable section

namespace HGM.Monoid.Triples

open Polynomial PingPong

/-- The system on the original companion coordinates of a triple. -/
abbrev CompanionSystem (T : HGM.Triple) :=
  CompanionCoordinates.system T (n := T.d - 1) (by have := T.dimension_pos; omega)

/-- The companion conjugacy also preserves the marked rank-one generator. -/
theorem companion_conjugacy_U (T : HGM.Triple) :
    T.companionRealConjugacy T.system.U = (CompanionSystem T).U := by
  have hU : T.system.U = T.system.A * T.system.B⁻¹ := by
    rw [A_eq_U_mul_B, mul_inv_cancel_right]
  have hUc : (CompanionSystem T).U = (CompanionSystem T).A *
      (CompanionSystem T).B⁻¹ := by
    rw [A_eq_U_mul_B, mul_inv_cancel_right]
  rw [hU, map_mul, map_inv, T.companionRealConjugacy_A,
    T.companionRealConjugacy_B, ← hUc]

/-- The even presentation, with the original companion generators free. -/
structure EvenCompanionStructure (T : HGM.Triple) : Prop where
  dimension_even : Even T.d
  free : IsFreePair (CompanionSystem T).A (CompanionSystem T).B
  infinite_A : ¬ IsOfFinOrder (CompanionSystem T).A
  infinite_B : ¬ IsOfFinOrder (CompanionSystem T).B
  group_iso : Nonempty (Monoid.CoprodI
    (Factors (Multiplicative ℤ) (Multiplicative ℤ)) ≃* T.companionRealGroup)
  dense : HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T)
    (CompanionCoordinates.complexGeneratedGroup T) =
      HGM.SymplecticGeneration.symplecticGroup T.companionComplexOmega

/-- The odd presentation in the original companion representation. -/
structure OddCompanionStructure (T : HGM.Triple) : Prop where
  dimension_odd : Odd T.d
  free : IsFreePair (CompanionSystem T).U (CompanionSystem T).B
  group_iso : Nonempty (Monoid.CoprodI
    (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃* T.companionRealGroup)
  dense : HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T)
    (CompanionCoordinates.complexGeneratedGroup T) =
      HGM.OrthogonalGeneration.orthogonalGroup T.companionComplexOmega

/-- The parity-sensitive presentation and full closure of a thin family. -/
def CompanionFamilyStructure (T : HGM.Triple) : Prop :=
  EvenCompanionStructure T ∨ OddCompanionStructure T

theorem evenCompanionStructure_of_core {T : HGM.Triple}
    (h : T.EvenFamilyStructure) : EvenCompanionStructure T :=
  ⟨h.dimension_even, h.companion_free, h.companion_infinite.1,
    h.companion_infinite.2, h.companion_group_iso, h.companion_dense⟩

/-- Transport of the marked free factors, including finite phased factors. -/
theorem companion_free_U_B {T : HGM.Triple}
    (h : IsFreePair T.system.U T.system.B) :
    IsFreePair (CompanionSystem T).U (CompanionSystem T).B := by
  let E := T.companionRealConjugacy
  have hU : E.symm (CompanionSystem T).U = T.system.U := by
    rw [← companion_conjugacy_U T]
    exact E.symm_apply_apply _
  have hB : E.symm (CompanionSystem T).B = T.system.B := by
    rw [← T.companionRealConjugacy_B]
    exact E.symm_apply_apply _
  apply linear_isFreePair_of_orders_eq E.symm.toMonoidHom
  · simpa only [MulEquiv.coe_toMonoidHom, hU, hB] using h
  · exact (E.symm.orderOf_eq _).symm
  · exact (E.symm.orderOf_eq _).symm

theorem oddCompanionStructure_of_core {T : HGM.Triple}
    (h : T.OddFamilyStructure) : OddCompanionStructure T :=
  ⟨h.dimension_odd, companion_free_U_B h.free, h.companion_group_iso, h.companion_dense⟩

/-- The marked finite-factor free product in `cor:phased-groups`. -/
structure FiniteOddCompanionStructure (T : HGM.Triple) (m : ℕ) : Prop where
  free : IsFreePair (CompanionSystem T).U (CompanionSystem T).B
  order_U : orderOf (CompanionSystem T).U = 2
  order_B : orderOf (CompanionSystem T).B = m
  generated_eq :
    Subgroup.zpowers (CompanionSystem T).A ⊔ Subgroup.zpowers (CompanionSystem T).B =
      Subgroup.zpowers (CompanionSystem T).U ⊔ Subgroup.zpowers (CompanionSystem T).B
  group_iso : Nonempty (Monoid.CoprodI
    (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod m))) ≃*
      T.companionRealGroup)

theorem finiteOddCompanionStructure_of_core {T : HGM.Triple} {m : ℕ}
    (hfree : IsFreePair T.system.U T.system.B)
    (hU : orderOf T.system.U = 2) (hB : orderOf T.system.B = m)
    (hiso : Nonempty (Monoid.CoprodI
      (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod m))) ≃*
        T.modelGeneratedGroup)) : FiniteOddCompanionStructure T m := by
  refine ⟨companion_free_U_B hfree, ?_, ?_,
    generated_A_B_eq_generated_U_B (CompanionSystem T), ?_⟩
  · rw [← companion_conjugacy_U T, T.companionRealConjugacy.orderOf_eq]
    exact hU
  · rw [← T.companionRealConjugacy_B, T.companionRealConjugacy.orderOf_eq]
    exact hB
  · obtain ⟨e⟩ := hiso
    exact ⟨e.trans T.companionRealGroupEquiv⟩

theorem companionFamilyStructure_of_core {T : HGM.Triple}
    (h : T.FamilyStructure) : CompanionFamilyStructure T := by
  rcases h with h | h
  · exact Or.inl (evenCompanionStructure_of_core h)
  · exact Or.inr (oddCompanionStructure_of_core h)

/-- The base presentation keeps both parity cases of the antiperiod,
including the genuine central amalgam in even antiperiod. -/
structure BaseCompanionStructure (T : HGM.Triple) (n : ℕ) : Prop where
  core : T.BaseFamilyStructure n
  odd_group_iso : Odd n → Nonempty (Monoid.CoprodI
    (Factors (Multiplicative ℤ) (Multiplicative (ZMod n))) ≃* T.companionRealGroup)
  even_group_iso : Even n → Nonempty (EvenAmalgam n ≃* T.companionRealGroup)
  dense : HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T)
    (CompanionCoordinates.complexGeneratedGroup T) =
      HGM.SymplecticGeneration.symplecticGroup T.companionComplexOmega

theorem baseCompanionStructure_of_core {T : HGM.Triple} {n : ℕ}
    (h : T.BaseFamilyStructure n) : BaseCompanionStructure T n :=
  ⟨h, h.companion_odd_group_iso, h.companion_even_group_iso, h.companion_dense⟩

/-- The first base lift has the finite free-product presentation and full
orthogonal closure in the original companion representation. -/
structure BaseLiftCompanionStructure (T : HGM.Triple) (n : ℕ) : Prop where
  core : T.BaseLiftFamilyStructure n
  finite : FiniteOddCompanionStructure T.lift (2 * n)
  group_iso : Nonempty (Monoid.CoprodI
    (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n)))) ≃*
      T.lift.companionRealGroup)
  dense : HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T.lift)
    (CompanionCoordinates.complexGeneratedGroup T.lift) =
      HGM.OrthogonalGeneration.orthogonalGroup T.lift.companionComplexOmega

theorem baseLiftCompanionStructure_of_core {T : HGM.Triple} {n : ℕ}
    (h : T.BaseLiftFamilyStructure n) : BaseLiftCompanionStructure T n :=
  ⟨h, finiteOddCompanionStructure_of_core h.free h.order_U h.order_B h.group_iso,
    h.companion_group_iso, h.companion_dense⟩

end HGM.Monoid.Triples

namespace HGM.Monoid.Triples.CompanionFamilyStructure

/-- The parity tag in a family conclusion selects its even presentation. -/
theorem even {T : HGM.Triple} (h : CompanionFamilyStructure T)
    (hd : Even T.d) : EvenCompanionStructure T := by
  rcases h with h | h
  · exact h
  · exact False.elim ((Nat.not_even_iff_odd.mpr h.dimension_odd) hd)

/-- The parity tag in a family conclusion selects its odd presentation. -/
theorem odd {T : HGM.Triple} (h : CompanionFamilyStructure T)
    (hd : Odd T.d) : OddCompanionStructure T := by
  rcases h with h | h
  · exact False.elim ((Nat.not_even_iff_odd.mpr hd) h.dimension_even)
  · exact h

end HGM.Monoid.Triples.CompanionFamilyStructure
