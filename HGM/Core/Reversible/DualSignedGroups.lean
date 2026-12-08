import HGM.Core.Reversible.SignedExtension
import HGM.Core.Lattices.Index

/-! # The common scalar extension in dual thinness

The two literal pairs `(a,b)` and `(-a,-b)` become equal after adjoining
the central scalar involution.  Both groups have index dividing two in
that same group, before any passage to projective transformations.
-/

namespace HGM.DualSignedGroups

variable {G : Type*} [Group G]

/-- Negating both generators gives the same common scalar extension. -/
theorem common_extension (a b z : G) (hz : z ^ 2 = 1) :
    Subgroup.closure {z*a, z*b} ⊔ Subgroup.zpowers z =
      Subgroup.closure {a,b} ⊔ Subgroup.zpowers z := by
  have hzz : z*z = 1 := by simpa only [pow_two] using hz
  apply le_antisymm
  · apply sup_le
    · apply (Subgroup.closure_le _).mpr
      intro g hg
      rcases hg with rfl | rfl
      · exact (Subgroup.closure {a,b} ⊔ Subgroup.zpowers z).mul_mem
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers z))
          (Subgroup.mem_sup_left (Subgroup.subset_closure (by simp)))
      · exact (Subgroup.closure {a,b} ⊔ Subgroup.zpowers z).mul_mem
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers z))
          (Subgroup.mem_sup_left (Subgroup.subset_closure (by simp)))
    · exact le_sup_right
  · apply sup_le
    · apply (Subgroup.closure_le _).mpr
      intro g hg
      rcases Set.mem_insert_iff.mp hg with hga | hgb
      · rw [hga]
        have h := (Subgroup.closure {z*a,z*b} ⊔ Subgroup.zpowers z).mul_mem
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers z))
          (Subgroup.mem_sup_left (Subgroup.subset_closure (by simp : z*a ∈ ({z*a,z*b} : Set G))))
        simpa only [← mul_assoc, hzz, one_mul] using h
      · rw [Set.mem_singleton_iff.mp hgb]
        have h := (Subgroup.closure {z*a,z*b} ⊔ Subgroup.zpowers z).mul_mem
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers z))
          (Subgroup.mem_sup_left (Subgroup.subset_closure (by simp : z*b ∈ ({z*a,z*b} : Set G))))
        simpa only [← mul_assoc, hzz, one_mul] using h
    · exact le_sup_right

/-- Each of the two actual groups has index at most two in the common
central extension. -/
theorem common_extension_indices (a b z : G) (hz : z ^ 2 = 1)
    (hc : ∀ g, Commute z g) :
    (Subgroup.closure {a,b}).relIndex
        (Subgroup.closure {a,b} ⊔ Subgroup.zpowers z) ∣ 2 ∧
      (Subgroup.closure {z*a,z*b}).relIndex
        (Subgroup.closure {a,b} ⊔ Subgroup.zpowers z) ∣ 2 := by
  constructor
  · exact SignedExtension.relIndex_adjoin_central_involution_dvd_two _ z hz hc
  · rw [← common_extension a b z hz]
    exact SignedExtension.relIndex_adjoin_central_involution_dvd_two _ z hz hc

/-- The two literal generated subgroups are commensurable. -/
theorem commensurable (a b z : G) (hz : z ^ 2 = 1)
    (hc : ∀ g, Commute z g) :
    (Subgroup.closure {a,b}).Commensurable (Subgroup.closure {z*a,z*b}) := by
  let C := Subgroup.closure {a,b} ⊔ Subgroup.zpowers z
  have hA : (Subgroup.closure {a,b}).Commensurable C := by
    refine ⟨SignedExtension.relIndex_adjoin_central_involution_ne_zero _ z hz hc, ?_⟩
    have h : C.relIndex (Subgroup.closure {a,b}) = 1 := Subgroup.relIndex_eq_one.mpr le_sup_left
    rw [h]
    exact one_ne_zero
  have hB : (Subgroup.closure {z*a,z*b}).Commensurable C := by
    have hC : C = Subgroup.closure {z*a,z*b} ⊔ Subgroup.zpowers z :=
      (common_extension a b z hz).symm
    rw [hC]
    refine ⟨SignedExtension.relIndex_adjoin_central_involution_ne_zero _ z hz hc, ?_⟩
    have h : (Subgroup.closure {z*a,z*b} ⊔ Subgroup.zpowers z).relIndex
        (Subgroup.closure {z*a,z*b}) = 1 := Subgroup.relIndex_eq_one.mpr le_sup_left
    rw [h]
    exact one_ne_zero
  exact hA.trans hB.symm

/-- Changing the numerator to a commensurable group also preserves whether
the index in any fixed ambient group is infinite. -/
theorem relIndex_eq_zero_iff_of_commensurable_left {A B C : Subgroup G}
    (hAB : A.Commensurable B) : A.relIndex C = 0 ↔ B.relIndex C = 0 := by
  constructor
  · intro hA
    by_contra hB
    exact (Subgroup.relIndex_ne_zero_trans hAB.1 hB) hA
  · intro hB
    by_contra hA
    exact (Subgroup.relIndex_ne_zero_trans hAB.2 hA) hB

end HGM.DualSignedGroups
