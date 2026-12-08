import HGM.Extras.PuncturedSphere.GenerationCircles
import HGM.Extras.PuncturedSphere.PathSubdivisionGroup

/-! # The actual finite local circles generate the fundamental group -/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Generation

open HGM.Extras.PathSubdivision

def referenceTransition {x : Space} (hL : x ∈ Lower) : PiOne :=
  HGM.Extras.PuncturedSphere.loopClass ((reference x).trans (lowerRoute hL).symm)

theorem referenceTransition_of_upper {x : Space} (hU : x ∈ Upper) (hL : x ∈ Lower) :
    referenceTransition hL = transition hU hL := by
  unfold referenceTransition transition
  rw [reference_of_upper hU]

theorem referenceTransition_of_not_upper {x : Space} (hU : x ∉ Upper) (hL : x ∈ Lower) :
    referenceTransition hL = 1 := by
  unfold referenceTransition
  rw [reference_of_not_upper hU]
  exact (HGM.Extras.PuncturedSphere.loopClass_homotopic (Path.Homotopic.trans_symm _)).trans
    HGM.Extras.PuncturedSphere.loopClass_refl

theorem referenceTransition_mem (H : Subgroup PiOne)
    (hleft : leftTransition ∈ H) (hright : rightTransition ∈ H)
    {x : Space} (hL : x ∈ Lower) : referenceTransition hL ∈ H := by
  by_cases hU : x ∈ Upper
  · rw [referenceTransition_of_upper hU hL]
    rcases transition_cases hU hL with h | h | h
    · rw [h]; exact hleft
    · rw [h]; exact H.one_mem
    · rw [h]; exact hright
  · rw [referenceTransition_of_not_upper hU hL]
    exact H.one_mem

theorem basedClass_lowerRoute {x : Space} (hL : x ∈ Lower) :
    basedClass reference (lowerRoute hL) = (referenceTransition hL)⁻¹ := by
  have heq : ((reference x).trans (lowerRoute hL).symm).symm =
      (lowerRoute hL).trans (reference x).symm := by
    rw [Path.trans_symm, Path.symm_symm]
  calc
    _ = HGM.Extras.PuncturedSphere.loopClass ((lowerRoute hL).trans (reference x).symm) :=
      basedClass_source reference reference_base _
    _ = HGM.Extras.PuncturedSphere.loopClass (((reference x).trans (lowerRoute hL).symm).symm) :=
      congrArg HGM.Extras.PuncturedSphere.loopClass heq.symm
    _ = (referenceTransition hL)⁻¹ := rfl

theorem basedClass_upper {x y : Space} (q : Path x y) (hq : ∀ t, q t ∈ Upper) :
    basedClass reference q = 1 := by
  have hx : x ∈ Upper := by simpa using hq 0
  have hy : y ∈ Upper := by simpa using hq 1
  unfold basedClass
  rw [reference_of_upper hx, reference_of_upper hy]
  exact (HGM.Extras.PuncturedSphere.loopClass_homotopic
    (homotopicIn Upper upper_contractible _ (Path.refl basepoint)
      (trans_mem (trans_mem (upperRoute_mem _) hq)
        (fun t => upperRoute_mem hy (unitInterval.symm t)))
      (fun _ => base_upper))).trans HGM.Extras.PuncturedSphere.loopClass_refl

theorem basedClass_lower {x y : Space} (q : Path x y) (hq : ∀ t, q t ∈ Lower) :
    basedClass reference q = (referenceTransition (by simpa using hq 1))⁻¹ *
      referenceTransition (by simpa using hq 0) := by
  have hx : x ∈ Lower := by simpa using hq 0
  have hy : y ∈ Lower := by simpa using hq 1
  have h := homotopicIn Lower lower_contractible q
    ((lowerRoute hx).symm.trans (lowerRoute hy)) hq
      (trans_mem (fun t => lowerRoute_mem hx (unitInterval.symm t)) (lowerRoute_mem _))
  rw [basedClass_homotopic reference h, basedClass_trans, basedClass_symm,
    basedClass_lowerRoute, basedClass_lowerRoute]
  simp

theorem basedClass_mem_of_upper_or_lower (H : Subgroup PiOne)
    (hleft : leftTransition ∈ H) (hright : rightTransition ∈ H)
    {x y : Space} (q : Path x y)
    (hq : (∀ t, q t ∈ Upper) ∨ (∀ t, q t ∈ Lower)) : basedClass reference q ∈ H := by
  rcases hq with hq | hq
  · rw [basedClass_upper q hq]; exact H.one_mem
  · rw [basedClass_lower q hq]
    exact H.mul_mem (H.inv_mem (referenceTransition_mem H hleft hright (by simpa using hq 1)))
      (referenceTransition_mem H hleft hright (by simpa using hq 0))

theorem subgroup_eq_top (H : Subgroup PiOne)
    (hleft : leftTransition ∈ H) (hright : rightTransition ∈ H) : H = ⊤ := by
  apply subgroup_eq_top_of_openCover basepoint H reference reference_base
    (fun i : Bool => if i then Upper else Lower)
  · intro i
    cases i with
    | false => exact lower_open
    | true => exact upper_open
  · intro x _
    rcases cover x with hx | hx
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  · intro i x y q hq
    apply basedClass_mem_of_upper_or_lower H hleft hright q
    cases i with
    | false => exact Or.inr (fun t => hq (Set.mem_range_self t))
    | true => exact Or.inl (fun t => hq (Set.mem_range_self t))

theorem leftTransition_mem_wordMap : leftTransition ∈ wordMap.range := by
  rw [leftTransition_eq_localZero]
  exact ⟨FreeGroup.of 0, wordMap_zero⟩

theorem rightTransition_mem_wordMap : rightTransition ∈ wordMap.range := by
  rw [rightTransition_eq_localOne_inv]
  exact wordMap.range.inv_mem ⟨FreeGroup.of 1, wordMap_one⟩

/-- The two specified positive finite local loops generate the actual
fundamental group of the punctured plane. -/
theorem wordMap_surjective : Function.Surjective wordMap :=
  MonoidHom.range_eq_top.mp (subgroup_eq_top wordMap.range
    leftTransition_mem_wordMap rightTransition_mem_wordMap)

end HGM.Extras.PuncturedSphere.Generation
