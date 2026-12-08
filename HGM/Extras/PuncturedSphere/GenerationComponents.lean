import HGM.Extras.PuncturedSphere.GenerationPaths

/-! # Reduction of transition loops to the three actual overlap regions -/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Generation

theorem upper_of_im_nonneg {x : Space} (hy : 0 ≤ (x : ℂ).im) : x ∈ Upper := by
  by_contra hu
  have hu' : (x : ℂ).im ≤ -clearance (x : ℂ).re := le_of_not_gt hu
  have hd := clearance_nonneg (x : ℂ).re
  have hd0 : clearance (x : ℂ).re = 0 := by linarith
  have hy0 : (x : ℂ).im = 0 := by linarith
  rcases (clearance_eq_zero_iff _).mp hd0 with hx | hx
  · exact x.2.1 (Complex.ext hx hy0)
  · exact x.2.2 (Complex.ext hx hy0)

theorem lower_of_im_nonpos {x : Space} (hy : (x : ℂ).im ≤ 0) : x ∈ Lower := by
  by_contra hl
  have hl' : clearance (x : ℂ).re ≤ (x : ℂ).im := le_of_not_gt hl
  have hd := clearance_nonneg (x : ℂ).re
  have hd0 : clearance (x : ℂ).re = 0 := by linarith
  have hy0 : (x : ℂ).im = 0 := by linarith
  rcases (clearance_eq_zero_iff _).mp hd0 with hx | hx
  · exact x.2.1 (Complex.ext hx hy0)
  · exact x.2.2 (Complex.ext hx hy0)

theorem left_subset_overlap : leftOverlap ⊆ upperRegion ∩ lowerRegion := by
  intro z hz
  rw [regions_inter]
  exact Or.inl (Or.inl hz)
theorem middle_subset_overlap : middleOverlap ⊆ upperRegion ∩ lowerRegion := by
  intro z hz
  rw [regions_inter]
  exact Or.inl (Or.inr hz)
theorem right_subset_overlap : rightOverlap ⊆ upperRegion ∩ lowerRegion := by
  intro z hz
  rw [regions_inter]
  exact Or.inr hz

theorem transition_eq_in (D : Set ℂ) (hD : ContractibleSpace D)
    (hsub : D ⊆ upperRegion ∩ lowerRegion) {x y : Space}
    (hx : (x : ℂ) ∈ D) (hy : (y : ℂ) ∈ D) :
    transition (hsub hx).1 (hsub hx).2 = transition (hsub hy).1 (hsub hy).2 := by
  letI := hD
  have hreg : ContractibleSpace (region D) :=
    (regionHomeomorph D (fun _ hz => upperRegion_avoids (hsub hz).1)).contractibleSpace
  let q := pathIn (region D) hreg x y hx hy
  have hq (t : unitInterval) : (q t : ℂ) ∈ D :=
    pathIn_mem (region D) hreg x y hx hy t
  exact transition_eq_along _ _ _ _ q
    (fun t => (hsub (hq t)).1)
    (fun t => (hsub (hq t)).2)

def leftPoint : Space := ⟨(-1 / 2 : ℂ), by norm_num⟩
def rightPoint : Space := ⟨(3 / 2 : ℂ), by norm_num⟩

theorem leftPoint_mem : (leftPoint : ℂ) ∈ leftOverlap := by norm_num [leftPoint, leftOverlap]
theorem basepoint_mem : (basepoint : ℂ) ∈ middleOverlap := by norm_num [basepoint, middleOverlap]
theorem rightPoint_mem : (rightPoint : ℂ) ∈ rightOverlap := by norm_num [rightPoint, rightOverlap]

def leftTransition : PiOne := transition (left_subset_overlap leftPoint_mem).1
  (left_subset_overlap leftPoint_mem).2
def middleTransition : PiOne := transition base_upper base_lower
def rightTransition : PiOne := transition (right_subset_overlap rightPoint_mem).1
  (right_subset_overlap rightPoint_mem).2

theorem transition_left {x : Space} (hx : (x : ℂ) ∈ leftOverlap)
    (hU : x ∈ Upper) (hL : x ∈ Lower) : transition hU hL = leftTransition :=
  transition_eq_in leftOverlap leftOverlap_contractible left_subset_overlap hx leftPoint_mem

theorem transition_middle {x : Space} (hx : (x : ℂ) ∈ middleOverlap)
    (hU : x ∈ Upper) (hL : x ∈ Lower) : transition hU hL = middleTransition :=
  transition_eq_in middleOverlap middleOverlap_contractible middle_subset_overlap hx basepoint_mem

theorem transition_right {x : Space} (hx : (x : ℂ) ∈ rightOverlap)
    (hU : x ∈ Upper) (hL : x ∈ Lower) : transition hU hL = rightTransition :=
  transition_eq_in rightOverlap rightOverlap_contractible right_subset_overlap hx rightPoint_mem

theorem middleTransition_eq_one : middleTransition = 1 := by
  have hU := homotopicIn Upper upper_contractible (upperRoute base_upper)
    (Path.refl basepoint) (upperRoute_mem _) (fun _ => base_upper)
  have hL := homotopicIn Lower lower_contractible (lowerRoute base_lower)
    (Path.refl basepoint) (lowerRoute_mem _) (fun _ => base_lower)
  calc
    _ = loopClass ((Path.refl basepoint).trans (Path.refl basepoint).symm) :=
      loopClass_homotopic (hU.hcomp hL.symm₂)
    _ = 1 := by rw [Path.refl_symm, Path.refl_trans_refl]; exact loopClass_refl

theorem transition_cases {x : Space} (hU : x ∈ Upper) (hL : x ∈ Lower) :
    transition hU hL = leftTransition ∨ transition hU hL = 1 ∨
      transition hU hL = rightTransition := by
  have hx : (x : ℂ) ∈ upperRegion ∩ lowerRegion := ⟨hU, hL⟩
  rw [regions_inter] at hx
  rcases hx with (hx | hx) | hx
  · exact Or.inl (transition_left hx hU hL)
  · exact Or.inr (Or.inl ((transition_middle hx hU hL).trans middleTransition_eq_one))
  · exact Or.inr (Or.inr (transition_right hx hU hL))

end HGM.Extras.PuncturedSphere.Generation
