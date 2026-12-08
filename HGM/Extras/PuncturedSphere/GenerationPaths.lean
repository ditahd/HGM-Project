import HGM.Extras.PuncturedSphere.Words
import HGM.Extras.PuncturedSphere.Cover
import HGM.Extras.PuncturedSphere.Topology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Reference paths in the two actual contractible covering regions -/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Generation

open CategoryTheory

variable {X : Type*} [TopologicalSpace X]

def liftPath (D : Set X) {x y : X} (p : Path x y)
    (hp : ∀ t, p t ∈ D) (hx : x ∈ D) (hy : y ∈ D) :
    Path (⟨x, hx⟩ : D) ⟨y, hy⟩ where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

theorem map_liftPath (D : Set X) {x y : X} (p : Path x y)
    (hp : ∀ t, p t ∈ D) (hx : x ∈ D) (hy : y ∈ D) :
    (liftPath D p hp hx hy).map continuous_subtype_val = p := by ext t; rfl

theorem trans_mem {D : Set X} {x y z : X} {p : Path x y} {q : Path y z}
    (hp : ∀ t, p t ∈ D) (hq : ∀ t, q t ∈ D) : ∀ t, (p.trans q) t ∈ D := by
  intro t
  have h : (p.trans q) t ∈ Set.range p ∪ Set.range q := by
    rw [← Path.trans_range]
    exact ⟨t, rfl⟩
  rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]; exact hp s
  · rw [← hs]; exact hq s

theorem homotopicIn (D : Set X) (hD : ContractibleSpace D) {x y : X}
    (p q : Path x y) (hp : ∀ t, p t ∈ D) (hq : ∀ t, q t ∈ D) :
    p.Homotopic q := by
  letI := hD
  have hx : x ∈ D := by simpa using hp 0
  have hy : y ∈ D := by simpa using hp 1
  have h := (SimplyConnectedSpace.paths_homotopic
    (liftPath D p hp hx hy) (liftPath D q hq hx hy)).map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(D, X))
  simpa only [map_liftPath] using h

def pathIn (D : Set X) (hD : ContractibleSpace D) (x y : X)
    (hx : x ∈ D) (hy : y ∈ D) : Path x y := by
  letI := hD
  exact (PathConnectedSpace.somePath (⟨x, hx⟩ : D) ⟨y, hy⟩).map continuous_subtype_val

theorem pathIn_mem (D : Set X) (hD : ContractibleSpace D) (x y : X)
    (hx : x ∈ D) (hy : y ∈ D) (t : unitInterval) : pathIn D hD x y hx hy t ∈ D := by
  letI := hD
  exact (PathConnectedSpace.somePath (⟨x, hx⟩ : D) ⟨y, hy⟩ t).property

def region (D : Set ℂ) : Set Space := {x | (x : ℂ) ∈ D}

def regionHomeomorph (D : Set ℂ) (hD : ∀ z ∈ D, z ≠ 0 ∧ z ≠ 1) :
    region D ≃ₜ D where
  toFun x := ⟨x.1.1, x.2⟩
  invFun z := ⟨⟨z.1, hD z.1 z.2⟩, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop

def Upper : Set Space := region upperRegion
def Lower : Set Space := region lowerRegion

theorem upper_contractible : ContractibleSpace Upper := by
  letI := upperRegion_contractible
  exact (regionHomeomorph upperRegion (fun _ hz => upperRegion_avoids hz)).contractibleSpace

theorem lower_contractible : ContractibleSpace Lower := by
  letI := lowerRegion_contractible
  exact (regionHomeomorph lowerRegion (fun _ hz => lowerRegion_avoids hz)).contractibleSpace

theorem upper_open : IsOpen Upper := upperRegion_isOpen.preimage continuous_subtype_val
theorem lower_open : IsOpen Lower := lowerRegion_isOpen.preimage continuous_subtype_val

theorem cover (x : Space) : x ∈ Upper ∨ x ∈ Lower := by
  have hx : (x : ℂ) ∈ upperRegion ∪ lowerRegion := by rw [regions_cover]; exact x.2
  exact hx

theorem base_upper : basepoint ∈ Upper := by norm_num [Upper, region, upperRegion, basepoint, clearance]
theorem base_lower : basepoint ∈ Lower := by norm_num [Lower, region, lowerRegion, basepoint, clearance]

def upperRoute {x : Space} (hx : x ∈ Upper) : Path basepoint x :=
  pathIn Upper upper_contractible basepoint x base_upper hx
def lowerRoute {x : Space} (hx : x ∈ Lower) : Path basepoint x :=
  pathIn Lower lower_contractible basepoint x base_lower hx

theorem upperRoute_mem {x : Space} (hx : x ∈ Upper) (t : unitInterval) :
    upperRoute hx t ∈ Upper := pathIn_mem _ _ _ _ _ _ t
theorem lowerRoute_mem {x : Space} (hx : x ∈ Lower) (t : unitInterval) :
    lowerRoute hx t ∈ Lower := pathIn_mem _ _ _ _ _ _ t

def reference (x : Space) : Path basepoint x := by
  classical
  exact if hx : x ∈ Upper then upperRoute hx else lowerRoute ((cover x).resolve_left hx)

theorem reference_of_upper {x : Space} (hx : x ∈ Upper) : reference x = upperRoute hx := by
  classical
  simp only [reference, dif_pos hx]

theorem reference_of_not_upper {x : Space} (hx : x ∉ Upper) :
    reference x = lowerRoute ((cover x).resolve_left hx) := by
  classical
  simp only [reference, dif_neg hx]

theorem reference_base : (reference basepoint).Homotopic (Path.refl basepoint) := by
  rw [reference_of_upper base_upper]
  exact homotopicIn Upper upper_contractible _ _ (upperRoute_mem _) (by intro t; exact base_upper)

def transition {x : Space} (hU : x ∈ Upper) (hL : x ∈ Lower) : PiOne :=
  loopClass ((upperRoute hU).trans (lowerRoute hL).symm)

def arrow {x y : Space} (p : Path x y) :
    FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := Path.Homotopic.Quotient.mk p

theorem arrow_trans {x y z : Space} (p : Path x y) (q : Path y z) :
    arrow (p.trans q) = arrow p ≫ arrow q := rfl

theorem arrow_symm {x y : Space} (p : Path x y) :
    arrow p.symm = inv (arrow p) := by
  change Groupoid.inv (arrow p) = inv (arrow p)
  exact Groupoid.inv_eq_inv _

theorem arrow_homotopic {x y : Space} {p q : Path x y} (h : p.Homotopic q) :
    arrow p = arrow q := Quotient.sound h

theorem transition_as_arrow {x : Space} (hU : x ∈ Upper) (hL : x ∈ Lower) :
    transition hU hL = arrow (upperRoute hU) ≫ inv (arrow (lowerRoute hL)) := by
  change arrow ((upperRoute hU).trans (lowerRoute hL).symm) = _
  rw [arrow_trans, arrow_symm]

theorem transition_eq_along {x y : Space} (hxU : x ∈ Upper) (hxL : x ∈ Lower)
    (hyU : y ∈ Upper) (hyL : y ∈ Lower) (q : Path x y)
    (hqU : ∀ t, q t ∈ Upper) (hqL : ∀ t, q t ∈ Lower) :
    transition hxU hxL = transition hyU hyL := by
  have hU : arrow (upperRoute hxU) ≫ arrow q = arrow (upperRoute hyU) := by
    rw [← arrow_trans]
    exact arrow_homotopic (homotopicIn Upper upper_contractible _ _
      (trans_mem (upperRoute_mem _) hqU)
      (upperRoute_mem _))
  have hL : arrow (lowerRoute hxL) ≫ arrow q = arrow (lowerRoute hyL) := by
    rw [← arrow_trans]
    exact arrow_homotopic (homotopicIn Lower lower_contractible _ _
      (trans_mem (lowerRoute_mem _) hqL)
      (lowerRoute_mem _))
  rw [transition_as_arrow, transition_as_arrow, ← hU, ← hL]
  simp [Category.assoc]

end HGM.Extras.PuncturedSphere.Generation
