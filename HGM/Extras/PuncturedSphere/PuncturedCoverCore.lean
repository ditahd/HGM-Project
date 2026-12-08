import HGM.Extras.PuncturedSphere.GenerationPaths
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# An actual free-group-fiber covering of the twice-punctured plane

The two checked open regions overlap in three open pieces. The upper-to-lower
coordinate changes are left multiplication by `a`, `1`, and `b⁻¹` respectively.
The fiber has the discrete topology, and the projection is a genuine covering.
-/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Covering

open Generation
open scoped Topology
open Filter

abbrev Word := FreeGroup (Fin 2)

@[ext] structure WordFiber where
  value : Word

instance : TopologicalSpace WordFiber := ⊥
instance : DiscreteTopology WordFiber := ⟨rfl⟩
instance : Inhabited WordFiber := ⟨⟨1⟩⟩

def fiberWordEquiv : WordFiber ≃ Word where
  toFun := WordFiber.value
  invFun := WordFiber.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The prescribed upper-to-lower transition word. The inverse on the right
piece makes both counterclockwise meridians act by positive generators. -/
def transitionLabel (x : Space) : Word := by
  classical
  exact if (x : ℂ) ∈ leftOverlap then FreeGroup.of 0
    else if (x : ℂ) ∈ rightOverlap then (FreeGroup.of 1)⁻¹ else 1

theorem transitionLabel_left {x : Space} (hx : (x : ℂ) ∈ leftOverlap) :
    transitionLabel x = FreeGroup.of 0 := by
  classical
  simp [transitionLabel, hx]

theorem transitionLabel_middle {x : Space} (hx : (x : ℂ) ∈ middleOverlap) :
    transitionLabel x = 1 := by
  classical
  have hl : (x : ℂ) ∉ leftOverlap := fun h =>
    Set.disjoint_left.mp overlap_pairwise_disjoint.1 h hx
  have hr : (x : ℂ) ∉ rightOverlap := fun h =>
    Set.disjoint_left.mp overlap_pairwise_disjoint.2.2 hx h
  simp [transitionLabel, hl, hr]

theorem transitionLabel_right {x : Space} (hx : (x : ℂ) ∈ rightOverlap) :
    transitionLabel x = (FreeGroup.of 1)⁻¹ := by
  classical
  have hl : (x : ℂ) ∉ leftOverlap := fun h =>
    Set.disjoint_left.mp overlap_pairwise_disjoint.2.1 h hx
  simp [transitionLabel, hl, hx]

/-- The transition word is locally constant on the actual overlap. -/
theorem transitionLabel_eventually_eq (x : Space) (hU : x ∈ Upper) (hL : x ∈ Lower) :
    (fun y : Space => transitionLabel y) =ᶠ[𝓝 x] fun _ => transitionLabel x := by
  have hx : (x : ℂ) ∈ upperRegion ∩ lowerRegion := ⟨hU, hL⟩
  rw [regions_inter] at hx
  rcases hx with (hl | hm) | hr
  · have hn := (leftOverlap_isOpen.preimage continuous_subtype_val).mem_nhds hl
    filter_upwards [hn] with y hy
    rw [transitionLabel_left hy, transitionLabel_left hl]
  · have hn := (middleOverlap_isOpen.preimage continuous_subtype_val).mem_nhds hm
    filter_upwards [hn] with y hy
    rw [transitionLabel_middle hy, transitionLabel_middle hm]
  · have hn := (rightOverlap_isOpen.preimage continuous_subtype_val).mem_nhds hr
    filter_upwards [hn] with y hy
    rw [transitionLabel_right hy, transitionLabel_right hr]

def baseSet : Bool → Set Space
  | false => Upper
  | true => Lower

def baseIndex (x : Space) : Bool := by
  classical
  exact if x ∈ Upper then false else true

def chartWeight : Bool → Space → Word
  | false, _ => 1
  | true, x => transitionLabel x

def coordinate (i j : Bool) (x : Space) (w : WordFiber) : WordFiber :=
  ⟨chartWeight j x * (chartWeight i x)⁻¹ * w.value⟩

@[simp] theorem coordinate_self (i : Bool) (x : Space) (w : WordFiber) :
    coordinate i i x w = w := by
  apply WordFiber.ext
  simp [coordinate]

theorem coordinate_comp (i j k : Bool) (x : Space) (w : WordFiber) :
    coordinate j k x (coordinate i j x w) = coordinate i k x w := by
  apply WordFiber.ext
  simp only [coordinate]
  group

private theorem coordinate_continuousAt (i j : Bool) (p : Space × WordFiber)
    (hU : p.1 ∈ Upper) (hL : p.1 ∈ Lower) :
    ContinuousAt (fun q : Space × WordFiber => coordinate i j q.1 q.2) p := by
  have hl := transitionLabel_eventually_eq p.1 hU hL
  have hw : ∀ᶠ w : WordFiber in 𝓝 p.2, w = p.2 := by simp
  have he : (fun q : Space × WordFiber => coordinate i j q.1 q.2)
      =ᶠ[𝓝 p] fun _ => coordinate i j p.1 p.2 := by
    filter_upwards [continuous_fst.continuousAt.eventually hl,
      continuous_snd.continuousAt.eventually hw] with q hq hqw
    cases i <;> cases j <;> simp [coordinate, chartWeight, hq, hqw]
  exact he.continuousAt

theorem coordinate_continuousOn (i j : Bool) :
    ContinuousOn (fun p : Space × WordFiber => coordinate i j p.1 p.2)
      ((baseSet i ∩ baseSet j) ×ˢ Set.univ) := by
  by_cases hij : i = j
  · subst j
    simpa only [coordinate_self] using
      (continuous_snd.continuousOn : ContinuousOn
        (fun p : Space × WordFiber => p.2) ((baseSet i ∩ baseSet i) ×ˢ Set.univ))
  · intro p hp
    cases i <;> cases j
    · exact False.elim (hij rfl)
    · exact (coordinate_continuousAt false true p hp.1.1 hp.1.2).continuousWithinAt
    · exact (coordinate_continuousAt true false p hp.1.2 hp.1.1).continuousWithinAt
    · exact False.elim (hij rfl)

/-- The two transition charts, with the actual discrete regular-action fiber. -/
def freeCoverCore : FiberBundleCore Bool Space WordFiber where
  baseSet := baseSet
  isOpen_baseSet i := by cases i; exact upper_open; exact lower_open
  indexAt := baseIndex
  mem_baseSet_at x := by
    classical
    by_cases hx : x ∈ Upper
    · simp [baseIndex, baseSet, hx]
    · simpa [baseIndex, baseSet, hx] using (Generation.cover x).resolve_left hx
  coordChange := coordinate
  coordChange_self i x _ w := coordinate_self i x w
  continuousOn_coordChange := coordinate_continuousOn
  coordChange_comp i j k x _ w := coordinate_comp i j k x w

abbrev FreeCover := freeCoverCore.TotalSpace

def projection : FreeCover → Space := freeCoverCore.proj

theorem projection_isCovering : IsCoveringMap projection :=
  FiberBundle.isCoveringMap (F := WordFiber) (E := freeCoverCore.Fiber)

/-- Coordinates in the actual fiber of the covering projection. -/
def coverFiberEquiv (x : Space) : (projection ⁻¹' {x}) ≃ WordFiber where
  toFun p := p.1.2
  invFun w := ⟨⟨x, w⟩, rfl⟩
  left_inv p := by
    rcases p with ⟨⟨y, w⟩, hy⟩
    change y = x at hy
    subst y
    rfl
  right_inv _ := rfl

end HGM.Extras.PuncturedSphere.Covering
