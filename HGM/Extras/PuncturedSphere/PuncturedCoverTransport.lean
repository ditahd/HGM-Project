import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

/-! # Actual monodromy of a path contained in one covering chart -/

noncomputable section

namespace HGM.PuncturedCoverSupport

variable {ι B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
    (Z : FiberBundleCore ι B F)

/-- A point expressed in the coordinates of a specified chart. -/
def chartPoint (i : ι) (x : B) (w : F) : Z.TotalSpace :=
  ⟨x, Z.coordChange i (Z.indexAt x) x w⟩

def chartFiberPoint (i : ι) (x : B) (w : F) : Z.proj ⁻¹' {x} :=
  ⟨chartPoint Z i x w, rfl⟩

theorem chartPoint_change (i j : ι) (x : B)
    (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j) (w : F) :
    chartPoint Z j x (Z.coordChange i j x w) = chartPoint Z i x w := by
  dsimp only [chartPoint]
  congr 1
  exact Z.coordChange_comp i j (Z.indexAt x) x
    ⟨⟨hi, hj⟩, Z.mem_baseSet_at x⟩ w

theorem chartFiberPoint_change (i j : ι) (x : B)
    (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j) (w : F) :
    chartFiberPoint Z j x (Z.coordChange i j x w) = chartFiberPoint Z i x w :=
  Subtype.ext (chartPoint_change Z i j x hi hj w)

/-- The actual path with constant chart coordinate, obtained through the
inverse local trivialization. Its projection is the prescribed base path. -/
def chartLiftPath (i : ι) {x y : B} (γ : Path x y)
    (hγ : ∀ t, γ t ∈ Z.baseSet i) (w : F) :
    Path (chartPoint Z i x w) (chartPoint Z i y w) where
  toFun t := chartPoint Z i (γ t) w
  continuous_toFun := by
    change Continuous (fun t => (Z.localTriv i).toOpenPartialHomeomorph.symm (γ t, w))
    apply (Z.localTriv i).continuousOn_invFun.comp_continuous
      (γ.continuous.prodMk continuous_const)
    intro t
    apply (Z.localTriv i).mem_target.mpr
    rw [← Z.baseSet_at]
    exact hγ t
  source' := by rw [γ.source]
  target' := by rw [γ.target]

theorem chartLiftPath_map (cov : IsCoveringMap Z.proj) (i : ι)
    {x y : B} (γ : Path x y) (hγ : ∀ t, γ t ∈ Z.baseSet i) (w : F) :
    (chartLiftPath Z i γ hγ w).map cov.continuous = γ := by
  ext t
  rfl

/-- This is the genuine covering monodromy, as defined by path lifting.
It follows from the actual lifted chart path, rather than a prescribed action. -/
theorem monodromy_chart (cov : IsCoveringMap Z.proj) (i : ι)
    {x y : B} (γ : Path x y) (hγ : ∀ t, γ t ∈ Z.baseSet i) (w : F) :
    cov.monodromy (Path.Homotopic.Quotient.mk γ) (chartFiberPoint Z i x w) =
      chartFiberPoint Z i y w := by
  have hm := cov.monodromy_map
    (Path.Homotopic.Quotient.mk (chartLiftPath Z i γ hγ w))
  rw [← Path.Homotopic.Quotient.mk_map, chartLiftPath_map Z cov i γ hγ w] at hm
  exact hm

end HGM.PuncturedCoverSupport
