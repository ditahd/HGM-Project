import HGM.Monoid.Systems.Paths
import HGM.Monoid.Systems.PathsGraph

/-! # Applying the general reachable-cone criterion to the six-edge graph -/

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def pathGraphMap (S : System V) (s t : PathState) (a : PathEdge s t) : V →ₗ[ℝ] V :=
  a.operator S

def pathGraphSeeds (S : System V) : PathState → Set V
  | .C => {S.e}
  | .Y => ∅

def pathGraphObservations (S : System V) : PathState → Set (V →ₗ[ℝ] ℝ) :=
  fun _ => {S.c}

theorem pathReached_iff_graphReachable (S : System V) (s : PathState) (v : V) :
    PathReached S s v ↔ PathsGraph.Reachable (V := fun _ : PathState => V)
      (pathGraphMap S) (pathGraphSeeds S) s v := by
  constructor
  · intro hv
    induction hv with
    | seed => exact .seed rfl
    | edge a hv ih => exact .edge a ih
  · intro hv
    exact PathsGraph.Reachable.rec
      (V := fun _ : PathState => V)
      (F := pathGraphMap S) (seeds := pathGraphSeeds S)
      (motive := fun s v _ => PathReached S s v)
      (fun {s v} hs => by
        cases s with
        | C =>
            have he : v = S.e := hs
            subst v
            exact .seed
        | Y => exact False.elim hs)
      (fun {_ _} a {_} _ ih => PathReached.edge a ih) hv

theorem pathPositive_iff_graphNonnegative (S : System V) :
    PathPositive S ↔ PathsGraph.Nonnegative (V := fun _ : PathState => V)
      (pathGraphMap S) (pathGraphSeeds S) (pathGraphObservations S) := by
  constructor
  · intro hpos s v hv f hf
    have hfc : f = S.c := hf
    subst f
    exact hpos s v ((pathReached_iff_graphReachable S s v).mpr hv)
  · intro hpos s v hv
    exact hpos s v ((pathReached_iff_graphReachable S s v).mp hv) S.c rfl

section FiniteDimensional

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- A graph certificate, before the stronger parity-specific signs are derived. -/
abbrev PathConeCertificate (S : System W) :=
  PathsGraph.Certificate (V := fun _ : PathState => W)
    (pathGraphMap S) (pathGraphSeeds S) (pathGraphObservations S)

theorem pathPositive_iff_closedConeCertificate (S : System W) :
    PathPositive S ↔ Nonempty (PathConeCertificate S) := by
  exact (pathPositive_iff_graphNonnegative S).trans
    (PathsGraph.finiteDimensional_nonnegative_iff_certificate
      (V := fun _ : PathState => W)
      (pathGraphMap S) (pathGraphSeeds S) (pathGraphObservations S))

omit [FiniteDimensional ℝ W] in
theorem pathCanonicalCone_eq (S : System W) (s : PathState) :
    PathsGraph.canonicalCone (V := fun _ : PathState => W)
      (pathGraphMap S) (pathGraphSeeds S) s =
        ConeSystems.closedHull {v | PathReached S s v} := by
  unfold PathsGraph.canonicalCone
  congr 1
  ext v
  exact (pathReached_iff_graphReachable S s v).symm

omit [FiniteDimensional ℝ W] in
/-- The hull of the actual uniform reached vectors is the least certificate. -/
theorem pathClosedHull_le_certificate (S : System W) (C : PathConeCertificate S)
    (s : PathState) : ConeSystems.closedHull {v | PathReached S s v} ≤ C.cone s := by
  rw [← pathCanonicalCone_eq S s]
  exact PathsGraph.canonicalCone_le_certificate
    (pathGraphMap S) (pathGraphSeeds S) (pathGraphObservations S) C s

end FiniteDimensional

end HGM.Reversible
