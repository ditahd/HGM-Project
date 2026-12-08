import HGM.Monoid.Systems.Core
import HGM.Core.Reversible.ConeSystems

/-!
# The uniform two-state paths

These are the six edges of section 4, with the same definition for both
values of the type. Paths are finite and their endpoints are part of their
type. `PathPositive` tests the distinguished observable at either endpoint.
-/

namespace HGM.Reversible

inductive PathState where
  | C | Y
  deriving DecidableEq

inductive PathEdge : PathState → PathState → Type where
  | loopC : PathEdge .C .C
  | shiftC : PathEdge .C .Y
  | reverseShiftC : PathEdge .C .Y
  | shiftY : PathEdge .Y .Y
  | returnY : PathEdge .Y .C
  | reverseReturnY : PathEdge .Y .C

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def PathEdge.operator (S : System V) : {s t : PathState} → PathEdge s t → V →ₗ[ℝ] V
  | _, _, .loopC => S.ν • S.U.toLinearMap
  | _, _, .shiftC => S.X.toLinearMap
  | _, _, .reverseShiftC => S.ν • (S.X.toLinearMap.comp S.E.toLinearMap)
  | _, _, .shiftY => S.X.toLinearMap
  | _, _, .returnY => -S.U.toLinearMap
  | _, _, .reverseReturnY => S.U.toLinearMap.comp S.E.toLinearMap

inductive AllowedPath : PathState → PathState → Type where
  | nil (s : PathState) : AllowedPath s s
  | snoc {s t u : PathState} : AllowedPath s t → PathEdge t u → AllowedPath s u

def AllowedPath.operator (S : System V) : {s t : PathState} →
    AllowedPath s t → V →ₗ[ℝ] V
  | _, _, .nil _ => LinearMap.id
  | _, _, .snoc p a => (a.operator S).comp (p.operator S)

/-- The inductive presentation of the vectors obtained by finite typed paths. -/
inductive PathReached (S : System V) : PathState → V → Prop where
  | seed : PathReached S .C S.e
  | edge {s t : PathState} {v : V} (a : PathEdge s t) :
      PathReached S s v → PathReached S t (a.operator S v)

theorem pathReached_iff_path (S : System V) (s : PathState) (v : V) :
    PathReached S s v ↔ ∃ p : AllowedPath .C s, p.operator S S.e = v := by
  constructor
  · intro hv
    induction hv with
    | seed => exact ⟨.nil .C, by simp [AllowedPath.operator]⟩
    | edge a hv ih =>
        obtain ⟨p, rfl⟩ := ih
        exact ⟨p.snoc a, by simp [AllowedPath.operator]⟩
  · rintro ⟨p, rfl⟩
    induction p with
    | nil => simpa [AllowedPath.operator] using (PathReached.seed (S := S))
    | snoc p a ih => simpa [AllowedPath.operator] using PathReached.edge a ih

/-- All allowed path observations, including the empty path, are nonnegative. -/
def PathPositive (S : System V) : Prop :=
  ∀ s v, PathReached S s v → 0 ≤ S.c v

theorem pathPositive_iff_paths (S : System V) :
    PathPositive S ↔ ∀ s (p : AllowedPath .C s), 0 ≤ S.c (p.operator S S.e) := by
  constructor
  · intro h s p
    exact h s _ ((pathReached_iff_path S s _).mpr ⟨p, rfl⟩)
  · intro h s v hv
    obtain ⟨p, rfl⟩ := (pathReached_iff_path S s v).mp hv
    exact h s p

namespace PathReached

theorem loopC {S : System V} {v : V} (hv : PathReached S .C v) :
    PathReached S .C (S.ν • S.U v) := .edge .loopC hv
theorem shiftC {S : System V} {v : V} (hv : PathReached S .C v) :
    PathReached S .Y (S.X v) := .edge .shiftC hv
theorem reverseShiftC {S : System V} {v : V} (hv : PathReached S .C v) :
    PathReached S .Y (S.ν • S.X (S.E v)) := .edge .reverseShiftC hv
theorem shiftY {S : System V} {v : V} (hv : PathReached S .Y v) :
    PathReached S .Y (S.X v) := .edge .shiftY hv
theorem returnY {S : System V} {v : V} (hv : PathReached S .Y v) :
    PathReached S .C (-(S.U v)) := .edge .returnY hv
theorem reverseReturnY {S : System V} {v : V} (hv : PathReached S .Y v) :
    PathReached S .C (S.U (S.E v)) := .edge .reverseReturnY hv

end PathReached

/-- The source paired table, with its type recorded explicitly. No disjointness
condition is part of this positivity certificate. -/
def PairedCertificate (S : System V) : Prop :=
  (S.ν = 1 ∧ Nonempty (ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap
    S.E.toLinearMap S.e S.c S.h S.φ)) ∨
  (S.ν = -1 ∧ Nonempty (ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap
    S.E.toLinearMap S.e S.c S.h))

end HGM.Reversible
