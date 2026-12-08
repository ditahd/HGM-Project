import HGM.Monoid.Systems.Paths
import HGM.Monoid.Systems.Morphisms

/-!
# Transport of uniform path positivity

A morphism sends the vector attached to each typed path to the vector
attached to the same path in the target. Its scalar observation is exactly
preserved. Thus positivity is equivalent across every morphism, without a
surjectivity requirement.
-/

namespace HGM.Reversible

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] {S : System V} {T : System W}

namespace Hom

theorem map_pathEdge (f : Hom S T) {s t : PathState} (a : PathEdge s t) (v : V) :
    f (a.operator S v) = a.operator T (f v) := by
  cases a with
  | loopC =>
      change f (S.ν • S.U v) = T.ν • T.U (f v)
      rw [f.map_smul, f.map_U, f.map_type]
  | shiftC =>
      change f (S.X v) = T.X (f v)
      exact f.map_X v
  | reverseShiftC =>
      change f (S.ν • S.X (S.E v)) = T.ν • T.X (T.E (f v))
      rw [f.map_smul, f.map_X, f.map_E, f.map_type]
  | shiftY =>
      change f (S.X v) = T.X (f v)
      exact f.map_X v
  | returnY =>
      change f (-(S.U v)) = -(T.U (f v))
      rw [f.map_neg, f.map_U]
  | reverseReturnY =>
      change f (S.U (S.E v)) = T.U (T.E (f v))
      rw [f.map_U, f.map_E]

theorem map_allowedPath (f : Hom S T) {s t : PathState}
    (p : AllowedPath s t) (v : V) :
    f (p.operator S v) = p.operator T (f v) := by
  induction p with
  | nil => simp only [AllowedPath.operator, LinearMap.id_apply]
  | snoc p a ih =>
      simp only [AllowedPath.operator, LinearMap.comp_apply]
      rw [f.map_pathEdge, ih]

theorem map_pathReached (f : Hom S T) {s : PathState} {v : V}
    (hv : PathReached S s v) : PathReached T s (f v) := by
  obtain ⟨p, hp⟩ := (pathReached_iff_path S s v).mp hv
  apply (pathReached_iff_path T s (f v)).mpr
  refine ⟨p, ?_⟩
  rw [← f.map_e, ← f.map_allowedPath, hp]

/-- The observable along the same finite typed path is exactly preserved. -/
theorem path_observation (f : Hom S T) {s : PathState}
    (p : AllowedPath .C s) :
    T.c (p.operator T T.e) = S.c (p.operator S S.e) := by
  rw [← f.map_e, ← f.map_allowedPath, f.map_c]

theorem pathPositive_iff (f : Hom S T) : PathPositive S ↔ PathPositive T := by
  rw [pathPositive_iff_paths, pathPositive_iff_paths]
  constructor
  · intro h s p
    rw [f.path_observation p]
    exact h s p
  · intro h s p
    rw [← f.path_observation p]
    exact h s p

end Hom

theorem Iso.pathPositive_iff (f : Iso S T) : PathPositive S ↔ PathPositive T :=
  f.toHom.pathPositive_iff

end HGM.Reversible
