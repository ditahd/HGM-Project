import HGM.Monoid.Systems.Iterates
import HGM.Monoid.Systems.Positivity
import HGM.Core.Reversible.ConeCertificates
import HGM.Core.Reversible.RankOnePositivity

/-! # Ordinary positivity and orthogonal finite phases

Corollary `cor:orthogonal-phased` applies to arbitrary reversible linear systems.
The invariant cone supplies a table even when its phases coincide.
-/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The older signed-group predicate and the paper's uniform path
predicate agree in orthogonal type. -/
theorem pathPositive_iff_positiveOdd (S : System V) (hν : S.ν = -1) :
    PathPositive S ↔ S.PositiveOdd :=
  (pathPositive_iff_groupOrbit_of_odd S hν).trans S.positiveOdd_iff_groupOrbit.symm

/-- A phased orthogonal table proves ordinary positivity, independently
of whether its interiors are disjoint. -/
theorem OrthogonalFiniteOrderTable.pathPositive [TopologicalSpace V] {S : System V} {m : ℕ}
    (P : OrthogonalFiniteOrderTable S m) (hν : S.ν = -1) : PathPositive S :=
  (pathPositive_iff_positiveOdd S hν).mpr (S.positiveOdd_of_oddPhased hν P.toLegacy)

section Analytic

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- A prescribed least period gives a phased table from the invariant cone. -/
def orthogonalPhasedFromPositive (S : System W) (hν : S.ν = -1)
    (hpos : PathPositive S) {m : ℕ} (hm : 0 < m)
    (hp : S.X.toLinearMap ^ m = LinearMap.id)
    (hleast : ∀ k, 0 < k → S.X.toLinearMap ^ k = LinearMap.id → m ≤ k) :
    OrthogonalFiniteOrderTable S m :=
  OrthogonalFiniteOrderTable.ofLegacy
    (S.oddPhasedFromPositive hν ((pathPositive_iff_positiveOdd S hν).mp hpos)
      (d := 3) le_rfl (by decide) hm hp hleast)

/-- The finite-order equivalence at a prescribed least period. -/
theorem pathPositive_iff_orthogonalFiniteOrder (S : System W) (hν : S.ν = -1)
    {m : ℕ} (hm : 0 < m) (hp : S.X.toLinearMap ^ m = LinearMap.id)
    (hleast : ∀ k, 0 < k → S.X.toLinearMap ^ k = LinearMap.id → m ≤ k) :
    PathPositive S ↔ Nonempty (OrthogonalFiniteOrderTable S m) := by
  constructor
  · intro hpos
    exact ⟨orthogonalPhasedFromPositive S hν hpos hm hp hleast⟩
  · rintro ⟨P⟩
    exact P.pathPositive hν

/-- The least period is selected from the finite-order assumption;
it is not an extra input to the paper's equivalence. -/
theorem pathPositive_iff_exists_orthogonalPhased (S : System W) (hν : S.ν = -1)
    (hfinite : ∃ m : ℕ, 0 < m ∧ S.X.toLinearMap ^ m = LinearMap.id) :
    PathPositive S ↔ ∃ m : ℕ, Nonempty (OrthogonalFiniteOrderTable S m) := by
  classical
  constructor
  · intro hpos
    have hs := Nat.find_spec hfinite
    exact ⟨Nat.find hfinite, ⟨orthogonalPhasedFromPositive S hν hpos hs.1 hs.2
      (fun k hk hp => Nat.find_min' hfinite ⟨hk, hp⟩)⟩⟩
  · rintro ⟨m, ⟨P⟩⟩
    exact P.pathPositive hν

end Analytic

end HGM.Reversible
