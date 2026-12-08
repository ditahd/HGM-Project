import HGM.Core.Reversible.OddOrbitCone
import HGM.Core.Reversible.FiniteOrderOrbit

/-! # Odd positivity and cone certificates for rank-one systems

This file connects the actual subgroup orbit in `def:positive` to the
inductively generated signed orbit and the cone certificates in
`cor:odd-certificates`.  The parity assumption is precisely the odd
rank-one sign `ν = -1`.
-/

namespace HGM.RankOneSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : RankOneSystem V)

/-- Odd positivity can be tested on the inductive signed orbit.  Both
directions use the full subgroup orbit, including inverse shifts. -/
theorem positiveOdd_iff_signedOrbit (hν : S.ν = -1) :
    S.PositiveOdd ↔
      ∀ v, ConeSystems.SignedOrbit S.X S.U.toLinearMap S.e v → 0 ≤ S.c v := by
  constructor
  · intro hpos v hv
    rcases (ConeSystems.signedOrbit_iff_groupOrbit (S.U_involutive_of_odd hν)).mp hv with
      ⟨g, hg, rfl⟩
    exact hpos g hg
  · intro hpos g hg
    exact hpos _ ((ConeSystems.signedOrbit_iff_groupOrbit
      (S.U_involutive_of_odd hν)).mpr ⟨g, hg, rfl⟩)

/-- A paired odd cone system proves positivity without any topological
or finite-dimensional hypotheses. -/
theorem positiveOdd_of_oddPaired (hν : S.ν = -1)
    (K : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) : S.PositiveOdd := by
  apply (S.positiveOdd_iff_signedOrbit hν).mpr
  intro v hv
  have hUe : S.U S.e = -S.e := by simp [S.U_e, hν]
  have hXE : ∀ y, S.X (S.E y) = S.E (S.X.symm y) :=
    fun y => (S.E_X_symm y).symm
  rcases ConeSystems.signedOrbit_subset_odd_states S.E_involutive
    (S.U_involutive_of_odd hν) hUe (S.E_U_commute_of_odd hν) hXE hv with
    hc | hy | ⟨y, hy, rfl⟩
  · exact K.c_C _ (ConeSystems.odd_generated_minimal K hc)
  · exact K.c_Y _ (ConeSystems.odd_generated_minimal K hy)
  · rw [map_neg]
    change 0 ≤ -S.c (S.E y)
    rw [← S.h_eq_neg_c_E y]
    exact K.h_Y _ (ConeSystems.odd_generated_minimal K hy)

/-- A single invariant odd cone is, in particular, a paired certificate. -/
theorem positiveOdd_of_oddInvariant (hν : S.ν = -1)
    (K : ConeSystems.OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) : S.PositiveOdd :=
  S.positiveOdd_of_oddPaired hν (K.paired S.E_involutive)

/-- A finite phased odd certificate proves positivity on the subgroup
orbit, the phased implication in `cor:odd-certificates`. -/
theorem positiveOdd_of_oddPhased [TopologicalSpace V] (hν : S.ν = -1)
    {d m : ℕ}
    (K : ConeSystems.OddFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h d m) : S.PositiveOdd := by
  apply (S.positiveOdd_iff_signedOrbit hν).mpr
  intro v hv
  apply FinitePhaseOrbit.oddPhased_nonnegative K (S.U_involutive_of_odd hν) _ hv
  simpa [hν] using S.U_e

end HGM.RankOneSystem
