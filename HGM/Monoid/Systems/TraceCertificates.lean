import HGM.Monoid.Systems.Trace
import HGM.Core.Reversible.ConeCertificates

/-! # The orthogonal generated table and the invariant cone

The generated states retain their table labels. They differ from uniform
path endpoints, whose two reached sets are both the full signed orbit in
orthogonal type. This distinction is essential for disjointness.
-/

noncomputable section

namespace HGM.Reversible

open scoped Pointwise

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {S : System V}

/-- The literal closed hulls of the two generated states form the orbit table. -/
def PathPositive.oddGeneratedTable (hpos : PathPositive S) (hν : S.ν = -1) :
    ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h :=
  let P := S.oddPairedOrbitCone hν (hpos.positiveOdd hν)
  ConeSystems.oddCanonical
    S.X.toLinearMap.continuous_of_finiteDimensional
    S.U.toLinearMap.continuous_of_finiteDimensional
    S.E.toLinearMap.continuous_of_finiteDimensional
    S.c.continuous_of_finiteDimensional S.h.continuous_of_finiteDimensional
    S.E_involutive
    (fun v hv => P.c_C v (ConeSystems.odd_generated_minimal P hv))
    (fun v hv => P.h_C v (ConeSystems.odd_generated_minimal P hv))
    (fun v hv => P.c_Y v (ConeSystems.odd_generated_minimal P hv))
    (fun v hv => P.h_Y v (ConeSystems.odd_generated_minimal P hv))

@[simp] theorem PathPositive.oddGeneratedTable_C (hpos : PathPositive S)
    (hν : S.ν = -1) : (hpos.oddGeneratedTable hν).C = S.distinguishedStateCone := rfl

@[simp] theorem PathPositive.oddGeneratedTable_Y (hpos : PathPositive S)
    (hν : S.ν = -1) : (hpos.oddGeneratedTable hν).Y = S.auxiliaryStateCone := rfl

/-- The source decomposition `Z=C₀+Y₀-EY₀` is an equality of actual sets,
without an extra closure on the right. -/
theorem PathPositive.oddOrbitCone_eq_generated_sum (hpos : PathPositive S)
    (hred : Reduced S) (hν : S.ν = -1) :
    (S.oddOrbitCone : Set V) =
      ((hpos.oddGeneratedTable hν).C : Set V) +
        ((hpos.oddGeneratedTable hν).Y : Set V) +
        (fun v => -(S.E v)) '' ((hpos.oddGeneratedTable hν).Y : Set V) :=
  S.oddOrbitCone_eq_state_sum hν (hpos.positiveOdd hν) hred.observationSeparates

/-- A disjoint paired table makes the canonical generated table disjoint. -/
theorem PathPositive.oddGeneratedTable_separated (hpos : PathPositive S)
    (hred : Reduced S) (hν : S.ν = -1)
    (P : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) (hP : P.Separated) : (hpos.oddGeneratedTable hν).Separated := by
  have hA : S.A.toLinearMap = -S.U.toLinearMap.comp S.X.toLinearMap := rfl
  have hcyc : Submodule.span ℝ (Set.range fun n : ℕ =>
      ((-S.U.toLinearMap.comp S.X.toLinearMap) ^ n) S.e) = ⊤ := by
    rw [← hA]
    exact hred.cyclic_A
  let Q := S.oddPairedOrbitCone hν (hpos.positiveOdd hν)
  exact ConeSystems.oddCanonical_separated
    S.X.toLinearMap.continuous_of_finiteDimensional
    S.U.toLinearMap.continuous_of_finiteDimensional
    S.E.toLinearMap.continuous_of_finiteDimensional
    S.c.continuous_of_finiteDimensional S.h.continuous_of_finiteDimensional
    S.E_involutive
    (fun v hv => Q.c_C v (ConeSystems.odd_generated_minimal Q hv))
    (fun v hv => Q.h_C v (ConeSystems.odd_generated_minimal Q hv))
    (fun v hv => Q.c_Y v (ConeSystems.odd_generated_minimal Q hv))
    (fun v hv => Q.h_Y v (ConeSystems.odd_generated_minimal Q hv))
    S.X.toContinuousLinearEquiv.isOpenMap hcyc P hP

/-- Replacing both states by the invariant cone always loses disjointness. -/
theorem PathPositive.oddInvariantTable_not_separated (hpos : PathPositive S)
    (hred : Reduced S) (hν : S.ν = -1) :
    ¬ ((hpos.oddInvariantTable hν).paired S.E_involutive).Separated :=
  S.invariantOddPair_not_separated hν (hpos.positiveOdd hν) hred.cyclic_A_equiv_span

end HGM.Reversible
