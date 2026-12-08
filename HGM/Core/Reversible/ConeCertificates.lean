import HGM.Core.Reversible.OddOrbitCone
import HGM.Core.Reversible.FiniteOrderOrbit
import HGM.Core.Reversible.Observation

/-! # Odd certificates and the canonical state decomposition

The statements of `cor:odd-certificates` for the actual signed group of
a rank-one system.  The supporting state and closed-hull arguments are
in `ConeSystems`; the invariant orbit cone is in `OddOrbitCone`.
-/

noncomputable section

open Set
open scoped Pointwise

namespace HGM.RankOneSystem

open HGM.ConeSystems HGM.OddOrbitCone

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable (S : HGM.RankOneSystem V)

/-- The two canonical closed generated cones. -/
def distinguishedStateCone : PointedCone ℝ V :=
  closedHull {v | OddGenerated S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e false v}

def auxiliaryStateCone : PointedCone ℝ V :=
  closedHull {v | OddGenerated S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e true v}

omit [FiniteDimensional ℝ V] in
theorem signedOrbit_iff_orbit (hν : S.ν = -1) (v : V) :
    SignedOrbit S.X S.U.toLinearMap S.e v ↔ groupOrbit S.signedGroup S.e v :=
  signedOrbit_iff_groupOrbit (S.U_involutive_of_odd hν)

omit [FiniteDimensional ℝ V] in
theorem generated_mem_orbit {b : Bool} {v : V} (hν : S.ν = -1)
    (hv : OddGenerated S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e b v) :
    v ∈ groupOrbit S.signedGroup S.e := by
  apply (S.signedOrbit_iff_orbit hν v).mp
  apply odd_generated_subset_signedOrbit (by simpa [hν] using S.E_e)
    (S.E_U_commute_of_odd hν) (fun y => (S.E_X_symm y).symm) S.E_X hv

omit [FiniteDimensional ℝ V] in
theorem distinguishedStateCone_le_orbitCone (hν : S.ν = -1) :
    S.distinguishedStateCone ≤ S.oddOrbitCone :=
  closedHull_minimal S.oddOrbitCone_closed
    (fun _ hv => orbit_subset_groupCone _ _ (S.generated_mem_orbit hν hv))

omit [FiniteDimensional ℝ V] in
theorem auxiliaryStateCone_le_orbitCone (hν : S.ν = -1) :
    S.auxiliaryStateCone ≤ S.oddOrbitCone :=
  closedHull_minimal S.oddOrbitCone_closed
    (fun _ hv => orbit_subset_groupCone _ _ (S.generated_mem_orbit hν hv))

/-- The closed cone obtained by summing the three canonical states. -/
def stateSumCone : PointedCone ℝ V :=
  S.distinguishedStateCone ⊔ S.auxiliaryStateCone ⊔
    S.auxiliaryStateCone.map S.negativeReverser.toLinearMap

theorem stateSumCone_le_orbitCone (hν : S.ν = -1) :
    S.stateSumCone ≤ S.oddOrbitCone := by
  apply sup_le
  · exact sup_le (S.distinguishedStateCone_le_orbitCone hν) (S.auxiliaryStateCone_le_orbitCone hν)
  · rintro v ⟨y, hy, rfl⟩
    have hyZ := S.auxiliaryStateCone_le_orbitCone hν hy
    change S.negativeReverser y ∈ (S.oddOrbitCone : Set V)
    rw [← S.oddOrbitCone_negativeReverser_image hν]
    exact ⟨y, hyZ, rfl⟩

omit [FiniteDimensional ℝ V] in
theorem orbit_subset_stateSumCone (hν : S.ν = -1) :
    groupOrbit S.signedGroup S.e ⊆ S.stateSumCone := by
  intro v hv
  have hs := (S.signedOrbit_iff_orbit hν v).mpr hv
  have hEe : S.E S.e = -S.e := by simpa [hν] using S.E_e
  have hUe : S.U S.e = -S.e := by simpa [hν] using S.U_e
  rcases (odd_orbit_states S.E_involutive (S.U_involutive_of_odd hν) hEe hUe
    (S.E_U_commute_of_odd hν) (fun y => (S.E_X_symm y).symm) S.E_X).mp hs with
    hc | hy | ⟨y, hy, rfl⟩
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (subset_closedHull hc))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (subset_closedHull hy))
  · exact Submodule.mem_sup_right ⟨y, subset_closedHull hy, rfl⟩

/-- The unconditional closed-hull version of the decomposition. -/
theorem oddOrbitCone_eq_closure_stateSum (hν : S.ν = -1) :
    S.oddOrbitCone = S.stateSumCone.closure := by
  apply le_antisymm
  · exact closedHull_minimal isClosed_closure
      (fun _ hv => subset_closure (S.orbit_subset_stateSumCone hν hv))
  · exact closure_minimal (S.stateSumCone_le_orbitCone hν) S.oddOrbitCone_closed

/-- The sum of the three canonical closed cones is closed. Its summands
lie in `Z`, where `μ` is strictly positive away from zero; compact bases
therefore prevent cancellation by unbounded summands. -/
theorem stateSumCone_closed (hν : S.ν = -1) (hpos : S.PositiveOdd)
    (hsep : S.ObservationSeparates) : IsClosed (S.stateSumCone : Set V) := by
  let C := S.distinguishedStateCone
  let Y := S.auxiliaryStateCone
  let D := Y.map S.negativeReverser.toLinearMap
  have hc : IsClosed (C : Set V) := closedHull_isClosed _
  have hy : IsClosed (Y : Set V) := closedHull_isClosed _
  have hd : IsClosed (D : Set V) :=
    S.negativeReverser.toContinuousLinearEquiv.toHomeomorph.isClosedMap _ hy
  have hCZ : (C : Set V) ⊆ S.oddOrbitCone := S.distinguishedStateCone_le_orbitCone hν
  have hYZ : (Y : Set V) ⊆ S.oddOrbitCone := S.auxiliaryStateCone_le_orbitCone hν
  have hDZ : (D : Set V) ⊆ S.oddOrbitCone := by
    intro v hv
    exact S.stateSumCone_le_orbitCone hν (Submodule.mem_sup_right hv)
  have hsumZ : (C : Set V) + (Y : Set V) ⊆ S.oddOrbitCone := by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact S.oddOrbitCone.add_mem (hCZ hu) (hYZ hv)
  have hμ : ∀ v ∈ S.oddOrbitCone, v ≠ 0 → 0 < S.μ v :=
    fun v hv hv0 => S.μ_pos_oddOrbitCone hpos hsep hv hv0
  have hsum := isClosed_add_of_positive S.oddOrbitCone S.oddOrbitCone_closed S.μ hμ hc hy hCZ hYZ
  have hall := isClosed_add_of_positive S.oddOrbitCone S.oddOrbitCone_closed S.μ hμ hsum hd hsumZ hDZ
  change IsClosed ((C ⊔ Y ⊔ D : PointedCone ℝ V) : Set V)
  simpa only [Submodule.coe_sup] using hall

/-- The closed-sum equality in `cor:odd-certificates`. -/
theorem oddOrbitCone_eq_stateSum (hν : S.ν = -1) (hpos : S.PositiveOdd)
    (hsep : S.ObservationSeparates) : S.oddOrbitCone = S.stateSumCone := by
  rw [S.oddOrbitCone_eq_closure_stateSum hν]
  apply SetLike.coe_injective
  exact (S.stateSumCone_closed hν hpos hsep).closure_eq

/-- The same equality in the manuscript's Minkowski-sum notation,
`Z=C₀+Y₀-EY₀`. -/
theorem oddOrbitCone_eq_state_sum (hν : S.ν = -1) (hpos : S.PositiveOdd)
    (hsep : S.ObservationSeparates) :
    (S.oddOrbitCone : Set V) =
      (S.distinguishedStateCone : Set V) + (S.auxiliaryStateCone : Set V) +
        (fun v => -(S.E v)) '' (S.auxiliaryStateCone : Set V) := by
  rw [S.oddOrbitCone_eq_stateSum hν hpos hsep]
  simp only [stateSumCone, Submodule.coe_sup, PointedCone.coe_map]
  rfl

theorem oddOrbitCone_pow_mem (k : ℕ) {v : V} (hv : v ∈ S.oddOrbitCone) :
    (S.X.toLinearMap ^ k) v ∈ S.oddOrbitCone := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    simpa [pow_succ', Module.End.mul_apply] using
      S.oddOrbitCone_group_invariant S.X S.X_mem_signedGroup _ ih

/-- For finite-order `X`, the invariant orbit cone supplies design (d),
the converse finite certificate in `cor:odd-certificates`. -/
def oddPhasedFromPositive (hν : S.ν = -1) (hpos : S.PositiveOdd) {d m : ℕ}
    (hd : 3 ≤ d) (hodd : Odd d) (hm : 0 < m)
    (hp : S.X.toLinearMap ^ m = LinearMap.id)
    (hleast : ∀ k, 0 < k → S.X.toLinearMap ^ k = LinearMap.id → m ≤ k) :
    OddFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h d m where
  dimension_at_least_three := hd
  dimension_odd := hodd
  period_pos := hm
  period := hp
  least_period := hleast
  C := S.oddOrbitCone
  closed_C := S.oddOrbitCone_closed
  seed := S.e_mem_oddOrbitCone
  c_C := S.c_nonneg_oddOrbitCone hpos
  h_C := S.h_nonneg_oddOrbitCone hpos
  negE_C_eq := S.oddOrbitCone_negativeReverser_image hν
  c_Y := by
    rintro k hk hkm _ ⟨v, hv, rfl⟩
    exact S.c_nonneg_oddOrbitCone hpos _ (S.oddOrbitCone_pow_mem k hv)
  h_Y := by
    rintro k hk hkm _ ⟨v, hv, rfl⟩
    exact S.h_nonneg_oddOrbitCone hpos _ (S.oddOrbitCone_pow_mem k hv)
  negU_Y := by
    rintro k hk hkm _ ⟨v, hv, rfl⟩
    exact S.oddOrbitCone_group_invariant S.signedReflection S.signedReflection_mem_signedGroup
      _ (S.oddOrbitCone_pow_mem k hv)

theorem positiveOdd_iff_phased (hν : S.ν = -1) {d m : ℕ}
    (hd : 3 ≤ d) (hodd : Odd d) (hm : 0 < m)
    (hp : S.X.toLinearMap ^ m = LinearMap.id)
    (hleast : ∀ k, 0 < k → S.X.toLinearMap ^ k = LinearMap.id → m ≤ k) :
    S.PositiveOdd ↔ Nonempty
      (OddFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h d m) := by
  constructor
  · intro hpos
    exact ⟨S.oddPhasedFromPositive hν hpos hd hodd hm hp hleast⟩
  · rintro ⟨T⟩ g hg
    apply HGM.FinitePhaseOrbit.oddPhased_nonnegative T (S.U_involutive_of_odd hν)
      (by simpa [hν] using S.U_e)
    exact (S.signedOrbit_iff_orbit hν (g S.e)).mpr ⟨g, hg, rfl⟩

/-- The least-period data can be selected from the finite-order
hypothesis; it is not an additional certificate assumption. -/
theorem positiveOdd_iff_exists_phased (hν : S.ν = -1) {d : ℕ}
    (hd : 3 ≤ d) (hodd : Odd d)
    (hfinite : ∃ m : ℕ, 0 < m ∧ S.X.toLinearMap ^ m = LinearMap.id) :
    S.PositiveOdd ↔ ∃ m : ℕ, Nonempty
      (OddFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h d m) := by
  classical
  constructor
  · intro hpos
    have hs := Nat.find_spec hfinite
    exact ⟨Nat.find hfinite, ⟨S.oddPhasedFromPositive hν hpos hd hodd hs.1 hs.2
      (fun k hk hp => Nat.find_min' hfinite ⟨hk, hp⟩)⟩⟩
  · rintro ⟨m, ⟨T⟩⟩ g hg
    apply HGM.FinitePhaseOrbit.oddPhased_nonnegative T (S.U_involutive_of_odd hν)
      (by simpa [hν] using S.U_e)
    exact (S.signedOrbit_iff_orbit hν (g S.e)).mpr ⟨g, hg, rfl⟩

/-- The invariant paired system `(Z,Z)` cannot be separated. -/
theorem invariantOddPair_not_separated (hν : S.ν = -1) (hpos : S.PositiveOdd)
    (hcyclic : Submodule.span ℝ (Set.range fun n : ℕ => (S.A ^ n) S.e) = ⊤) :
    ¬ (S.oddPairedOrbitCone hν hpos).Separated := by
  intro hs
  obtain ⟨v, hv⟩ := S.oddOrbitCone_interior_nonempty hcyclic
  exact Set.disjoint_left.mp hs.2 hv hv

/-- Coprimality of the two characteristic polynomials discharges the
observation-separation hypothesis in the closed-state decomposition. -/
theorem oddOrbitCone_eq_state_sum_of_coprime (hν : S.ν = -1) (hpos : S.PositiveOdd)
    (hcop : IsCoprime S.A.toLinearMap.charpoly S.B.toLinearMap.charpoly) :
    (S.oddOrbitCone : Set V) =
      (S.distinguishedStateCone : Set V) + (S.auxiliaryStateCone : Set V) +
        (fun v => -(S.E v)) '' (S.auxiliaryStateCone : Set V) := by
  obtain ⟨_, _, hirred⟩ := HGM.Companion.cyclic_and_irreducible_of_coprime_charpoly
    S.A.toLinearMap S.B.toLinearMap S.e (S.φ.comp S.B.toLinearMap) S.A_sub_B hcop
  exact S.oddOrbitCone_eq_state_sum hν hpos (S.observationSeparates_of_irreducible hirred)

/-- Forward coordinates separate vectors in an irreducible rank-one
system: finite-dimensional invertibility supplies the negative indices. -/
theorem forwardObservations_separate_of_irreducible (hirred : S.PairIrreducible) :
    ∀ v, (∀ n : ℕ, S.c ((S.X.toLinearMap ^ n) v) = 0) → v = 0 := by
  intro v hv
  apply S.observationSeparates_of_irreducible hirred v
  have hinv : v ∈ S.invisible := (S.mem_invisible_iff_forward v).mpr (by
    intro n
    simpa only [LinearEquiv.pow_apply, Module.End.pow_apply] using hv n)
  exact (S.mem_invisible v).mp hinv

/-- `lem:even-proper` for an actual rank-one realization, with cyclicity
and forward observability derived from the coprime polynomial data. -/
theorem evenPaired_nondegenerate
    (T : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ)
    (hcop : IsCoprime S.A.toLinearMap.charpoly S.B.toLinearMap.charpoly) :
    Salient (T.C : Set V) ∧ Salient (T.Y : Set V) ∧
      (interior (T.C : Set V)).Nonempty ∧ (interior (T.Y : Set V)).Nonempty := by
  obtain ⟨hcyc, _, hirred⟩ := HGM.Companion.cyclic_and_irreducible_of_coprime_charpoly
    S.A.toLinearMap S.B.toLinearMap S.e (S.φ.comp S.B.toLinearMap) S.A_sub_B hcop
  have hA : S.A.toLinearMap = -(S.U.toLinearMap.comp S.X.toLinearMap) := rfl
  have hcyc' : Submodule.span ℝ (Set.range (fun n : ℕ => ((-S.U.toLinearMap.comp S.X.toLinearMap) ^ n) S.e)) = ⊤ := by
    simpa only [hA] using hcyc
  have hsep := S.forwardObservations_separate_of_irreducible hirred
  obtain ⟨hCi, hYi⟩ := T.interior_nonempty S.X.toContinuousLinearEquiv.isOpenMap hcyc'
  exact ⟨T.salient_C S.X.injective hsep, T.salient_Y hsep, hCi, hYi⟩

end HGM.RankOneSystem
