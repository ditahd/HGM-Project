import HGM.Monoid.Systems.ConeSupplements

/-!
# Prescribed finite-order cones in Theorem 3.11

The first return generates a spanning orbit inside the given cone. Convexity
then identifies its interior with that of its closure. The same argument works
for each odd phase, allowing separation to descend to the least closed cone.
For even phases we use the two images of the interior separately, since the
union defining a phase need not be convex.
-/

noncomputable section

open Set HGM.ConeSystems HGM.FinitePhaseOrbit HGM.PingPong

namespace HGM.Monoid.ConeSupplements

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {S : RankOneSystem V} {d m n : ℕ}

/-- Separation of the given cone, in the sense of Definition 3.9(b). -/
def RawOddFiniteCert.Separated (R : RawOddFiniteCert S d m) : Prop :=
  ∀ k, 0 < k → k < m →
    Disjoint (interior (R.C : Set V)) (interior (oddPhase S.X.toLinearMap R.C k))

/-- Forget the closedness of an even certificate while retaining its carrier. -/
def RawEvenFiniteCert.ofEvenPhased
    (P : EvenFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ n) :
    RawEvenFiniteCert S n where
  antiperiod_pos := P.antiperiod_pos
  antiperiod := P.antiperiod
  least_antiperiod := P.least_antiperiod
  C := P.C
  seed := P.seed
  c_C := P.c_C
  phi_C := P.phi_C
  negU_X_C := fun k hk hkn v hv => P.negU_Y k hk hkn _ (Or.inl ⟨v, hv, rfl⟩)
  negU_X_E_C := fun k hk hkn v hv => P.negU_Y k hk hkn _ (Or.inr ⟨v, hv, rfl⟩)

/-- Forget the closedness of an odd certificate while retaining its carrier. -/
def RawOddFiniteCert.ofOddPhased
    (P : OddFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h d m) :
    RawOddFiniteCert S d m where
  dimension_at_least_three := P.dimension_at_least_three
  dimension_odd := P.dimension_odd
  period_pos := P.period_pos
  period := P.period
  least_period := P.least_period
  C := P.C
  seed := P.seed
  c_C := P.c_C
  h_C := P.h_C
  negE_C_eq := P.negE_C_eq
  negU_Y := fun k hk hkm v hv => P.negU_Y k hk hkm _ ⟨v, hv, rfl⟩

private theorem interior_nonempty_of_first_return [FiniteDimensional ℝ V]
    (C : PointedCone ℝ V) (he : S.e ∈ C)
    (hret : ∀ v ∈ C, -(S.U (S.X v)) ∈ C)
    (hcyc : Submodule.span ℝ (range fun k : ℕ => (S.A.toLinearMap ^ k) S.e) = ⊤) :
    (interior (C : Set V)).Nonempty := by
  apply cone_interior_nonempty C
  rw [eq_top_iff, ← hcyc]
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  have hA : MapsTo S.A.toLinearMap (C : Set V) C := hret
  change (S.A.toLinearMap ^ k) S.e ∈ C
  rw [Module.End.pow_apply]
  exact hA.iterate k he

namespace RawEvenFiniteCert

variable (R : RawEvenFiniteCert S n)

/-- The entire generating orbit belongs to the prescribed cone. -/
theorem generated_subset : Reversible.PhasedGeneratedSet S n ⊆ R.C := by
  intro v hv
  induction hv with
  | seed => exact R.seed
  | U_C _ ih => exact R.U_mem ih
  | phaseReturn k hk hkn _ ih => exact R.negU_X_C k hk hkn _ ih
  | phaseReturnE k hk hkn _ ih => exact R.negU_X_E_C k hk hkn _ ih

/-- Taking closed conic hulls gives containment in the closure of the certificate. -/
theorem minimal_le_closure : closedHull (Reversible.PhasedGeneratedSet S n) ≤ R.C.closure :=
  closedHull_minimal isClosed_closure (R.generated_subset.trans subset_closure)

/-- Every closed certificate contains the closed hull of the orbit. -/
theorem minimal_le (hc : IsClosed (R.C : Set V)) :
    closedHull (Reversible.PhasedGeneratedSet S n) ≤ R.C :=
  closedHull_minimal hc R.generated_subset

variable [FiniteDimensional ℝ V]

/-- The first return places the cyclic orbit of the seed in the prescribed cone. -/
theorem interior_nonempty (hn : 2 ≤ n)
    (hcyc : Submodule.span ℝ (range fun k : ℕ => (S.A.toLinearMap ^ k) S.e) = ⊤) :
    (interior (R.C : Set V)).Nonempty := by
  apply interior_nonempty_of_first_return R.C R.seed _ hcyc
  simpa only [pow_one] using R.negU_X_C 1 (by omega) hn

theorem interior_closure (hn : 2 ≤ n)
    (hcyc : Submodule.span ℝ (range fun k : ℕ => (S.A.toLinearMap ^ k) S.e) = ⊤) :
    interior (R.C.closure : Set V) = interior (R.C : Set V) :=
  R.C.convex.interior_closure_eq_interior_of_nonempty_interior (R.interior_nonempty hn hcyc)

theorem salient (hn : 2 ≤ n)
    (hcyc : Submodule.span ℝ (range fun k : ℕ => (S.A.toLinearMap ^ k) S.e) = ⊤)
    (hsep : ∀ v, (∀ k : ℕ, S.c ((S.X.toLinearMap ^ k) v) = 0) → v = 0) :
    Salient (R.C : Set V) :=
  fun v hv hneg => R.closure_salient hn hcyc hsep v (subset_closure hv) (subset_closure hneg)

/-- The central sign holds also on the interior of the reversed cone. -/
theorem sign_central :
    ∀ v ∈ interior (R.C : Set V) ∪ interior (S.E '' (R.C : Set V)),
      0 < separationSign S v := by
  have hp : ∀ v ∈ interior (R.C : Set V), 0 < separationSign S v := by
    intro v hv
    have hc := Separation.positive_on_interior S.c (observation_ne_zero S) R.c_C hv
    have hphi := R.phi_C v (interior_subset hv)
    rw [RankOneSystem.φ_apply] at hphi
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hc (by linarith))
  have he : interior (S.E '' (R.C : Set V)) = S.E '' interior (R.C : Set V) :=
    (S.E.toContinuousLinearEquiv.toHomeomorph.image_interior _).symm
  rw [he]
  rintro v (hv | ⟨w, hw, rfl⟩)
  · exact hp v hv
  · rw [separationSign_E]
    exact hp w hw

omit [FiniteDimensional ℝ V] in
/-- Both observations are strictly positive on the interior of the phase union. -/
theorem c_h_evenPhase_pos {k : ℕ} (hk : 0 < k) (hkn : k < n) {v : V}
    (hv : v ∈ interior (evenPhase S.X.toLinearMap S.E.toLinearMap R.C k)) :
    0 < S.c v ∧ 0 < S.h v :=
  ⟨Separation.positive_on_interior S.c (observation_ne_zero S)
    (fun _ hw => (R.c_h_evenPhase_nonneg hk hkn hw).1) hv,
   Separation.positive_on_interior S.h (previous_observation_ne_zero S)
    (fun _ hw => (R.c_h_evenPhase_nonneg hk hkn hw).2) hv⟩

/-- The two images of the central interior have negative quadratic sign. -/
theorem sign_phase {k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ∀ v ∈ evenPhase S.X.toLinearMap S.E.toLinearMap (interior (R.C : Set V)) k,
      separationSign S v < 0 := by
  have hsub : evenPhase S.X.toLinearMap S.E.toLinearMap (interior (R.C : Set V)) k ⊆
      interior (evenPhase S.X.toLinearMap S.E.toLinearMap R.C k) := by
    apply interior_maximal
    · exact union_subset_union (image_mono interior_subset) (image_mono interior_subset)
    · unfold evenPhase
      rw [← SignedPowers.toLinearMap_pow]
      exact ((S.X ^ k).toContinuousLinearEquiv.toHomeomorph.isOpenMap _ isOpen_interior).union
        (((S.X ^ k) * S.E).toContinuousLinearEquiv.toHomeomorph.isOpenMap _ isOpen_interior)
  intro v hv
  obtain ⟨hc, hh⟩ := R.c_h_evenPhase_pos hk hkn (hsub hv)
  exact neg_neg_of_pos (mul_pos hc hh)

end RawEvenFiniteCert

namespace RawOddFiniteCert

variable (R : RawOddFiniteCert S d m)

/-- The nonzero phase returns all stay in the original cone. -/
theorem returnState_subset : {v | ReturnState S.X S.U.toLinearMap S.e m v} ⊆ R.C := by
  intro v hv
  apply returnState_mem R.seed _ hv
  intro k hk hkm w hw
  have h := R.negU_Y k hk hkm w hw
  rw [← SignedPowers.toLinearMap_pow] at h
  exact h

/-- Taking closed conic hulls gives containment in the closure of the certificate. -/
theorem minimal_le_closure : minimalOddFiniteCone S m ≤ R.C.closure :=
  closedHull_minimal isClosed_closure (R.returnState_subset.trans subset_closure)

/-- Every closed certificate contains the closed hull of the orbit. -/
theorem minimal_le (hc : IsClosed (R.C : Set V)) : minimalOddFiniteCone S m ≤ R.C :=
  closedHull_minimal hc R.returnState_subset

variable [FiniteDimensional ℝ V]

/-- At period one the seed is fixed by the first return, so cyclicity
still yields a spanning subset of the cone. -/
theorem interior_nonempty (hν : S.ν = -1)
    (hcyc : Submodule.span ℝ (range fun k : ℕ => (S.A.toLinearMap ^ k) S.e) = ⊤) :
    (interior (R.C : Set V)).Nonempty := by
  by_cases hm : 1 < m
  · apply interior_nonempty_of_first_return R.C R.seed _ hcyc
    simpa only [pow_one] using R.negU_Y 1 (by omega) hm
  · have hm' : m = 1 := le_antisymm (le_of_not_gt hm) R.period_pos
    have hX : S.X.toLinearMap = LinearMap.id := by simpa [hm'] using R.period
    have hfix : S.A.toLinearMap S.e = S.e := by
      change -(S.U (S.X.toLinearMap S.e)) = S.e
      simp [hX, S.U_e, hν]
    apply cone_interior_nonempty R.C
    rw [eq_top_iff, ← hcyc]
    apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    change (S.A.toLinearMap ^ k) S.e ∈ R.C
    rw [Module.End.pow_apply, Function.iterate_fixed hfix]
    exact R.seed

theorem interior_closure (hν : S.ν = -1)
    (hcyc : Submodule.span ℝ (range fun k : ℕ => (S.A.toLinearMap ^ k) S.e) = ⊤) :
    interior (R.C.closure : Set V) = interior (R.C : Set V) :=
  R.C.convex.interior_closure_eq_interior_of_nonempty_interior (R.interior_nonempty hν hcyc)

/-- Periodicity extends the phase signs to all forward observations. -/
theorem closure_salient
    (hsep : ∀ v, (∀ k : ℕ, S.c ((S.X.toLinearMap ^ k) v) = 0) → v = 0) :
    Salient (R.C.closure : Set V) := by
  have hnonneg (v : V) (hv : v ∈ R.C.closure) (k : ℕ) : 0 ≤ S.c ((S.X.toLinearMap ^ k) v) := by
    have hr : S.X.toLinearMap ^ (k % m) = S.X.toLinearMap ^ k :=
      pow_eq_pow_of_modEq (Nat.mod_mod k m) R.period
    rw [← hr]
    by_cases hk : k % m = 0
    · simpa [hk] using R.toOddPhased.c_C v hv
    · exact R.toOddPhased.c_Y _ (Nat.pos_of_ne_zero hk) (Nat.mod_lt _ R.period_pos)
        _ ⟨v, hv, rfl⟩
  intro v hv hneg
  apply hsep v
  intro k
  have hh := hnonneg (-v) hneg k
  rw [map_neg, map_neg] at hh
  exact le_antisymm (neg_nonneg.mp hh) (hnonneg v hv k)

theorem salient
    (hsep : ∀ v, (∀ k : ℕ, S.c ((S.X.toLinearMap ^ k) v) = 0) → v = 0) :
    Salient (R.C : Set V) :=
  fun v hv hneg => R.closure_salient hsep v (subset_closure hv) (subset_closure hneg)

/-- Each odd phase is a homeomorphic image of the given cone. -/
theorem phase_interior_closure (hν : S.ν = -1)
    (hcyc : Submodule.span ℝ (range fun k : ℕ => (S.A.toLinearMap ^ k) S.e) = ⊤) (k : ℕ) :
    interior (oddPhase S.X.toLinearMap R.C.closure k) =
      interior (oddPhase S.X.toLinearMap R.C k) := by
  unfold oddPhase
  rw [← SignedPowers.toLinearMap_pow]
  let H := (S.X ^ k).toContinuousLinearEquiv.toHomeomorph
  change interior (H '' (R.C.closure : Set V)) = interior (H '' (R.C : Set V))
  rw [← H.image_interior, ← H.image_interior, R.interior_closure hν hcyc]

/-- Closure preserves and reflects the separation condition. -/
theorem toOddPhased_separated_iff (hν : S.ν = -1)
    (hcyc : Submodule.span ℝ (range fun k : ℕ => (S.A.toLinearMap ^ k) S.e) = ⊤) :
    R.toOddPhased.Separated ↔ R.Separated := by
  unfold OddFiniteOrder.Separated Separated
  rw [show R.toOddPhased.C = R.C.closure from rfl, R.interior_closure hν hcyc]
  simp only [R.phase_interior_closure hν hcyc, R.interior_nonempty hν hcyc, true_and]

/-- The least closed certificate inherits separation from any prescribed
certificate, even if the prescribed cone is not closed. -/
theorem minimal_separated (hν : S.ν = -1) (hpos : S.PositiveOdd)
    (hcyc : Submodule.span ℝ (range fun k : ℕ => (S.A.toLinearMap ^ k) S.e) = ⊤)
    (hsep : R.Separated) :
    (minimalOddFiniteCone_oddPhased S hν hpos R.dimension_at_least_three R.dimension_odd
      R.period_pos R.period R.least_period).Separated := by
  let P := minimalOddFiniteCone_oddPhased S hν hpos R.dimension_at_least_three R.dimension_odd
    R.period_pos R.period R.least_period
  have hsub : (P.C : Set V) ⊆ R.toOddPhased.C := R.minimal_le_closure
  refine ⟨(ofOddPhased P).interior_nonempty hν hcyc, ?_⟩
  intro k hk hkm
  have hdis := ((R.toOddPhased_separated_iff hν hcyc).mpr hsep).2 k hk hkm
  exact hdis.mono (interior_mono hsub) (interior_mono (image_mono hsub))

end RawOddFiniteCert

end HGM.Monoid.ConeSupplements
