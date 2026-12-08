import HGM.Monoid.Systems.Forms
import HGM.Monoid.Systems.PathsOdd
import HGM.Monoid.Systems.PositivityEven
import HGM.Core.Reversible.OddOrbitCone
import HGM.Core.Reversible.Consequences

/-!
# Proper cones and the trace bound for reduced reversible linear systems

Part I's invariant-cone lemma and trace lemma apply to every
reduced Levelt realization. Spectral coprimality is not needed: reachability
and observability supply exactly the cyclicity and separation used below.
-/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {S : System V}

/-- Reducedness says that all bilateral observations separate vectors. -/
theorem Reduced.bilateralObservationsSeparate (h : Reduced S) :
    ∀ v, (∀ n : ℤ, S.c ((S.X ^ n) v) = 0) → v = 0 := by
  intro v hv
  have hmem : v ∈ S.invisible := (S.mem_invisible v).mpr hv
  rwa [h.observable, Submodule.mem_bot] at hmem

/-- The first legal shift already proves the weak trace bound. -/
theorem PathPositive.delta_ge_one (hpos : PathPositive S) : 1 ≤ S.delta := by
  have hc := hpos .Y (S.X S.e) PathReached.seed.shiftC
  rw [S.c_X_e] at hc
  linarith

/-- Orthogonal positivity is positivity on the actual signed group orbit. -/
theorem PathPositive.positiveOdd (hpos : PathPositive S) (hν : S.ν = -1) :
    S.PositiveOdd :=
  S.positiveOdd_iff_groupOrbit.mpr
    ((pathPositive_iff_groupOrbit_of_odd S hν).mp hpos)

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- In finite dimension, forward observations suffice for reducedness. -/
theorem Reduced.forwardObservationsSeparate (h : Reduced S) :
    ∀ v, (∀ n : ℕ, S.c ((S.X.toLinearMap ^ n) v) = 0) → v = 0 := by
  intro v hv
  have hmem : v ∈ S.invisible := (S.mem_invisible_iff_forward v).mpr (by
    intro n
    simpa only [LinearEquiv.pow_apply, Module.End.pow_apply] using hv n)
  rwa [h.observable, Submodule.mem_bot] at hmem

/-- The cyclic basis is contained in the signed group orbit. -/
theorem Reduced.cyclic_A_equiv_span (h : Reduced S) :
    Submodule.span ℝ (Set.range fun n : ℕ => (S.A ^ n) S.e) = ⊤ := by
  have hc := h.cyclic_A
  change Submodule.span ℝ (Set.range fun n : ℕ =>
    (S.A.toLinearMap ^ n) S.e) = ⊤ at hc
  simpa only [LinearEquiv.pow_apply, Module.End.pow_apply] using hc

end FiniteDimensional

section Cones

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {T : System W}

omit [FiniteDimensional ℝ W] in
/-- The observation-separation interface of the invariant-cone engine. -/
theorem Reduced.observationSeparates (h : Reduced T) : T.ObservationSeparates :=
  h.bilateralObservationsSeparate

/-- Every even paired table has salient cones with nonempty interiors.
This is the part of properness independent of closedness of the table. -/
theorem Reduced.evenPaired_nondegenerate (h : Reduced T)
    (P : ConeSystems.EvenPaired T.X.toLinearMap T.U.toLinearMap
      T.E.toLinearMap T.e T.c T.h T.φ) :
    ConeSystems.Salient (P.C : Set W) ∧ ConeSystems.Salient (P.Y : Set W) ∧
      (interior (P.C : Set W)).Nonempty ∧ (interior (P.Y : Set W)).Nonempty := by
  have hA : T.A.toLinearMap = -T.U.toLinearMap.comp T.X.toLinearMap := rfl
  have hcyc : Submodule.span ℝ (Set.range fun n : ℕ =>
      ((-T.U.toLinearMap.comp T.X.toLinearMap) ^ n) T.e) = ⊤ := by
    rw [← hA]
    exact h.cyclic_A
  obtain ⟨hC, hY⟩ := P.interior_nonempty
    T.X.toContinuousLinearEquiv.isOpenMap hcyc
  exact ⟨P.salient_C T.X.injective h.forwardObservationsSeparate,
    P.salient_Y h.forwardObservationsSeparate, hC, hY⟩

/-- Closed paired tables are proper under the standing reducedness hypothesis. -/
theorem Reduced.evenPaired_proper (h : Reduced T)
    (P : ConeSystems.EvenPaired T.X.toLinearMap T.U.toLinearMap
      T.E.toLinearMap T.e T.c T.h T.φ)
    (hC : IsClosed (P.C : Set W)) (hY : IsClosed (P.Y : Set W)) :
    ConeSystems.Proper P.C ∧ ConeSystems.Proper P.Y := by
  obtain ⟨hsC, hsY, hiC, hiY⟩ := h.evenPaired_nondegenerate P
  exact ⟨⟨hC, hsC, hiC⟩, ⟨hY, hsY, hiY⟩⟩

/-- In particular, the literal closed hulls of uniform reached states are
proper cones in symplectic type. -/
theorem PathPositive.evenPathCertificate_proper (hpos : PathPositive T)
    (h : Reduced T) (hν : T.ν = 1) :
    ConeSystems.Proper (evenPathCertificate T hν hpos).C ∧
      ConeSystems.Proper (evenPathCertificate T hν hpos).Y := by
  exact h.evenPaired_proper _ (ConeSystems.closedHull_isClosed _)
    (ConeSystems.closedHull_isClosed _)

/-- All parts of the invariant-cone lemma, for the literal closed orbit cone. -/
theorem PathPositive.normalOdd (hpos : PathPositive T) (h : Reduced T)
    (hν : T.ν = -1) : T.NormalOddFacts h.laurentCyclic :=
  T.normal_odd h.laurentCyclic hν (hpos.positiveOdd hν)
    h.observationSeparates h.cyclic_A_equiv_span

/-- The orbit cone is proper without any irreducibility or coprimality
assumption beyond reducedness. -/
theorem PathPositive.oddOrbitCone_proper (hpos : PathPositive T) (h : Reduced T)
    (hν : T.ν = -1) : ConeSystems.Proper T.oddOrbitCone := by
  have hn := hpos.normalOdd h hν
  exact ⟨hn.closed, hn.salient, hn.interior_nonempty⟩

/-- The invariant orbit cone gives the source paired table `(Z,Z)`. -/
def PathPositive.oddInvariantTable (hpos : PathPositive T) (hν : T.ν = -1) :
    ConeSystems.OddInvariant T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap
      T.e T.c T.h := T.oddInvariantOrbitCone hν (hpos.positiveOdd hν)

/-- The exact orbit-pairing inequality, expressed using the new normalized form. -/
theorem PathPositive.orthogonal_orbit_pairing (hpos : PathPositive T)
    (h : Reduced T) (hν : T.ν = -1) (g : W ≃ₗ[ℝ] W) (hg : g ∈ T.signedGroup) :
    2 ≤ orthogonalForm T h T.e (g T.e) ∧
      (orthogonalForm T h T.e (g T.e) = 2 ↔ g T.e = T.e) :=
  T.odd_orbit_pairing h.laurentCyclic hν (hpos.positiveOdd hν)
    h.observationSeparates g hg

/-- The orthogonal trace bound, including its exact equality condition. -/
theorem PathPositive.odd_delta_ge_two (hpos : PathPositive T) (h : Reduced T)
    (hν : T.ν = -1) :
    2 ≤ T.delta ∧ (T.delta = 2 ↔ T.A T.e = T.e) := by
  simpa only [T.orthogonalForm_e_Ae_of_odd h.laurentCyclic hν] using
    T.odd_orbit_pairing h.laurentCyclic hν (hpos.positiveOdd hν)
      h.observationSeparates T.A T.A_mem_signedGroup

/-- In dimension greater than one, cyclicity rules out the equality case. -/
theorem PathPositive.odd_delta_gt_two (hpos : PathPositive T) (h : Reduced T)
    (hν : T.ν = -1) (hd : 1 < Module.finrank ℝ W) : 2 < T.delta := by
  obtain ⟨hle, heq⟩ := hpos.odd_delta_ge_two h hν
  apply lt_of_le_of_ne hle
  intro hδ
  have hfix := heq.mp hδ.symm
  have hdim := T.finrank_eq_one_of_cyclic_fixed h.cyclic_A hfix
  omega

/-- The two type cases of Part I's trace lemma. -/
theorem PathPositive.trace_bound (hpos : PathPositive T) (h : Reduced T) :
    (T.ν = 1 → 1 ≤ T.delta) ∧
      (T.ν = -1 → 2 ≤ T.delta ∧
        (1 < Module.finrank ℝ W → 2 < T.delta)) := by
  exact ⟨fun _ => hpos.delta_ge_one, fun hν =>
    ⟨(hpos.odd_delta_ge_two h hν).1, hpos.odd_delta_gt_two h hν⟩⟩

end Cones

end HGM.Reversible
