import HGM.Monoid.Products.DualityPF
import HGM.Core.Reversible.DualityTransport
import HGM.Core.Reversible.Positivity

/-! # Positivity is invariant under duality

This is `thm:duality` of Part I, on the actual canonical model. The
proper invariant cones are obtained from the orbit construction; no
nonnegativity of the dual observation is assumed in the theorem.
-/

noncomputable section

namespace HGM.Duality

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem end_pow_apply (X : V ≃ₗ[ℝ] V) (n : ℕ) (v : V) :
    (X.toLinearMap ^ n) v = (X ^ n) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', LinearEquiv.mul_apply, ih]
    rfl

end HGM.Duality

namespace HGM.Triple

open ConeSystems

/-- A closed canonical even paired system obtained from any paired system. -/
def closedEvenPaired (T : HGM.Triple) (P : T.EvenPairedSystem) : T.EvenPairedSystem :=
  evenCanonical
    T.system.X.toLinearMap.continuous_of_finiteDimensional
    T.system.U.toLinearMap.continuous_of_finiteDimensional
    T.system.E.toLinearMap.continuous_of_finiteDimensional
    T.system.c.continuous_of_finiteDimensional
    T.system.h.continuous_of_finiteDimensional
    T.system.φ.continuous_of_finiteDimensional
    (fun v hv => P.c_C v (even_generated_minimal P hv))
    (fun v hv => P.phi_C v (even_generated_minimal P hv))
    (fun v hv => P.c_Y v (even_generated_minimal P hv))
    (fun v hv => P.h_Y v (even_generated_minimal P hv))

/-- Both cones in the canonical even pair are proper, with no extra
nondegeneracy hypotheses on the original certificate. -/
theorem closedEvenPaired_proper (T : HGM.Triple) (P : T.EvenPairedSystem) :
    Proper (T.closedEvenPaired P).C ∧ Proper (T.closedEvenPaired P).Y := by
  apply evenCanonical_proper
  · exact T.system.X.injective
  · exact T.system.X.toContinuousLinearEquiv.isOpenMap
  · have hA : -(T.system.U.toLinearMap.comp T.system.X.toLinearMap) =
        T.system.A.toLinearMap := by ext a; rfl
    rw [hA]
    exact T.model_cyclic_A_B.1
  · intro a ha
    apply T.system_forward_observable a
    intro n
    rw [← Duality.end_pow_apply]
    exact ha n

/-- One direction of even duality uses only the unit-circle roots of `q`. -/
theorem evenPaired_dual (T : HGM.Triple) (ha : T.Admissible) (he : Even T.d)
    (hq : UnitCircle.UnitCircleRoots T.q.poly) (P : T.EvenPairedSystem) :
    Nonempty (T.dual ha).EvenPairedSystem := by
  let Q := T.closedEvenPaired P
  have hproper := (T.closedEvenPaired_proper P).2
  have hnonneg : ∀ a ∈ Q.Y, 0 ≤ T.dualObservation a :=
    T.dualObservation_nonnegative_on_invariant_cone ha hq Q.Y hproper
      Q.X_Y (Q.X_C T.e Q.seed)
  have hν : T.system.ν = 1 := by
    change (-1 : ℝ) ^ T.d = 1
    exact he.neg_one_pow
  have Pstar := Duality.dualEvenPaired T.system hν T.dualObservation
    (T.dualObservation_X ha) T.dualObservation_e T.dualObservation_E Q hnonneg
  exact (T.dual_evenPaired_iff ha).mpr ⟨Pstar⟩

/-- One direction of odd duality, with the new observation made nonnegative
on the proper signed-orbit cone by the Perron lemma. -/
theorem positiveOdd_dual (T : HGM.Triple) (ha : T.Admissible) (ho : Odd T.d)
    (hq : UnitCircle.UnitCircleRoots T.q.poly) (hpos : T.system.PositiveOdd) :
    (T.dual ha).system.PositiveOdd := by
  have hsep : T.system.ObservationSeparates := by
    intro a ha
    apply T.system_forward_observable a
    intro n
    simpa only [zpow_natCast] using ha (n : ℤ)
  have hcyc : Submodule.span ℝ
      (Set.range fun n : ℕ => (T.system.A ^ n) T.system.e) = ⊤ := by
    have hc : Submodule.span ℝ (Set.range fun n : ℕ =>
        (T.system.A.toLinearMap ^ n) T.system.e) = ⊤ := T.model_cyclic_A_B.1
    simpa only [Duality.end_pow_apply] using hc
  let K := T.system.oddOrbitCone
  have hproper : Proper K :=
    ⟨T.system.oddOrbitCone_closed, T.system.oddOrbitCone_salient hpos hsep,
      T.system.oddOrbitCone_interior_nonempty hcyc⟩
  have hXK : ∀ a ∈ K, T.modelX a ∈ K :=
    T.system.oddOrbitCone_group_invariant T.system.X T.system.X_mem_signedGroup
  have hXe : T.modelX T.e ∈ K := hXK T.e T.system.e_mem_oddOrbitCone
  have hnonneg := T.dualObservation_nonnegative_on_invariant_cone ha hq K hproper hXK hXe
  apply (T.dual_positiveOdd_iff_orbit ha ho).mpr
  intro g hg
  exact hnonneg (g T.e)
    (OddOrbitCone.orbit_subset_groupCone T.system.signedGroup T.e ⟨g, hg, rfl⟩)

/-- Forward admissible duality; only the denominator core polynomial needs unit-circle roots. -/
theorem positiveAdmissible_dual_forward (T : HGM.Triple) (ha : T.Admissible)
    (hq : UnitCircle.UnitCircleRoots T.q.poly) (hpos : T.PositiveAdmissible) :
    (T.dual ha).PositiveAdmissible := by
  refine ⟨T.dual_admissible ha, ?_⟩
  rcases hpos.2 with ⟨he, ⟨P⟩⟩ | ⟨ho, hP⟩
  · exact Or.inl ⟨he, T.evenPaired_dual ha he hq P⟩
  · exact Or.inr ⟨ho, T.positiveOdd_dual ha ho hq hP⟩

/-- Admissible positivity is unchanged by duality. -/
theorem positiveAdmissible_dual_iff (T : HGM.Triple) (ha : T.Admissible)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly) :
    T.PositiveAdmissible ↔ (T.dual ha).PositiveAdmissible := by
  constructor
  · exact T.positiveAdmissible_dual_forward ha hq
  · intro hpos
    have hqdual : UnitCircle.UnitCircleRoots (T.dual ha).q.poly :=
      UnitCircle.roots_comp_neg hp
    have h := (T.dual ha).positiveAdmissible_dual_forward (T.dual_admissible ha) hqdual hpos
    rwa [T.dual_dual ha] at h

/-- On admissible triples the two manuscript positivity conventions coincide. -/
theorem positive_iff_positiveAdmissible (T : HGM.Triple) (ha : T.Admissible) :
    T.Positive ↔ T.PositiveAdmissible := by
  constructor
  · rintro (hpos | hpos)
    · exact hpos
    · have hb : T.kappa2 = 0 := hpos.1
      have hapos : 0 < T.kappa2 := ha
      rw [hb] at hapos
      exact (Nat.lt_irrefl 0 hapos).elim
  · exact Or.inl

/-- `thm:duality`: positivity of an admissible unit-circle triple is
 equivalent to positivity of its dual. -/
theorem duality (T : HGM.Triple) (ha : T.Admissible)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly) :
    T.Positive ↔ (T.dual ha).Positive := by
  rw [T.positive_iff_positiveAdmissible ha,
    (T.dual ha).positive_iff_positiveAdmissible (T.dual_admissible ha)]
  exact T.positiveAdmissible_dual_iff ha hp hq

end HGM.Triple
