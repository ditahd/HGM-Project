import HGM.Monoid.Systems.FiniteChecks
import HGM.Monoid.Systems.Iterates

/-!
# Finite generator checks on each prescribed symplectic phase

The two parts of a phase are a union of two linear images, not a cone
sum. Their signs and transition inclusions are checked separately.
-/

namespace HGM.ReversibleChecks

open HGM.FiniteCertificates HGM.ConeSystems HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Signs on both parts of a phase reduce to the specified generators. -/
theorem phase_sign_iff (X E : V →ₗ[ℝ] V) (M : Finset V) (j : ℕ)
    (ell : V →ₗ[ℝ] ℝ) :
    (∀ v ∈ evenPhase X E (finiteCone M : Set V) j, 0 ≤ ell v) ↔
      (∀ v ∈ M, 0 ≤ ell ((X ^ j) v)) ∧
      (∀ v ∈ M, 0 ≤ ell ((X ^ j) (E v))) := by
  constructor
  · intro h
    constructor
    · intro v hv
      exact h _ (Or.inl ⟨v, PointedCone.subset_span hv, rfl⟩)
    · intro v hv
      exact h _ (Or.inr ⟨v, PointedCone.subset_span hv, rfl⟩)
  · rintro ⟨h₁, h₂⟩ v (hv | hv)
    · obtain ⟨w, hw, rfl⟩ := hv
      exact (nonnegative_finiteCone_iff (ell.comp (X ^ j)) M).mpr h₁ w hw
    · obtain ⟨w, hw, rfl⟩ := hv
      exact (nonnegative_finiteCone_iff (ell.comp ((X ^ j).comp E)) M).mpr h₂ w hw

/-- Each part of a phase has its own generator membership test. -/
theorem phase_transition_iff (X E L : V →ₗ[ℝ] V) (M : Finset V) (j : ℕ)
    (D : PointedCone ℝ V) :
    (∀ v ∈ evenPhase X E (finiteCone M : Set V) j, L v ∈ D) ↔
      (∀ v ∈ M, L ((X ^ j) v) ∈ D) ∧
      (∀ v ∈ M, L ((X ^ j) (E v)) ∈ D) := by
  constructor
  · intro h
    constructor
    · intro v hv
      exact h _ (Or.inl ⟨v, PointedCone.subset_span hv, rfl⟩)
    · intro v hv
      exact h _ (Or.inr ⟨v, PointedCone.subset_span hv, rfl⟩)
  · rintro ⟨h₁, h₂⟩ v (hv | hv)
    · obtain ⟨w, hw, rfl⟩ := hv
      exact (transition_iff (L.comp (X ^ j)) M D).mpr h₁ w hw
    · obtain ⟨w, hw, rfl⟩ := hv
      exact (transition_iff (L.comp ((X ^ j).comp E)) M D).mpr h₂ w hw

/-- Finite seed, sign and transition tests once the antiperiod is known.
The nonempty-interior and closedness requirements are handled separately. -/
structure PhasedGeneratorTests (S : System V) (n : ℕ) (M : Finset V) : Prop where
  seed : S.e ∈ finiteCone M
  c_C : ∀ v ∈ M, 0 ≤ S.c v
  phi_C : ∀ v ∈ M, 0 ≤ S.φ v
  c_phase : ∀ j : Fin n, 0 < j.val →
    (∀ v ∈ M, 0 ≤ S.c ((S.X.toLinearMap ^ j.val) v)) ∧
    (∀ v ∈ M, 0 ≤ S.c ((S.X.toLinearMap ^ j.val) (S.E v)))
  h_phase : ∀ j : Fin n, 0 < j.val →
    (∀ v ∈ M, 0 ≤ S.h ((S.X.toLinearMap ^ j.val) v)) ∧
    (∀ v ∈ M, 0 ≤ S.h ((S.X.toLinearMap ^ j.val) (S.E v)))
  return_phase : ∀ j : Fin n, 0 < j.val →
    (∀ v ∈ M, -(S.U ((S.X.toLinearMap ^ j.val) v)) ∈ finiteCone M) ∧
    (∀ v ∈ M, -(S.U ((S.X.toLinearMap ^ j.val) (S.E v))) ∈ finiteCone M)

/-- A successful finite check constructs the prescribed phased table.
The `U`-loop is obtained from the rank-one formula, not tested separately. -/
def PhasedGeneratorTests.toPhasedTable [TopologicalSpace V]
    {S : System V} {n : ℕ} {M : Finset V} (F : PhasedGeneratorTests S n M)
    (hn : 0 < n) (ha : S.X.toLinearMap ^ n = -LinearMap.id)
    (hl : ∀ k, 0 < k → S.X.toLinearMap ^ k = -LinearMap.id → n ≤ k)
    (hc : IsClosed (finiteCone M : Set V))
    (hi : (interior (finiteCone M : Set V)).Nonempty) : SymplecticPhasedTable S n where
  antiperiod_pos := hn
  antiperiod := ha
  least_antiperiod := hl
  C := finiteCone M
  closed_C := hc
  interior_C := hi
  seed := F.seed
  c_C := (nonnegative_finiteCone_iff S.c M).mpr F.c_C
  phi_C := (nonnegative_finiteCone_iff S.φ M).mpr F.phi_C
  U_C := system_automatic_U S _ F.seed ((nonnegative_finiteCone_iff S.φ M).mpr F.phi_C)
  c_Y := by
    intro j hj hjn
    exact (phase_sign_iff S.X.toLinearMap S.E.toLinearMap M j S.c).mpr
      (F.c_phase ⟨j, hjn⟩ hj)
  h_Y := by
    intro j hj hjn
    exact (phase_sign_iff S.X.toLinearMap S.E.toLinearMap M j S.h).mpr
      (F.h_phase ⟨j, hjn⟩ hj)
  negU_Y := by
    intro j hj hjn
    exact (phase_transition_iff S.X.toLinearMap S.E.toLinearMap (-S.U.toLinearMap)
      M j (finiteCone M)).mpr (F.return_phase ⟨j, hjn⟩ hj)

/-- Conversely every table whose seed cone is the specified finite cone
passes precisely these generator tests. -/
theorem phasedTable_generatorTests [TopologicalSpace V] (S : System V) {n : ℕ}
    (P : SymplecticPhasedTable S n) (M : Finset V) (hC : P.C = finiteCone M) :
    PhasedGeneratorTests S n M := by
  have hs : S.e ∈ finiteCone M := hC ▸ P.seed
  have hc : ∀ v ∈ finiteCone M, 0 ≤ S.c v := hC ▸ P.c_C
  have hp : ∀ v ∈ finiteCone M, 0 ≤ S.φ v := hC ▸ P.phi_C
  refine ⟨hs, (nonnegative_finiteCone_iff S.c M).mp hc,
    (nonnegative_finiteCone_iff S.φ M).mp hp, ?_, ?_, ?_⟩
  · intro j hj
    apply (phase_sign_iff S.X.toLinearMap S.E.toLinearMap M j.val S.c).mp
    simpa only [hC] using P.c_Y j.val hj j.isLt
  · intro j hj
    apply (phase_sign_iff S.X.toLinearMap S.E.toLinearMap M j.val S.h).mp
    simpa only [hC] using P.h_Y j.val hj j.isLt
  · intro j hj
    apply (phase_transition_iff S.X.toLinearMap S.E.toLinearMap (-S.U.toLinearMap)
      M j.val (finiteCone M)).mp
    simpa only [hC] using P.negU_Y j.val hj j.isLt

/-- Literal equivalence for a prescribed finite cone, with the geometric
requirements of the phased-table definition displayed explicitly. -/
theorem prescribedFiniteOrderTable_iff [TopologicalSpace V] (S : System V) (n : ℕ)
    (M : Finset V) (hn : 0 < n) (ha : S.X.toLinearMap ^ n = -LinearMap.id)
    (hl : ∀ k, 0 < k → S.X.toLinearMap ^ k = -LinearMap.id → n ≤ k) :
    (∃ P : SymplecticPhasedTable S n, P.C = finiteCone M) ↔
      IsClosed (finiteCone M : Set V) ∧
      (interior (finiteCone M : Set V)).Nonempty ∧ PhasedGeneratorTests S n M := by
  constructor
  · rintro ⟨P, hC⟩
    exact ⟨hC ▸ P.closed_C, hC ▸ P.interior_C, phasedTable_generatorTests S P M hC⟩
  · rintro ⟨hc, hi, F⟩
    exact ⟨F.toPhasedTable hn ha hl hc hi, rfl⟩

end HGM.ReversibleChecks
