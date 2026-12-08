import HGM.Monoid.Systems.Core
import HGM.Core.Reversible.FiniteCertificates

/-!
# Finite tests for Part I's paired tables

For fixed finitely generated cones, the seed, four sign conditions and five
nontrivial transitions are equivalent to tests on the specified generators.
The rank-one formula makes the remaining `U` transition automatic. These are
tests of a proposed table; no assertion of polyhedral completeness is made.
-/

namespace HGM.ReversibleChecks

open HGM.FiniteCertificates

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- All symplectic paired-table conditions, with the two cones fixed. -/
structure TableConditions (X U E : V →ₗ[ℝ] V) (e : V)
    (c h phi : V →ₗ[ℝ] ℝ) (C Y : PointedCone ℝ V) : Prop where
  seed : e ∈ C
  c_C : ∀ v ∈ C, 0 ≤ c v
  phi_C : ∀ v ∈ C, 0 ≤ phi v
  c_Y : ∀ v ∈ Y, 0 ≤ c v
  h_Y : ∀ v ∈ Y, 0 ≤ h v
  U_C : ∀ v ∈ C, U v ∈ C
  X_C : ∀ v ∈ C, X v ∈ Y
  XE_C : ∀ v ∈ C, X (E v) ∈ Y
  X_Y : ∀ v ∈ Y, X v ∈ Y
  negU_Y : ∀ v ∈ Y, -(U v) ∈ C
  UE_Y : ∀ v ∈ Y, U (E v) ∈ C

/-- The finite tests. The `U` loop is deliberately absent: it follows from
the seed, the sign of `phi`, and the rank-one formula. -/
structure GeneratorTests (X U E : V →ₗ[ℝ] V) (e : V)
    (c h phi : V →ₗ[ℝ] ℝ) (M N : Finset V) : Prop where
  seed : e ∈ finiteCone M
  c_C : ∀ v ∈ M, 0 ≤ c v
  phi_C : ∀ v ∈ M, 0 ≤ phi v
  c_Y : ∀ v ∈ N, 0 ≤ c v
  h_Y : ∀ v ∈ N, 0 ≤ h v
  X_C : ∀ v ∈ M, X v ∈ finiteCone N
  XE_C : ∀ v ∈ M, X (E v) ∈ finiteCone N
  X_Y : ∀ v ∈ N, X v ∈ finiteCone N
  negU_Y : ∀ v ∈ N, -(U v) ∈ finiteCone M
  UE_Y : ∀ v ∈ N, U (E v) ∈ finiteCone M

/-- Equation `eq:automatic-U`, for every convex cone containing its seed. -/
theorem automatic_U (U : V →ₗ[ℝ] V) (e : V) (phi : V →ₗ[ℝ] ℝ)
    (hU : ∀ v, U v = v + phi v • e) (C : PointedCone ℝ V)
    (he : e ∈ C) (hphi : ∀ v ∈ C, 0 ≤ phi v) : ∀ v ∈ C, U v ∈ C := by
  intro v hv
  rw [hU]
  exact C.add_mem hv (PointedCone.smul_mem C (hphi v hv) he)

/-- An inclusion from a finite cone is exactly a generator membership test. -/
theorem transition_iff (L : V →ₗ[ℝ] V) (M : Finset V) (D : PointedCone ℝ V) :
    (∀ v ∈ finiteCone M, L v ∈ D) ↔ ∀ v ∈ M, L v ∈ D := by
  constructor
  · intro h v hv
    exact h v (PointedCone.subset_span hv)
  · intro h v hv
    exact (map_finiteCone_le L M D).mpr h ⟨v, hv, rfl⟩

/-- `prop:finite-checks`: an equivalence, for each specified pair of generator
sets. It uses only the rank-one formula, so in particular applies to every
Standing symplectic reversible linear system. -/
theorem table_iff_generatorTests (X U E : V →ₗ[ℝ] V) (e : V)
    (c h phi : V →ₗ[ℝ] ℝ) (M N : Finset V)
    (hU : ∀ v, U v = v + phi v • e) :
    TableConditions X U E e c h phi (finiteCone M) (finiteCone N) ↔
      GeneratorTests X U E e c h phi M N := by
  constructor
  · intro P
    exact ⟨P.seed, (nonnegative_finiteCone_iff c M).mp P.c_C,
      (nonnegative_finiteCone_iff phi M).mp P.phi_C,
      (nonnegative_finiteCone_iff c N).mp P.c_Y,
      (nonnegative_finiteCone_iff h N).mp P.h_Y,
      (transition_iff X M _).mp P.X_C,
      (transition_iff (X.comp E) M _).mp P.XE_C,
      (transition_iff X N _).mp P.X_Y,
      (transition_iff (-U) N _).mp P.negU_Y,
      (transition_iff (U.comp E) N _).mp P.UE_Y⟩
  · intro F
    have hp := (nonnegative_finiteCone_iff phi M).mpr F.phi_C
    exact ⟨F.seed, (nonnegative_finiteCone_iff c M).mpr F.c_C, hp,
      (nonnegative_finiteCone_iff c N).mpr F.c_Y,
      (nonnegative_finiteCone_iff h N).mpr F.h_Y,
      automatic_U U e phi hU _ F.seed hp,
      (transition_iff X M _).mpr F.X_C,
      (transition_iff (X.comp E) M _).mpr F.XE_C,
      (transition_iff X N _).mpr F.X_Y,
      (transition_iff (-U) N _).mpr F.negU_Y,
      (transition_iff (U.comp E) N _).mpr F.UE_Y⟩

/-- The fixed-cone formulation supplies the existing paired-table interface. -/
def TableConditions.toEvenPaired {X U E : V →ₗ[ℝ] V} {e : V}
    {c h phi : V →ₗ[ℝ] ℝ} {C Y : PointedCone ℝ V}
    (P : TableConditions X U E e c h phi C Y) :
    ConeSystems.EvenPaired X U E e c h phi where
  C := C
  Y := Y
  seed := P.seed
  c_C := P.c_C
  phi_C := P.phi_C
  c_Y := P.c_Y
  h_Y := P.h_Y
  U_C := P.U_C
  X_C := P.X_C
  XE_C := P.XE_C
  X_Y := P.X_Y
  negU_Y := P.negU_Y
  UE_Y := P.UE_Y

theorem evenPaired_conditions {X U E : V →ₗ[ℝ] V} {e : V}
    {c h phi : V →ₗ[ℝ] ℝ} (P : ConeSystems.EvenPaired X U E e c h phi) :
    TableConditions X U E e c h phi P.C P.Y :=
  ⟨P.seed, P.c_C, P.phi_C, P.c_Y, P.h_Y, P.U_C,
    P.X_C, P.XE_C, P.X_Y, P.negU_Y, P.UE_Y⟩

/-- A successful finite test constructs the table itself. -/
def GeneratorTests.toEvenPaired {X U E : V →ₗ[ℝ] V} {e : V}
    {c h phi : V →ₗ[ℝ] ℝ} {M N : Finset V}
    (F : GeneratorTests X U E e c h phi M N)
    (hU : ∀ v, U v = v + phi v • e) :
    ConeSystems.EvenPaired X U E e c h phi :=
  ((table_iff_generatorTests X U E e c h phi M N hU).mpr F).toEvenPaired

/-- The finite tests attached directly to an arbitrary reversible linear system. -/
abbrev SystemTests (S : Reversible.System V) (M N : Finset V) : Prop :=
  GeneratorTests S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
    S.e S.c S.h S.φ M N

theorem system_table_iff_tests (S : Reversible.System V) (M N : Finset V) :
    TableConditions S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ (finiteCone M) (finiteCone N) ↔ SystemTests S M N :=
  table_iff_generatorTests _ _ _ _ _ _ _ _ _ S.U_apply

/-- The omitted loop is automatic in every reversible linear system, independently of
finite generation, dimension, reducedness, or spectral hypotheses. -/
theorem system_automatic_U (S : Reversible.System V) (C : PointedCone ℝ V)
    (he : S.e ∈ C) (hphi : ∀ v ∈ C, 0 ≤ S.φ v) : ∀ v ∈ C, S.U v ∈ C :=
  automatic_U S.U.toLinearMap S.e S.φ S.U_apply C he hphi

def SystemTests.toEvenPaired {S : Reversible.System V} {M N : Finset V}
    (F : SystemTests S M N) :
    ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ :=
  GeneratorTests.toEvenPaired F S.U_apply

end HGM.ReversibleChecks
