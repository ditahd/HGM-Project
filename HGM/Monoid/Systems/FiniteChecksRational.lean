import HGM.Monoid.Systems.FiniteChecks
import HGM.Monoid.Systems.CertificateDecision

/-!
# Exact arithmetic for a proposed two-cone table

These are Part I's two-cone tests, rather than the older
phase-based F1--F4 tests. Every cone test runs the proved rational linear
feasibility solver. Its rational witnesses characterize the actual real
cones, including unsuccessful membership tests.
-/

namespace HGM.ReversibleChecks

open HGM.CertificateDecision HGM.FiniteCertificates
open scoped BigOperators

/-- The finite rational checks for the specified pair of generator arrays.
There is no separate `U`-loop test. -/
def RationalTests {n k l : ℕ} (D : Data n)
    (M : Fin k → Vec n) (N : Fin l → Vec n) : Prop :=
  ConeMember M D.e ∧
  (∀ j, 0 ≤ observe D.c (M j)) ∧
  (∀ j, 0 ≤ observe D.φ (M j)) ∧
  (∀ j, 0 ≤ observe D.c (N j)) ∧
  (∀ j, 0 ≤ observe D.h (N j)) ∧
  (∀ j, ConeMember N (D.X (M j))) ∧
  (∀ j, ConeMember N (D.X (D.E (M j)))) ∧
  (∀ j, ConeMember N (D.X (N j))) ∧
  (∀ j, ConeMember M (-(D.U (N j)))) ∧
  (∀ j, ConeMember M (D.U (D.E (N j))))

/-- This instance uses the executable exact rational cone-membership solver. -/
instance {n k l : ℕ} (D : Data n) (M : Fin k → Vec n) (N : Fin l → Vec n) :
    Decidable (RationalTests D M N) := by
  unfold RationalTests
  infer_instance

/-- A total checker for one proposed rational paired table. -/
def checkTable {n k l : ℕ} (D : Data n)
    (M : Fin k → Vec n) (N : Fin l → Vec n) : Bool :=
  decide (RationalTests D M N)

theorem checkTable_iff {n k l : ℕ} (D : Data n)
    (M : Fin k → Vec n) (N : Fin l → Vec n) :
    checkTable D M N = true ↔ RationalTests D M N := by
  simp [checkTable]

/-- The exact rational inequalities and membership problems are equivalent
to the finite generator tests in the corresponding real vector space. -/
theorem rationalTests_iff_realTests {n k l : ℕ} (D : Data n)
    (M : Fin k → Vec n) (N : Fin l → Vec n) :
    RationalTests D M N ↔
      GeneratorTests (realLinear D.X) (realLinear D.U) (realLinear D.E)
        (castVec D.e) (realForm D.c) (realForm D.h) (realForm D.φ)
        (realGenerators M) (realGenerators N) := by
  constructor
  · rintro ⟨hs, hc, hp, hcy, hh, hx, hxe, hxy, hn, hue⟩
    refine ⟨(mem_finiteCone_iff M D.e).mpr hs,
      (real_sign_iff D.c M).mpr hc, (real_sign_iff D.φ M).mpr hp,
      (real_sign_iff D.c N).mpr hcy, (real_sign_iff D.h N).mpr hh,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨j, rfl⟩ := (mem_realGenerators M v).mp hv
      rw [realLinear_cast, mem_finiteCone_iff]
      exact hx j
    · intro v hv
      obtain ⟨j, rfl⟩ := (mem_realGenerators M v).mp hv
      rw [realLinear_cast, realLinear_cast, mem_finiteCone_iff]
      exact hxe j
    · intro v hv
      obtain ⟨j, rfl⟩ := (mem_realGenerators N v).mp hv
      rw [realLinear_cast, mem_finiteCone_iff]
      exact hxy j
    · intro v hv
      obtain ⟨j, rfl⟩ := (mem_realGenerators N v).mp hv
      rw [realLinear_cast, ← castVec_neg, mem_finiteCone_iff]
      exact hn j
    · intro v hv
      obtain ⟨j, rfl⟩ := (mem_realGenerators N v).mp hv
      rw [realLinear_cast, realLinear_cast, mem_finiteCone_iff]
      exact hue j
  · intro F
    refine ⟨(mem_finiteCone_iff M D.e).mp F.seed,
      (real_sign_iff D.c M).mp F.c_C, (real_sign_iff D.φ M).mp F.phi_C,
      (real_sign_iff D.c N).mp F.c_Y, (real_sign_iff D.h N).mp F.h_Y,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      have hj := F.X_C _ (generator_mem M j)
      rw [realLinear_cast, mem_finiteCone_iff] at hj
      exact hj
    · intro j
      have hj := F.XE_C _ (generator_mem M j)
      rw [realLinear_cast, realLinear_cast, mem_finiteCone_iff] at hj
      exact hj
    · intro j
      have hj := F.X_Y _ (generator_mem N j)
      rw [realLinear_cast, mem_finiteCone_iff] at hj
      exact hj
    · intro j
      have hj := F.negU_Y _ (generator_mem N j)
      rw [realLinear_cast, ← castVec_neg, mem_finiteCone_iff] at hj
      exact hj
    · intro j
      have hj := F.UE_Y _ (generator_mem N j)
      rw [realLinear_cast, realLinear_cast, mem_finiteCone_iff] at hj
      exact hj

/-- Under the structural rank-one identity, the rational check is equivalent
to every condition on the actual real cones. -/
theorem rationalTests_iff_realTable {n k l : ℕ} (D : Data n)
    (M : Fin k → Vec n) (N : Fin l → Vec n)
    (hU : ∀ v, realLinear D.U v = v + realForm D.φ v • castVec D.e) :
    RationalTests D M N ↔
      TableConditions (realLinear D.X) (realLinear D.U) (realLinear D.E)
        (castVec D.e) (realForm D.c) (realForm D.h) (realForm D.φ)
        (realCone M) (realCone N) := by
  rw [← finiteCone_realGenerators M, ← finiteCone_realGenerators N,
    table_iff_generatorTests _ _ _ _ _ _ _ _ _ hU]
  exact rationalTests_iff_realTests D M N

/-- Rational coordinate data for an actual reversible linear system. This records the
coordinate representation, not any table or positivity assumption. -/
structure Realization {n : ℕ} (D : Data n) (S : Reversible.System (RealVec n)) : Prop where
  X : realLinear D.X = S.X.toLinearMap
  U : realLinear D.U = S.U.toLinearMap
  E : realLinear D.E = S.E.toLinearMap
  e : castVec D.e = S.e
  c : realForm D.c = S.c
  h : realForm D.h = S.h
  phi : realForm D.φ = S.φ

/-- In rational coordinates of any actual reversible linear system, the loop identity
is automatic, so the checker covers the full paired-table definition. -/
theorem rationalTests_iff_systemTable {n k l : ℕ} (D : Data n)
    (S : Reversible.System (RealVec n)) (R : Realization D S)
    (M : Fin k → Vec n) (N : Fin l → Vec n) :
    RationalTests D M N ↔
      TableConditions S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
        S.e S.c S.h S.φ (realCone M) (realCone N) := by
  have hU : ∀ v, realLinear D.U v = v + realForm D.φ v • castVec D.e := by
    simpa only [R.U, R.phi, R.e] using S.U_apply
  simpa only [R.X, R.U, R.E, R.e, R.c, R.h, R.phi] using
    rationalTests_iff_realTable D M N hU

/-- Soundness and completeness of the total checker for a proposed table.
This is not a decision procedure for the existence of a polyhedral table. -/
theorem checkTable_iff_systemTable {n k l : ℕ} (D : Data n)
    (S : Reversible.System (RealVec n)) (R : Realization D S)
    (M : Fin k → Vec n) (N : Fin l → Vec n) :
    checkTable D M N = true ↔
      TableConditions S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
        S.e S.c S.h S.φ (realCone M) (realCone N) :=
  (checkTable_iff D M N).trans (rationalTests_iff_systemTable D S R M N)

/-- Each successful membership problem has explicit nonnegative rational
coefficients, even though the intended cone uses arbitrary real coefficients. -/
theorem realCone_iff_rational_witness {n k : ℕ} (M : Fin k → Vec n) (v : Vec n) :
    castVec v ∈ realCone M ↔
      ∃ a : Fin k → ℚ, (∀ j, 0 ≤ a j) ∧
        ∀ i, ∑ j, M j i * a j = v i :=
  mem_realCone_iff M v

/-- A failed exact membership computation excludes real cone membership. -/
theorem coneCoefficients_none_iff_real {n k : ℕ} (M : Fin k → Vec n) (v : Vec n) :
    coneCoefficients? M v = none ↔ castVec v ∉ realCone M := by
  rw [coneCoefficients?_none_iff, mem_realCone_iff]

end HGM.ReversibleChecks
