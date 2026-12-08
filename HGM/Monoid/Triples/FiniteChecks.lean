import HGM.Monoid.Systems.FiniteChecksRational
import HGM.Monoid.Systems.Positivity

/-!
# `prop:finite-checks` and finite allowed-path obstructions

The positive certificate checks concern a specified finitely generated
paired table. Negative certificates are finite paths in the rewritten
paper's typed graph. There is no completeness assumption on polyhedral
tables and no claimed unconditional positivity decision algorithm.
-/

namespace HGM.ReversibleChecks

open HGM.Reversible HGM.CertificateDecision

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every allowed path is a finite inductive object with this natural length. -/
def pathLength : {s t : PathState} → AllowedPath s t → ℕ
  | _, _, .nil _ => 0
  | _, _, .snoc p _ => pathLength p + 1

/-- A finite obstruction uses a correctly typed path starting at `C`. -/
structure NegativePathWitness (S : System V) where
  endpoint : PathState
  path : AllowedPath .C endpoint
  negative : S.c (path.operator S S.e) < 0

/-- Nonpositivity has precisely the finite allowed-path witness stated in
`prop:finite-checks`. No untyped word language is substituted here. -/
theorem not_pathPositive_iff_negative_path (S : System V) :
    ¬ PathPositive S ↔
      ∃ s, ∃ p : AllowedPath .C s, S.c (p.operator S S.e) < 0 := by
  classical
  rw [pathPositive_iff_paths]
  simp only [not_forall, not_le]

theorem not_pathPositive_iff_witness (S : System V) :
    ¬ PathPositive S ↔ Nonempty (NegativePathWitness S) := by
  rw [not_pathPositive_iff_negative_path]
  constructor
  · rintro ⟨s, p, h⟩
    exact ⟨⟨s, p, h⟩⟩
  · rintro ⟨w⟩
    exact ⟨w.endpoint, w.path, w.negative⟩

/-- The obstruction has a finite natural-number length, not merely a limit
of words or vectors. -/
theorem not_pathPositive_iff_bounded_witness (S : System V) :
    ¬ PathPositive S ↔
      ∃ n : ℕ, ∃ s, ∃ p : AllowedPath .C s,
        pathLength p ≤ n ∧ S.c (p.operator S S.e) < 0 := by
  rw [not_pathPositive_iff_negative_path]
  constructor
  · rintro ⟨s, p, h⟩
    exact ⟨pathLength p, s, p, le_rfl, h⟩
  · rintro ⟨_, s, p, _, h⟩
    exact ⟨s, p, h⟩

/-- By the generic paired-table characterization, the same witness excludes
all paired certificates, without any finite-generation assumption. -/
theorem not_pairedCertificate_iff_negative_path {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (S : System W) :
    ¬ PairedCertificate S ↔
      ∃ s, ∃ p : AllowedPath .C s, S.c (p.operator S S.e) < 0 := by
  rw [← pathPositive_iff_pairedCertificate]
  exact not_pathPositive_iff_negative_path S

/-- The certificate-to-positivity direction needs no topology or dimension
assumption: each finite path stays in its assigned cone. -/
theorem evenPaired_pathPositive (S : System V) (hν : S.ν = 1)
    (P : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ) : PathPositive S := by
  intro s v hv
  have hg := (pathReached_iff_evenGenerated S hν s v).mp hv
  have hm := ConeSystems.even_generated_minimal P hg
  cases s with
  | C => exact P.c_C v hm
  | Y => exact P.c_Y v hm

/-- Successful finite generator checks prove positivity in symplectic type. -/
theorem systemTests_pathPositive (S : System V) (hν : S.ν = 1)
    {M N : Finset V} (F : SystemTests S M N) : PathPositive S :=
  evenPaired_pathPositive S hν (SystemTests.toEvenPaired F)

theorem tableConditions_pathPositive (S : System V) (hν : S.ν = 1)
    {C Y : PointedCone ℝ V}
    (P : TableConditions S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ C Y) : PathPositive S :=
  evenPaired_pathPositive S hν P.toEvenPaired

/-- A finite negative path rules out each proposed finite table. Failure of
one proposed table is not asserted to supply a negative path. -/
theorem negative_path_excludes_systemTests (S : System V) (hν : S.ν = 1)
    {s : PathState} (p : AllowedPath .C s)
    (hp : S.c (p.operator S S.e) < 0) (M N : Finset V) :
    ¬ SystemTests S M N := by
  intro F
  have h := (pathPositive_iff_paths S).mp (systemTests_pathPositive S hν F) s p
  exact (not_lt_of_ge h) hp

/-- Exact arithmetic on a proposed rational table produces actual positivity
of its represented symplectic reversible linear system. -/
theorem checkTable_pathPositive {n k l : ℕ} (D : Data n)
    (S : System (RealVec n)) (R : Realization D S) (hν : S.ν = 1)
    (M : Fin k → Vec n) (N : Fin l → Vec n)
    (hc : checkTable D M N = true) : PathPositive S :=
  tableConditions_pathPositive S hν ((checkTable_iff_systemTable D S R M N).mp hc)

/-- Each finite negative path makes every candidate-table check fail, in
symplectic type. This implication does not assume polyhedral completeness. -/
theorem checkTable_false_of_negative_path {n k l : ℕ} (D : Data n)
    (S : System (RealVec n)) (R : Realization D S) (hν : S.ν = 1)
    {s : PathState} (p : AllowedPath .C s) (hp : S.c (p.operator S S.e) < 0)
    (M : Fin k → Vec n) (N : Fin l → Vec n) : checkTable D M N = false := by
  cases hc : checkTable D M N with
  | false => rfl
  | true =>
      have h := (pathPositive_iff_paths S).mp
        (checkTable_pathPositive D S R hν M N hc) s p
      exact False.elim ((not_lt_of_ge h) hp)

end HGM.ReversibleChecks
