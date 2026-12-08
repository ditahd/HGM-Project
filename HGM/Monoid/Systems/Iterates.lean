import HGM.Monoid.Systems.Core
import HGM.Core.Reversible.ConeSystems

/-!
# Phased tables for arbitrary reversible linear systems

These are the two tables of Definition `def:phased-table` in Part I.
Orthogonal tables carry no dimension restriction: in particular the
one-dimensional lifting system is allowed.  The older cone interface's
independent dimension index is forgotten by `ofLegacy`.
-/

noncomputable section

namespace HGM.Reversible

open HGM.ConeSystems

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The symplectic table, including its least antiperiod. -/
abbrev SymplecticPhasedTable [TopologicalSpace V] (S : System V) (n : ℕ) :=
  EvenFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ n

/-- Symplectic finite-order positivity is distinct from ordinary path positivity. -/
def PhasedPositive [TopologicalSpace V] (S : System V) : Prop :=
  S.ν = 1 ∧ ∃ n : ℕ, Nonempty (SymplecticPhasedTable S n)

/-- The orthogonal table of Part I. -/
structure OrthogonalFiniteOrderTable [TopologicalSpace V] (S : System V) (m : ℕ) where
  period_pos : 0 < m
  period : S.X.toLinearMap ^ m = LinearMap.id
  least_period : ∀ k, 0 < k → S.X.toLinearMap ^ k = LinearMap.id → m ≤ k
  C : PointedCone ℝ V
  closed_C : IsClosed (C : Set V)
  seed : S.e ∈ C
  c_C : ∀ v ∈ C, 0 ≤ S.c v
  h_C : ∀ v ∈ C, 0 ≤ S.h v
  negE_C_eq : (fun v => -(S.E v)) '' (C : Set V) = C
  c_Y : ∀ k, 0 < k → k < m → ∀ v ∈ oddPhase S.X.toLinearMap C k, 0 ≤ S.c v
  h_Y : ∀ k, 0 < k → k < m → ∀ v ∈ oddPhase S.X.toLinearMap C k, 0 ≤ S.h v
  negU_Y : ∀ k, 0 < k → k < m → ∀ v ∈ oddPhase S.X.toLinearMap C k,
    -(S.U v) ∈ C

namespace OrthogonalFiniteOrderTable

variable [TopologicalSpace V] {S : System V} {m : ℕ}

/-- Disjointness is an interior condition, not an additional table axiom. -/
def Disjoint (P : OrthogonalFiniteOrderTable S m) : Prop :=
  (interior (P.C : Set V)).Nonempty ∧ ∀ k, 0 < k → k < m →
    _root_.Disjoint (interior (P.C : Set V))
      (interior (oddPhase S.X.toLinearMap P.C k))

/-- Forget the older certificate's independent dimension bookkeeping. -/
def ofLegacy {d : ℕ}
    (P : OddFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h d m) :
    OrthogonalFiniteOrderTable S m where
  period_pos := P.period_pos
  period := P.period
  least_period := P.least_period
  C := P.C
  closed_C := P.closed_C
  seed := P.seed
  c_C := P.c_C
  h_C := P.h_C
  negE_C_eq := P.negE_C_eq
  c_Y := P.c_Y
  h_Y := P.h_Y
  negU_Y := P.negU_Y

/-- The old dimension parameter is independent of the ambient state space.
Choosing its fixed admissible value permits reuse of the algebraic lemmas. -/
def toLegacy (P : OrthogonalFiniteOrderTable S m) :
    OddFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h 3 m where
  dimension_at_least_three := le_rfl
  dimension_odd := by decide
  period_pos := P.period_pos
  period := P.period
  least_period := P.least_period
  C := P.C
  closed_C := P.closed_C
  seed := P.seed
  c_C := P.c_C
  h_C := P.h_C
  negE_C_eq := P.negE_C_eq
  c_Y := P.c_Y
  h_Y := P.h_Y
  negU_Y := P.negU_Y

theorem ofLegacy_disjoint {d : ℕ}
    (P : OddFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h d m)
    (h : P.Separated) : (ofLegacy P).Disjoint := h

theorem toLegacy_separated (P : OrthogonalFiniteOrderTable S m) (h : P.Disjoint) :
    P.toLegacy.Separated := h

end OrthogonalFiniteOrderTable

/-- Iterating the two shift arrows of a paired orthogonal table. -/
theorem oddPaired_pow_mem_auxiliary (S : System V)
    (P : OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h)
    {v : V} (hv : v ∈ P.C) {k : ℕ} (hk : 0 < k) :
    (S.X.toLinearMap ^ k) v ∈ P.Y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  clear hk
  induction j with
  | zero => simpa using P.X_C v hv
  | succ j ih =>
    simpa only [pow_succ', Module.End.mul_apply] using P.X_Y _ ih

/-- The finite-order obstruction in `lem:no-disjointness`. -/
theorem oddPaired_not_disjoint_of_finiteOrder [TopologicalSpace V] (S : System V)
    (P : OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h)
    {N : ℕ} (hN : 0 < N) (hperiod : S.X.toLinearMap ^ N = LinearMap.id) :
    ¬ P.Separated := by
  have hCY : (P.C : Set V) ⊆ P.Y := by
    intro v hv
    simpa only [hperiod, LinearMap.id_apply] using oddPaired_pow_mem_auxiliary S P hv hN
  rintro ⟨hne, hd⟩
  obtain ⟨v, hv⟩ := hne
  exact Set.disjoint_left.mp hd hv (interior_mono hCY hv)

end HGM.Reversible
