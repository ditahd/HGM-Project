import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Topology
import HGM.Core.Reversible.RankOne
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Cone systems and generated states

The four designs in Part I, Definitions `def:cone-system`,
`def:table-even`, `def:finite-type`, `def:table-odd`, and
`def:odd-finite-type`.  The linear maps and observations are explicit
parameters, so the statements apply to the sequence model as well as any
linearly conjugate realization.  `PointedCone` is mathlib's name for a
convex cone containing zero; manuscript pointedness is called `Salient`
below, to distinguish the two conventions.
-/

namespace HGM.ConeSystems

open Set

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Manuscript pointedness: a cone contains no line. -/
def Salient (C : Set V) : Prop := ∀ v, v ∈ C → -v ∈ C → v = 0

/-- Design (a), `def:table-even`. -/
structure EvenPaired (X U E : V →ₗ[ℝ] V) (e : V)
    (c h phi : V →ₗ[ℝ] ℝ) where
  C : PointedCone ℝ V
  Y : PointedCone ℝ V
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

/-- Design (c), `def:table-odd`. The equality is `-EC=C`, equivalently
`EC=-C`; it does not depend on a choice of direction of an inclusion. -/
structure OddPaired (X U E : V →ₗ[ℝ] V) (e : V)
    (c h : V →ₗ[ℝ] ℝ) where
  C : PointedCone ℝ V
  Y : PointedCone ℝ V
  seed : e ∈ C
  c_C : ∀ v ∈ C, 0 ≤ c v
  h_C : ∀ v ∈ C, 0 ≤ h v
  c_Y : ∀ v ∈ Y, 0 ≤ c v
  h_Y : ∀ v ∈ Y, 0 ≤ h v
  negE_C_eq : (fun v => -(E v)) '' (C : Set V) = C
  X_C : ∀ v ∈ C, X v ∈ Y
  X_Y : ∀ v ∈ Y, X v ∈ Y
  negU_Y : ∀ v ∈ Y, -(U v) ∈ C

namespace OddPaired

theorem negE_C {X U E : V →ₗ[ℝ] V} {e : V} {c h : V →ₗ[ℝ] ℝ}
    (S : OddPaired X U E e c h) {v : V} (hv : v ∈ S.C) : -(E v) ∈ S.C := by
  change -(E v) ∈ (S.C : Set V)
  rw [← S.negE_C_eq]
  exact mem_image_of_mem _ hv

end OddPaired

/-- The auxiliary set in design (b). It is a union, not a convex hull. -/
def evenPhase (X E : V →ₗ[ℝ] V) (C : Set V) (k : ℕ) : Set V :=
  (fun v => (X ^ k) v) '' C ∪ (fun v => (X ^ k) (E v)) '' C

/-- The auxiliary set in design (d). -/
def oddPhase (X : V →ₗ[ℝ] V) (C : Set V) (k : ℕ) : Set V :=
  (fun v => (X ^ k) v) '' C

/-- Design (b), including the least-antiperiod requirement. -/
structure EvenFiniteOrder [TopologicalSpace V] (X U E : V →ₗ[ℝ] V) (e : V)
    (c h phi : V →ₗ[ℝ] ℝ) (n : ℕ) where
  antiperiod_pos : 0 < n
  antiperiod : X ^ n = -LinearMap.id
  least_antiperiod : ∀ k, 0 < k → X ^ k = -LinearMap.id → n ≤ k
  C : PointedCone ℝ V
  closed_C : IsClosed (C : Set V)
  interior_C : (interior (C : Set V)).Nonempty
  seed : e ∈ C
  c_C : ∀ v ∈ C, 0 ≤ c v
  phi_C : ∀ v ∈ C, 0 ≤ phi v
  c_Y : ∀ k, 0 < k → k < n → ∀ v ∈ evenPhase X E C k, 0 ≤ c v
  h_Y : ∀ k, 0 < k → k < n → ∀ v ∈ evenPhase X E C k, 0 ≤ h v
  U_C : ∀ v ∈ C, U v ∈ C
  negU_Y : ∀ k, 0 < k → k < n → ∀ v ∈ evenPhase X E C k, -(U v) ∈ C

/-- Design (d), including the least-period requirement. The hypothesis on
the manuscript dimension is stated by a separate natural-number parameter. -/
structure OddFiniteOrder [TopologicalSpace V] (X U E : V →ₗ[ℝ] V) (e : V)
    (c h : V →ₗ[ℝ] ℝ) (d m : ℕ) where
  dimension_at_least_three : 3 ≤ d
  dimension_odd : Odd d
  period_pos : 0 < m
  period : X ^ m = LinearMap.id
  least_period : ∀ k, 0 < k → X ^ k = LinearMap.id → m ≤ k
  C : PointedCone ℝ V
  closed_C : IsClosed (C : Set V)
  seed : e ∈ C
  c_C : ∀ v ∈ C, 0 ≤ c v
  h_C : ∀ v ∈ C, 0 ≤ h v
  negE_C_eq : (fun v => -(E v)) '' (C : Set V) = C
  c_Y : ∀ k, 0 < k → k < m → ∀ v ∈ oddPhase X C k, 0 ≤ c v
  h_Y : ∀ k, 0 < k → k < m → ∀ v ∈ oddPhase X C k, 0 ≤ h v
  negU_Y : ∀ k, 0 < k → k < m → ∀ v ∈ oddPhase X C k, -(U v) ∈ C

def OddPaired.Separated [TopologicalSpace V]
    {X U E : V →ₗ[ℝ] V} {e : V} {c h : V →ₗ[ℝ] ℝ}
    (S : OddPaired X U E e c h) : Prop :=
  (interior (S.C : Set V)).Nonempty ∧
    Disjoint (interior (S.C : Set V)) (interior (S.Y : Set V))

def OddFiniteOrder.Separated [TopologicalSpace V]
    {X U E : V →ₗ[ℝ] V} {e : V} {c h : V →ₗ[ℝ] ℝ} {d m : ℕ}
    (S : OddFiniteOrder X U E e c h d m) : Prop :=
  (interior (S.C : Set V)).Nonempty ∧
    ∀ k, 0 < k → k < m →
      Disjoint (interior (S.C : Set V)) (interior (oddPhase X S.C k))

/-- An invariant odd cone, as used in `lem:normal-odd` and products.
Only invariance inclusions are required here; when the maps are
involutions or preserve finite-dimensional volume these give the
corresponding equalities by the appropriate algebraic hypotheses. -/
structure OddInvariant (X U E : V →ₗ[ℝ] V) (e : V)
    (c h : V →ₗ[ℝ] ℝ) where
  Z : PointedCone ℝ V
  seed : e ∈ Z
  c_Z : ∀ v ∈ Z, 0 ≤ c v
  h_Z : ∀ v ∈ Z, 0 ≤ h v
  X_Z : ∀ v ∈ Z, X v ∈ Z
  negU_Z : ∀ v ∈ Z, -(U v) ∈ Z
  negE_Z : ∀ v ∈ Z, -(E v) ∈ Z

namespace OddInvariant

def paired {X U E : V →ₗ[ℝ] V} {e : V} {c h : V →ₗ[ℝ] ℝ}
    (S : OddInvariant X U E e c h) (hE : Function.Involutive E) :
    OddPaired X U E e c h where
  C := S.Z
  Y := S.Z
  seed := S.seed
  c_C := S.c_Z
  h_C := S.h_Z
  c_Y := S.c_Z
  h_Y := S.h_Z
  negE_C_eq := by
    apply Set.Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact S.negE_Z v hv
    · intro v hv
      refine ⟨-(E v), S.negE_Z v hv, ?_⟩
      simp [hE v]
  X_C := S.X_Z
  X_Y := S.X_Z
  negU_Y := S.negU_Z

end OddInvariant

/-! ## Generated states (`def:generated-states`)

The Boolean index `false` is the distinguished state and `true` is the
auxiliary state.  Inductive generation makes minimality literal: there
are no extra points, closure operations, or assumed transition facts.
-/

inductive EvenGenerated (X U E : V →ₗ[ℝ] V) (e : V) : Bool → V → Prop
  | seed : EvenGenerated X U E e false e
  | U_C {v} : EvenGenerated X U E e false v → EvenGenerated X U E e false (U v)
  | X_C {v} : EvenGenerated X U E e false v → EvenGenerated X U E e true (X v)
  | XE_C {v} : EvenGenerated X U E e false v → EvenGenerated X U E e true (X (E v))
  | X_Y {v} : EvenGenerated X U E e true v → EvenGenerated X U E e true (X v)
  | negU_Y {v} : EvenGenerated X U E e true v → EvenGenerated X U E e false (-(U v))
  | UE_Y {v} : EvenGenerated X U E e true v → EvenGenerated X U E e false (U (E v))

inductive OddGenerated (X U E : V →ₗ[ℝ] V) (e : V) : Bool → V → Prop
  | seed : OddGenerated X U E e false e
  | negE_C {v} : OddGenerated X U E e false v → OddGenerated X U E e false (-(E v))
  | X_C {v} : OddGenerated X U E e false v → OddGenerated X U E e true (X v)
  | X_Y {v} : OddGenerated X U E e true v → OddGenerated X U E e true (X v)
  | negU_Y {v} : OddGenerated X U E e true v → OddGenerated X U E e false (-(U v))

inductive PhasedGenerated (X U E : V →ₗ[ℝ] V) (e : V) (n : ℕ) : V → Prop
  | seed : PhasedGenerated X U E e n e
  | U_C {v} : PhasedGenerated X U E e n v → PhasedGenerated X U E e n (U v)
  | phaseReturn {v} (k : ℕ) : 0 < k → k < n →
      PhasedGenerated X U E e n v → PhasedGenerated X U E e n (-(U ((X ^ k) v)))
  | phaseReturnE {v} (k : ℕ) : 0 < k → k < n →
      PhasedGenerated X U E e n v → PhasedGenerated X U E e n (-(U ((X ^ k) (E v))))

/-- `lem:orbit-systems`(a), design (a): every cone system contains the
corresponding generated states. -/
theorem even_generated_minimal {X U E : V →ₗ[ℝ] V} {e : V}
    {c h phi : V →ₗ[ℝ] ℝ} (S : EvenPaired X U E e c h phi)
    {b : Bool} {v : V} (hv : EvenGenerated X U E e b v) :
    v ∈ if b then S.Y else S.C := by
  induction hv with
  | seed => exact S.seed
  | U_C hv ih => exact S.U_C _ ih
  | X_C hv ih => exact S.X_C _ ih
  | XE_C hv ih => exact S.XE_C _ ih
  | X_Y hv ih => exact S.X_Y _ ih
  | negU_Y hv ih => exact S.negU_Y _ ih
  | UE_Y hv ih => exact S.UE_Y _ ih

/-- `lem:orbit-systems`(a), design (c). -/
theorem odd_generated_minimal {X U E : V →ₗ[ℝ] V} {e : V}
    {c h : V →ₗ[ℝ] ℝ} (S : OddPaired X U E e c h)
    {b : Bool} {v : V} (hv : OddGenerated X U E e b v) :
    v ∈ if b then S.Y else S.C := by
  induction hv with
  | seed => exact S.seed
  | negE_C hv ih => exact S.negE_C ih
  | X_C hv ih => exact S.X_C _ ih
  | X_Y hv ih => exact S.X_Y _ ih
  | negU_Y hv ih => exact S.negU_Y _ ih

/-- `lem:orbit-systems`(a), design (b). -/
theorem phased_generated_minimal [TopologicalSpace V]
    {X U E : V →ₗ[ℝ] V} {e : V} {c h phi : V →ₗ[ℝ] ℝ} {n : ℕ}
    (S : EvenFiniteOrder X U E e c h phi n) {v : V}
    (hv : PhasedGenerated X U E e n v) : v ∈ S.C := by
  induction hv with
  | seed => exact S.seed
  | U_C hv ih => exact S.U_C _ ih
  | phaseReturn k hk hn hv ih =>
      exact S.negU_Y k hk hn _ (Or.inl ⟨_, ih, rfl⟩)
  | phaseReturnE k hk hn hv ih =>
      exact S.negU_Y k hk hn _ (Or.inr ⟨_, ih, rfl⟩)

theorem even_generated_A {X U E : V →ₗ[ℝ] V} {e v : V}
    (hv : EvenGenerated X U E e false v) :
    EvenGenerated X U E e false (-(U (X v))) :=
  .negU_Y (.X_C hv)

theorem odd_generated_A {X U E : V →ₗ[ℝ] V} {e v : V}
    (hv : OddGenerated X U E e false v) :
    OddGenerated X U E e false (-(U (X v))) :=
  .negU_Y (.X_C hv)

theorem phased_generated_A {X U E : V →ₗ[ℝ] V} {e v : V} {n : ℕ}
    (hn : 1 < n) (hv : PhasedGenerated X U E e n v) :
    PhasedGenerated X U E e n (-(U (X v))) := by
  simpa using PhasedGenerated.phaseReturn 1 (by omega) hn hv

section ClosedHull

variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousNeg V] [ContinuousConstSMul ℝ V]

/-- The closed conic hull, literally the closure of the nonnegative span. -/
def closedHull (s : Set V) : PointedCone ℝ V := (PointedCone.span ℝ s).closure

omit [ContinuousNeg V] in
theorem subset_closedHull {s : Set V} : s ⊆ closedHull s :=
  fun _ hv => subset_closure (PointedCone.subset_span hv)

omit [ContinuousNeg V] in
theorem closedHull_isClosed (s : Set V) : IsClosed (closedHull s : Set V) :=
  isClosed_closure

omit [ContinuousNeg V] in
theorem closedHull_minimal {s : Set V} {D : PointedCone ℝ V}
    (hD : IsClosed (D : Set V)) (hs : s ⊆ D) : closedHull s ≤ D := by
  apply closure_minimal _ hD
  exact Submodule.span_le.mpr hs

omit [ContinuousNeg V] in
theorem closedHull_transition {s t : Set V} (f : V →ₗ[ℝ] V)
    (hf : Continuous f) (h : ∀ v ∈ s, f v ∈ t) :
    ∀ v ∈ closedHull s, f v ∈ closedHull t := by
  have hle : closedHull s ≤ (closedHull t).comap f :=
    closedHull_minimal ((closedHull_isClosed t).preimage hf)
      (fun v hv => subset_closedHull (h v hv))
  exact fun v hv => hle hv

omit [ContinuousNeg V] in
theorem closedHull_nonneg {s : Set V} (f : V →ₗ[ℝ] ℝ)
    (hf : Continuous f) (h : ∀ v ∈ s, 0 ≤ f v) :
    ∀ v ∈ closedHull s, 0 ≤ f v := by
  let D : PointedCone ℝ V := (PointedCone.positive ℝ ℝ).comap f
  have hD : IsClosed (D : Set V) := isClosed_le continuous_const hf
  exact fun v hv => closedHull_minimal hD h hv

/-- The canonical closed system in `lem:orbit-systems`(b), design (a). -/
def evenCanonical {X U E : V →ₗ[ℝ] V} {e : V}
    {c h phi : V →ₗ[ℝ] ℝ}
    (hX : Continuous X) (hU : Continuous U) (hE : Continuous E)
    (hc : Continuous c) (hh : Continuous h) (hp : Continuous phi)
    (sc : ∀ v, EvenGenerated X U E e false v → 0 ≤ c v)
    (sp : ∀ v, EvenGenerated X U E e false v → 0 ≤ phi v)
    (tc : ∀ v, EvenGenerated X U E e true v → 0 ≤ c v)
    (th : ∀ v, EvenGenerated X U E e true v → 0 ≤ h v) :
    EvenPaired X U E e c h phi where
  C := closedHull {v | EvenGenerated X U E e false v}
  Y := closedHull {v | EvenGenerated X U E e true v}
  seed := subset_closedHull .seed
  c_C := closedHull_nonneg c hc sc
  phi_C := closedHull_nonneg phi hp sp
  c_Y := closedHull_nonneg c hc tc
  h_Y := closedHull_nonneg h hh th
  U_C := closedHull_transition U hU (fun _ hv => .U_C hv)
  X_C := closedHull_transition X hX (fun _ hv => .X_C hv)
  XE_C := closedHull_transition (X.comp E) (hX.comp hE) (fun _ hv => .XE_C hv)
  X_Y := closedHull_transition X hX (fun _ hv => .X_Y hv)
  negU_Y := closedHull_transition (-U) hU.neg (fun _ hv => .negU_Y hv)
  UE_Y := closedHull_transition (U.comp E) (hU.comp hE) (fun _ hv => .UE_Y hv)

/-- The full sign criterion for design (a), `lem:orbit-systems`(b). -/
theorem even_orbit_criterion {X U E : V →ₗ[ℝ] V} {e : V}
    {c h phi : V →ₗ[ℝ] ℝ}
    (hX : Continuous X) (hU : Continuous U) (hE : Continuous E)
    (hc : Continuous c) (hh : Continuous h) (hp : Continuous phi) :
    Nonempty (EvenPaired X U E e c h phi) ↔
      (∀ v, EvenGenerated X U E e false v → 0 ≤ c v) ∧
      (∀ v, EvenGenerated X U E e false v → 0 ≤ phi v) ∧
      (∀ v, EvenGenerated X U E e true v → 0 ≤ c v) ∧
      (∀ v, EvenGenerated X U E e true v → 0 ≤ h v) := by
  constructor
  · rintro ⟨S⟩
    exact ⟨fun v hv => S.c_C v (even_generated_minimal S hv),
      fun v hv => S.phi_C v (even_generated_minimal S hv),
      fun v hv => S.c_Y v (even_generated_minimal S hv),
      fun v hv => S.h_Y v (even_generated_minimal S hv)⟩
  · rintro ⟨sc, sp, tc, th⟩
    exact ⟨evenCanonical hX hU hE hc hh hp sc sp tc th⟩

/-- The canonical closed system in design (c), with all observation signs.
The reduction to `c` alone is proved separately from reversing identities. -/
def oddCanonical {X U E : V →ₗ[ℝ] V} {e : V} {c h : V →ₗ[ℝ] ℝ}
    (hX : Continuous X) (hU : Continuous U) (hE : Continuous E)
    (hc : Continuous c) (hh : Continuous h) (hEE : Function.Involutive E)
    (sc : ∀ v, OddGenerated X U E e false v → 0 ≤ c v)
    (sh : ∀ v, OddGenerated X U E e false v → 0 ≤ h v)
    (tc : ∀ v, OddGenerated X U E e true v → 0 ≤ c v)
    (th : ∀ v, OddGenerated X U E e true v → 0 ≤ h v) :
    OddPaired X U E e c h where
  C := closedHull {v | OddGenerated X U E e false v}
  Y := closedHull {v | OddGenerated X U E e true v}
  seed := subset_closedHull .seed
  c_C := closedHull_nonneg c hc sc
  h_C := closedHull_nonneg h hh sh
  c_Y := closedHull_nonneg c hc tc
  h_Y := closedHull_nonneg h hh th
  negE_C_eq := by
    have hf : ∀ v ∈ closedHull {v | OddGenerated X U E e false v},
        -(E v) ∈ closedHull {v | OddGenerated X U E e false v} :=
      closedHull_transition (-E) hE.neg (fun _ hv => .negE_C hv)
    apply Set.Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact hf v hv
    · intro v hv
      refine ⟨-(E v), hf v hv, ?_⟩
      simp [hEE v]
  X_C := closedHull_transition X hX (fun _ hv => .X_C hv)
  X_Y := closedHull_transition X hX (fun _ hv => .X_Y hv)
  negU_Y := closedHull_transition (-U) hU.neg (fun _ hv => .negU_Y hv)

theorem odd_orbit_criterion_all_signs {X U E : V →ₗ[ℝ] V} {e : V}
    {c h : V →ₗ[ℝ] ℝ}
    (hX : Continuous X) (hU : Continuous U) (hE : Continuous E)
    (hc : Continuous c) (hh : Continuous h) (hEE : Function.Involutive E) :
    Nonempty (OddPaired X U E e c h) ↔
      (∀ v, OddGenerated X U E e false v → 0 ≤ c v) ∧
      (∀ v, OddGenerated X U E e false v → 0 ≤ h v) ∧
      (∀ v, OddGenerated X U E e true v → 0 ≤ c v) ∧
      (∀ v, OddGenerated X U E e true v → 0 ≤ h v) := by
  constructor
  · rintro ⟨S⟩
    exact ⟨fun v hv => S.c_C v (odd_generated_minimal S hv),
      fun v hv => S.h_C v (odd_generated_minimal S hv),
      fun v hv => S.c_Y v (odd_generated_minimal S hv),
      fun v hv => S.h_Y v (odd_generated_minimal S hv)⟩
  · rintro ⟨sc, sh, tc, th⟩
    exact ⟨oddCanonical hX hU hE hc hh hEE sc sh tc th⟩

end ClosedHull

namespace EvenPaired

theorem iterate_mem_Y {X U E : V →ₗ[ℝ] V} {e : V} {c h phi : V →ₗ[ℝ] ℝ}
    (S : EvenPaired X U E e c h phi) {v : V} (hv : v ∈ S.Y) (n : ℕ) :
    (X ^ n) v ∈ S.Y := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    simpa [pow_succ', Module.End.mul_apply] using S.X_Y _ ih

/-- Pointedness in `lem:even-proper`. Forward observability is the exact
linear-algebraic hypothesis supplied by the recurrence model. -/
theorem salient_Y {X U E : V →ₗ[ℝ] V} {e : V} {c h phi : V →ₗ[ℝ] ℝ}
    (S : EvenPaired X U E e c h phi)
    (observe : ∀ v, (∀ n : ℕ, c ((X ^ n) v) = 0) → v = 0) :
    Salient (S.Y : Set V) := by
  intro v hv hn
  apply observe v
  intro n
  have hp := S.c_Y _ (S.iterate_mem_Y hv n)
  have hm := S.c_Y _ (S.iterate_mem_Y hn n)
  simp only [map_neg] at hm
  linarith

theorem salient_C {X U E : V →ₗ[ℝ] V} {e : V} {c h phi : V →ₗ[ℝ] ℝ}
    (S : EvenPaired X U E e c h phi) (hX : Function.Injective X)
    (observe : ∀ v, (∀ n : ℕ, c ((X ^ n) v) = 0) → v = 0) :
    Salient (S.C : Set V) := by
  intro v hv hn
  apply hX
  rw [map_zero]
  apply S.salient_Y observe (X v) (S.X_C _ hv)
  simpa using S.X_C _ hn

end EvenPaired

/-- Every generated auxiliary point has a predecessor in one of the two
generated states. This is the minimality identity used in
`lem:odd-orbit-states`. -/
theorem odd_generated_predecessor {X : V ≃ₗ[ℝ] V} {U E : V →ₗ[ℝ] V} {e v : V}
    (hv : OddGenerated X.toLinearMap U E e true v) :
    OddGenerated X.toLinearMap U E e false (X.symm v) ∨
      OddGenerated X.toLinearMap U E e true (X.symm v) := by
  cases hv with
  | X_C hw => exact Or.inl (by simpa using hw)
  | X_Y hw => exact Or.inr (by simpa using hw)

/-- The reduction of odd generated-state signs to `c`, as asserted in
`lem:orbit-systems`. The hypotheses are the two observation identities
`h(v)=c(-Ev)=c(X⁻¹v)` in the sequence model. -/
theorem odd_generated_h_signs {X : V ≃ₗ[ℝ] V} {U E : V →ₗ[ℝ] V}
    {e : V} {c h : V →ₗ[ℝ] ℝ}
    (hE : ∀ v, h v = c (-(E v))) (hX : ∀ v, h v = c (X.symm v))
    (sc : ∀ v, OddGenerated X.toLinearMap U E e false v → 0 ≤ c v)
    (tc : ∀ v, OddGenerated X.toLinearMap U E e true v → 0 ≤ c v) :
    (∀ v, OddGenerated X.toLinearMap U E e false v → 0 ≤ h v) ∧
    (∀ v, OddGenerated X.toLinearMap U E e true v → 0 ≤ h v) := by
  constructor
  · intro v hv
    rw [hE]
    exact sc _ (.negE_C hv)
  · intro v hv
    rw [hX]
    rcases odd_generated_predecessor hv with hw | hw
    · exact sc _ hw
    · exact tc _ hw

theorem odd_orbit_criterion [TopologicalSpace V] [ContinuousAdd V]
    [ContinuousNeg V] [ContinuousConstSMul ℝ V]
    {X : V ≃ₗ[ℝ] V} {U E : V →ₗ[ℝ] V} {e : V} {c h : V →ₗ[ℝ] ℝ}
    (hX : Continuous X) (hU : Continuous U) (hE : Continuous E)
    (hc : Continuous c) (hh : Continuous h) (hEE : Function.Involutive E)
    (hcE : ∀ v, h v = c (-(E v))) (hcX : ∀ v, h v = c (X.symm v)) :
    Nonempty (OddPaired X.toLinearMap U E e c h) ↔
      (∀ v, OddGenerated X.toLinearMap U E e false v → 0 ≤ c v) ∧
      (∀ v, OddGenerated X.toLinearMap U E e true v → 0 ≤ c v) := by
  rw [odd_orbit_criterion_all_signs hX hU hE hc hh hEE]
  constructor
  · rintro ⟨sc, _, tc, _⟩
    exact ⟨sc, tc⟩
  · rintro ⟨sc, tc⟩
    obtain ⟨sh, th⟩ := odd_generated_h_signs hcE hcX sc tc
    exact ⟨sc, sh, tc, th⟩

/-- The signed orbit under `X` and `-U`, written inductively. Under
`(-U)²=I` this is the orbit of the group generated by those maps, since
both the forward and backward shift moves are included. -/
inductive SignedOrbit (X : V ≃ₗ[ℝ] V) (U : V →ₗ[ℝ] V) (e : V) : V → Prop
  | seed : SignedOrbit X U e e
  | forward {v} : SignedOrbit X U e v → SignedOrbit X U e (X v)
  | backward {v} : SignedOrbit X U e v → SignedOrbit X U e (X.symm v)
  | reflect {v} : SignedOrbit X U e v → SignedOrbit X U e (-(U v))

/-- Membership in the three pieces displayed in `lem:odd-orbit-states`. -/
def OddStateUnion (X : V ≃ₗ[ℝ] V) (U E : V →ₗ[ℝ] V) (e v : V) : Prop :=
  OddGenerated X.toLinearMap U E e false v ∨
    OddGenerated X.toLinearMap U E e true v ∨
      ∃ y, OddGenerated X.toLinearMap U E e true y ∧ -(E y) = v

theorem odd_state_union_negE {X : V ≃ₗ[ℝ] V} {U E : V →ₗ[ℝ] V} {e v : V}
    (hEE : Function.Involutive E) (hv : OddStateUnion X U E e v) :
    OddStateUnion X U E e (-(E v)) := by
  rcases hv with hv | hv | ⟨y, hy, rfl⟩
  · exact Or.inl (.negE_C hv)
  · exact Or.inr (Or.inr ⟨v, hv, rfl⟩)
  · right; left
    simpa [hEE y] using hy

theorem odd_state_union_X {X : V ≃ₗ[ℝ] V} {U E : V →ₗ[ℝ] V} {e v : V}
    (hXE : ∀ y, X (E y) = E (X.symm y))
    (hv : OddStateUnion X U E e v) : OddStateUnion X U E e (X v) := by
  rcases hv with hv | hv | ⟨y, hy, rfl⟩
  · exact Or.inr (Or.inl (.X_C hv))
  · exact Or.inr (Or.inl (.X_Y hv))
  · rcases odd_generated_predecessor hy with hc | hy'
    · left
      simpa [hXE] using OddGenerated.negE_C hc
    · right; right
      exact ⟨X.symm y, hy', by simp [hXE]⟩

theorem odd_state_union_Xinv {X : V ≃ₗ[ℝ] V} {U E : V →ₗ[ℝ] V} {e v : V}
    (hEE : Function.Involutive E) (hXE : ∀ y, X (E y) = E (X.symm y))
    (hv : OddStateUnion X U E e v) : OddStateUnion X U E e (X.symm v) := by
  have hw := odd_state_union_negE hEE (odd_state_union_X hXE (odd_state_union_negE hEE hv))
  simpa [hXE, hEE (X.symm v)] using hw

theorem odd_state_union_negU {X : V ≃ₗ[ℝ] V} {U E : V →ₗ[ℝ] V} {e v : V}
    (hEE : Function.Involutive E) (hUU : Function.Involutive U)
    (hUe : U e = -e) (hEU : ∀ y, E (U y) = U (E y))
    (hv : OddStateUnion X U E e v) : OddStateUnion X U E e (-(U v)) := by
  have hC : ∀ {b : Bool} {w : V}, OddGenerated X.toLinearMap U E e b w →
      (b = false → OddStateUnion X U E e (-(U w))) := by
    intro b w hw
    induction hw with
    | seed => intro _; left; simpa [hUe] using (OddGenerated.seed (X := X.toLinearMap) (U := U) (E := E) (e := e))
    | negE_C hw ih =>
      intro _
      have hg := odd_state_union_negE hEE (ih rfl)
      simpa [hEU] using hg
    | X_C hw ih => simp
    | X_Y hw ih => simp
    | @negU_Y w hw ih =>
      intro _; right; left
      simpa [hUU w] using hw
  rcases hv with hv | hv | ⟨y, hy, rfl⟩
  · exact hC hv rfl
  · exact Or.inl (.negU_Y hv)
  · left
    simpa [hEU] using OddGenerated.negE_C (OddGenerated.negU_Y hy)

theorem signedOrbit_subset_odd_states {X : V ≃ₗ[ℝ] V} {U E : V →ₗ[ℝ] V} {e v : V}
    (hEE : Function.Involutive E) (hUU : Function.Involutive U)
    (hUe : U e = -e) (hEU : ∀ y, E (U y) = U (E y))
    (hXE : ∀ y, X (E y) = E (X.symm y)) (hv : SignedOrbit X U e v) :
    OddStateUnion X U E e v := by
  induction hv with
  | seed => exact Or.inl .seed
  | forward hv ih => exact odd_state_union_X hXE ih
  | backward hv ih => exact odd_state_union_Xinv hEE hXE ih
  | reflect hv ih => exact odd_state_union_negU hEE hUU hUe hEU ih

theorem signedOrbit_negE {X : V ≃ₗ[ℝ] V} {U E : V →ₗ[ℝ] V} {e v : V}
    (hEe : E e = -e) (hEU : ∀ y, E (U y) = U (E y))
    (hXE : ∀ y, X (E y) = E (X.symm y))
    (hEX : ∀ y, E (X y) = X.symm (E y))
    (hv : SignedOrbit X U e v) : SignedOrbit X U e (-(E v)) := by
  induction hv with
  | seed => simpa [hEe] using SignedOrbit.seed (X := X) (U := U) (e := e)
  | forward hv ih => simpa [hEX] using SignedOrbit.backward ih
  | backward hv ih => simpa [hXE] using SignedOrbit.forward ih
  | reflect hv ih => simpa [hEU] using SignedOrbit.reflect ih

theorem odd_generated_subset_signedOrbit {X : V ≃ₗ[ℝ] V} {U E : V →ₗ[ℝ] V} {e v : V}
    (hEe : E e = -e) (hEU : ∀ y, E (U y) = U (E y))
    (hXE : ∀ y, X (E y) = E (X.symm y))
    (hEX : ∀ y, E (X y) = X.symm (E y))
    {b : Bool} (hv : OddGenerated X.toLinearMap U E e b v) :
    SignedOrbit X U e v := by
  induction hv with
  | seed => exact .seed
  | negE_C hv ih => exact signedOrbit_negE hEe hEU hXE hEX ih
  | X_C hv ih => exact .forward ih
  | X_Y hv ih => exact .forward ih
  | negU_Y hv ih => exact .reflect ih

/-- `lem:odd-orbit-states`: the signed orbit is exactly the three generated
pieces, with all algebraic identities stated explicitly. -/
theorem odd_orbit_states {X : V ≃ₗ[ℝ] V} {U E : V →ₗ[ℝ] V} {e v : V}
    (hEE : Function.Involutive E) (hUU : Function.Involutive U)
    (hEe : E e = -e) (hUe : U e = -e)
    (hEU : ∀ y, E (U y) = U (E y))
    (hXE : ∀ y, X (E y) = E (X.symm y))
    (hEX : ∀ y, E (X y) = X.symm (E y)) :
    SignedOrbit X U e v ↔ OddStateUnion X U E e v := by
  constructor
  · exact signedOrbit_subset_odd_states hEE hUU hUe hEU hXE
  · rintro (hv | hv | ⟨y, hy, rfl⟩)
    · exact odd_generated_subset_signedOrbit hEe hEU hXE hEX hv
    · exact odd_generated_subset_signedOrbit hEe hEU hXE hEX hv
    · exact signedOrbit_negE hEe hEU hXE hEX
        (odd_generated_subset_signedOrbit hEe hEU hXE hEX hy)

/-- The sign conclusion of `lem:odd-orbit-states`. -/
theorem odd_orbit_states_nonneg {X : V ≃ₗ[ℝ] V} {U E : V →ₗ[ℝ] V}
    {e : V} {c : V →ₗ[ℝ] ℝ}
    (hEE : Function.Involutive E) (hUU : Function.Involutive U)
    (hEe : E e = -e) (hUe : U e = -e)
    (hEU : ∀ y, E (U y) = U (E y))
    (hXE : ∀ y, X (E y) = E (X.symm y))
    (hEX : ∀ y, E (X y) = X.symm (E y))
    (hcE : ∀ y, c (-(E y)) = c (X.symm y)) :
    (∀ v, SignedOrbit X U e v → 0 ≤ c v) ↔
      (∀ v, OddGenerated X.toLinearMap U E e false v → 0 ≤ c v) ∧
      (∀ v, OddGenerated X.toLinearMap U E e true v → 0 ≤ c v) := by
  constructor
  · intro h
    exact ⟨fun v hv => h v (odd_generated_subset_signedOrbit hEe hEU hXE hEX hv),
      fun v hv => h v (odd_generated_subset_signedOrbit hEe hEU hXE hEX hv)⟩
  · rintro ⟨sc, tc⟩ v hv
    rcases (odd_orbit_states hEE hUU hEe hUe hEU hXE hEX).mp hv with
      hw | hw | ⟨y, hy, rfl⟩
    · exact sc _ hw
    · exact tc _ hw
    · rw [hcE]
      rcases odd_generated_predecessor hy with hw | hw
      · exact sc _ hw
      · exact tc _ hw

/-- The paired-certificate equivalence in `cor:odd-certificates`, before
specializing the explicit algebraic data to the recurrence model. -/
theorem odd_positive_iff_paired [TopologicalSpace V] [ContinuousAdd V]
    [ContinuousNeg V] [ContinuousConstSMul ℝ V]
    {X : V ≃ₗ[ℝ] V} {U E : V →ₗ[ℝ] V} {e : V} {c h : V →ₗ[ℝ] ℝ}
    (hX : Continuous X) (hU : Continuous U) (hE : Continuous E)
    (hc : Continuous c) (hh : Continuous h)
    (hEE : Function.Involutive E) (hUU : Function.Involutive U)
    (hEe : E e = -e) (hUe : U e = -e)
    (hEU : ∀ y, E (U y) = U (E y))
    (hXE : ∀ y, X (E y) = E (X.symm y))
    (hEX : ∀ y, E (X y) = X.symm (E y))
    (hcE : ∀ y, h y = c (-(E y))) (hcX : ∀ y, h y = c (X.symm y)) :
    (∀ v, SignedOrbit X U e v → 0 ≤ c v) ↔
      Nonempty (OddPaired X.toLinearMap U E e c h) := by
  rw [odd_orbit_states_nonneg hEE hUU hEe hUe hEU hXE hEX
      (fun y => (hcE y).symm.trans (hcX y))]
  exact (odd_orbit_criterion hX hU hE hc hh hEE hcE hcX).symm

section Interior

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A convex cone with full linear span has nonempty interior. -/
theorem cone_interior_nonempty (C : PointedCone ℝ W)
    (hspan : Submodule.span ℝ (C : Set W) = ⊤) :
    (interior (C : Set W)).Nonempty := by
  apply C.convex.interior_nonempty_iff_affineSpan_eq_top.mpr
  have ha : (affineSpan ℝ (C : Set W) : Set W) = (⊤ : Set W) := by
    calc
      (affineSpan ℝ (C : Set W) : Set W) = Submodule.span ℝ (C : Set W) := by
        simpa only [Set.insert_eq_of_mem C.zero_mem] using affineSpan_insert_zero (k := ℝ) (C : Set W)
      _ = Set.univ := by rw [hspan]; rfl
  exact SetLike.coe_injective ha

omit [FiniteDimensional ℝ W] in
theorem cone_image_interior_nonempty {X : W →ₗ[ℝ] W} (hX : IsOpenMap X)
    {C Y : PointedCone ℝ W} (hC : (interior (C : Set W)).Nonempty)
    (hXY : ∀ v ∈ C, X v ∈ Y) : (interior (Y : Set W)).Nonempty := by
  obtain ⟨v, hv⟩ := hC
  refine ⟨X v, interior_mono ?_ (hX.image_interior_subset _ ⟨v, hv, rfl⟩)⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hXY w hw

/-- The interior assertions in `lem:even-proper`, with cyclicity written
as the full-span condition that the recurrence model supplies. -/
theorem EvenPaired.interior_nonempty {X U E : W →ₗ[ℝ] W} {e : W}
    {c h phi : W →ₗ[ℝ] ℝ} (S : EvenPaired X U E e c h phi)
    (hX : IsOpenMap X)
    (hcyclic : Submodule.span ℝ (Set.range (fun n : ℕ => ((-U.comp X) ^ n) e)) = ⊤) :
    (interior (S.C : Set W)).Nonempty ∧ (interior (S.Y : Set W)).Nonempty := by
  have hn : ∀ n : ℕ, ((-U.comp X) ^ n) e ∈ S.C := by
    intro n
    induction n with
    | zero => simpa using S.seed
    | succ n ih =>
      simpa [pow_succ', Module.End.mul_apply] using S.negU_Y _ (S.X_C _ ih)
  have hfull : Submodule.span ℝ (S.C : Set W) = ⊤ := by
    apply top_unique
    rw [← hcyclic]
    apply Submodule.span_mono
    rintro _ ⟨n, rfl⟩
    exact hn n
  have hi := cone_interior_nonempty S.C hfull
  exact ⟨hi, cone_image_interior_nonempty hX hi S.X_C⟩

end Interior

/-- The actual orbit of the subgroup generated by `X` and `-U`. -/
def GroupOrbit (X U : V ≃ₗ[ℝ] V) (e v : V) : Prop :=
  ∃ γ : V ≃ₗ[ℝ] V,
    γ ∈ Subgroup.closure ({X, U.trans (LinearEquiv.neg ℝ)} : Set (V ≃ₗ[ℝ] V)) ∧ γ e = v

/-- The inductive signed orbit is the actual group orbit in odd parity.
This prevents a generated-monoid interpretation from silently weakening
the group-orbit statements in the manuscript. -/
theorem signedOrbit_iff_groupOrbit {X U : V ≃ₗ[ℝ] V} {e v : V}
    (hUU : Function.Involutive U) :
    SignedOrbit X U.toLinearMap e v ↔ GroupOrbit X U e v := by
  let J := U.trans (LinearEquiv.neg ℝ)
  let G := Subgroup.closure ({X, J} : Set (V ≃ₗ[ℝ] V))
  have hX : X ∈ G := Subgroup.subset_closure (by simp)
  have hJ : J ∈ G := Subgroup.subset_closure (by simp)
  constructor
  · intro hv
    induction hv with
    | seed => exact ⟨1, G.one_mem, rfl⟩
    | forward hv ih =>
      rcases ih with ⟨γ, hγ, rfl⟩
      exact ⟨X * γ, G.mul_mem hX hγ, rfl⟩
    | backward hv ih =>
      rcases ih with ⟨γ, hγ, rfl⟩
      exact ⟨X⁻¹ * γ, G.mul_mem (G.inv_mem hX) hγ, rfl⟩
    | reflect hv ih =>
      rcases ih with ⟨γ, hγ, rfl⟩
      exact ⟨J * γ, G.mul_mem hJ hγ, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    let H : Subgroup (V ≃ₗ[ℝ] V) :=
      { carrier := {g | ∀ w, SignedOrbit X U.toLinearMap e w ↔ SignedOrbit X U.toLinearMap e (g w)}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb w
          change SignedOrbit X U.toLinearMap e w ↔ SignedOrbit X U.toLinearMap e (a (b w))
          exact (hb w).trans (ha (b w))
        inv_mem' := by
          intro a ha w
          have hh := ha (a.symm w)
          simpa using hh.symm }
    have hGH : G ≤ H := by
      apply (Subgroup.closure_le H).mpr
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · intro w
        constructor
        · exact SignedOrbit.forward
        · intro hw
          simpa using SignedOrbit.backward hw
      · have hg' : g = J := Set.mem_singleton_iff.mp hg
        subst g
        intro w
        constructor
        · exact SignedOrbit.reflect
        · intro hw
          have hh := SignedOrbit.reflect hw
          simpa [J, hUU w] using hh
    exact (hGH hγ e).mp .seed

/-- Arithmetic coverage of the finite list in `lem:S-terms`. The four
index families together are precisely `0,...,n-1`. -/
theorem finite_phase_signs (a : ℤ → ℝ) (n : ℤ) (hn : 0 < n) :
    (0 ≤ a 0 ∧ ∀ k : ℤ, 0 < k → k < n →
      0 ≤ a k ∧ 0 ≤ a (k - 1) ∧ 0 ≤ a (n - 1 - k) ∧ 0 ≤ a (n - k)) ↔
      ∀ j : ℤ, 0 ≤ j → j < n → 0 ≤ a j := by
  constructor
  · rintro ⟨h0, hk⟩ j hj hjn
    by_cases hz : j = 0
    · simpa [hz] using h0
    · exact (hk j (by omega) hjn).1
  · intro h
    refine ⟨h 0 (by omega) hn, ?_⟩
    intro k hk hkn
    exact ⟨h k (by omega) hkn, h (k - 1) (by omega) (by omega),
      h (n - 1 - k) (by omega) (by omega), h (n - k) (by omega) (by omega)⟩

/-- The generated-state sign conditions for design (b). -/
structure PhasedSigns (X U E : V →ₗ[ℝ] V) (e : V)
    (c h phi : V →ₗ[ℝ] ℝ) (n : ℕ) : Prop where
  c_C : ∀ v, PhasedGenerated X U E e n v → 0 ≤ c v
  phi_C : ∀ v, PhasedGenerated X U E e n v → 0 ≤ phi v
  c_phase : ∀ k, 0 < k → k < n → ∀ v, PhasedGenerated X U E e n v →
    0 ≤ c ((X ^ k) v) ∧ 0 ≤ c ((X ^ k) (E v))
  h_phase : ∀ k, 0 < k → k < n → ∀ v, PhasedGenerated X U E e n v →
    0 ≤ h ((X ^ k) v) ∧ 0 ≤ h ((X ^ k) (E v))

theorem EvenFiniteOrder.generated_signs [TopologicalSpace V]
    {X U E : V →ₗ[ℝ] V} {e : V} {c h phi : V →ₗ[ℝ] ℝ} {n : ℕ}
    (S : EvenFiniteOrder X U E e c h phi n) : PhasedSigns X U E e c h phi n where
  c_C := fun v hv => S.c_C v (phased_generated_minimal S hv)
  phi_C := fun v hv => S.phi_C v (phased_generated_minimal S hv)
  c_phase := by
    intro k hk hn v hv
    have hm := phased_generated_minimal S hv
    exact ⟨S.c_Y k hk hn _ (Or.inl ⟨v, hm, rfl⟩), S.c_Y k hk hn _ (Or.inr ⟨v, hm, rfl⟩)⟩
  h_phase := by
    intro k hk hn v hv
    have hm := phased_generated_minimal S hv
    exact ⟨S.h_Y k hk hn _ (Or.inl ⟨v, hm, rfl⟩), S.h_Y k hk hn _ (Or.inr ⟨v, hm, rfl⟩)⟩

theorem phased_generated_A_of_antiperiod {X U E : V →ₗ[ℝ] V} {e v : V} {n : ℕ}
    (hn : 0 < n) (ha : X ^ n = -LinearMap.id)
    (hv : PhasedGenerated X U E e n v) :
    PhasedGenerated X U E e n (-(U (X v))) := by
  by_cases h1 : n = 1
  · subst n
    rw [pow_one] at ha
    simpa [ha] using PhasedGenerated.U_C hv
  · exact phased_generated_A (by omega) hv

section PhasedCanonical

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The canonical closed finite-order cone of `lem:orbit-systems`(b). Its
interior follows from cyclicity; it is not an extra assumed conclusion. -/
def phasedCanonical {X U E : W →ₗ[ℝ] W} {e : W}
    {c h phi : W →ₗ[ℝ] ℝ} {n : ℕ}
    (hn : 0 < n) (ha : X ^ n = -LinearMap.id)
    (hleast : ∀ k, 0 < k → X ^ k = -LinearMap.id → n ≤ k)
    (hcyclic : Submodule.span ℝ (Set.range (fun j : ℕ => ((-U.comp X) ^ j) e)) = ⊤)
    (signs : PhasedSigns X U E e c h phi n) : EvenFiniteOrder X U E e c h phi n where
  antiperiod_pos := hn
  antiperiod := ha
  least_antiperiod := hleast
  C := closedHull {v | PhasedGenerated X U E e n v}
  closed_C := closedHull_isClosed _
  interior_C := by
    apply cone_interior_nonempty
    apply top_unique
    rw [← hcyclic]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    apply subset_closedHull
    induction j with
    | zero => simpa using (PhasedGenerated.seed (X := X) (U := U) (E := E) (e := e) (n := n))
    | succ j ih =>
      simpa [pow_succ', Module.End.mul_apply] using phased_generated_A_of_antiperiod hn ha ih
  seed := subset_closedHull .seed
  c_C := closedHull_nonneg c c.continuous_of_finiteDimensional signs.c_C
  phi_C := closedHull_nonneg phi phi.continuous_of_finiteDimensional signs.phi_C
  c_Y := by
    intro k hk hkn y hy
    rcases hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact closedHull_nonneg (c.comp (X ^ k)) (c.comp (X ^ k)).continuous_of_finiteDimensional
        (fun w hw => (signs.c_phase k hk hkn w hw).1) v hv
    · exact closedHull_nonneg ((c.comp (X ^ k)).comp E) ((c.comp (X ^ k)).comp E).continuous_of_finiteDimensional
        (fun w hw => (signs.c_phase k hk hkn w hw).2) v hv
  h_Y := by
    intro k hk hkn y hy
    rcases hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact closedHull_nonneg (h.comp (X ^ k)) (h.comp (X ^ k)).continuous_of_finiteDimensional
        (fun w hw => (signs.h_phase k hk hkn w hw).1) v hv
    · exact closedHull_nonneg ((h.comp (X ^ k)).comp E) ((h.comp (X ^ k)).comp E).continuous_of_finiteDimensional
        (fun w hw => (signs.h_phase k hk hkn w hw).2) v hv
  U_C := closedHull_transition U U.continuous_of_finiteDimensional (fun _ hv => .U_C hv)
  negU_Y := by
    intro k hk hkn y hy
    rcases hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact closedHull_transition (-(U.comp (X ^ k))) (-(U.comp (X ^ k))).continuous_of_finiteDimensional
        (fun w hw => .phaseReturn k hk hkn hw) v hv
    · exact closedHull_transition (-((U.comp (X ^ k)).comp E)) (-((U.comp (X ^ k)).comp E)).continuous_of_finiteDimensional
        (fun w hw => .phaseReturnE k hk hkn hw) v hv

theorem phased_orbit_criterion {X U E : W →ₗ[ℝ] W} {e : W}
    {c h phi : W →ₗ[ℝ] ℝ} {n : ℕ}
    (hn : 0 < n) (ha : X ^ n = -LinearMap.id)
    (hleast : ∀ k, 0 < k → X ^ k = -LinearMap.id → n ≤ k)
    (hcyclic : Submodule.span ℝ (Set.range (fun j : ℕ => ((-U.comp X) ^ j) e)) = ⊤) :
    Nonempty (EvenFiniteOrder X U E e c h phi n) ↔ PhasedSigns X U E e c h phi n := by
  constructor
  · rintro ⟨S⟩
    exact S.generated_signs
  · intro hs
    exact ⟨phasedCanonical hn ha hleast hcyclic hs⟩

end PhasedCanonical

section CanonicalSeparation

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem odd_generated_interior {X U E : W →ₗ[ℝ] W} {e : W}
    (hcyclic : Submodule.span ℝ (Set.range (fun j : ℕ => ((-U.comp X) ^ j) e)) = ⊤) :
    (interior (closedHull {v | OddGenerated X U E e false v} : Set W)).Nonempty := by
  apply cone_interior_nonempty
  apply top_unique
  rw [← hcyclic]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  apply subset_closedHull
  induction j with
  | zero => simpa using (OddGenerated.seed (X := X) (U := U) (E := E) (e := e))
  | succ j ih =>
    simpa [pow_succ', Module.End.mul_apply] using odd_generated_A ih

/-- The separation-retention assertion of `lem:orbit-systems`(b). -/
theorem oddCanonical_separated {X U E : W →ₗ[ℝ] W} {e : W} {c h : W →ₗ[ℝ] ℝ}
    (hX : Continuous X) (hU : Continuous U) (hE : Continuous E)
    (hc : Continuous c) (hh : Continuous h) (hEE : Function.Involutive E)
    (sc : ∀ v, OddGenerated X U E e false v → 0 ≤ c v)
    (sh : ∀ v, OddGenerated X U E e false v → 0 ≤ h v)
    (tc : ∀ v, OddGenerated X U E e true v → 0 ≤ c v)
    (th : ∀ v, OddGenerated X U E e true v → 0 ≤ h v)
    (hXopen : IsOpenMap X)
    (hcyclic : Submodule.span ℝ (Set.range (fun j : ℕ => ((-U.comp X) ^ j) e)) = ⊤)
    (S : OddPaired X U E e c h) (hs : S.Separated) :
    (oddCanonical hX hU hE hc hh hEE sc sh tc th).Separated := by
  let T := oddCanonical hX hU hE hc hh hEE sc sh tc th
  have hC : (T.C : Set W) ⊆ closure (S.C : Set W) := by
    change closedHull {v | OddGenerated X U E e false v} ≤ S.C.closure
    apply closedHull_minimal isClosed_closure
    intro v hv
    exact subset_closure (show v ∈ S.C from odd_generated_minimal S hv)
  have hY : (T.Y : Set W) ⊆ closure (S.Y : Set W) := by
    change closedHull {v | OddGenerated X U E e true v} ≤ S.Y.closure
    apply closedHull_minimal isClosed_closure
    intro v hv
    exact subset_closure (show v ∈ S.Y from odd_generated_minimal S hv)
  have hYint : (interior (S.Y : Set W)).Nonempty :=
    cone_image_interior_nonempty hXopen hs.1 S.X_C
  have hCi : interior (T.C : Set W) ⊆ interior (S.C : Set W) := by
    rw [← S.C.convex.interior_closure_eq_interior_of_nonempty_interior hs.1]
    exact interior_mono hC
  have hYi : interior (T.Y : Set W) ⊆ interior (S.Y : Set W) := by
    rw [← S.Y.convex.interior_closure_eq_interior_of_nonempty_interior hYint]
    exact interior_mono hY
  exact ⟨odd_generated_interior hcyclic, hs.2.mono hCi hYi⟩

/-- The manuscript's definition of a proper cone includes nonempty
interior, in addition to closedness and pointedness. -/
def Proper (C : PointedCone ℝ W) : Prop :=
  IsClosed (C : Set W) ∧ Salient (C : Set W) ∧ (interior (C : Set W)).Nonempty

/-- The closed orbit paired cone in even parity consists of proper cones,
the final assertion of `lem:even-proper`. -/
theorem evenCanonical_proper {X U E : W →ₗ[ℝ] W} {e : W}
    {c h phi : W →ₗ[ℝ] ℝ}
    (hX : Continuous X) (hU : Continuous U) (hE : Continuous E)
    (hc : Continuous c) (hh : Continuous h) (hp : Continuous phi)
    (sc : ∀ v, EvenGenerated X U E e false v → 0 ≤ c v)
    (sp : ∀ v, EvenGenerated X U E e false v → 0 ≤ phi v)
    (tc : ∀ v, EvenGenerated X U E e true v → 0 ≤ c v)
    (th : ∀ v, EvenGenerated X U E e true v → 0 ≤ h v)
    (hXinj : Function.Injective X) (hXopen : IsOpenMap X)
    (hcyclic : Submodule.span ℝ (Set.range (fun j : ℕ => ((-U.comp X) ^ j) e)) = ⊤)
    (observe : ∀ v, (∀ j : ℕ, c ((X ^ j) v) = 0) → v = 0) :
    Proper (evenCanonical hX hU hE hc hh hp sc sp tc th).C ∧
      Proper (evenCanonical hX hU hE hc hh hp sc sp tc th).Y := by
  let T := evenCanonical hX hU hE hc hh hp sc sp tc th
  obtain ⟨hCi, hYi⟩ := T.interior_nonempty hXopen hcyclic
  exact ⟨⟨closedHull_isClosed _, T.salient_C hXinj observe, hCi⟩,
    ⟨closedHull_isClosed _, T.salient_Y observe, hYi⟩⟩

end CanonicalSeparation

section RankOneSpecialization

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The odd paired-certificate equivalence for an actual rank-one system.
All reversing and reflection hypotheses of the abstract proof are
discharged from Definition `def:system`. -/
theorem rankOne_odd_positive_iff_paired (S : HGM.RankOneSystem W) (hν : S.ν = -1) :
    (∀ v, GroupOrbit S.X S.U S.e v → 0 ≤ S.c v) ↔
      Nonempty (OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h) := by
  have hgroup : (∀ v, GroupOrbit S.X S.U S.e v → 0 ≤ S.c v) ↔
      ∀ v, SignedOrbit S.X S.U.toLinearMap S.e v → 0 ≤ S.c v := by
    constructor
    · intro hs v hv
      exact hs v ((signedOrbit_iff_groupOrbit (S.U_involutive_of_odd hν)).mp hv)
    · intro hs v hv
      exact hs v ((signedOrbit_iff_groupOrbit (S.U_involutive_of_odd hν)).mpr hv)
  rw [hgroup]
  apply odd_positive_iff_paired
    S.X.toLinearMap.continuous_of_finiteDimensional
    S.U.toLinearMap.continuous_of_finiteDimensional
    S.E.toLinearMap.continuous_of_finiteDimensional
    S.c.continuous_of_finiteDimensional S.h.continuous_of_finiteDimensional
    S.E_involutive (S.U_involutive_of_odd hν)
  · simpa [hν] using S.E_e
  · simpa [hν] using S.U_e
  · exact S.E_U_commute_of_odd hν
  · intro v
    exact (S.E_X_symm v).symm
  · exact S.E_X
  · intro v
    simpa only [map_neg] using S.h_eq_neg_c_E v
  · exact S.h_apply

end RankOneSpecialization

end HGM.ConeSystems
