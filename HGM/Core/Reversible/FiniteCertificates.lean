import Mathlib.Data.Real.Basic
import HGM.Core.Reversible.ConeSystems
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.LinearAlgebra.Span.Basic

/-! # Finite cone certificates

The nonnegative spans used here are actual submodules over nonnegative real
scalars. In particular no cone-membership test or finite computation is assumed.
This file proves the general finite-generation arguments of `lem:finite` and
coordinate invariance underlying `cor:companion-certificate`.
-/

noncomputable section

namespace HGM.FiniteCertificates

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- The manuscript's nonnegative linear span of a finite set. -/
def finiteCone (M : Finset V) : PointedCone ℝ V := PointedCone.span ℝ (M : Set V)

/-- This is precisely finite conical combination membership. -/
theorem mem_finiteCone (M : Finset V) (x : V) :
    x ∈ finiteCone M ↔ ∃ a : V →₀ ℝ,
      (↑a.support : Set V) ⊆ (M : Set V) ∧
      (∀ v, 0 ≤ a v) ∧ a.sum (fun v r => r • v) = x :=
  PointedCone.mem_span_set

/-- A real linear map carries the nonnegative span to the span of the images. -/
theorem map_span (L : V →ₗ[ℝ] W) (M : Set V) :
    (PointedCone.span ℝ M).map L = PointedCone.span ℝ (L '' M) := by
  exact Submodule.map_span (L : V →ₗ[{r : ℝ // 0 ≤ r}] W) M

/-- The image of a finitely generated cone is finitely generated. -/
theorem map_finiteCone [DecidableEq W] (L : V →ₗ[ℝ] W) (M : Finset V) :
    (finiteCone M).map L = finiteCone (M.image L) := by
  rw [finiteCone, map_span, finiteCone]
  congr 1
  simp

/-- Generator tests suffice for arbitrary target cones. -/
theorem map_finiteCone_le (L : V →ₗ[ℝ] W) (M : Finset V)
    (D : PointedCone ℝ W) :
    (finiteCone M).map L ≤ D ↔ ∀ x ∈ M, L x ∈ D := by
  exact Submodule.map_span_le (L : V →ₗ[{r : ℝ // 0 ≤ r}] W) (M : Set V) D

/-- The nonnegative halfspace of a linear form is a cone. -/
def nonnegative (ℓ : V →ₗ[ℝ] ℝ) : PointedCone ℝ V where
  carrier := {v | 0 ≤ ℓ v}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; simpa using add_nonneg hx hy
  smul_mem' := by
    intro a x hx
    change 0 ≤ ℓ ((a : ℝ) • x)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg a.property hx

/-- Sign tests on generators are equivalent to signs on the entire cone. -/
theorem nonnegative_finiteCone_iff (ℓ : V →ₗ[ℝ] ℝ) (M : Finset V) :
    (∀ x ∈ finiteCone M, 0 ≤ ℓ x) ↔ ∀ x ∈ M, 0 ≤ ℓ x := by
  change finiteCone M ≤ nonnegative ℓ ↔ (M : Set V) ⊆ nonnegative ℓ
  exact Submodule.span_le

/-- Applying a linear map commutes with a sum (supremum) of cones. -/
theorem map_iSup {ι : Sort*} (L : V →ₗ[ℝ] W) (C : ι → PointedCone ℝ V) :
    (iSup C).map L = ⨆ i, (C i).map L :=
  Submodule.map_iSup (L : V →ₗ[{r : ℝ // 0 ≤ r}] W) C

/-- The individual cones `X K, …, X^η K`, indexed from zero. -/
def phase (X : V →ₗ[ℝ] V) (K : PointedCone ℝ V) (η : ℕ) (i : Fin η) :
    PointedCone ℝ V := K.map (X ^ (i.val + 1))

/-- Return conditions on an entire phase reduce to its finite generators. -/
theorem map_phase_le_iff (L : V →ₗ[ℝ] W) (X : V →ₗ[ℝ] V)
    (M : Finset V) (η : ℕ) (i : Fin η) (D : PointedCone ℝ W) :
    (phase X (finiteCone M) η i).map L ≤ D ↔
      ∀ x ∈ M, L ((X ^ (i.val + 1)) x) ∈ D := by
  rw [phase, PointedCone.map_map, map_finiteCone_le]
  rfl

/-- The sum of the finitely many phase cones; supremum is their conical sum. -/
def phaseSum (X : V →ₗ[ℝ] V) (K : PointedCone ℝ V) (η : ℕ) :
    PointedCone ℝ V := ⨆ i : Fin η, phase X K η i

/-- The first phase lies in the sum. -/
theorem first_phase_le (X : V →ₗ[ℝ] V) (K : PointedCone ℝ V)
    {η : ℕ} (hη : 0 < η) : K.map X ≤ phaseSum X K η := by
  simpa [phase, pow_one] using
    (le_iSup (fun i : Fin η => phase X K η i) ⟨0, hη⟩)

/-- Periodicity of the seed cone, rather than periodicity of `X`, suffices. -/
theorem phaseSum_forward (X : V →ₗ[ℝ] V) (K : PointedCone ℝ V)
    {η : ℕ} (hη : 0 < η) (hperiod : K.map (X ^ η) ≤ K) :
    (phaseSum X K η).map X ≤ phaseSum X K η := by
  rw [phaseSum, map_iSup]
  refine iSup_le fun i => ?_
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  by_cases hi : i.val + 1 < η
  · let j : Fin η := ⟨i.val + 1, hi⟩
    apply le_iSup (fun i : Fin η => phase X K η i) j
    refine ⟨v, hv, ?_⟩
    change (X ^ (i.val + 1 + 1)) v = X ((X ^ (i.val + 1)) v)
    rw [pow_succ', Module.End.mul_apply]
  · have hiη : i.val + 1 = η :=
      le_antisymm (Nat.succ_le_of_lt i.isLt) (le_of_not_gt hi)
    apply first_phase_le X K hη
    refine ⟨(X ^ η) v, hperiod ⟨v, hv, rfl⟩, ?_⟩
    change X ((X ^ η) v) = X ((X ^ (i.val + 1)) v)
    rw [hiη]

/-- The hypotheses (F1)–(F4) of manuscript `lem:finite`.
The phase index `i : Fin η` denotes manuscript index `i+1`. -/
structure Certificate (X U E : V →ₗ[ℝ] V) (e : V)
    (c h phi : V →ₗ[ℝ] ℝ) (M M₁ : Finset V) (η : ℕ) : Prop where
  period_pos : 0 < η
  seed : e ∈ finiteCone M
  c_generators : ∀ x ∈ M, 0 ≤ c x
  phi_generators : ∀ x ∈ M, 0 ≤ phi x
  c_phase_generators : ∀ i : Fin η, ∀ x ∈ M₁, 0 ≤ c ((X ^ (i.val + 1)) x)
  h_phase_generators : ∀ i : Fin η, ∀ x ∈ M₁, 0 ≤ h ((X ^ (i.val + 1)) x)
  U_C : (finiteCone M).map U ≤ finiteCone M
  C_K : finiteCone M ≤ finiteCone M₁
  E_C_K : (finiteCone M).map E ≤ finiteCone M₁
  periodic_K : (finiteCone M₁).map (X ^ η) ≤ finiteCone M₁
  negU_phase : ∀ i : Fin η, (phase X (finiteCone M₁) η i).map (-U) ≤ finiteCone M
  UE_phase : ∀ i : Fin η, (phase X (finiteCone M₁) η i).map (U.comp E) ≤ finiteCone M

/-- `lem:finite`: all the even paired-cone axioms follow from (F1)–(F4).
The proof constructs precisely `C = cone M` and `Y = ∑ᵢ Xⁱ (cone M₁)`. -/
def finite_certificates {X U E : V →ₗ[ℝ] V} {e : V}
    {c h phi : V →ₗ[ℝ] ℝ} {M M₁ : Finset V} {η : ℕ}
    (F : Certificate X U E e c h phi M M₁ η) :
    ConeSystems.EvenPaired X U E e c h phi where
  C := finiteCone M
  Y := phaseSum X (finiteCone M₁) η
  seed := F.seed
  c_C := (nonnegative_finiteCone_iff c M).mpr F.c_generators
  phi_C := (nonnegative_finiteCone_iff phi M).mpr F.phi_generators
  c_Y := by
    change phaseSum X (finiteCone M₁) η ≤ nonnegative c
    refine iSup_le fun i => ?_
    change (finiteCone M₁).map (X ^ (i.val + 1)) ≤ nonnegative c
    exact (map_finiteCone_le _ M₁ (nonnegative c)).mpr (F.c_phase_generators i)
  h_Y := by
    change phaseSum X (finiteCone M₁) η ≤ nonnegative h
    refine iSup_le fun i => ?_
    change (finiteCone M₁).map (X ^ (i.val + 1)) ≤ nonnegative h
    exact (map_finiteCone_le _ M₁ (nonnegative h)).mpr (F.h_phase_generators i)
  U_C := fun v hv => F.U_C ⟨v, hv, rfl⟩
  X_C := fun v hv => first_phase_le X (finiteCone M₁) F.period_pos ⟨v, F.C_K hv, rfl⟩
  XE_C := fun v hv => first_phase_le X (finiteCone M₁) F.period_pos
    ⟨E v, F.E_C_K ⟨v, hv, rfl⟩, rfl⟩
  X_Y := fun v hv => phaseSum_forward X (finiteCone M₁) F.period_pos F.periodic_K
    ⟨v, hv, rfl⟩
  negU_Y := by
    have hh : (phaseSum X (finiteCone M₁) η).map (-U) ≤ finiteCone M := by
      rw [phaseSum, map_iSup]
      exact iSup_le F.negU_phase
    exact fun v hv => hh ⟨v, hv, rfl⟩
  UE_Y := by
    have hh : (phaseSum X (finiteCone M₁) η).map (U.comp E) ≤ finiteCone M := by
      rw [phaseSum, map_iSup]
      exact iSup_le F.UE_phase
    exact fun v hv => hh ⟨v, hv, rfl⟩

/-- The existential positivity conclusion in the even design. -/
theorem finite_certificates_positive {X U E : V →ₗ[ℝ] V} {e : V}
    {c h phi : V →ₗ[ℝ] ℝ} {M M₁ : Finset V} {η : ℕ}
    (F : Certificate X U E e c h phi M M₁ η) :
    Nonempty (ConeSystems.EvenPaired X U E e c h phi) :=
  ⟨finite_certificates F⟩

/-- A change of coordinates transports every even paired-cone axiom. -/
def transportEvenPaired (σ : V ≃ₗ[ℝ] W)
    {X U E : V →ₗ[ℝ] V} {e : V} {c h phi : V →ₗ[ℝ] ℝ}
    {X' U' E' : W →ₗ[ℝ] W} {e' : W} {c' h' phi' : W →ₗ[ℝ] ℝ}
    (hX : ∀ v, σ (X v) = X' (σ v))
    (hU : ∀ v, σ (U v) = U' (σ v))
    (hE : ∀ v, σ (E v) = E' (σ v))
    (he : σ e = e')
    (hc : ∀ v, c' (σ v) = c v)
    (hh : ∀ v, h' (σ v) = h v)
    (hphi : ∀ v, phi' (σ v) = phi v)
    (P : ConeSystems.EvenPaired X U E e c h phi) :
    ConeSystems.EvenPaired X' U' E' e' c' h' phi' where
  C := P.C.map σ.toLinearMap
  Y := P.Y.map σ.toLinearMap
  seed := ⟨e, P.seed, he⟩
  c_C := by
    rintro _ ⟨v, hv, rfl⟩
    change 0 ≤ c' (σ v)
    rw [hc]
    exact P.c_C v hv
  phi_C := by
    rintro _ ⟨v, hv, rfl⟩
    change 0 ≤ phi' (σ v)
    rw [hphi]
    exact P.phi_C v hv
  c_Y := by
    rintro _ ⟨v, hv, rfl⟩
    change 0 ≤ c' (σ v)
    rw [hc]
    exact P.c_Y v hv
  h_Y := by
    rintro _ ⟨v, hv, rfl⟩
    change 0 ≤ h' (σ v)
    rw [hh]
    exact P.h_Y v hv
  U_C := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨U v, P.U_C v hv, hU v⟩
  X_C := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨X v, P.X_C v hv, hX v⟩
  XE_C := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨X (E v), P.XE_C v hv, by
      change σ (X (E v)) = X' (E' (σ v))
      rw [hX, hE]⟩
  X_Y := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨X v, P.X_Y v hv, hX v⟩
  negU_Y := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨-(U v), P.negU_Y v hv, by
      change σ (-(U v)) = -(U' (σ v))
      rw [map_neg, hU]⟩
  UE_Y := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨U (E v), P.UE_Y v hv, by
      change σ (U (E v)) = U' (E' (σ v))
      rw [hU, hE]⟩

/-- Coordinate-invariant finite certificate theorem, the general implication
used in `cor:companion-certificate`. Instantiating the coordinate dictionary
requires its explicit seed, observation, and three operator intertwinings. -/
def finite_certificates_in_coordinates (σ : V ≃ₗ[ℝ] W)
    {X U E : V →ₗ[ℝ] V} {e : V} {c h phi : V →ₗ[ℝ] ℝ}
    {X' U' E' : W →ₗ[ℝ] W} {e' : W} {c' h' phi' : W →ₗ[ℝ] ℝ}
    {M M₁ : Finset V} {η : ℕ}
    (hX : ∀ v, σ (X v) = X' (σ v))
    (hU : ∀ v, σ (U v) = U' (σ v))
    (hE : ∀ v, σ (E v) = E' (σ v))
    (he : σ e = e')
    (hc : ∀ v, c' (σ v) = c v)
    (hh : ∀ v, h' (σ v) = h v)
    (hphi : ∀ v, phi' (σ v) = phi v)
    (F : Certificate X U E e c h phi M M₁ η) :
    ConeSystems.EvenPaired X' U' E' e' c' h' phi' :=
  transportEvenPaired σ hX hU hE he hc hh hphi (finite_certificates F)

end HGM.FiniteCertificates
