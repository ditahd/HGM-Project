import HGM.Monoid.Systems.Morphisms
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Actual invariant subsystems and quotient systems

Only forward shift invariance is assumed. In finite dimension the inverse
invariance follows from injectivity, rather than becoming an extra hypothesis.
-/

noncomputable section
namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (S : System V) (P : Submodule ℝ V)

def restrictionX (hX : ∀ v ∈ P, S.X v ∈ P) : P ≃ₗ[ℝ] P where
  toFun v := ⟨S.X v, hX v v.property⟩
  invFun v := ⟨S.X.symm v, Observation.inverse_mem_of_shift_mem S.X P hX v.property⟩
  left_inv v := by apply Subtype.ext; exact S.X.symm_apply_apply v
  right_inv v := by apply Subtype.ext; exact S.X.apply_symm_apply v
  map_add' v w := by apply Subtype.ext; exact S.X.map_add v w
  map_smul' a v := by apply Subtype.ext; exact S.X.map_smul a v

def restrictionE (hE : ∀ v ∈ P, S.E v ∈ P) : P ≃ₗ[ℝ] P where
  toFun v := ⟨S.E v, hE v v.property⟩
  invFun v := ⟨S.E v, hE v v.property⟩
  left_inv v := by apply Subtype.ext; exact S.E_involutive v
  right_inv v := by apply Subtype.ext; exact S.E_involutive v
  map_add' v w := by apply Subtype.ext; exact S.E.map_add v w
  map_smul' a v := by apply Subtype.ext; exact S.E.map_smul a v

/-- The primitive system on an invariant subspace containing the point. -/
def restriction (he : S.e ∈ P) (hX : ∀ v ∈ P, S.X v ∈ P)
    (hE : ∀ v ∈ P, S.E v ∈ P) : System P where
  ν := S.ν
  ν_sq := S.ν_sq
  X := restrictionX S P hX
  E := restrictionE S P hE
  e := ⟨S.e, he⟩
  c := S.c.comp P.subtype
  E_involutive v := by apply Subtype.ext; exact S.E_involutive v
  reverse v := by apply Subtype.ext; exact S.reverse v
  c_E v := S.c_E v
  c_e := S.c_e
  E_e := by apply Subtype.ext; exact S.E_e

/-- Inclusion of an actual subsystem preserves all Levelt data. -/
def restrictionInclusion (he : S.e ∈ P) (hX : ∀ v ∈ P, S.X v ∈ P)
    (hE : ∀ v ∈ P, S.E v ∈ P) : Hom (restriction S P he hX hE) S where
  toLinearMap := P.subtype
  map_X _ := rfl
  map_E _ := rfl
  map_e := rfl
  map_c _ := rfl

@[simp] theorem restriction_type (he : S.e ∈ P) (hX : ∀ v ∈ P, S.X v ∈ P)
    (hE : ∀ v ∈ P, S.E v ∈ P) : (restriction S P he hX hE).ν = S.ν := rfl

/-- The quotient equivalence induced by an automorphism and its inverse. -/
def invariantQuotientEquiv (L : V ≃ₗ[ℝ] V)
    (hL : ∀ v ∈ P, L v ∈ P) (hLi : ∀ v ∈ P, L.symm v ∈ P) :
    (V ⧸ P) ≃ₗ[ℝ] (V ⧸ P) where
  toLinearMap := P.mapQ P L.toLinearMap hL
  invFun := P.mapQ P L.symm.toLinearMap hLi
  left_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | _ v => change P.mkQ (L.symm (L v)) = P.mkQ v; rw [L.symm_apply_apply]
  right_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | _ v => change P.mkQ (L (L.symm v)) = P.mkQ v; rw [L.apply_symm_apply]

omit [FiniteDimensional ℝ V] in
@[simp] theorem invariantQuotientEquiv_mk (L : V ≃ₗ[ℝ] V)
    (hL : ∀ v ∈ P, L v ∈ P) (hLi : ∀ v ∈ P, L.symm v ∈ P) (v : V) :
    invariantQuotientEquiv P L hL hLi (P.mkQ v) = P.mkQ (L v) := rfl

omit [FiniteDimensional ℝ V] in
@[simp] theorem invariantQuotientEquiv_symm_mk (L : V ≃ₗ[ℝ] V)
    (hL : ∀ v ∈ P, L v ∈ P) (hLi : ∀ v ∈ P, L.symm v ∈ P) (v : V) :
    (invariantQuotientEquiv P L hL hLi).symm (P.mkQ v) = P.mkQ (L.symm v) := rfl

/-- Quotient by an invariant subspace killed by the observable. -/
def quotient (hX : ∀ v ∈ P, S.X v ∈ P) (hE : ∀ v ∈ P, S.E v ∈ P)
    (hc : P ≤ S.c.ker) : System (V ⧸ P) where
  ν := S.ν
  ν_sq := S.ν_sq
  X := invariantQuotientEquiv P S.X hX
    (fun _ hv => Observation.inverse_mem_of_shift_mem S.X P hX hv)
  E := invariantQuotientEquiv P S.E hE (fun v hv => by
    have h : S.E.symm v = S.E v := by
      apply S.E.injective
      rw [S.E.apply_symm_apply, S.E_involutive]
    rw [h]
    exact hE v hv)
  e := P.mkQ S.e
  c := P.liftQ S.c hc
  E_involutive q := by
    induction q using Submodule.Quotient.induction_on with
    | _ v => change P.mkQ (S.E (S.E v)) = P.mkQ v; rw [S.E_involutive]
  reverse q := by
    induction q using Submodule.Quotient.induction_on with
    | _ v => change P.mkQ (S.E (S.X (S.E v))) = P.mkQ (S.X.symm v); rw [S.reverse]
  c_E q := by
    induction q using Submodule.Quotient.induction_on with
    | _ v => exact S.c_E v
  c_e := S.c_e
  E_e := by change P.mkQ (S.E S.e) = S.ν • P.mkQ S.e; rw [S.E_e, map_smul]

/-- Projection to an actual quotient is a primitive-data morphism. -/
def quotientProjection (hX : ∀ v ∈ P, S.X v ∈ P) (hE : ∀ v ∈ P, S.E v ∈ P)
    (hc : P ≤ S.c.ker) : Hom S (quotient S P hX hE hc) where
  toLinearMap := P.mkQ
  map_X _ := rfl
  map_E _ := rfl
  map_e := rfl
  map_c _ := rfl

theorem quotient_e_ne_zero (hX : ∀ v ∈ P, S.X v ∈ P)
    (hE : ∀ v ∈ P, S.E v ∈ P) (hc : P ≤ S.c.ker) :
    (quotient S P hX hE hc).e ≠ 0 := by
  intro h
  have he := (quotient S P hX hE hc).c_e
  rw [h, map_zero] at he
  exact zero_ne_one he

/-- Any subspace that can be divided out lies in the invisible subspace. -/
theorem quotientKernel_le_invisible (hX : ∀ v ∈ P, S.X v ∈ P)
    (hc : P ≤ S.c.ker) : P ≤ S.invisible := by
  intro v hv
  rw [RankOneSystem.mem_invisible]
  intro n
  have hreach := Observation.reachable_le_of_shift_mem S.X v P hv hX
  exact hc (hreach (Observation.zpow_e_mem_reachable S.X v n))

/-- The generated subspace is contained in every invariant subsystem. -/
theorem reachable_le_subsystem (he : S.e ∈ P) (hX : ∀ v ∈ P, S.X v ∈ P) :
    S.reachable ≤ P := Observation.reachable_le_of_shift_mem S.X S.e P he hX

omit [FiniteDimensional ℝ V] in
theorem invisible_U_symm_eq_self {v : V} (hv : v ∈ S.invisible) :
    S.U.symm v = v := by
  rw [S.U_symm_apply, S.φ_eq_zero_of_invisible hv]
  simp

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {T : System W}
variable {S P}

/-- A morphism that kills the divided-out subspace descends to the quotient. -/
def Hom.quotientLift (f : Hom S T) (P : Submodule ℝ V) (hX : ∀ v ∈ P, S.X v ∈ P)
    (hE : ∀ v ∈ P, S.E v ∈ P) (hc : P ≤ S.c.ker)
    (hf : P ≤ f.toLinearMap.ker) : Hom (quotient S P hX hE hc) T where
  toLinearMap := P.liftQ f.toLinearMap hf
  map_X q := by
    induction q using Submodule.Quotient.induction_on with
    | _ v => exact f.map_X v
  map_E q := by
    induction q using Submodule.Quotient.induction_on with
    | _ v => exact f.map_E v
  map_e := f.map_e
  map_c q := by
    induction q using Submodule.Quotient.induction_on with
    | _ v => exact f.map_c v

@[simp] theorem Hom.quotientLift_mk (f : Hom S T) (P : Submodule ℝ V)
    (hX : ∀ v ∈ P, S.X v ∈ P) (hE : ∀ v ∈ P, S.E v ∈ P)
    (hc : P ≤ S.c.ker) (hf : P ≤ f.toLinearMap.ker) (v : V) :
    f.quotientLift P hX hE hc hf (P.mkQ v) = f v := rfl

/-- Quotienting a surjective morphism by its actual kernel gives an
isomorphism of systems, strengthening the linear first isomorphism theorem. -/
def Hom.quotientIso (f : Hom S T) (P : Submodule ℝ V) (hX : ∀ v ∈ P, S.X v ∈ P)
    (hE : ∀ v ∈ P, S.E v ∈ P) (hc : P ≤ S.c.ker)
    (hf : P = f.toLinearMap.ker) (hsurj : Function.Surjective f) :
    Iso (quotient S P hX hE hc) T :=
  Iso.ofHom (f.quotientLift P hX hE hc hf.le) (by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply le_antisymm _ bot_le
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | _ v =>
        change f v = 0 at hq
        change P.mkQ v = 0
        change v ∈ P.mkQ.ker
        rw [Submodule.ker_mkQ, hf]
        exact hq
    · intro w
      obtain ⟨v, rfl⟩ := hsurj w
      exact ⟨P.mkQ v, rfl⟩)

omit [FiniteDimensional ℝ V] in
theorem Hom.ker_X (f : Hom S T) :
    ∀ v ∈ f.toLinearMap.ker, S.X v ∈ f.toLinearMap.ker := by
  intro v hv
  change f (S.X v) = 0
  change f v = 0 at hv
  rw [f.map_X, hv]
  exact T.X.map_zero

omit [FiniteDimensional ℝ V] in
theorem Hom.ker_E (f : Hom S T) :
    ∀ v ∈ f.toLinearMap.ker, S.E v ∈ f.toLinearMap.ker := by
  intro v hv
  change f (S.E v) = 0
  change f v = 0 at hv
  rw [f.map_E, hv]
  exact T.E.map_zero

omit [FiniteDimensional ℝ V] in
theorem Hom.ker_le_ker_c (f : Hom S T) : f.toLinearMap.ker ≤ S.c.ker := by
  intro v hv
  change S.c v = 0
  rw [← f.map_c]
  change f v = 0 at hv
  rw [hv, T.c.map_zero]

def Hom.kernelQuotient (f : Hom S T) : System (V ⧸ f.toLinearMap.ker) :=
  quotient S f.toLinearMap.ker f.ker_X f.ker_E f.ker_le_ker_c

def Hom.kernelProjection (f : Hom S T) : Hom S f.kernelQuotient :=
  quotientProjection S f.toLinearMap.ker f.ker_X f.ker_E f.ker_le_ker_c

def Hom.kernelIso (f : Hom S T) (h : Function.Surjective f) :
    Iso f.kernelQuotient T :=
  f.quotientIso f.toLinearMap.ker f.ker_X f.ker_E f.ker_le_ker_c rfl h

end HGM.Reversible
