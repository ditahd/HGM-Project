import HGM.Core.Reversible.Sequence
import HGM.Core.Model.Basic
import HGM.Core.Reversible.RankOne
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

/-! # Elementary sequence examples

The examples `ex:L` and `ex:affine-sequences` are constructed inside the
actual bilateral recurrence submodules, with their spectral triples.
-/

noncomputable section

namespace HGM.Examples
open Polynomial

/-- The two-dimensional unit-defect triple `(1,1,2)`. -/
def affineTriple : Triple := Triple.elementary.lift

@[simp] theorem affineTriple_d : affineTriple.d = 2 := rfl
@[simp] theorem affineTriple_f : affineTriple.f = (X - 1) ^ 2 := by
  simp [affineTriple, Triple.f, Triple.kappa1, Triple.lift, Triple.elementary]
@[simp] theorem affineTriple_g : affineTriple.g = (X + 1) ^ 2 := by
  simp [affineTriple, Triple.g, Triple.kappa2, Triple.lift, Triple.elementary]
@[simp] theorem affineTriple_nu : affineTriple.nu = 1 := by
  norm_num [Triple.nu, affineTriple, Triple.lift, Triple.elementary]

@[simp] theorem elementary_delta : Triple.elementary.delta = 1 - X := by
  rw [Triple.delta, Triple.elementary_g]
  simp
  ring

@[simp] theorem affineTriple_delta : affineTriple.delta = (1 - X) ^ 2 := by
  rw [Triple.delta, affineTriple_g, pow_comp]
  simp
  ring

/-- The actual fixed denominator of the lifting factor. -/
def liftingDenom : ℕ → ℝ := Triple.elementary.delta.coeff
/-- The actual fixed denominator of the affine sequence example. -/
def affineDenom : ℕ → ℝ := affineTriple.delta.coeff

@[simp] theorem liftingDenom_zero : liftingDenom 0 = 1 := by
  simp [liftingDenom]
@[simp] theorem liftingDenom_one : liftingDenom 1 = -1 := by
  norm_num [liftingDenom, coeff_one]
private theorem affine_delta_expanded :
    affineTriple.delta = 1 - C 2 * X + X ^ 2 := by
  rw [affineTriple_delta]
  rw [Polynomial.C_ofNat]
  ring

@[simp] theorem affineDenom_zero : affineDenom 0 = 1 := by
  rw [affineDenom, affine_delta_expanded]
  norm_num
@[simp] theorem affineDenom_one : affineDenom 1 = -2 := by
  rw [affineDenom, affine_delta_expanded]
  norm_num [coeff_one]
@[simp] theorem affineDenom_two : affineDenom 2 = 1 := by
  rw [affineDenom, affine_delta_expanded]
  norm_num [coeff_one]

abbrev LiftingSpace := Sequence.space 1 liftingDenom
abbrev AffineSpace := Sequence.space 2 affineDenom

 theorem mem_liftingSpace (a : ℤ → ℝ) : a ∈ LiftingSpace ↔
    ∀ n : ℤ, a n - a (n - 1) = 0 := by
  simp [LiftingSpace, Sequence.mem_space, Finset.sum_range_succ, sub_eq_add_neg]

 theorem mem_affineSpace (a : ℤ → ℝ) : a ∈ AffineSpace ↔
    ∀ n : ℤ, a n - 2 * a (n - 1) + a (n - 2) = 0 := by
  simp [AffineSpace, Sequence.mem_space, Finset.sum_range_succ, sub_eq_add_neg]

/-- Constant sequences lie in the actual recurrence space for `1-t`. -/
def constant (α : ℝ) : LiftingSpace :=
  ⟨fun _ => α, (mem_liftingSpace _).mpr (fun _ => sub_self α)⟩

/-- Affine sequences lie in the actual recurrence space for `(1-t)^2`. -/
def affine (α β : ℝ) : AffineSpace :=
  ⟨fun n => α + β * n, (mem_affineSpace _).mpr (by
    intro n
    push_cast
    ring)⟩

@[simp] theorem constant_apply (α : ℝ) (n : ℤ) : constant α n = α := rfl
@[simp] theorem affine_apply (α β : ℝ) (n : ℤ) : affine α β n = α + β * n := rfl

/-- Every sequence in the first-order recurrence is constant. -/
 theorem lifting_eq_constant (a : LiftingSpace) : a = constant (a 0) := by
  apply (Sequence.initialEquiv 1 liftingDenom (by decide) liftingDenom_zero
    (-1 : ℝˣ) (by simp)).injective
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp

/-- Every sequence in the second-order recurrence is affine. -/
 theorem affine_eq (a : AffineSpace) : a = affine (a 0) (a 1 - a 0) := by
  apply (Sequence.initialEquiv 2 affineDenom (by decide) affineDenom_zero
    (1 : ℝˣ) (by simp)).injective
  ext i
  fin_cases i <;> simp

/-- The first-order recurrence has exactly the constant bilateral solutions. -/
 theorem lifting_space_iff (a : ℤ → ℝ) :
    a ∈ LiftingSpace ↔ ∃ α : ℝ, ∀ n, a n = α := by
  constructor
  · intro ha
    refine ⟨a 0, fun n => ?_⟩
    exact congrArg (fun b : LiftingSpace => b n) (lifting_eq_constant ⟨a, ha⟩)
  · rintro ⟨α, hα⟩
    have heq : a = fun _ => α := funext hα
    rw [heq]
    exact (constant α).property

/-- The second-order recurrence has exactly the affine bilateral solutions. -/
 theorem affine_space_iff (a : ℤ → ℝ) :
    a ∈ AffineSpace ↔ ∃ α β : ℝ, ∀ n, a n = α + β * n := by
  constructor
  · intro ha
    refine ⟨a 0, a 1 - a 0, fun n => ?_⟩
    exact congrArg (fun b : AffineSpace => b n) (affine_eq ⟨a, ha⟩)
  · rintro ⟨α, β, hab⟩
    have heq : a = fun n : ℤ => α + β * (n : ℝ) := funext hab
    rw [heq]
    exact (affine α β).property

/-- Exact one-dimensional coordinates on the recurrence submodule. -/
def constantEquiv : ℝ ≃ₗ[ℝ] LiftingSpace where
  toFun := constant
  invFun := fun a => a 0
  left_inv α := rfl
  right_inv a := (lifting_eq_constant a).symm
  map_add' α β := by ext n; rfl
  map_smul' r α := by ext n; rfl

/-- Exact `(α,β)` coordinates on the recurrence submodule. -/
def affineEquiv : (ℝ × ℝ) ≃ₗ[ℝ] AffineSpace where
  toFun := fun p => affine p.1 p.2
  invFun := fun a => (a 0, a 1 - a 0)
  left_inv p := by ext <;> simp
  right_inv a := (affine_eq a).symm
  map_add' p q := by ext n; simp [affine]; ring
  map_smul' r p := by ext n; simp [affine]; ring

 theorem shift_constant (α : ℝ) :
    Sequence.shift 1 liftingDenom (constant α) = constant α := by
  ext n; rfl

 theorem shift_affine (α β : ℝ) :
    Sequence.shift 2 affineDenom (affine α β) = affine (α + β) β := by
  ext n
  change α + β * ((n + 1 : ℤ) : ℝ) = α + β + β * n
  push_cast
  ring

 theorem lifting_reciprocity (i : ℕ) (hi : i ≤ 1) :
    liftingDenom (1 - i) = (-1 : ℝ) * liftingDenom i := by
  interval_cases i <;> norm_num

 theorem affine_reciprocity (i : ℕ) (hi : i ≤ 2) :
    affineDenom (2 - i) = (1 : ℝ) * affineDenom i := by
  interval_cases i <;> norm_num

 theorem reversal_constant (α : ℝ) :
    Sequence.reversal 1 liftingDenom (-1) lifting_reciprocity (constant α) = constant (-α) := by
  ext n; rfl

 theorem reversal_affine (α β : ℝ) :
    Sequence.reversal 2 affineDenom 1 affine_reciprocity (affine α β) =
      affine (β - α) β := by
  ext n
  change -(α + β * ((-1 - n : ℤ) : ℝ)) = β - α + β * n
  push_cast
  ring

@[simp] theorem affine_responseNumerator : affineTriple.responseNumerator = X + 1 := by
  simp [Triple.responseNumerator, affineTriple, Triple.lift, Triple.elementary,
    Triple.kappa1]

/-- The canonical distinguished sequence of the lifting triple is constant one. -/
 theorem elementary_e : Triple.elementary.e = constant 1 := by
  rw [lifting_eq_constant Triple.elementary.e]
  congr 1
  exact Triple.elementary.model_c_e

/-- The canonical distinguished sequence of the affine triple is `1+2n`. -/
 theorem affineTriple_e : affineTriple.e = affine 1 2 := by
  have h0 : affineTriple.e 0 = 1 := affineTriple.model_c_e
  have hn := congrArg
    (fun p : Polynomial.degreeLT ℝ affineTriple.d => (p : ℝ[X]).coeff 1)
    affineTriple.numerator_e
  change ((Sequence.numerator 2 affineDenom affineTriple.e : Polynomial.degreeLT ℝ 2) :
    ℝ[X]).coeff 1 = affineTriple.responseNumerator.coeff 1 at hn
  rw [Sequence.numerator_coeff _ _ _ 1 (by decide)] at hn
  rw [affine_responseNumerator] at hn
  norm_num [Sequence.convolution, Finset.sum_range_succ, h0, coeff_one] at hn
  have h1 : affineTriple.e 1 = 3 := by linarith
  rw [affine_eq affineTriple.e, h0, h1]
  norm_num

/-- The canonical one-dimensional sequence rank-one system. -/
abbrev liftingSystem : RankOneSystem LiftingSpace := Triple.elementary.system

/-- The canonical affine sequence rank-one system. -/
abbrev affineSystem : RankOneSystem AffineSpace := affineTriple.system

@[simp] theorem lifting_e : liftingSystem.e = constant 1 := elementary_e
@[simp] theorem affine_e : affineSystem.e = affine 1 2 := affineTriple_e

 theorem lifting_finrank : Module.finrank ℝ LiftingSpace = 1 :=
  Triple.elementary.model_finrank

 theorem affine_finrank : Module.finrank ℝ AffineSpace = 2 :=
  affineTriple.model_finrank

/-- The distinguished sequence of the lifting factor is literally `e_n=1`. -/
@[simp] theorem lifting_e_apply (n : ℤ) : liftingSystem.e n = 1 := by
  rw [lifting_e]; rfl

/-- The distinguished sequence of the affine example is literally `e_n=2n+1`. -/
@[simp] theorem affine_e_apply (n : ℤ) : affineSystem.e n = 2 * n + 1 := by
  rw [affine_e]
  change 1 + 2 * (n : ℝ) = _
  ring

 theorem lifting_X : liftingSystem.X = LinearEquiv.refl ℝ LiftingSpace := by
  ext a n
  rw [lifting_eq_constant a]
  rfl

 theorem lifting_E (a : LiftingSpace) : liftingSystem.E a = -a := by
  rw [lifting_eq_constant a]
  ext n
  rfl

 theorem lifting_c_eq_h : liftingSystem.c = liftingSystem.h := by
  ext a
  rw [lifting_eq_constant a]
  rfl

 theorem lifting_U (a : LiftingSpace) : liftingSystem.U a = -a := by
  rw [lifting_eq_constant a, RankOneSystem.U_apply, lifting_e]
  ext n
  change a 0 + (-(a 0 + a 0)) * 1 = -(a 0)
  ring

/-- The shift in the exact affine coordinates from the manuscript. -/
 theorem affine_X (α β : ℝ) :
    affineSystem.X (affine α β) = affine (α + β) β := shift_affine α β

/-- Signed reversal in the exact affine coordinates from the manuscript. -/
 theorem affine_E (α β : ℝ) :
    affineSystem.E (affine α β) = affine (β - α) β := by
  ext n
  change -(α + β * ((-1 - n : ℤ) : ℝ)) = β - α + β * n
  push_cast
  ring

/-- The rank-one correction in the exact affine coordinates from the manuscript. -/
 theorem affine_U (α β : ℝ) :
    affineSystem.U (affine α β) = affine (β - α) (3 * β - 4 * α) := by
  rw [RankOneSystem.U_apply, affine_e]
  ext n
  simp [RankOneSystem.φ_apply, RankOneSystem.h_apply, affineSystem,
    Triple.system, Triple.modelX, Sequence.c, Sequence.shift, Sequence.translate, affine]
  ring

/-- The signed group in `ex:L`, on the actual space of constant sequences. -/
def liftingSignedGroup : Subgroup (LiftingSpace ≃ₗ[ℝ] LiftingSpace) :=
  Subgroup.closure {liftingSystem.X, liftingSystem.U.trans (LinearEquiv.neg ℝ)}

 theorem liftingSignedGroup_eq_bot : liftingSignedGroup = ⊥ := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases hg with rfl | rfl
    · exact lifting_X
    · change liftingSystem.U.trans (LinearEquiv.neg ℝ) = 1
      apply LinearEquiv.ext
      intro a
      change -liftingSystem.U a = a
      rw [lifting_U, neg_neg]
  · exact bot_le

/-- Every signed orbit point equals the distinguished vector. -/
 theorem lifting_orbit_eq (g : LiftingSpace ≃ₗ[ℝ] LiftingSpace)
    (hg : g ∈ liftingSignedGroup) : g liftingSystem.e = liftingSystem.e := by
  rw [liftingSignedGroup_eq_bot] at hg
  rw [Subgroup.mem_bot.mp hg]
  rfl

/-- Positivity is verified on the entire signed group orbit. -/
 theorem lifting_positive (g : LiftingSpace ≃ₗ[ℝ] LiftingSpace)
    (hg : g ∈ liftingSignedGroup) : 0 ≤ liftingSystem.c (g liftingSystem.e) := by
  rw [lifting_orbit_eq g hg, lifting_e]
  change (0 : ℝ) ≤ 1
  norm_num

 theorem lifting_function : Triple.elementary.W = Triple.L := Triple.elementary_W

end HGM.Examples
