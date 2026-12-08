import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-!
# Iteration and period of a coupled shift

The finite-period argument in the proof of `thm:products` (b), immediately
following `eq:pair-iterate`.  The block argument works for every linear
forcing term, not only the rank-one forcing in the manuscript.
-/

noncomputable section

namespace HGM.CompositionPeriod

open Finset

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- A triangular shift with a linear forcing term. -/
def block (A : Module.End ℝ V) (B : Module.End ℝ W) (F : V →ₗ[ℝ] W) :
    Module.End ℝ (V × W) where
  toFun p := (A p.1, B p.2 + F p.1)
  map_add' p q := by ext <;> simp [map_add]; abel
  map_smul' a p := by ext <;> simp [smul_add]

@[simp] theorem block_apply (A : Module.End ℝ V) (B : Module.End ℝ W)
    (F : V →ₗ[ℝ] W) (z : V) (w : W) :
    block A B F (z, w) = (A z, B w + F z) := rfl

@[simp] theorem block_pow_fst (A : Module.End ℝ V) (B : Module.End ℝ W)
    (F : V →ₗ[ℝ] W) (m : ℕ) (z : V) (w : W) :
    ((block A B F ^ m) (z, w)).1 = (A ^ m) z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simpa only [pow_succ', Module.End.mul_apply, block, LinearMap.coe_mk,
      AddHom.coe_mk] using congrArg A ih

@[simp] theorem block_pow_zero_left (A : Module.End ℝ V) (B : Module.End ℝ W)
    (F : V →ₗ[ℝ] W) (m : ℕ) (w : W) :
    (block A B F ^ m) (0, w) = (0, (B ^ m) w) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [pow_succ', Module.End.mul_apply, ih]

theorem block_pow_apply (A : Module.End ℝ V) (B : Module.End ℝ W)
    (F : V →ₗ[ℝ] W) (m : ℕ) (z : V) (w : W) :
    (block A B F ^ m) (z, w) =
      ((A ^ m) z, ((block A B F ^ m) (z, 0)).2 + (B ^ m) w) := by
  have hp : (z, w) = (z, 0) + (0, w) := by simp
  rw [hp, map_add, block_pow_zero_left]
  ext <;> simp

/-- The usual variation-of-constants formula for the triangular shift. -/
theorem block_pow_sum (A : Module.End ℝ V) (B : Module.End ℝ W)
    (F : V →ₗ[ℝ] W) (m : ℕ) (z : V) (w : W) :
    (block A B F ^ m) (z, w) =
      ((A ^ m) z, (B ^ m) w +
        ∑ i ∈ range m, (B ^ (m - 1 - i)) (F ((A ^ i) z))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsum :
        B (∑ i ∈ range m, (B ^ (m - 1 - i)) (F ((A ^ i) z))) =
          ∑ i ∈ range m, (B ^ (m - i)) (F ((A ^ i) z)) := by
      rw [map_sum]
      apply sum_congr rfl
      intro i hi
      rw [show m - i = (m - 1 - i) + 1 by
        have := mem_range.mp hi
        omega, pow_succ', Module.End.mul_apply]
    rw [pow_succ', Module.End.mul_apply, ih]
    ext
    · simp [pow_succ', Module.End.mul_apply, block]
    · simp only [block_apply, map_add, hsum, sum_range_succ,
        Nat.add_sub_cancel, Nat.sub_self, pow_zero, Module.End.one_apply]
      rw [pow_succ', Module.End.mul_apply]
      simp [add_assoc]

/-- The `y_m` in `eq:pair-iterate`, with its index shifted by one so that
the empty sum corresponds to the first iterate. -/
def pairY (A : Module.End ℝ V) (B : Module.End ℝ W)
    (c : Module.Dual ℝ V) (e : W) (z : V) (w : W) (m : ℕ) : W :=
  (B ^ (m + 1)) (w + c z • e) +
    ∑ i ∈ range m, (c ((A ^ (i + 1)) z) + c ((A ^ i) z)) • (B ^ (m - i)) e

theorem pairY_succ (A : Module.End ℝ V) (B : Module.End ℝ W)
    (c : Module.Dual ℝ V) (e : W) (z : V) (w : W) (m : ℕ) :
    pairY A B c e z w (m + 1) =
      B (pairY A B c e z w m) +
        (c ((A ^ (m + 1)) z) + c ((A ^ m) z)) • B e := by
  have hsum :
      B (∑ i ∈ range m,
        (c ((A ^ (i + 1)) z) + c ((A ^ i) z)) • (B ^ (m - i)) e) =
      ∑ i ∈ range m,
        (c ((A ^ (i + 1)) z) + c ((A ^ i) z)) • (B ^ (m + 1 - i)) e := by
    rw [map_sum]
    apply sum_congr rfl
    intro i hi
    rw [map_smul]
    congr 1
    rw [show m + 1 - i = (m - i) + 1 by
      have := mem_range.mp hi
      omega, pow_succ', Module.End.mul_apply]
  simp only [pairY, map_add, hsum, sum_range_succ]
  rw [pow_succ', Module.End.mul_apply]
  simp [add_assoc]

/-- `eq:pair-iterate` for every positive iterate, with `m+1` in place of
the manuscript's `m` and the summation index shifted from `1,...,m-1`
to `0,...,m-2`. -/
theorem pair_iterate (A : Module.End ℝ V) (B : Module.End ℝ W)
    (c : Module.Dual ℝ V) (e : W) (m : ℕ) (z : V) (w : W) :
    (block A B (c.smulRight (e + B e)) ^ (m + 1)) (z, w) =
      ((A ^ (m + 1)) z, pairY A B c e z w m + c ((A ^ m) z) • e) := by
  induction m with
  | zero =>
    simp [pairY, map_add, map_smul, smul_add]
    abel
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    ext
    · simp [block, pow_succ', Module.End.mul_apply]
    · simp only [block_apply, LinearMap.smulRight_apply,
        map_add, map_smul, pairY_succ, smul_add, add_smul]
      abel

/-- After one common factor period the forcing depends only on the first
coordinate, while the second coordinate changes sign. -/
theorem block_pow_period_apply (A : Module.End ℝ V) (B : Module.End ℝ W)
    (F : V →ₗ[ℝ] W) (n : ℕ) (hA : A ^ n = 1) (hB : B ^ n = -1)
    (z : V) (w : W) :
    (block A B F ^ n) (z, w) =
      (z, ((block A B F ^ n) (z, 0)).2 - w) := by
  rw [block_pow_apply, hA, hB]
  simp [sub_eq_add_neg]

/-- The forcing cancels in two common factor periods.  This is the period
claim in `thm:products` (b); no finite-dimensionality is needed. -/
theorem block_pow_two_mul (A : Module.End ℝ V) (B : Module.End ℝ W)
    (F : V →ₗ[ℝ] W) (n : ℕ) (hA : A ^ n = 1) (hB : B ^ n = -1) :
    block A B F ^ (2 * n) = 1 := by
  apply LinearMap.ext
  rintro ⟨z, w⟩
  rw [show 2 * n = n + n by omega, pow_add, Module.End.mul_apply,
    block_pow_period_apply A B F n hA hB,
    block_pow_period_apply A B F n hA hB]
  simp

end HGM.CompositionPeriod
