import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
# Tits chamber-disjointness for Coxeter reflections with angles π/2, π/3, π/4, or 0

This module proves Tits's geometric representation, parabolic root-support property, and
chamber-disjointness theorem for any symmetric bilinear Gram matrix `a : B → B → ℝ` on an
arbitrary (possibly infinite) index type `B` satisfying:
- `a i i = -2` (spacelike `(-2)`-roots in Lorentzian signature `(1, n-1)`),
- `a i j = 0 ∨ a i j = 1 ∨ a i j = Real.sqrt 2 ∨ 2 ≤ a i j` for `i ≠ j` (corresponding to
  dihedral angles `π/2`, `π/3`, `π/4`, or disjoint/tangent mirrors).

Main consequences:
- `chamber_disjoint_of_roots` / `chamber_disjoint_of_roots_ext`: Tits chamber disjointness.
- `GramData.geomRep_posRoot_or_negRoot`: every formal root `w e_i` is either positive or negative.
- `GramData.parabolic_support_of_pos_neg`: if `w` lies in a standard parabolic subgroup `W_I` and
  sends a positive vector `x` to a negative vector `w x`, then `x` is supported in `I`.
-/

noncomputable section

namespace HGM.Core.CoxeterTits

open Finsupp CoxeterSystem

section FormalTits

variable {B : Type*} [DecidableEq B]

/-- Generalized Gram data for a right/π/3/π/4/ultra-parallel Coxeter system. -/
structure GramData (B : Type*) where
  a : B → B → ℝ
  symm : ∀ i j, a i j = a j i
  diag : ∀ i, a i i = -2
  off_diag : ∀ i j, i ≠ j → a i j = 0 ∨ a i j = 1 ∨ a i j = Real.sqrt 2 ∨ 2 ≤ a i j

namespace GramData

variable (G : GramData B)

private theorem sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The associated Coxeter matrix with entries in `{1, 2, 3, 4, 0}` (`0` denotes `∞`). -/
def coxeterMatrix : CoxeterMatrix B where
  M := Matrix.of fun i j =>
    if i = j then 1
    else if G.a i j = 0 then 2
    else if G.a i j = 1 then 3
    else if G.a i j = Real.sqrt 2 then 4
    else 0
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h', G.symm j i]
  diagonal i := by simp
  off_diagonal i j hij := by
    simp only [Matrix.of_apply, hij, ↓reduceIte]
    split_ifs <;> decide

@[simp] theorem coxeterMatrix_diag (i : B) : G.coxeterMatrix i i = 1 :=
  G.coxeterMatrix.diagonal i

theorem coxeterMatrix_off_zero {i j : B} (hij : i ≠ j) (h0 : G.a i j = 0) :
    G.coxeterMatrix i j = 2 := by
  simp [coxeterMatrix, hij, h0]

theorem coxeterMatrix_off_one {i j : B} (hij : i ≠ j) (h1 : G.a i j = 1) :
    G.coxeterMatrix i j = 3 := by
  have h10 : (1 : ℝ) ≠ 0 := one_ne_zero
  simp [coxeterMatrix, hij, h1, h10]

theorem coxeterMatrix_off_sqrt_two {i j : B} (hij : i ≠ j) (hs : G.a i j = Real.sqrt 2) :
    G.coxeterMatrix i j = 4 := by
  simp [coxeterMatrix, hij, hs]

theorem coxeterMatrix_off_ge_two {i j : B} (hij : i ≠ j) (h2 : 2 ≤ G.a i j) :
    G.coxeterMatrix i j = 0 := by
  have h0 : G.a i j ≠ 0 := by linarith
  have h1 : G.a i j ≠ 1 := by linarith
  have hs : G.a i j ≠ Real.sqrt 2 := by linarith [sqrt_two_lt_two]
  simp [coxeterMatrix, hij, h0, h1, hs]

/-- Pairing of a formal vector `x : B →₀ ℝ` with the `i`-th simple root. -/
def pairSingle (i : B) : (B →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun k => G.a k i)

omit [DecidableEq B] in
@[simp] theorem pairSingle_single (k i : B) (r : ℝ) :
    G.pairSingle i (Finsupp.single k r) = r * G.a k i := by
  simp [pairSingle, Finsupp.linearCombination_single, smul_eq_mul]

/-- The formal simple reflection `σ_i(x) = x + Q(x, e_i) • e_i`. -/
def reflLin (i : B) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  LinearMap.id + (G.pairSingle i).smulRight (Finsupp.single i 1)

omit [DecidableEq B] in
@[simp] theorem reflLin_apply (i : B) (x : B →₀ ℝ) :
    G.reflLin i x = x + G.pairSingle i x • Finsupp.single i 1 := rfl

omit [DecidableEq B] in
@[simp] theorem reflLin_single (i k : B) :
    G.reflLin i (Finsupp.single k 1) =
      Finsupp.single k 1 + G.a k i • Finsupp.single i 1 := by
  simp [reflLin_apply, pairSingle_single]

omit [DecidableEq B] in
theorem reflLin_involutive (i : B) (x : B →₀ ℝ) :
    G.reflLin i (G.reflLin i x) = x := by
  simp only [reflLin_apply, map_add, map_smul, pairSingle_single, one_mul, G.diag i]
  module

/-- Formal simple reflection as a linear equivalence. -/
def reflEquiv (i : B) : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
  LinearEquiv.ofInvolutive (G.reflLin i) (G.reflLin_involutive i)

omit [DecidableEq B] in
@[simp] theorem reflEquiv_apply (i : B) (x : B →₀ ℝ) :
    G.reflEquiv i x = G.reflLin i x := rfl

omit [DecidableEq B] in
theorem reflEquiv_mul_self (i : B) : G.reflEquiv i * G.reflEquiv i = 1 := by
  apply LinearEquiv.ext
  intro x
  exact G.reflLin_involutive i x

omit [DecidableEq B] in
theorem reflEquiv_comm_of_zero {i j : B} (h0 : G.a i j = 0) :
    (G.reflEquiv i * G.reflEquiv j) ^ 2 = 1 := by
  have h0' : G.a j i = 0 := by rw [G.symm]; exact h0
  have hcomm : G.reflEquiv i * G.reflEquiv j = G.reflEquiv j * G.reflEquiv i := by
    apply LinearEquiv.toLinearMap_injective
    apply Finsupp.lhom_ext'
    intro k
    apply LinearMap.ext_ring
    change G.reflLin i (G.reflLin j (Finsupp.single k 1)) =
      G.reflLin j (G.reflLin i (Finsupp.single k 1))
    simp only [reflLin_single, map_add, map_smul, h0, h0', zero_smul, add_zero]
    abel
  calc
    (G.reflEquiv i * G.reflEquiv j) ^ 2
        = G.reflEquiv i * G.reflEquiv j * (G.reflEquiv i * G.reflEquiv j) := pow_two _
    _ = G.reflEquiv i * (G.reflEquiv j * G.reflEquiv i) * G.reflEquiv j := by simp [mul_assoc]
    _ = G.reflEquiv i * (G.reflEquiv i * G.reflEquiv j) * G.reflEquiv j := by rw [hcomm]
    _ = (G.reflEquiv i * G.reflEquiv i) * (G.reflEquiv j * G.reflEquiv j) := by simp [mul_assoc]
    _ = 1 := by rw [reflEquiv_mul_self, reflEquiv_mul_self, one_mul]

omit [DecidableEq B] in
theorem reflEquiv_braid_of_one {i j : B} (h1 : G.a i j = 1) :
    (G.reflEquiv i * G.reflEquiv j) ^ 3 = 1 := by
  have h1' : G.a j i = 1 := by rw [G.symm]; exact h1
  have hdiag_i : G.a i i = -2 := G.diag i
  have hdiag_j : G.a j j = -2 := G.diag j
  have hstep : ∀ k : B,
      (G.reflEquiv i * G.reflEquiv j) ((G.reflEquiv i * G.reflEquiv j)
        ((G.reflEquiv i * G.reflEquiv j) (Finsupp.single k 1))) = Finsupp.single k 1 := by
    intro k
    change G.reflLin i (G.reflLin j (G.reflLin i (G.reflLin j (G.reflLin i
      (G.reflLin j (Finsupp.single k 1)))))) = Finsupp.single k 1
    simp only [reflLin_single, map_add, map_smul, h1, h1', hdiag_i, hdiag_j, smul_add,
      smul_smul]
    module
  have hpow : (G.reflEquiv i * G.reflEquiv j) ^ 3 =
      (G.reflEquiv i * G.reflEquiv j) * ((G.reflEquiv i * G.reflEquiv j) *
        (G.reflEquiv i * G.reflEquiv j)) := by
    rw [pow_succ, pow_two, mul_assoc]
  rw [hpow]
  apply LinearEquiv.toLinearMap_injective
  apply Finsupp.lhom_ext'
  intro k
  apply LinearMap.ext_ring
  exact hstep k

omit [DecidableEq B] in
theorem reflEquiv_braid_of_sqrt_two {i j : B} (hs : G.a i j = Real.sqrt 2) :
    (G.reflEquiv i * G.reflEquiv j) ^ 4 = 1 := by
  have hs' : G.a j i = Real.sqrt 2 := by rw [G.symm]; exact hs
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hdi : G.a i i = -2 := G.diag i
  have hdj : G.a j j = -2 := G.diag j
  let R := G.reflEquiv i * G.reflEquiv j
  have hR_i : R (Finsupp.single i 1) = Finsupp.single i 1 + Real.sqrt 2 • Finsupp.single j 1 := by
    change G.reflLin i (G.reflLin j (Finsupp.single i 1)) = _
    simp only [reflLin_single, map_add, map_smul, hs, hs', hdi, smul_add, smul_smul, hsq2]
    module
  have hR_j : R (Finsupp.single j 1) = -(Real.sqrt 2 • Finsupp.single i 1 + Finsupp.single j 1) := by
    change G.reflLin i (G.reflLin j (Finsupp.single j 1)) = _
    simp only [reflLin_single, map_add, map_smul, hs', hdj, smul_add, smul_smul]
    module
  have hR2_i : R (R (Finsupp.single i 1)) = -(Finsupp.single i 1) := by
    rw [hR_i, map_add, map_smul, hR_i, hR_j, smul_neg, smul_add, smul_smul, hsq2]
    module
  have hR2_j : R (R (Finsupp.single j 1)) = -(Finsupp.single j 1) := by
    rw [hR_j, map_neg, map_add, map_smul, hR_i, hR_j, smul_add, smul_smul, hsq2]
    module
  have hstep : ∀ k : B, (R ^ 2) ((R ^ 2) (Finsupp.single k 1)) = Finsupp.single k 1 := by
    intro k
    have hRk : R (Finsupp.single k 1) =
        Finsupp.single k 1 + (G.a k i + G.a k j * Real.sqrt 2) • Finsupp.single i 1 +
          G.a k j • Finsupp.single j 1 := by
      change G.reflLin i (G.reflLin j (Finsupp.single k 1)) = _
      simp only [reflLin_single, map_add, map_smul, hs', smul_add, smul_smul]
      module
    have hR2k : (R ^ 2) (Finsupp.single k 1) =
        Finsupp.single k 1 +
          ((G.a k i + G.a k j * Real.sqrt 2) • (Finsupp.single i 1 + R (Finsupp.single i 1)) +
            G.a k j • (Finsupp.single j 1 + R (Finsupp.single j 1))) := by
      rw [pow_two, LinearEquiv.mul_apply, hRk, map_add, map_add, map_smul, map_smul, hRk]
      module
    have hR2_apply : ∀ u : B →₀ ℝ, (R ^ 2) u = R (R u) := fun u => by
      rw [pow_two, LinearEquiv.mul_apply]
    have hR2_i' : (R ^ 2) (Finsupp.single i 1) = -(Finsupp.single i 1) := by
      rw [hR2_apply, hR2_i]
    have hR2_j' : (R ^ 2) (Finsupp.single j 1) = -(Finsupp.single j 1) := by
      rw [hR2_apply, hR2_j]
    have hR2_Ri : (R ^ 2) (R (Finsupp.single i 1)) = -(R (Finsupp.single i 1)) := by
      rw [hR_i, map_add, map_smul, hR2_i', hR2_j']; module
    have hR2_Rj : (R ^ 2) (R (Finsupp.single j 1)) = -(R (Finsupp.single j 1)) := by
      rw [hR_j, map_neg, map_add, map_smul, hR2_i', hR2_j']; module
    rw [hR2k, map_add, map_add, map_smul, map_smul, map_add, map_add,
      hR2k, hR2_i', hR2_Ri, hR2_j', hR2_Rj]
    module
  have hpow : (G.reflEquiv i * G.reflEquiv j) ^ 4 = (R ^ 2) * (R ^ 2) := by
    change R ^ 4 = R ^ 2 * R ^ 2; rw [← pow_add]
  rw [hpow]
  apply LinearEquiv.toLinearMap_injective
  apply Finsupp.lhom_ext'
  intro k
  apply LinearMap.ext_ring
  exact hstep k

theorem reflEquiv_isLiftable : G.coxeterMatrix.IsLiftable G.reflEquiv := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [G.coxeterMatrix_diag, pow_one, G.reflEquiv_mul_self]
  · rcases G.off_diag i j hij with h0 | h1 | hs | h2
    · rw [G.coxeterMatrix_off_zero hij h0]
      exact G.reflEquiv_comm_of_zero h0
    · rw [G.coxeterMatrix_off_one hij h1]
      exact G.reflEquiv_braid_of_one h1
    · rw [G.coxeterMatrix_off_sqrt_two hij hs]
      exact G.reflEquiv_braid_of_sqrt_two hs
    · rw [G.coxeterMatrix_off_ge_two hij h2, pow_zero]

/-- The formal geometric representation `M.Group →* (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)`. -/
def geomRep : G.coxeterMatrix.Group →* ((B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ)) :=
  G.coxeterMatrix.toCoxeterSystem.lift ⟨G.reflEquiv, G.reflEquiv_isLiftable⟩

@[simp] theorem geomRep_simple (i : B) :
    G.geomRep (G.coxeterMatrix.simple i) = G.reflEquiv i :=
  G.coxeterMatrix.toCoxeterSystem.lift_apply_simple _ i

/-- Positive cone of nonzero nonnegative formal combinations of simple roots. -/
def PosRoot (x : B →₀ ℝ) : Prop := x ≠ 0 ∧ ∀ k, 0 ≤ x k

/-- Negative cone of nonzero nonpositive formal combinations of simple roots. -/
def NegRoot (x : B →₀ ℝ) : Prop := x ≠ 0 ∧ ∀ k, x k ≤ 0

theorem posRoot_single (i : B) : PosRoot (Finsupp.single i (1 : ℝ)) := by
  refine ⟨Finsupp.single_ne_zero.mpr one_ne_zero, fun k => ?_⟩
  by_cases h : i = k
  · subst h; simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm h)]

omit [DecidableEq B] in
theorem posRoot_add_nonneg {x y : B →₀ ℝ} (hx : PosRoot x) (hy : PosRoot y)
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < c + d) :
    PosRoot (c • x + d • y) := by
  refine ⟨?_, fun k => add_nonneg (mul_nonneg hc (hx.2 k)) (mul_nonneg hd (hy.2 k))⟩
  intro hzero
  by_cases hc0 : 0 < c
  · obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hx.1 (Finsupp.ext hall)
    have hkx : 0 < x k := lt_of_le_of_ne (hx.2 k) (Ne.symm hk)
    have hval := congrArg (fun f : B →₀ ℝ => f k) hzero
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hval
    have h1 : 0 < c * x k := mul_pos hc0 hkx
    have h2 : 0 ≤ d * y k := mul_nonneg hd (hy.2 k)
    linarith
  · have hd0 : 0 < d := by linarith
    obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hy.1 (Finsupp.ext hall)
    have hky : 0 < y k := lt_of_le_of_ne (hy.2 k) (Ne.symm hk)
    have hval := congrArg (fun f : B →₀ ℝ => f k) hzero
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hval
    have h1 : 0 ≤ c * x k := mul_nonneg hc (hx.2 k)
    have h2 : 0 < d * y k := mul_pos hd0 hky
    linarith

omit [DecidableEq B] in
theorem negRoot_of_neg_posRoot {x : B →₀ ℝ} (hx : PosRoot x) : NegRoot (-x) :=
  ⟨neg_ne_zero.mpr hx.1, fun k => by simpa using neg_nonpos.mpr (hx.2 k)⟩

/-- For `a i j ≥ 2`, every alternating product ending in `s_j` sends `e_i` to a
nonnegative nontrivial linear combination of `e_i` and `e_j`. -/
private theorem alternatingWord_ge_two_pos {i j : B} (h2 : 2 ≤ G.a i j) (k : ℕ) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
      (Even k → β ≤ α) ∧ (Odd k → α ≤ β) ∧
      G.geomRep (G.coxeterMatrix.toCoxeterSystem.wordProd (alternatingWord i j k))
        (Finsupp.single i 1) = α • Finsupp.single i 1 + β • Finsupp.single j 1 := by
  have hsym : G.a j i = G.a i j := G.symm j i
  have hdi : G.a i i = -2 := G.diag i
  have hdj : G.a j j = -2 := G.diag j
  let cs := G.coxeterMatrix.toCoxeterSystem
  induction k with
  | zero =>
    refine ⟨1, 0, by norm_num, by norm_num, by norm_num, fun _ => by norm_num,
      fun h => by simp at h, ?_⟩
    simp [alternatingWord]
  | succ k ih =>
    obtain ⟨α, β, hα, hβ, hsum, hev, hodd, hval⟩ := ih
    -- alternatingWord i j (k + 1) prepends `i` (if k odd) or `j` (if k even) on the LEFT!
    -- Check Mathlib's `alternatingWord` parity convention.
    -- `alternatingWord i j (k + 1)` ends in `j` and has `alternatingWord i j (k + 1) =
    -- (if Even k then j else i) :: alternatingWord i j k`!
    by_cases hk : Even k
    · -- k is even, so k+1 is odd; the new leftmost letter is j!
      have hleft : alternatingWord i j (k + 1) = j :: alternatingWord i j k := by
        simp [alternatingWord_succ', hk]
      have hβα : β ≤ α := hev hk
      have hαpos : 0 < α := by linarith
      refine ⟨α, G.a i j * α - β, hα, by nlinarith, by nlinarith,
        fun h => by exfalso; exact (Nat.not_even_iff_odd.mpr hk.add_one) h,
        fun _ => by nlinarith, ?_⟩
      rw [hleft, cs.wordProd_cons, map_mul, LinearEquiv.mul_apply, hval,
        CoxeterMatrix.toCoxeterSystem_simple, G.geomRep_simple, reflEquiv_apply,
        map_add, map_smul, map_smul, reflLin_single, reflLin_single, hdj]
      module
    · -- k is odd, so k+1 is even; the new leftmost letter is i!
      have hkodd : Odd k := Nat.not_even_iff_odd.mp hk
      have hleft : alternatingWord i j (k + 1) = i :: alternatingWord i j k := by
        simp [alternatingWord_succ', hk]
      have hαβ : α ≤ β := hodd hkodd
      have hβpos : 0 < β := by linarith
      refine ⟨G.a i j * β - α, β, by nlinarith, hβ, by nlinarith,
        fun _ => by nlinarith,
        fun h => by exfalso; exact (Nat.not_odd_iff_even.mpr (hkodd.add_one)) h, ?_⟩
      rw [hleft, cs.wordProd_cons, map_mul, LinearEquiv.mul_apply, hval,
        CoxeterMatrix.toCoxeterSystem_simple, G.geomRep_simple, reflEquiv_apply,
        map_add, map_smul, map_smul, reflLin_single, reflLin_single, hdi, hsym]
      module

/-- Stripping alternating right descents `s_j, s_i, s_j, …` from `w` stops at a strictly
shorter element `u` with neither `i` nor `j` as a right descent. -/
private theorem strip_pair_descents :
    ∀ n : ℕ, ∀ {i j : B}, ∀ w : G.coxeterMatrix.Group,
      G.coxeterMatrix.toCoxeterSystem.length w = n →
      ¬ G.coxeterMatrix.toCoxeterSystem.IsRightDescent w i →
      G.coxeterMatrix.toCoxeterSystem.IsRightDescent w j →
      ∃ (k : ℕ) (u : G.coxeterMatrix.Group),
        1 ≤ k ∧
        G.coxeterMatrix.toCoxeterSystem.length u + k = n ∧
        ¬ G.coxeterMatrix.toCoxeterSystem.IsRightDescent u i ∧
        ¬ G.coxeterMatrix.toCoxeterSystem.IsRightDescent u j ∧
        w = u * G.coxeterMatrix.toCoxeterSystem.wordProd (alternatingWord i j k) := by
  let cs := G.coxeterMatrix.toCoxeterSystem
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j w hlen hni hdj
    have hdj_len : cs.length (w * cs.simple j) + 1 = n := by
      have h := cs.length_mul_simple w j
      have hlt : cs.length (w * cs.simple j) < cs.length w := hdj
      have hlen' : cs.length w = n := hlen
      omega
    let w1 := w * cs.simple j
    have hw1_len : cs.length w1 = n - 1 := by
      change cs.length (w * cs.simple j) = n - 1
      omega
    have hw1_nj : ¬ cs.IsRightDescent w1 j := by
      intro hd
      have hlt : cs.length (w1 * cs.simple j) < cs.length w1 := hd
      simp only [w1, mul_assoc, cs.simple_mul_simple_self, mul_one] at hlt
      have hlen' : cs.length w = n := hlen
      omega
    by_cases hw1_di : cs.IsRightDescent w1 i
    · have hlt_n : n - 1 < n := by omega
      obtain ⟨k', u, hk'1, hulen, hui, huj, hw1_eq⟩ :=
        ih (n - 1) hlt_n w1 hw1_len hw1_nj hw1_di
      refine ⟨k' + 1, u, by omega, by omega, huj, hui, ?_⟩
      have hw : w = w1 * cs.simple j := by simp [w1, mul_assoc]
      rw [hw, hw1_eq, mul_assoc, ← cs.wordProd_concat]
      rfl
    · refine ⟨1, w1, le_rfl, by omega, hw1_di, hw1_nj, ?_⟩
      have hw : w = w1 * cs.simple j := by simp [w1, mul_assoc]
      simpa [alternatingWord, cs.wordProd_singleton] using hw

/-- **Tits's sign theorem** (Humphreys §5.4): for every `w ∈ W` and `i ∈ B`,
`¬ IsRightDescent w i → PosRoot (geomRep w e_i)` and
`IsRightDescent w i → NegRoot (geomRep w e_i)`. -/
theorem geomRep_posRoot_of_not_isRightDescent :
    ∀ n : ℕ, ∀ w : G.coxeterMatrix.Group,
      G.coxeterMatrix.toCoxeterSystem.length w = n →
      ∀ i : B, ¬ G.coxeterMatrix.toCoxeterSystem.IsRightDescent w i →
        PosRoot (G.geomRep w (Finsupp.single i 1)) := by
  let cs := G.coxeterMatrix.toCoxeterSystem
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen i hni
    by_cases hn0 : n = 0
    · subst hn0
      have hw1 : w = 1 := cs.length_eq_zero_iff.mp hlen
      subst hw1
      simpa using posRoot_single i
    · -- Pick a right descent `j` of `w` from the last letter of a reduced word
      obtain ⟨ω, hωlen, rfl⟩ := cs.exists_reduced_word w
      have hωne : ω ≠ [] := by
        intro hnil; subst hnil; simp [cs.wordProd_nil] at hlen; omega
      rcases List.eq_nil_or_concat ω with rfl | ⟨ω', j, rfl⟩
      · exact absurd rfl hωne
      have hdj : cs.IsRightDescent (cs.wordProd (ω'.concat j)) j := by
        change cs.length (cs.wordProd (ω'.concat j) * cs.simple j) < cs.length (cs.wordProd (ω'.concat j))
        rw [cs.wordProd_concat, mul_assoc, cs.simple_mul_simple_self, mul_one]
        have hle := cs.length_wordProd_le ω'
        have hωlen' : ω'.length + 1 = cs.length (cs.wordProd ω' * cs.simple j) := by
          rw [← List.length_concat, ← cs.wordProd_concat]; exact hωlen
        omega
      have hij : i ≠ j := by intro heq; subst heq; exact hni hdj
      obtain ⟨k, u, hk1, hulen, huni, hunj, hw_eq⟩ :=
        G.strip_pair_descents n (cs.wordProd (ω'.concat j)) hlen hni hdj
      have hulen' : cs.length u + k = n := hulen
      have hlen' : cs.length (cs.wordProd (ω'.concat j)) = n := hlen
      have hu_lt : cs.length u < n := by omega
      have hPi : PosRoot (G.geomRep u (Finsupp.single i 1)) :=
        ih (cs.length u) hu_lt u rfl i huni
      have hPj : PosRoot (G.geomRep u (Finsupp.single j 1)) :=
        ih (cs.length u) hu_lt u rfl j hunj
      -- Notice `alternatingWord j i (k + 1) = alternatingWord i j k ++ [i]` is reduced!
      have hred : cs.IsReduced (alternatingWord j i (k + 1)) := by
        have hprod : cs.wordProd (alternatingWord j i (k + 1)) =
            cs.wordProd (alternatingWord i j k) * cs.simple i := by
          rw [alternatingWord_succ, cs.wordProd_concat]
        have hlen_wsi : cs.length (cs.wordProd (ω'.concat j) * cs.simple i) = n + 1 := by
          rcases cs.length_mul_simple (cs.wordProd (ω'.concat j)) i with hinc | hdec
          · omega
          · exfalso
            have hlt : cs.length (cs.wordProd (ω'.concat j) * cs.simple i) <
                cs.length (cs.wordProd (ω'.concat j)) := by omega
            exact hni hlt
        have hle1 : cs.length (cs.wordProd (alternatingWord j i (k + 1))) ≤ k + 1 := by
          simpa [length_alternatingWord] using cs.length_wordProd_le (alternatingWord j i (k + 1))
        have hge1 : k + 1 ≤ cs.length (cs.wordProd (alternatingWord j i (k + 1))) := by
          have htri := cs.length_mul_le u (cs.wordProd (alternatingWord j i (k + 1)))
          have hw_eq' : cs.wordProd (ω'.concat j) = u * cs.wordProd (alternatingWord i j k) := hw_eq
          have hmul : u * cs.wordProd (alternatingWord j i (k + 1)) =
              cs.wordProd (ω'.concat j) * cs.simple i := by
            rw [hprod, ← mul_assoc, ← hw_eq']
          rw [hmul, hlen_wsi] at htri
          omega
        change cs.length (cs.wordProd (alternatingWord j i (k + 1))) =
          (alternatingWord j i (k + 1)).length
        rw [length_alternatingWord]
        omega
      -- Split on the four values of `G.a i j`: 0, 1, √2, or ≥ 2
      rcases G.off_diag i j hij with h0 | h1 | hs | h2
      · -- M(j, i) = 2, so k + 1 ≤ 2, hence k = 1
        have hM : G.coxeterMatrix j i = 2 := by
          rw [G.coxeterMatrix.symmetric]; exact G.coxeterMatrix_off_zero hij h0
        have hk2 : k + 1 ≤ 2 := by
          by_contra hgt
          have := cs.not_isReduced_alternatingWord j i (m := k + 1) (by omega) (by omega)
          exact this hred
        have hk_eq : k = 1 := by omega
        subst hk_eq
        rw [hw_eq, map_mul, LinearEquiv.mul_apply]
        have h1s : G.geomRep (G.coxeterMatrix.toCoxeterSystem.wordProd (alternatingWord i j 1))
            (Finsupp.single i 1) = Finsupp.single i 1 := by
          simp [alternatingWord, CoxeterMatrix.toCoxeterSystem_simple,
            G.geomRep_simple, reflEquiv_apply, h0]
        rw [h1s]
        exact hPi
      · -- M(j, i) = 3, so k + 1 ≤ 3, hence k = 1 or k = 2
        have hM : G.coxeterMatrix j i = 3 := by
          rw [G.coxeterMatrix.symmetric]; exact G.coxeterMatrix_off_one hij h1
        have hk3 : k + 1 ≤ 3 := by
          by_contra hgt
          have := cs.not_isReduced_alternatingWord j i (m := k + 1) (by omega) (by omega)
          exact this hred
        have hk_cases : k = 1 ∨ k = 2 := by omega
        rw [hw_eq, map_mul, LinearEquiv.mul_apply]
        rcases hk_cases with rfl | rfl
        · -- v = s_j: reflLin j e_i = e_i + e_j
          have hv : G.geomRep (G.coxeterMatrix.toCoxeterSystem.wordProd (alternatingWord i j 1))
              (Finsupp.single i 1) = Finsupp.single i 1 + Finsupp.single j 1 := by
            simp only [alternatingWord, List.concat_eq_append, List.nil_append,
              CoxeterSystem.wordProd_singleton, CoxeterMatrix.toCoxeterSystem_simple,
              G.geomRep_simple, reflEquiv_apply, reflLin_single, h1, one_smul]
          rw [hv, map_add]
          simpa using posRoot_add_nonneg hPi hPj (c := 1) (d := 1) (by norm_num) (by norm_num) (by norm_num)
        · -- v = s_i s_j: reflLin i (e_i + e_j) = e_j
          have h1' : G.a j i = 1 := by rw [G.symm]; exact h1
          have hv : G.geomRep (G.coxeterMatrix.toCoxeterSystem.wordProd (alternatingWord i j 2))
              (Finsupp.single i 1) = Finsupp.single j 1 := by
            have h2w : alternatingWord i j 2 = [i, j] := by simp [alternatingWord]
            rw [h2w, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton,
              map_mul, LinearEquiv.mul_apply,
              CoxeterMatrix.toCoxeterSystem_simple,
              G.geomRep_simple, G.geomRep_simple, reflEquiv_apply, reflEquiv_apply,
              reflLin_single, h1, one_smul, map_add, reflLin_single, reflLin_single,
              G.diag i, h1']
            module
          rw [hv]
          exact hPj
      · -- M(j, i) = 4, so k + 1 ≤ 4, hence k ∈ {1, 2, 3}
        have hM : G.coxeterMatrix j i = 4 := by
          rw [G.coxeterMatrix.symmetric]; exact G.coxeterMatrix_off_sqrt_two hij hs
        have hk4 : k + 1 ≤ 4 := by
          by_contra hgt
          have := cs.not_isReduced_alternatingWord j i (m := k + 1) (by omega) (by omega)
          exact this hred
        have hs' : G.a j i = Real.sqrt 2 := by rw [G.symm]; exact hs
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hsqrt_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rw [hw_eq, map_mul, LinearEquiv.mul_apply]
        rcases hk_cases with rfl | rfl | rfl
        · -- k = 1: s_j e_i = e_i + √2 e_j
          have hv : G.geomRep (G.coxeterMatrix.toCoxeterSystem.wordProd (alternatingWord i j 1))
              (Finsupp.single i 1) = Finsupp.single i 1 + Real.sqrt 2 • Finsupp.single j 1 := by
            simp only [alternatingWord, List.concat_eq_append, List.nil_append,
              CoxeterSystem.wordProd_singleton, CoxeterMatrix.toCoxeterSystem_simple,
              G.geomRep_simple, reflEquiv_apply, reflLin_single, hs]
          rw [hv, map_add, map_smul]
          simpa using posRoot_add_nonneg hPi hPj (c := 1) (d := Real.sqrt 2)
            (by norm_num) hsqrt_pos (by linarith)
        · -- k = 2: s_i s_j e_i = e_i + √2 e_j
          have hv : G.geomRep (G.coxeterMatrix.toCoxeterSystem.wordProd (alternatingWord i j 2))
              (Finsupp.single i 1) = Finsupp.single i 1 + Real.sqrt 2 • Finsupp.single j 1 := by
            have h2w : alternatingWord i j 2 = [i, j] := by simp [alternatingWord]
            rw [h2w, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton,
              map_mul, LinearEquiv.mul_apply, CoxeterMatrix.toCoxeterSystem_simple,
              G.geomRep_simple, G.geomRep_simple, reflEquiv_apply, reflEquiv_apply,
              reflLin_single, hs, map_add, map_smul, reflLin_single, reflLin_single,
              G.diag i, hs', smul_add, smul_smul, hsq2]
            module
          rw [hv, map_add, map_smul]
          simpa using posRoot_add_nonneg hPi hPj (c := 1) (d := Real.sqrt 2)
            (by norm_num) hsqrt_pos (by linarith)
        · -- k = 3: s_j s_i s_j e_i = e_i
          have hv : G.geomRep (G.coxeterMatrix.toCoxeterSystem.wordProd (alternatingWord i j 3))
              (Finsupp.single i 1) = Finsupp.single i 1 := by
            have h3w : alternatingWord i j 3 = [j, i, j] := by simp [alternatingWord]
            rw [h3w, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons,
              CoxeterSystem.wordProd_singleton, map_mul, map_mul, LinearEquiv.mul_apply,
              LinearEquiv.mul_apply, CoxeterMatrix.toCoxeterSystem_simple]
            simp only [G.geomRep_simple, reflEquiv_apply,
              reflLin_single, hs, map_add, map_smul, G.diag i, hs', smul_add, smul_smul, hsq2,
              G.diag j]
            module
          rw [hv]
          exact hPi
      · -- a i j ≥ 2: alternatingWord_ge_two_pos gives α, β ≥ 0, α + β > 0
        obtain ⟨α, β, hα, hβ, hsum, _, _, hv⟩ := G.alternatingWord_ge_two_pos h2 k
        rw [hw_eq, map_mul, LinearEquiv.mul_apply, hv, map_add, map_smul, map_smul]
        exact posRoot_add_nonneg hPi hPj hα hβ hsum

theorem geomRep_negRoot_of_isRightDescent (w : G.coxeterMatrix.Group) (i : B)
    (hd : G.coxeterMatrix.toCoxeterSystem.IsRightDescent w i) :
    NegRoot (G.geomRep w (Finsupp.single i 1)) := by
  let cs := G.coxeterMatrix.toCoxeterSystem
  have hni : ¬ cs.IsRightDescent (w * cs.simple i) i := by
    intro h
    have hlt1 : cs.length (w * cs.simple i) < cs.length w := hd
    have hlt2 : cs.length (w * cs.simple i * cs.simple i) < cs.length (w * cs.simple i) := h
    simp only [mul_assoc, cs.simple_mul_simple_self, mul_one] at hlt2
    omega
  have hpos := G.geomRep_posRoot_of_not_isRightDescent _ (w * cs.simple i) rfl i hni
  have heq : G.geomRep w (Finsupp.single i 1) =
      -(G.geomRep (w * cs.simple i) (Finsupp.single i 1)) := by
    rw [map_mul, LinearEquiv.mul_apply, CoxeterMatrix.toCoxeterSystem_simple,
      G.geomRep_simple, reflEquiv_apply, reflLin_single, G.diag i]
    have hneg : Finsupp.single i (1 : ℝ) + (-2 : ℝ) • Finsupp.single i 1 =
        -(Finsupp.single i 1) := by module
    rw [hneg, map_neg, neg_neg]
  rw [heq]
  exact negRoot_of_neg_posRoot hpos

/-- Every formal root `geomRep w e_i` is either a positive root or a negative root. -/
theorem geomRep_posRoot_or_negRoot (w : G.coxeterMatrix.Group) (i : B) :
    PosRoot (G.geomRep w (Finsupp.single i 1)) ∨ NegRoot (G.geomRep w (Finsupp.single i 1)) := by
  by_cases hd : G.coxeterMatrix.toCoxeterSystem.IsRightDescent w i
  · exact Or.inr (G.geomRep_negRoot_of_isRightDescent w i hd)
  · exact Or.inl (G.geomRep_posRoot_of_not_isRightDescent _ w rfl i hd)

/-- Elements of the standard parabolic subgroup generated by `I ⊆ B` act trivially on every
coordinate `j ∉ I` of the formal Tits representation. -/
theorem geomRep_apply_eq_of_mem_parabolic (I : Set B) {w : G.coxeterMatrix.Group}
    (hw : w ∈ Subgroup.closure (G.coxeterMatrix.simple '' I)) (x : B →₀ ℝ) {j : B} (hj : j ∉ I) :
    G.geomRep w x j = x j := by
  revert x
  refine Subgroup.closure_induction
    (p := fun w _ => ∀ x : B →₀ ℝ, G.geomRep w x j = x j)
    ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨i, hi, rfl⟩ x
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [G.geomRep_simple, reflEquiv_apply, reflLin_apply]
    simp [hij]
  · intro x; simp
  · intro u v _ _ hu hv x
    rw [map_mul, LinearEquiv.mul_apply, hu, hv]
  · intro u _ hu x
    have h := hu (G.geomRep u⁻¹ x)
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, LinearEquiv.coe_one, id_eq] at h
    exact h.symm

/-- **Parabolic root-support lemma**: if `w` lies in the standard parabolic subgroup `W_I` and
maps a nonnegative formal vector `x` to a nonpositive formal vector `w x`, then every coordinate
of `x` outside `I` vanishes. -/
theorem parabolic_support_of_pos_neg (I : Set B) {w : G.coxeterMatrix.Group}
    (hw : w ∈ Subgroup.closure (G.coxeterMatrix.simple '' I))
    {x : B →₀ ℝ} (hx_pos : ∀ k, 0 ≤ x k) (hneg : ∀ k, G.geomRep w x k ≤ 0)
    {j : B} (hj : j ∉ I) : x j = 0 := by
  have heq := G.geomRep_apply_eq_of_mem_parabolic I hw x hj
  have h1 : 0 ≤ x j := hx_pos j
  have h2 : x j ≤ 0 := heq ▸ hneg j
  linarith

/-- Pairing of a dual functional `ξ : B → ℝ` with a formal vector `x : B →₀ ℝ`. -/
def dualEval (ξ : B → ℝ) (x : B →₀ ℝ) : ℝ :=
  Finsupp.linearCombination ℝ ξ x

omit [DecidableEq B] in
@[simp] theorem dualEval_single (ξ : B → ℝ) (i : B) (r : ℝ) :
    dualEval ξ (Finsupp.single i r) = r * ξ i := by
  simp [dualEval, Finsupp.linearCombination_single, smul_eq_mul]

theorem dualEval_neg_of_pos_of_negRoot {ξ : B → ℝ} (hξ : ∀ k, 0 < ξ k)
    {x : B →₀ ℝ} (hx : NegRoot x) : dualEval ξ x < 0 := by
  obtain ⟨k0, hk0⟩ : ∃ k0, x k0 ≠ 0 := by
    by_contra hall; push_neg at hall; exact hx.1 (Finsupp.ext hall)
  have hk0_lt : x k0 < 0 := lt_of_le_of_ne (hx.2 k0) hk0
  have hmem : k0 ∈ x.support := Finsupp.mem_support_iff.mpr hk0
  rw [dualEval, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [← Finset.add_sum_erase _ _ hmem]
  have h1 : x k0 * ξ k0 < 0 := mul_neg_of_neg_of_pos hk0_lt (hξ k0)
  have h2 : ∑ k ∈ x.support.erase k0, x k * ξ k ≤ 0 :=
    Finset.sum_nonpos (fun k _ => mul_nonpos_of_nonpos_of_nonneg (hx.2 k) (hξ k).le)
  simpa only [smul_eq_mul] using add_lt_of_lt_of_nonpos h1 h2

end GramData

end FormalTits

/-! ### Pullback to an arbitrary real bilinear space `(V, Q)` -/

section Pullback

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {B : Type*} [DecidableEq B]

/-- The reflection `x ↦ x + Q x α • α` in a `(-2)`-root `α`. -/
def rootRefl (Q : LinearMap.BilinForm ℝ V) (α : V) : V →ₗ[ℝ] V :=
  LinearMap.id + (Q.flip α).smulRight α

@[simp] theorem rootRefl_apply (Q : LinearMap.BilinForm ℝ V) (α x : V) :
    rootRefl Q α x = x + Q x α • α := rfl

theorem rootRefl_involutive {Q : LinearMap.BilinForm ℝ V} {α : V} (hα : Q α α = -2) (x : V) :
    rootRefl Q α (rootRefl Q α x) = x := by
  simp only [rootRefl_apply, map_add, map_smul, hα]
  module

/-- Reflection in a `(-2)`-root as a linear automorphism. -/
def rootReflEquiv (Q : LinearMap.BilinForm ℝ V) (α : V) (hα : Q α α = -2) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofInvolutive (rootRefl Q α) (rootRefl_involutive hα)

@[simp] theorem rootReflEquiv_apply (Q : LinearMap.BilinForm ℝ V) (α : V) (hα : Q α α = -2)
    (x : V) : rootReflEquiv Q α hα x = x + Q x α • α := rfl

theorem rootRefl_isometry {Q : LinearMap.BilinForm ℝ V} (hQ : Q.IsSymm)
    {α : V} (hα : Q α α = -2) (x y : V) :
    Q (rootRefl Q α x) (rootRefl Q α y) = Q x y := by
  simp only [rootRefl_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hα, smul_eq_mul, hQ.eq α y]
  ring

theorem rootRefl_self_adj {Q : LinearMap.BilinForm ℝ V} (hQ : Q.IsSymm)
    {α : V} (hα : Q α α = -2) (x y : V) :
    Q (rootRefl Q α x) y = Q x (rootRefl Q α y) := by
  rw [← rootRefl_isometry hQ hα (rootRefl Q α x) y, rootRefl_involutive hα]

/-- Reflections in a `(-2)`-root family with off-diagonal pairings in `{0, 1, √2} ∪ [2, ∞)`
satisfy the Coxeter relations of `G.coxeterMatrix`. -/
theorem rootReflEquiv_isLiftable
    (Q : LinearMap.BilinForm ℝ V) (hQ : Q.IsSymm)
    (α : B → V)
    (hdiag : ∀ i, Q (α i) (α i) = -2)
    (hoff : ∀ i j, i ≠ j → Q (α i) (α j) = 0 ∨ Q (α i) (α j) = 1 ∨
      Q (α i) (α j) = Real.sqrt 2 ∨ 2 ≤ Q (α i) (α j)) :
    let G : GramData B := ⟨fun i j => Q (α i) (α j), fun _ _ => hQ.eq _ _, hdiag, hoff⟩
    let r : B → (V ≃ₗ[ℝ] V) := fun i => rootReflEquiv Q (α i) (hdiag i)
    G.coxeterMatrix.IsLiftable r := by
  intro G r i j
  by_cases hij : i = j
  · subst hij
    rw [G.coxeterMatrix_diag, pow_one]
    ext x
    exact rootRefl_involutive (hdiag i) x
  · rcases hoff i j hij with h0 | h1 | hs | h2
    · rw [G.coxeterMatrix_off_zero hij h0]
      have h0' : Q (α j) (α i) = 0 := by rw [hQ.eq]; exact h0
      have hcomm : r i * r j = r j * r i := by
        ext x
        simp only [LinearEquiv.mul_apply, r, rootReflEquiv_apply, map_add, map_smul,
          h0, h0', zero_smul, add_zero]
        abel
      have hsq : ∀ k, r k * r k = 1 := fun k => by ext x; exact rootRefl_involutive (hdiag k) x
      calc
        (r i * r j) ^ 2 = r i * (r j * r i) * r j := by rw [pow_two]; simp [mul_assoc]
        _ = r i * (r i * r j) * r j := by rw [hcomm]
        _ = (r i * r i) * (r j * r j) := by simp [mul_assoc]
        _ = 1 := by rw [hsq i, hsq j, one_mul]
    · rw [G.coxeterMatrix_off_one hij h1]
      have h1' : Q (α j) (α i) = 1 := by rw [hQ.eq]; exact h1
      have hdi := hdiag i
      have hdj := hdiag j
      rw [pow_succ, pow_two, mul_assoc]
      ext x
      simp only [LinearEquiv.mul_apply, LinearEquiv.coe_one, id_eq, r, rootReflEquiv_apply,
        map_add, map_smul, smul_add, smul_smul, h1, h1', hdi, hdj]
      module
    · rw [G.coxeterMatrix_off_sqrt_two hij hs]
      have hs' : Q (α j) (α i) = Real.sqrt 2 := by rw [hQ.eq]; exact hs
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hdi := hdiag i
      have hdj := hdiag j
      let R := r i * r j
      have hR_i : R (α i) = α i + Real.sqrt 2 • α j := by
        change rootRefl Q (α i) (rootRefl Q (α j) (α i)) = _
        simp only [rootRefl_apply, map_add, map_smul, hs, hs', hdi, smul_add, smul_smul, hsq2]
        module
      have hR_j : R (α j) = -(Real.sqrt 2 • α i + α j) := by
        change rootRefl Q (α i) (rootRefl Q (α j) (α j)) = _
        simp only [rootRefl_apply, map_add, map_smul, hs', hdj, smul_add, smul_smul]
        module
      have hR2_i : (R ^ 2) (α i) = -(α i) := by
        rw [pow_two, LinearEquiv.mul_apply, hR_i, map_add, map_smul, hR_i, hR_j, smul_neg,
          smul_add, smul_smul, hsq2]
        module
      have hR2_j : (R ^ 2) (α j) = -(α j) := by
        rw [pow_two, LinearEquiv.mul_apply, hR_j, map_neg, map_add, map_smul, hR_i, hR_j,
          smul_add, smul_smul, hsq2]
        module
      have hR2_Ri : (R ^ 2) (R (α i)) = -(R (α i)) := by
        rw [hR_i, map_add, map_smul, hR2_i, hR2_j]; module
      have hR2_Rj : (R ^ 2) (R (α j)) = -(R (α j)) := by
        rw [hR_j, map_neg, map_add, map_smul, hR2_i, hR2_j]; module
      have hpow4 : (r i * r j) ^ 4 = (R ^ 2) * (R ^ 2) := by
        change R ^ 4 = R ^ 2 * R ^ 2; rw [← pow_add]
      rw [hpow4]
      ext x
      have hRx : R x = x + (Q x (α i) + Q x (α j) * Real.sqrt 2) • α i + Q x (α j) • α j := by
        change rootRefl Q (α i) (rootRefl Q (α j) x) = _
        simp only [rootRefl_apply, map_add, map_smul, hs', smul_add, smul_smul]
        module
      have hR2x : (R ^ 2) x =
          x + ((Q x (α i) + Q x (α j) * Real.sqrt 2) • (α i + R (α i)) +
            Q x (α j) • (α j + R (α j))) := by
        rw [pow_two, LinearEquiv.mul_apply, hRx, map_add, map_add, map_smul, map_smul, hRx]
        module
      change (R ^ 2) ((R ^ 2) x) = x
      rw [hR2x, map_add, map_add, map_smul, map_smul, map_add, map_add,
        hR2x, hR2_i, hR2_Ri, hR2_j, hR2_Rj]
      module
    · rw [G.coxeterMatrix_off_ge_two hij h2, pow_zero]

/-- Equivariant homomorphism `ρ : G.coxeterMatrix.Group →* (V ≃ₗ[ℝ] V)` sending `simple i` to
`rootReflEquiv Q (α i)` and intertwining `G.geomRep` with `Finsupp.linearCombination ℝ α`. -/
def geomRepPullback
    (Q : LinearMap.BilinForm ℝ V) (hQ : Q.IsSymm)
    (α : B → V)
    (hdiag : ∀ i, Q (α i) (α i) = -2)
    (hoff : ∀ i j, i ≠ j → Q (α i) (α j) = 0 ∨ Q (α i) (α j) = 1 ∨
      Q (α i) (α j) = Real.sqrt 2 ∨ 2 ≤ Q (α i) (α j)) :
    let G : GramData B := ⟨fun i j => Q (α i) (α j), fun _ _ => hQ.eq _ _, hdiag, hoff⟩
    G.coxeterMatrix.Group →* (V ≃ₗ[ℝ] V) :=
  let G : GramData B := ⟨fun i j => Q (α i) (α j), fun _ _ => hQ.eq _ _, hdiag, hoff⟩
  let r : B → (V ≃ₗ[ℝ] V) := fun i => rootReflEquiv Q (α i) (hdiag i)
  G.coxeterMatrix.toCoxeterSystem.lift ⟨r, rootReflEquiv_isLiftable Q hQ α hdiag hoff⟩

@[simp] theorem geomRepPullback_simple
    (Q : LinearMap.BilinForm ℝ V) (hQ : Q.IsSymm)
    (α : B → V)
    (hdiag : ∀ i, Q (α i) (α i) = -2)
    (hoff : ∀ i j, i ≠ j → Q (α i) (α j) = 0 ∨ Q (α i) (α j) = 1 ∨
      Q (α i) (α j) = Real.sqrt 2 ∨ 2 ≤ Q (α i) (α j))
    (i : B) :
    let G : GramData B := ⟨fun i j => Q (α i) (α j), fun _ _ => hQ.eq _ _, hdiag, hoff⟩
    geomRepPullback Q hQ α hdiag hoff (G.coxeterMatrix.simple i) =
      rootReflEquiv Q (α i) (hdiag i) := by
  intro G
  exact G.coxeterMatrix.toCoxeterSystem.lift_apply_simple _ i

theorem geomRepPullback_equiv
    (Q : LinearMap.BilinForm ℝ V) (hQ : Q.IsSymm)
    (α : B → V)
    (hdiag : ∀ i, Q (α i) (α i) = -2)
    (hoff : ∀ i j, i ≠ j → Q (α i) (α j) = 0 ∨ Q (α i) (α j) = 1 ∨
      Q (α i) (α j) = Real.sqrt 2 ∨ 2 ≤ Q (α i) (α j)) :
    let G : GramData B := ⟨fun i j => Q (α i) (α j), fun _ _ => hQ.eq _ _, hdiag, hoff⟩
    ∀ (w : G.coxeterMatrix.Group) (u : B →₀ ℝ),
      geomRepPullback Q hQ α hdiag hoff w (Finsupp.linearCombination ℝ α u) =
        Finsupp.linearCombination ℝ α (G.geomRep w u) := by
  intro G w
  let cs := G.coxeterMatrix.toCoxeterSystem
  let ρ := geomRepPullback Q hQ α hdiag hoff
  let evalF : (B →₀ ℝ) →ₗ[ℝ] V := Finsupp.linearCombination ℝ α
  have heval_single : ∀ i, evalF (Finsupp.single i 1) = α i := by
    intro i; simp [evalF, Finsupp.linearCombination_single]
  refine cs.simple_induction_left
    (p := fun w => ∀ u : B →₀ ℝ, ρ w (evalF u) = evalF (G.geomRep w u))
    w (fun u => by simp [ρ]) (fun w' i ih u => ?_)
  rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih]
  have hsi_ρ : ρ (cs.simple i) = rootReflEquiv Q (α i) (hdiag i) :=
    geomRepPullback_simple Q hQ α hdiag hoff i
  have hsi_G : G.geomRep (cs.simple i) = G.reflEquiv i := by
    rw [CoxeterMatrix.toCoxeterSystem_simple, G.geomRep_simple]
  rw [hsi_ρ, hsi_G]
  set v := G.geomRep w' u
  change rootRefl Q (α i) (evalF v) = evalF (G.reflLin i v)
  simp only [rootRefl_apply, GramData.reflLin_apply, map_add, map_smul, heval_single]
  congr 2
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single k c =>
    simp [evalF, Finsupp.linearCombination_single, GramData.pairSingle_single, G, smul_eq_mul]

theorem geomRepPullback_isometry
    (Q : LinearMap.BilinForm ℝ V) (hQ : Q.IsSymm)
    (α : B → V)
    (hdiag : ∀ i, Q (α i) (α i) = -2)
    (hoff : ∀ i j, i ≠ j → Q (α i) (α j) = 0 ∨ Q (α i) (α j) = 1 ∨
      Q (α i) (α j) = Real.sqrt 2 ∨ 2 ≤ Q (α i) (α j)) :
    let G : GramData B := ⟨fun i j => Q (α i) (α j), fun _ _ => hQ.eq _ _, hdiag, hoff⟩
    ∀ (w : G.coxeterMatrix.Group) (x y : V),
      Q (geomRepPullback Q hQ α hdiag hoff w x) (geomRepPullback Q hQ α hdiag hoff w y) = Q x y := by
  intro G w
  let cs := G.coxeterMatrix.toCoxeterSystem
  let ρ := geomRepPullback Q hQ α hdiag hoff
  refine cs.simple_induction_left
    (p := fun w => ∀ x y : V, Q (ρ w x) (ρ w y) = Q x y)
    w (fun x y => by simp [ρ]) (fun w' i ih x y => ?_)
  rw [map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
    show ρ (cs.simple i) = rootReflEquiv Q (α i) (hdiag i) from
      geomRepPullback_simple Q hQ α hdiag hoff i]
  exact (rootRefl_isometry hQ (hdiag i) _ _).trans (ih x y)

/-- **Tits chamber-disjointness (extended with `π/4` walls)** for any `(-2)`-root family in `(V, Q)`
with off-diagonal pairings in `{0, 1, √2} ∪ [2, ∞)`. -/
theorem chamber_disjoint_of_roots_ext
    (Q : LinearMap.BilinForm ℝ V) (hQ : Q.IsSymm)
    (α : B → V)
    (hdiag : ∀ i, Q (α i) (α i) = -2)
    (hoff : ∀ i j, i ≠ j → Q (α i) (α j) = 0 ∨ Q (α i) (α j) = 1 ∨
      Q (α i) (α j) = Real.sqrt 2 ∨ 2 ≤ Q (α i) (α j)) :
    let r : B → (V ≃ₗ[ℝ] V) := fun i => rootReflEquiv Q (α i) (hdiag i)
    ∀ g ∈ Subgroup.closure (Set.range r),
      (∃ x : V, (∀ i, 0 < Q x (α i)) ∧ (∀ i, 0 < Q (g x) (α i))) → g = 1 := by
  intro r
  let G : GramData B := ⟨fun i j => Q (α i) (α j), fun i j => hQ.eq _ _, hdiag, hoff⟩
  let cs := G.coxeterMatrix.toCoxeterSystem
  let ρ := geomRepPullback Q hQ α hdiag hoff
  let evalF : (B →₀ ℝ) →ₗ[ℝ] V := Finsupp.linearCombination ℝ α
  have heval_single : ∀ i, evalF (Finsupp.single i 1) = α i := by
    intro i; simp [evalF, Finsupp.linearCombination_single]
  have hequiv := geomRepPullback_equiv Q hQ α hdiag hoff
  have hisom := geomRepPullback_isometry Q hQ α hdiag hoff
  have hrange : Subgroup.closure (Set.range r) ≤ ρ.range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨cs.simple i, geomRepPullback_simple Q hQ α hdiag hoff i⟩
  intro g hg ⟨x, hx, hgx⟩
  obtain ⟨w, rfl⟩ := hrange hg
  by_cases hw1 : w = 1
  · rw [hw1, map_one]
  · have hwinv : w⁻¹ ≠ 1 := inv_ne_one.mpr hw1
    obtain ⟨ω, hωlen, hωeq⟩ := cs.exists_reduced_word w⁻¹
    have hωne : ω ≠ [] := by intro h; subst h; simp at hωeq; exact hw1 hωeq
    rcases List.eq_nil_or_concat ω with rfl | ⟨ω', i, rfl⟩
    · exact absurd rfl hωne
    have hdi : cs.IsRightDescent w⁻¹ i := by
      change cs.length (w⁻¹ * cs.simple i) < cs.length w⁻¹
      rw [hωeq, cs.wordProd_concat, mul_assoc, cs.simple_mul_simple_self, mul_one]
      have hle := cs.length_wordProd_le ω'
      have hωlen' : ω'.length + 1 = cs.length (cs.wordProd ω' * cs.simple i) := by
        rw [← List.length_concat, ← cs.wordProd_concat, ← hωeq]; exact hωlen
      omega
    have hneg : GramData.NegRoot (G.geomRep w⁻¹ (Finsupp.single i 1)) :=
      G.geomRep_negRoot_of_isRightDescent w⁻¹ i hdi
    have hpair_eq : Q (ρ w x) (α i) =
        GramData.dualEval (fun k => Q x (α k)) (G.geomRep w⁻¹ (Finsupp.single i 1)) := by
      calc
        Q (ρ w x) (α i)
            = Q (ρ w⁻¹ (ρ w x)) (ρ w⁻¹ (α i)) := (hisom w⁻¹ _ _).symm
        _ = Q x (ρ w⁻¹ (α i)) := by rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
        _ = Q x (evalF (G.geomRep w⁻¹ (Finsupp.single i 1))) := by rw [← heval_single i, hequiv]
        _ = GramData.dualEval (fun k => Q x (α k)) (G.geomRep w⁻¹ (Finsupp.single i 1)) := by
            set v := G.geomRep w⁻¹ (Finsupp.single i 1)
            induction v using Finsupp.induction_linear with
            | zero => simp [GramData.dualEval]
            | add a b ha hb => simp [map_add, ha, hb, GramData.dualEval]
            | single k c =>
              simp [evalF, Finsupp.linearCombination_single, GramData.dualEval_single, smul_eq_mul]
    have hlt : Q (ρ w x) (α i) < 0 := by
      rw [hpair_eq]
      exact GramData.dualEval_neg_of_pos_of_negRoot hx hneg
    linarith [hgx i]

/-- **Tits chamber-disjointness for any `(-2)`-root family in `(V, Q)`**:
Let `α : B → V` have Gram matrix `Q (α i) (α j)` with `-2` on the diagonal and entries in
`{0, 1} ∪ [2, ∞)` off the diagonal. Let `W ≤ GL(V)` be the subgroup generated by the
reflections `rootReflEquiv Q (α i)`. Then any `g ∈ W` carrying some point of the open
chamber `C = {x | ∀ i, 0 < Q x (α i)}` back into `C` must equal `1`. -/
theorem chamber_disjoint_of_roots
    (Q : LinearMap.BilinForm ℝ V) (hQ : Q.IsSymm)
    (α : B → V)
    (hdiag : ∀ i, Q (α i) (α i) = -2)
    (hoff : ∀ i j, i ≠ j → Q (α i) (α j) = 0 ∨ Q (α i) (α j) = 1 ∨ 2 ≤ Q (α i) (α j)) :
    let r : B → (V ≃ₗ[ℝ] V) := fun i => rootReflEquiv Q (α i) (hdiag i)
    ∀ g ∈ Subgroup.closure (Set.range r),
      (∃ x : V, (∀ i, 0 < Q x (α i)) ∧ (∀ i, 0 < Q (g x) (α i))) → g = 1 :=
  chamber_disjoint_of_roots_ext Q hQ α hdiag (fun i j hij => by
    rcases hoff i j hij with h0 | h1 | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr h2)))

end Pullback

end HGM.Core.CoxeterTits
