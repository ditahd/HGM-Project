import HGM.Core.Hyperbolic.CoxeterClosedChamber
import HGM.Core.Hyperbolic.CollarThinness
import HGM.Core.Lattices.Arithmetic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Vinberg's horoball cusp criterion and kernel-checked `LDL^T` short-vector verification

This module provides an unconditional replacement for Nikulin's finite classification
of `2`-reflective Lorentzian lattices (used in `HGM.FMS` Section 5):

1. **Decidable integer `LDL^T` short-vector checker (`checkShortVectors`)**:
   Given an `m × m` positive-definite symmetric integer Gram matrix `G_red` with exact
   cleared-denominator decomposition `M • G_red = U_triᵀ * diag(c) * U_tri` (`M > 0`,
   `c_k > 0`, `U_tri` upper triangular with `U_tri k k > 0`), `checkShortVectors_sound`
   proves that if the finite branch-and-bound checker returns `true`, then every
   `w : Fin m → ℤ` with `wᵀ G_red w = 2` is orthogonal to `v_tilde`. This evaluates via
   pure kernel `decide` (zero `native_decide`).

2. **Vinberg's horoball cusp theorem (`horoball_nonreflective`)**:
   Given an even symmetric integral Gram matrix `G` on `ℤ^n` (`n ≥ 3`), a unimodular basis
   `U_basis * U_inv = 1` splitting off a nonzero isotropic vector `u`, `u^⊥`-basis vectors
   `b_0, ..., b_{n-3}` with positive-definite `G_red = -(b_iᵀ G b_j)` (certified by `LDL^T`),
   and a nonzero witness `v_coords : Fin (n - 2) → ℤ` orthogonal to every `(-2)`-root in
   `u^⊥ ∩ ℤ^n`:
   - Every `(-2)`-root `r` with `Q(r, u) ≠ 0` misses the open horoball `{h > √2}`.
   - The reflections in `(-2)`-roots generate a Coxeter group `W_S = R_{-2}(L)` acting
     freely on its open chambers (via `HGM.Core.CoxeterTits.chamber_disjoint_of_roots`).
   - Convexity of horoball height along segments forces `Stab_{R_{-2}(L)}(u) ≤ W_u`.
   - Every element of `W_u` fixes the witness `v`, whereas powers `T^k` (`k ≥ 1`) of an
     integral Eichler parabolic `T = E_{u, mv} ∈ O(L)` shift `Q(T^k v₀, v)` linearly,
     proving `T^k ∉ R_{-2}(L)` for all `k ≥ 1` and hence `|O(L) / R_{-2}(L)| = ∞`.

3. **Reflection-quotient infinite index (`reflection_quotient_index_eq_zero`)**:
   Combines FMS Proposition 5.1 with `horoball_nonreflective`.
-/

namespace HGM.Core.HoroballCusp

/-! ### Part 1: Kernel-decidable integer `LDL^T` short-vector checker -/

section ShortVectorChecker

/-- Dot product of two integer lists (padded with zero if lengths differ). -/
def dotList : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotList as bs

/-- Evaluate `∑_{j = k + 1}^{m - 1} U k j * tail[j - (k + 1)]`. -/
def upperShift {m : ℕ} (U : Fin m → Fin m → ℤ) (k : Fin m) :
    (offset : ℕ) → List ℤ → ℤ
  | _, [] => 0
  | offset, w :: ws =>
    (if h : offset < m then U k ⟨offset, h⟩ * w else 0) + upperShift U k (offset + 1) ws

/-- Check a boolean predicate on all integers `lo, lo + 1, ..., lo + (count - 1)`. -/
def allRangeInt (lo : ℤ) : ℕ → (ℤ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f lo && allRangeInt (lo + 1) n f

theorem allRangeInt_eq_true {lo : ℤ} {n : ℕ} {f : ℤ → Bool}
    (h : allRangeInt lo n f = true) :
    ∀ w : ℤ, lo ≤ w → w < lo + n → f w = true := by
  induction n generalizing lo with
  | zero =>
    intro w h1 h2; omega
  | succ n ih =>
    simp only [allRangeInt, Bool.and_eq_true] at h
    intro w h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih h.2 w (by omega) (by omega)

/-- Recursive branch-and-bound checker over `w_{k-1}, ..., w_0`, given already-chosen
tail `tail = [w_k, ..., w_{m-1}]` and remaining quadratic budget `rem : ℕ`. -/
def checkTail {m : ℕ} (c : Fin m → ℕ) (U : Fin m → Fin m → ℤ) (vTilde : List ℤ) :
    (k : ℕ) → (hk : k ≤ m) → (rem : ℕ) → (tail : List ℤ) → Bool
  | 0, _, rem, tail =>
    if rem == 0 then dotList tail vTilde == 0 else true
  | k + 1, hk, rem, tail =>
    let idx : Fin m := ⟨k, by omega⟩
    let ck : ℕ := c idx
    let ukk : ℤ := U idx idx
    let s : ℤ := upperShift U idx (k + 1) tail
    let R : ℤ := (Nat.sqrt (rem / ck) : ℤ)
    let lo : ℤ := -((R + s) / ukk)
    let hi : ℤ := (R - s) / ukk
    if hi < lo then true
    else
      allRangeInt lo ((hi - lo).toNat + 1) fun w =>
        let val : ℤ := ukk * w + s
        let term : ℕ := ck * val.natAbs * val.natAbs
        if hle : term ≤ rem then
          checkTail c U vTilde k (by omega) (rem - term) (w :: tail)
        else
          true

/-- Top-level decidable certificate check: all `w ∈ ℤ^m` with `wᵀ G_red w = 2` satisfy
`wᵀ vTilde = 0`. -/
def checkShortVectors {m : ℕ} (M : ℕ) (c : Fin m → ℕ) (U : Fin m → Fin m → ℤ)
    (vTilde : Fin m → ℤ) : Bool :=
  checkTail c U (List.ofFn vTilde) m le_rfl (2 * M) []

private theorem dotList_ofFn_eq_sum {m : ℕ} (w v : Fin m → ℤ) :
    dotList (List.ofFn w) (List.ofFn v) = ∑ j : Fin m, w j * v j := by
  induction m with
  | zero => simp [dotList]
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dotList, Fin.sum_univ_succ, ih]

private theorem upperShift_eq_sum {m : ℕ} (U : Fin m → Fin m → ℤ) (k : Fin m)
    (w : Fin m → ℤ) :
    ∀ (t : ℕ) (ht : t ≤ m),
      upperShift U k t (List.ofFn fun i : Fin (m - t) => w ⟨t + i.val, by omega⟩) =
        ∑ j : Fin m, if t ≤ j.val then U k j * w j else 0 := by
  suffices h : ∀ (d t : ℕ) (ht : t ≤ m) (hd : m - t = d),
      upperShift U k t (List.ofFn fun i : Fin d => w ⟨t + i.val, by omega⟩) =
        ∑ j : Fin m, if t ≤ j.val then U k j * w j else 0 by
    intro t ht
    exact h (m - t) t ht rfl
  intro d
  induction d with
  | zero =>
    intro t ht hd
    have htm : t = m := by omega
    subst htm
    simp only [List.ofFn_zero, upperShift]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hj : ¬ t ≤ j.val := by omega
    rw [if_neg hj]
  | succ d ih =>
    intro t ht hd
    have hlt : t < m := by omega
    have hofFn :
        (List.ofFn fun i : Fin (d + 1) => w ⟨t + i.val, by omega⟩) =
          w ⟨t, hlt⟩ :: List.ofFn fun i : Fin d => w ⟨t + 1 + i.val, by omega⟩ := by
      rw [List.ofFn_succ]
      congr 1
      congr 1
      funext i
      congr 1
      exact Fin.ext (by dsimp; omega)
    rw [hofFn, upperShift, dif_pos hlt]
    have hrec := ih (t + 1) (by omega) (by omega)
    rw [hrec]
    have hsplit :
        (∑ j : Fin m, if t ≤ j.val then U k j * w j else 0) =
          U k ⟨t, hlt⟩ * w ⟨t, hlt⟩ +
            ∑ j : Fin m, if t + 1 ≤ j.val then U k j * w j else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨t, hlt⟩ : Fin m))]
      have hhead : (if t ≤ (⟨t, hlt⟩ : Fin m).val then U k ⟨t, hlt⟩ * w ⟨t, hlt⟩ else 0) =
          U k ⟨t, hlt⟩ * w ⟨t, hlt⟩ := by simp
      rw [hhead]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨t, hlt⟩ : Fin m))]
      have hzero : (if t + 1 ≤ (⟨t, hlt⟩ : Fin m).val then U k ⟨t, hlt⟩ * w ⟨t, hlt⟩ else 0) = 0 := by
        simp
      rw [hzero, zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      have hjne : j.val ≠ t := fun he => (Finset.mem_erase.mp hj).1 (Fin.ext he)
      have hiff : t ≤ j.val ↔ t + 1 ≤ j.val := by omega
      simp [hiff]
    rw [hsplit]

private theorem tail_list_cons {m : ℕ} (w : Fin m → ℤ) (k : ℕ) (hk : k + 1 ≤ m) :
    w ⟨k, by omega⟩ :: (List.ofFn fun i : Fin (m - (k + 1)) => w ⟨k + 1 + i.val, by omega⟩) =
      List.ofFn fun i : Fin (m - k) => w ⟨k + i.val, by omega⟩ := by
  have heq : m - k = (m - (k + 1)) + 1 := by omega
  -- Cast `Fin (m - k)` via `heq`
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    cases n with
    | zero =>
      simp
    | succ n =>
      simp only [List.getElem_cons_succ, List.getElem_ofFn]
      congr 1; ext; dsimp; omega

private theorem tail_sum_eq_row_eval {m : ℕ} (U : Fin m → Fin m → ℤ)
    (hU_upper : ∀ k j : Fin m, j < k → U k j = 0)
    (w : Fin m → ℤ) (k : Fin m) :
    U k k * w k + upperShift U k (k.val + 1)
        (List.ofFn fun i : Fin (m - (k.val + 1)) => w ⟨k.val + 1 + i.val, by omega⟩) =
      ∑ j : Fin m, U k j * w j := by
  rw [upperShift_eq_sum U k w (k.val + 1) (by omega)]
  symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hzero : (if k.val + 1 ≤ k.val then U k k * w k else 0) = 0 := by simp
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  have hjne : j ≠ k := (Finset.mem_erase.mp hj).1
  by_cases hlt : j.val < k.val
  · have h1 : ¬ (k.val + 1 ≤ j.val) := by omega
    rw [if_neg h1, hU_upper k j hlt, zero_mul]
  · have h2 : k.val + 1 ≤ j.val := by
      have : j.val ≠ k.val := fun h => hjne (Fin.ext h)
      omega
    rw [if_pos h2]

private theorem int_bounds_of_sq_le {ck rem : ℕ} (hck : 0 < ck) {ukk s w : ℤ} (hukk : 0 < ukk)
    (hle : ck * (ukk * w + s).natAbs * (ukk * w + s).natAbs ≤ rem) :
    let R : ℤ := (Nat.sqrt (rem / ck) : ℤ);
    -((R + s) / ukk) ≤ w ∧ w ≤ (R - s) / ukk := by
  intro R
  have hsq_nat : (ukk * w + s).natAbs * (ukk * w + s).natAbs ≤ rem / ck := by
    rw [Nat.le_div_iff_mul_le hck]
    linarith
  have hnatAbs_le : (ukk * w + s).natAbs ≤ Nat.sqrt (rem / ck) :=
    Nat.le_sqrt.mpr hsq_nat
  have habs_le : |ukk * w + s| ≤ R := by
    have h1 : (|(ukk * w + s)| : ℤ) = ((ukk * w + s).natAbs : ℤ) := Int.abs_eq_natAbs _
    rw [h1]
    exact Int.ofNat_le.mpr hnatAbs_le
  have hlo_val : -R ≤ ukk * w + s := (abs_le.mp habs_le).1
  have hhi_val : ukk * w + s ≤ R := (abs_le.mp habs_le).2
  constructor
  · have hmul : (-w) * ukk ≤ R + s := by linarith
    have hdiv : -w ≤ (R + s) / ukk := (Int.le_ediv_iff_mul_le hukk).mpr hmul
    linarith
  · have hmul : w * ukk ≤ R - s := by linarith
    exact (Int.le_ediv_iff_mul_le hukk).mpr hmul

private theorem checkTail_sound {m : ℕ} (c : Fin m → ℕ) (hc : ∀ k, 0 < c k)
    (U : Fin m → Fin m → ℤ)
    (hU_diag : ∀ k, 0 < U k k)
    (hU_upper : ∀ k j : Fin m, j < k → U k j = 0)
    (vTilde : Fin m → ℤ) :
    ∀ (k : ℕ) (hk : k ≤ m) (rem : ℕ) (w : Fin m → ℤ),
      checkTail c U (List.ofFn vTilde) k hk rem
          (List.ofFn fun i : Fin (m - k) => w ⟨k + i.val, by omega⟩) = true →
      (∑ i : Fin m, if i.val < k then
          c i * (∑ j : Fin m, U i j * w j).natAbs * (∑ j : Fin m, U i j * w j).natAbs
        else 0) = rem →
      (∑ j : Fin m, w j * vTilde j) = 0 := by
  intro k
  induction k with
  | zero =>
    intro hk rem w hcheck hsum
    have hrem0 : rem = 0 := by
      rw [← hsum]
      apply Finset.sum_eq_zero
      intro i _; simp
    subst hrem0
    simp only [checkTail, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hcheck
    have hlist : (List.ofFn fun i : Fin (m - 0) => w ⟨0 + i.val, by omega⟩) = List.ofFn w := by
      apply List.ext_getElem
      · simp
      · intro n h1 h2
        simp
    rw [hlist, dotList_ofFn_eq_sum] at hcheck
    exact hcheck
  | succ k ih =>
    intro hk rem w hcheck hsum
    let idx : Fin m := ⟨k, by omega⟩
    let val : ℤ := ∑ j : Fin m, U idx j * w j
    let term : ℕ := c idx * val.natAbs * val.natAbs
    have hsplit :
        (∑ i : Fin m, if i.val < k + 1 then
            c i * (∑ j : Fin m, U i j * w j).natAbs * (∑ j : Fin m, U i j * w j).natAbs
          else 0) =
        term +
        (∑ i : Fin m, if i.val < k then
            c i * (∑ j : Fin m, U i j * w j).natAbs * (∑ j : Fin m, U i j * w j).natAbs
          else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
      have hhead : (if idx.val < k + 1 then
          c idx * (∑ j : Fin m, U idx j * w j).natAbs * (∑ j : Fin m, U idx j * w j).natAbs
        else 0) = term := by simp [idx, term, val]
      rw [hhead]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
      have hzero : (if idx.val < k then
          c idx * (∑ j : Fin m, U idx j * w j).natAbs * (∑ j : Fin m, U idx j * w j).natAbs
        else 0) = 0 := by simp [idx]
      rw [hzero, zero_add]
      apply Finset.sum_congr rfl
      intro i hi
      have hine : i.val ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hiff : i.val < k + 1 ↔ i.val < k := by omega
      simp [hiff]
    have hterm_le : term ≤ rem := by omega
    have hval_eq : U idx idx * w idx +
        upperShift U idx (k + 1)
          (List.ofFn fun i : Fin (m - (k + 1)) => w ⟨k + 1 + i.val, by omega⟩) = val :=
      tail_sum_eq_row_eval U hU_upper w idx
    have hterm_le' :
        c idx * (U idx idx * w idx + upperShift U idx (k + 1)
          (List.ofFn fun i : Fin (m - (k + 1)) => w ⟨k + 1 + i.val, by omega⟩)).natAbs *
          (U idx idx * w idx + upperShift U idx (k + 1)
          (List.ofFn fun i : Fin (m - (k + 1)) => w ⟨k + 1 + i.val, by omega⟩)).natAbs ≤ rem := by
      rw [hval_eq]; exact hterm_le
    have hbounds := int_bounds_of_sq_le (hc idx) (hU_diag idx) hterm_le'
    simp only [checkTail] at hcheck
    dsimp only at hbounds hcheck
    have hnot_lt : ¬ ((↑(Nat.sqrt (rem / c idx)) -
        upperShift U idx (k + 1) (List.ofFn fun i : Fin (m - (k + 1)) => w ⟨k + 1 + i.val, by omega⟩)) /
        U idx idx <
        -((↑(Nat.sqrt (rem / c idx)) +
        upperShift U idx (k + 1) (List.ofFn fun i : Fin (m - (k + 1)) => w ⟨k + 1 + i.val, by omega⟩)) /
        U idx idx)) := by
      linarith [hbounds.1, hbounds.2]
    rw [if_neg hnot_lt] at hcheck
    have hhi_lo : w idx <
        -((↑(Nat.sqrt (rem / c idx)) +
          upperShift U idx (k + 1) (List.ofFn fun i : Fin (m - (k + 1)) => w ⟨k + 1 + i.val, by omega⟩)) /
          U idx idx) +
        (((↑(Nat.sqrt (rem / c idx)) -
          upperShift U idx (k + 1) (List.ofFn fun i : Fin (m - (k + 1)) => w ⟨k + 1 + i.val, by omega⟩)) /
          U idx idx -
        -((↑(Nat.sqrt (rem / c idx)) +
          upperShift U idx (k + 1) (List.ofFn fun i : Fin (m - (k + 1)) => w ⟨k + 1 + i.val, by omega⟩)) /
          U idx idx)).toNat + 1 : ℕ) := by
      have hge0 : 0 ≤ (↑(Nat.sqrt (rem / c idx)) -
          upperShift U idx (k + 1) (List.ofFn fun i : Fin (m - (k + 1)) => w ⟨k + 1 + i.val, by omega⟩)) /
          U idx idx -
        -((↑(Nat.sqrt (rem / c idx)) +
          upperShift U idx (k + 1) (List.ofFn fun i : Fin (m - (k + 1)) => w ⟨k + 1 + i.val, by omega⟩)) /
          U idx idx) := by linarith [hbounds.1, hbounds.2]
      push_cast
      rw [Int.toNat_of_nonneg hge0]
      linarith [hbounds.2]
    have hstep := allRangeInt_eq_true hcheck (w idx) hbounds.1 hhi_lo
    rw [hval_eq] at hstep
    rw [dif_pos hterm_le] at hstep
    have hcons := tail_list_cons w k hk
    change checkTail c U (List.ofFn vTilde) k (by omega) (rem - term)
      (w idx :: List.ofFn fun i : Fin (m - (k + 1)) => w ⟨k + 1 + i.val, by omega⟩) = true at hstep
    rw [hcons] at hstep
    exact ih (by omega) (rem - term) w hstep (by omega)

/-- **Soundness of `checkShortVectors`**: if the kernel-decidable integer `LDL^T` checker
returns `true`, then every `w : Fin m → ℤ` with `wᵀ G_red w = 2` satisfies `∑ j, w j * vTilde j = 0`. -/
theorem checkShortVectors_sound {m : ℕ}
    (G_red : Fin m → Fin m → ℤ)
    (M : ℕ) (c : Fin m → ℕ) (U : Fin m → Fin m → ℤ) (vTilde : Fin m → ℤ)
    (hc : ∀ k, 0 < c k)
    (hU_diag : ∀ k, 0 < U k k)
    (hU_upper : ∀ k j : Fin m, j < k → U k j = 0)
    (hdecomp : ∀ i j : Fin m, (M : ℤ) * G_red i j = ∑ k : Fin m, (c k : ℤ) * U k i * U k j)
    (hcheck : checkShortVectors M c U vTilde = true) :
    ∀ w : Fin m → ℤ,
      (∑ i : Fin m, ∑ j : Fin m, w i * G_red i j * w j) = 2 →
      (∑ j : Fin m, w j * vTilde j) = 0 := by
  intro w hw2
  have hsum_int :
      (∑ k : Fin m, (c k : ℤ) * (∑ j : Fin m, U k j * w j) ^ 2) = (2 * M : ℤ) := by
    calc
      (∑ k : Fin m, (c k : ℤ) * (∑ j : Fin m, U k j * w j) ^ 2)
          = ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m,
              w i * ((c k : ℤ) * U k i * U k j) * w j := by
            apply Finset.sum_congr rfl
            intro k _
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = ∑ i : Fin m, ∑ j : Fin m,
            w i * (∑ k : Fin m, (c k : ℤ) * U k i * U k j) * w j := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i : Fin m, ∑ j : Fin m, w i * ((M : ℤ) * G_red i j) * w j := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            rw [hdecomp i j]
      _ = (M : ℤ) * (∑ i : Fin m, ∑ j : Fin m, w i * G_red i j * w j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = (2 * M : ℤ) := by rw [hw2]; ring
  have hsum_nat :
      (∑ i : Fin m, if i.val < m then
          c i * (∑ j : Fin m, U i j * w j).natAbs * (∑ j : Fin m, U i j * w j).natAbs
        else 0) = 2 * M := by
    apply Int.ofNat.inj
    change ((∑ i : Fin m, if i.val < m then
        c i * (∑ j : Fin m, U i j * w j).natAbs * (∑ j : Fin m, U i j * w j).natAbs
      else 0 : ℕ) : ℤ) = ((2 * M : ℕ) : ℤ)
    push_cast
    rw [← hsum_int]
    apply Finset.sum_congr rfl
    intro k _
    rw [if_pos k.isLt]
    rw [mul_assoc, ← sq, sq_abs]
  have hnil : (List.ofFn fun i : Fin (m - m) => w ⟨m + i.val, by omega⟩) = [] := by
    simp
  exact checkTail_sound c hc U hU_diag hU_upper vTilde m le_rfl (2 * M) w
    (hnil ▸ hcheck) hsum_nat

/-- Purely computable integer bilinear pairing `xᵀ G y` for fast kernel `decide`. -/
def intPair {n : ℕ} (G : Fin n → Fin n → ℤ) (x y : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * G i j * y j

/-- A complete, kernel-decidable integer certificate for Vinberg's horoball cusp criterion
on `(ℤ^n, G)` (`n ≥ 3`). Every field is decidable by pure kernel `decide` (no `native_decide`). -/
structure HoroballCert (n : ℕ) where
  hn : 3 ≤ n
  G : Matrix (Fin n) (Fin n) ℤ
  G_symm_entry : ∀ i j : Fin n, G j i = G i j
  U_basis : Matrix (Fin n) (Fin n) ℤ
  U_inv : Matrix (Fin n) (Fin n) ℤ
  U_mul_inv_entry : ∀ i j : Fin n, (∑ k : Fin n, U_basis i k * U_inv k j) = if i = j then 1 else 0
  -- Column 0 is isotropic u, cols 1..n-2 are b_0..b_{n-3} ⊥ u, col n-1 is e_* with Q(u, e_*) ≠ 0
  u_iso_int : intPair G (fun i => U_basis i ⟨0, by omega⟩) (fun i => U_basis i ⟨0, by omega⟩) = 0
  b_orth_int : ∀ k : Fin (n - 2),
    intPair G (fun i => U_basis i ⟨0, by omega⟩)
      (fun i => U_basis i ⟨k.val + 1, by omega⟩) = 0
  estar_ne_int :
    intPair G (fun i => U_basis i ⟨0, by omega⟩)
      (fun i => U_basis i ⟨n - 1, by omega⟩) ≠ 0
  -- Reduced positive-definite Gram matrix G_red = -(b_iᵀ G b_j) and its integer LDL^T
  G_red : Fin (n - 2) → Fin (n - 2) → ℤ
  G_red_eq_int : ∀ a b : Fin (n - 2),
    G_red a b = -intPair G
      (fun i => U_basis i ⟨a.val + 1, by omega⟩)
      (fun i => U_basis i ⟨b.val + 1, by omega⟩)
  M : ℕ
  M_pos : 0 < M
  c : Fin (n - 2) → ℕ
  c_pos : ∀ k, 0 < c k
  U_tri : Fin (n - 2) → Fin (n - 2) → ℤ
  U_tri_diag : ∀ k, 0 < U_tri k k
  U_tri_upper : ∀ k j : Fin (n - 2), j < k → U_tri k j = 0
  ldlt_eq : ∀ i j : Fin (n - 2),
    (M : ℤ) * G_red i j = ∑ k : Fin (n - 2), (c k : ℤ) * U_tri k i * U_tri k j
  -- Nonzero orthogonal witness v in the b-coordinates
  v_coords : Fin (n - 2) → ℤ
  v_ne : ∃ k : Fin (n - 2), v_coords k ≠ 0
  v_tilde : Fin (n - 2) → ℤ
  v_tilde_eq : ∀ j : Fin (n - 2), v_tilde j = ∑ k : Fin (n - 2), G_red j k * v_coords k
  short_check : checkShortVectors M c U_tri v_tilde = true

/-- Purely computable integer matrix multiplication for fast kernel `decide`. -/
def intMatMul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => ∑ k : Fin n, A i k * B k j

/-- Purely computable integer identity matrix. -/
def intMatOne (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then 1 else 0

/-- Purely computable integer matrix power. -/
def intMatPow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℕ → Matrix (Fin n) (Fin n) ℤ
  | 0 => intMatOne n
  | k + 1 => intMatMul A (intMatPow A k)

/-- Purely computable integer reflection matrix `s_r(z) = z + (zᵀ G r) r`. -/
def intReflMat {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (r : Fin n → ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (if i = j then 1 else 0) + r i * ∑ k : Fin n, G j k * r k

/-- Purely computable product of reflection matrices for a list of roots. -/
def intReflProd {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) :
    List (Fin n → ℤ) → Matrix (Fin n) (Fin n) ℤ
  | [] => intMatOne n
  | r :: rs => intMatMul (intReflMat G r) (intReflProd G rs)

/-- Complete kernel-decidable certificate combining a `HoroballCert n` with explicit
integer matrices `X_mat`, `U_mat` and a list of `(-2)`-roots `roots` conjugating `U` to `X U X⁻¹`. -/
structure ReflPathCert (n : ℕ) where
  cusp : HoroballCert n
  X_mat : Matrix (Fin n) (Fin n) ℤ
  U_mat : Matrix (Fin n) (Fin n) ℤ
  X_ord : ℕ
  X_ord_pos : 0 < X_ord
  X_isom : ∀ i j : Fin n, intMatMul (intMatMul X_mat.transpose cusp.G) X_mat i j = cusp.G i j
  U_isom : ∀ i j : Fin n, intMatMul (intMatMul U_mat.transpose cusp.G) U_mat i j = cusp.G i j
  X_pow_one : ∀ i j : Fin n, intMatPow X_mat X_ord i j = intMatOne n i j
  U_sq_one : ∀ i j : Fin n, intMatMul U_mat U_mat i j = intMatOne n i j
  roots : List (Fin n → ℤ)
  roots_norm : ∀ r ∈ roots, intPair cusp.G r r = -2
  conj_eq :
    let S := intReflProd cusp.G roots
    let X_inv := intMatPow X_mat (X_ord - 1)
    ∀ i j : Fin n,
      intMatMul S U_mat i j =
        intMatMul (intMatMul (intMatMul X_mat U_mat) X_inv) S i j

end ShortVectorChecker

/-! ### Part 2: General Lorentzian reflection-chamber theory and horoball cusp theorem -/

noncomputable section HoroballGeometry

open LinearMap (BilinForm)

/-- Hyperplane avoidance: a finite collection of nonzero linear functionals on a finite-dimensional
real normed space cannot cover a nonempty open set. -/
theorem exists_mem_open_forall_ne_zero {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L]
    {O : Set L} (hO_open : IsOpen O) (hO_ne : O.Nonempty)
    (H : Finset (L →ₗ[ℝ] ℝ)) (hH : ∀ f ∈ H, f ≠ 0) :
    ∃ z ∈ O, ∀ f ∈ H, f z ≠ 0 := by
  classical
  -- Show each `{z | f z ≠ 0}` is open and dense
  have hopen_dense : ∀ f ∈ H, IsOpen {z : L | f z ≠ 0} ∧ Dense {z : L | f z ≠ 0} := by
    intro f hf
    have hcont : Continuous f := f.continuous_of_finiteDimensional
    refine ⟨isOpen_ne_fun hcont continuous_const, ?_⟩
    rw [Metric.dense_iff]
    intro y ε hε
    by_cases hfy : f y = 0
    · obtain ⟨v, hv⟩ : ∃ v : L, f v ≠ 0 := by
        by_contra! hall; exact hH f hf (LinearMap.ext hall)
      let t : ℝ := ε / (2 * (‖v‖ + 1))
      have ht_pos : 0 < t := div_pos hε (by positivity)
      refine ⟨y + t • v, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le]
        have hlt : ‖v‖ < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
        have h1 : t * ‖v‖ = ε * (‖v‖ / (2 * (‖v‖ + 1))) := by dsimp [t]; ring
        have h2 : ‖v‖ / (2 * (‖v‖ + 1)) < 1 := (div_lt_one (by positivity)).mpr hlt
        nlinarith
      · change f (y + t • v) ≠ 0
        rw [map_add, map_smul, hfy, zero_add, smul_eq_mul]
        exact mul_ne_zero ht_pos.ne' hv
    · exact ⟨y, Metric.mem_ball_self hε, hfy⟩
  -- Finite intersection of open dense sets is open and dense
  have hinter : ∀ S : Finset (L →ₗ[ℝ] ℝ), (∀ f ∈ S, f ≠ 0) →
      IsOpen {z : L | ∀ f ∈ S, f z ≠ 0} ∧ Dense {z : L | ∀ f ∈ S, f z ≠ 0} := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; simp [isOpen_univ, dense_univ]
    | @insert f S hfS ih =>
      intro hall
      have ⟨hSo, hSd⟩ := ih (fun g hg => hall g (Finset.mem_insert_of_mem hg))
      have ⟨hfo, hfd⟩ : IsOpen {z : L | f z ≠ 0} ∧ Dense {z : L | f z ≠ 0} := by
        have hcont : Continuous f := f.continuous_of_finiteDimensional
        refine ⟨isOpen_ne_fun hcont continuous_const, ?_⟩
        rw [Metric.dense_iff]
        intro y ε hε
        by_cases hfy : f y = 0
        · obtain ⟨v, hv⟩ : ∃ v : L, f v ≠ 0 := by
            by_contra! h0; exact hall f (Finset.mem_insert_self _ _) (LinearMap.ext h0)
          let t : ℝ := ε / (2 * (‖v‖ + 1))
          have ht_pos : 0 < t := div_pos hε (by positivity)
          refine ⟨y + t • v, ?_, ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg ht_pos.le]
            have hlt : ‖v‖ < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
            have h1 : t * ‖v‖ = ε * (‖v‖ / (2 * (‖v‖ + 1))) := by dsimp [t]; ring
            have h2 : ‖v‖ / (2 * (‖v‖ + 1)) < 1 := (div_lt_one (by positivity)).mpr hlt
            nlinarith
          · change f (y + t • v) ≠ 0
            rw [map_add, map_smul, hfy, zero_add, smul_eq_mul]
            exact mul_ne_zero ht_pos.ne' hv
        · exact ⟨y, Metric.mem_ball_self hε, hfy⟩
      have heq : {z : L | ∀ g ∈ insert f S, g z ≠ 0} =
          {z : L | f z ≠ 0} ∩ {z : L | ∀ g ∈ S, g z ≠ 0} := by
        ext z; simp [Finset.mem_insert]
      rw [heq]
      exact ⟨hfo.inter hSo, hfd.inter_of_isOpen_left hSd hfo⟩
  have ⟨_, hd⟩ := hinter H hH
  obtain ⟨z, hzH, hzO⟩ := hd.exists_mem_open hO_open hO_ne
  exact ⟨z, hzO, hzH⟩

/-- A `(-2)`-root reflection preserves the open future light cone `‖x.2‖ < x.1`. -/
theorem rootRefl_preserves_futureTimelike {m : ℕ}
    {r x : ℝ × EuclideanSpace ℝ (Fin m)}
    (hr : HGM.Lorentz.quadratic r = -2) (hx : ‖x.2‖ < x.1) :
    let rx := x + HGM.Lorentz.pairing x r • r
    ‖rx.2‖ < rx.1 := by
  intro rx
  have hxq : 0 < HGM.Lorentz.quadratic x := by
    rw [HGM.Lorentz.quadratic_eq]; nlinarith [norm_nonneg x.2]
  have hrxq : HGM.Lorentz.quadratic rx = HGM.Lorentz.quadratic x := by
    simp only [rx, HGM.Lorentz.quadratic, HGM.Lorentz.pairing, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, smul_eq_mul]
    have hr' : r.1 * r.1 - inner ℝ r.2 r.2 = -2 := hr
    have hcomm : inner ℝ r.2 x.2 = inner ℝ x.2 r.2 := real_inner_comm _ _
    rw [hcomm]
    linear_combination (x.1 * r.1 - inner ℝ x.2 r.2) ^ 2 * hr'
  have hpair : HGM.Lorentz.pairing x rx =
      HGM.Lorentz.quadratic x + (HGM.Lorentz.pairing x r) ^ 2 := by
    simp only [rx, HGM.Lorentz.quadratic, HGM.Lorentz.pairing, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, inner_add_right, inner_smul_right, smul_eq_mul]
    ring
  have hpair_pos : 0 < HGM.Lorentz.pairing x rx := by nlinarith [sq_nonneg (HGM.Lorentz.pairing x r)]
  have hx_fut : x ∈ HGM.Lorentz.futureCone := hx.le
  exact HGM.Core.CollarThinness.future_timelike_of_quadratic_pos_pairing_pos
    (hrxq.symm ▸ hxq) hx_fut (by
      have hcomm : HGM.Lorentz.pairing rx x = HGM.Lorentz.pairing x rx := by
        unfold HGM.Lorentz.pairing; rw [mul_comm, real_inner_comm]
      linarith)

/-- Any nonzero vector with `Q(v, v) ≥ 0` cannot change sign on the open future light cone. -/
theorem lorentz_nonneg_constant_sign {m : ℕ} {v z₁ z₂ : ℝ × EuclideanSpace ℝ (Fin m)}
    (hv0 : v ≠ 0) (hvq : 0 ≤ HGM.Lorentz.quadratic v)
    (hz₁ : ‖z₁.2‖ < z₁.1) (hz₂ : ‖z₂.2‖ < z₂.1)
    (h1 : HGM.Lorentz.pairing z₁ v < 0) (h2 : 0 < HGM.Lorentz.pairing z₂ v) : False := by
  rcases (HGM.Lorentz.quadratic_nonneg_iff v).mp hvq with hfut | hneg
  · have hp := HGM.Core.CollarThinness.pairing_pos_of_future_timelike_null hz₁ hfut hv0
    linarith
  · have hp := HGM.Core.CollarThinness.pairing_pos_of_future_timelike_null hz₂ hneg (neg_ne_zero.mpr hv0)
    rw [HGM.Lorentz.pairing_neg_right] at hp
    linarith

/-- Finiteness of integer `(-2)`-roots orthogonal to some point in a uniformly timelike
bounded region `{z | ε ≤ z.1 - ‖z.2‖ ∧ z.1 ≤ M}`. -/
theorem finite_int_roots_meeting_region {n m : ℕ}
    (F : (Fin n → ℝ) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)))
    (ε M : ℝ) (hε : 0 < ε) :
    Set.Finite {r : Fin n → ℤ |
      HGM.Lorentz.quadratic (F (fun i => (r i : ℝ))) = -2 ∧
      ∃ z : ℝ × EuclideanSpace ℝ (Fin m),
        ε ≤ z.1 - ‖z.2‖ ∧ z.1 ≤ M ∧
        HGM.Lorentz.pairing z (F (fun i => (r i : ℝ))) = 0} := by
  -- Use continuity of F.symm (finite-dimensional!) to get an operator norm bound
  let F_inv : (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] (Fin n → ℝ) :=
    F.symm.toLinearMap.toContinuousLinearMap
  obtain ⟨C, hC_nn, hC⟩ := F_inv.bound
  let B_lorentz : ℝ := Real.sqrt (2 * M ^ 2 / ε ^ 2 + 2)
  let B_int : ℕ := Nat.ceil (C * B_lorentz) + 1
  have hsub :
      {r : Fin n → ℤ |
        HGM.Lorentz.quadratic (F (fun i => (r i : ℝ))) = -2 ∧
        ∃ z : ℝ × EuclideanSpace ℝ (Fin m),
          ε ≤ z.1 - ‖z.2‖ ∧ z.1 ≤ M ∧
          HGM.Lorentz.pairing z (F (fun i => (r i : ℝ))) = 0} ⊆
      Set.pi Set.univ (fun _ : Fin n => (Finset.Icc (-(B_int : ℤ)) (B_int : ℤ) : Set ℤ)) := by
    intro r ⟨hrq, z, hzε, hzM, hzr⟩
    set rL := F (fun i => (r i : ℝ))
    have hnorm_sq : ‖rL.2‖ ^ 2 = rL.1 ^ 2 + 2 := by
      have := HGM.Lorentz.quadratic_eq rL; linarith
    have hz1_ge : ε ≤ z.1 := by linarith [norm_nonneg z.2]
    have hz_diff_nn : 0 ≤ z.1 - ε := by linarith
    have hinner : z.1 * rL.1 = inner ℝ z.2 rL.2 := by
      unfold HGM.Lorentz.pairing at hzr; linarith
    have hcs : z.1 * |rL.1| ≤ (z.1 - ε) * ‖rL.2‖ := by
      have h1 : |z.1 * rL.1| = z.1 * |rL.1| := by rw [abs_mul, abs_of_pos (by linarith)]
      rw [← h1, hinner]
      exact (abs_real_inner_le_norm z.2 rL.2).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg rL.2))
    have hsq1 : z.1 ^ 2 * rL.1 ^ 2 ≤ (z.1 - ε) ^ 2 * (rL.1 ^ 2 + 2) := by
      have hlhs : (z.1 * |rL.1|) ^ 2 = z.1 ^ 2 * rL.1 ^ 2 := by rw [mul_pow, sq_abs]
      have hrhs : ((z.1 - ε) * ‖rL.2‖) ^ 2 = (z.1 - ε) ^ 2 * (rL.1 ^ 2 + 2) := by
        rw [mul_pow, hnorm_sq]
      rw [← hlhs, ← hrhs]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) (abs_nonneg _)) hcs 2
    have hbound_r1 : rL.1 ^ 2 ≤ 2 * M ^ 2 / ε ^ 2 := by
      have h1 : ε * (2 * z.1 - ε) * rL.1 ^ 2 ≤ 2 * (z.1 - ε) ^ 2 := by nlinarith
      have hε_le : ε ^ 2 ≤ ε * (2 * z.1 - ε) := by nlinarith
      have h2 : ε ^ 2 * rL.1 ^ 2 ≤ ε * (2 * z.1 - ε) * rL.1 ^ 2 :=
        mul_le_mul_of_nonneg_right hε_le (sq_nonneg rL.1)
      have h3 : (z.1 - ε) ^ 2 ≤ M ^ 2 := by nlinarith
      have h4 : ε ^ 2 * rL.1 ^ 2 ≤ 2 * M ^ 2 := by linarith
      exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by linarith)
    have hrL_norm : ‖rL‖ ≤ B_lorentz := by
      rw [Prod.norm_def, max_le_iff]
      have h1 : ‖rL.1‖ ^ 2 ≤ 2 * M ^ 2 / ε ^ 2 + 2 := by
        rw [Real.norm_eq_abs, sq_abs]; linarith
      have h2 : ‖rL.2‖ ^ 2 ≤ 2 * M ^ 2 / ε ^ 2 + 2 := by linarith
      constructor
      · exact Real.le_sqrt_of_sq_le h1
      · exact Real.le_sqrt_of_sq_le h2
    have hcoord_le : ∀ i : Fin n, |(r i : ℝ)| ≤ (B_int : ℝ) := by
      intro i
      have hfi : (fun j => (r j : ℝ)) = F_inv rL := by
        change (fun j => (r j : ℝ)) = F.symm (F (fun j => (r j : ℝ)))
        rw [F.symm_apply_apply]
      have hni : ‖(r i : ℝ)‖ ≤ ‖(fun j => (r j : ℝ))‖ := norm_le_pi_norm (fun j => (r j : ℝ)) i
      have h1 : |(r i : ℝ)| ≤ C * ‖rL‖ := by
        rw [← Real.norm_eq_abs]
        exact hni.trans (hfi ▸ hC rL)
      have h2 : C * ‖rL‖ ≤ C * B_lorentz := mul_le_mul_of_nonneg_left hrL_norm hC_nn.le
      have h3 : C * B_lorentz ≤ (Nat.ceil (C * B_lorentz) : ℝ) := Nat.le_ceil _
      have h4 : (Nat.ceil (C * B_lorentz) : ℝ) ≤ (B_int : ℝ) := by
        dsimp [B_int]; push_cast; linarith
      linarith
    intro i _
    rw [Finset.mem_coe, Finset.mem_Icc]
    have hci : -(B_int : ℝ) ≤ (r i : ℝ) ∧ (r i : ℝ) ≤ (B_int : ℝ) := abs_le.mp (hcoord_le i)
    exact ⟨by exact_mod_cast hci.1, by exact_mod_cast hci.2⟩
  exact (Set.Finite.pi (fun _ : Fin n => Finset.finite_toSet _)).subset hsub

/-! ### Part 3: Unconditional Vinberg Horoball Cusp Theorem on `(ℤ^n, G)` -/

section LatticeHoroball

/-- Bilinear form on `Fin n → R` induced by a matrix `G : Matrix (Fin n) (Fin n) ℤ`. -/
def matBilin {n : ℕ} (R : Type*) [CommRing R] (G : Matrix (Fin n) (Fin n) ℤ) :
    BilinForm R (Fin n → R) :=
  Matrix.toBilin' (G.map (Int.castRingHom R))

@[simp] theorem matBilin_apply {n : ℕ} (R : Type*) [CommRing R] (G : Matrix (Fin n) (Fin n) ℤ)
    (x y : Fin n → R) :
    matBilin R G x y = ∑ i : Fin n, ∑ j : Fin n, x i * (G i j : R) * y j := by
  simp only [matBilin, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec,
    Matrix.map_apply, eq_intCast, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem matBilin_isSymm {n : ℕ} (R : Type*) [CommRing R] {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : G.transpose = G) : (matBilin R G).IsSymm := by
  refine ⟨fun x y => ?_⟩
  simp only [matBilin_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hij : G j i = G i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i j) hG
  rw [hij]; ring

/-- Cast an integer vector `Fin n → ℤ` to `Fin n → ℚ` or `Fin n → ℝ`. -/
def castVec {n : ℕ} (R : Type*) [Ring R] (x : Fin n → ℤ) : Fin n → R := fun i => (x i : R)

/-- The standard integer coordinate lattice `ℤ^n ⊆ ℚ^n`. -/
def stdIntLattice (n : ℕ) : Submodule ℤ (Fin n → ℚ) where
  carrier := {x | ∀ i, ∃ z : ℤ, (z : ℚ) = x i}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := fun hx hy i => by
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by push_cast; rw [ha, hb]; rfl⟩
  smul_mem' := fun c _ hx i => by
    obtain ⟨a, ha⟩ := hx i
    exact ⟨c * a, by push_cast; rw [ha]; rfl⟩

/-- The integral orthogonal group `O(ℤ^n, G)` as `integralFormGroup`. -/
abbrev IntOrthGroup {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) :
    Subgroup ((Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) :=
  HGM.integralFormGroup (matBilin ℚ G) (stdIntLattice n)

/-- Reflection in an integral `(-2)`-root `r : Fin n → ℤ` as an element of `O(ℤ^n, G)`. -/
def intRootRefl {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.transpose = G)
    (r : Fin n → ℤ) (hr : matBilin ℤ G r r = -2) : IntOrthGroup G := by
  have hQ : (matBilin ℚ G).IsSymm := matBilin_isSymm ℚ hG
  have hrQ : matBilin ℚ G (castVec ℚ r) (castVec ℚ r) = -2 := by
    have h1 : (matBilin ℤ G r r : ℚ) = matBilin ℚ G (castVec ℚ r) (castVec ℚ r) := by
      simp [matBilin_apply, castVec]
    rw [← h1, hr]; norm_num
  let f : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    LinearMap.id + ((matBilin ℚ G).flip (castVec ℚ r)).smulRight (castVec ℚ r)
  have hinv : Function.Involutive f := by
    intro x
    change (x + matBilin ℚ G x (castVec ℚ r) • castVec ℚ r) +
      matBilin ℚ G (x + matBilin ℚ G x (castVec ℚ r) • castVec ℚ r) (castVec ℚ r) •
        castVec ℚ r = x
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hrQ, smul_eq_mul]
    rw [add_assoc, ← add_smul]
    have h0 : matBilin ℚ G x (castVec ℚ r) +
        (matBilin ℚ G x (castVec ℚ r) + matBilin ℚ G x (castVec ℚ r) * -2) = 0 := by ring
    rw [h0, zero_smul, add_zero]
  let e : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) := LinearEquiv.ofInvolutive f hinv
  have hisom : ∀ x y, matBilin ℚ G (e x) (e y) = matBilin ℚ G x y := by
    intro x y
    change matBilin ℚ G (x + matBilin ℚ G x (castVec ℚ r) • castVec ℚ r)
      (y + matBilin ℚ G y (castVec ℚ r) • castVec ℚ r) = matBilin ℚ G x y
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hrQ, smul_eq_mul,
      hQ.eq (castVec ℚ r) y]
    ring
  have hlat_fwd : ∀ x ∈ stdIntLattice n, e x ∈ stdIntLattice n := by
    intro x hx
    choose z hz using hx
    have hx_eq : x = castVec ℚ z := funext fun i => (hz i).symm
    have hpair_int : ∃ k : ℤ, (k : ℚ) = matBilin ℚ G x (castVec ℚ r) := by
      refine ⟨matBilin ℤ G z r, ?_⟩
      simp [hx_eq, matBilin_apply, castVec]
    obtain ⟨k, hk⟩ := hpair_int
    intro i
    refine ⟨z i + k * r i, ?_⟩
    change ((z i + k * r i : ℤ) : ℚ) = x i + matBilin ℚ G x (castVec ℚ r) * (r i : ℚ)
    push_cast
    rw [hz i, hk]
  refine ⟨e, hisom, fun x => ⟨fun hex => ?_, hlat_fwd x⟩⟩
  have h := hlat_fwd (e x) hex
  rwa [show e (e x) = x from hinv x] at h

/-- The `(-2)`-reflection subgroup `R_{-2}(L) ≤ O(ℤ^n, G)`. -/
def reflSubgroup {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.transpose = G) :
    Subgroup (IntOrthGroup G) :=
  Subgroup.closure {g : IntOrthGroup G |
    ∃ (r : Fin n → ℤ) (hr : matBilin ℤ G r r = -2), g = intRootRefl hG r hr}

namespace HoroballCert

variable {n : ℕ} (C : HoroballCert n)

theorem matBilin_int_eq_intPair (x y : Fin n → ℤ) :
    matBilin ℤ C.G x y = intPair C.G x y := by
  simp [matBilin_apply, intPair]

theorem G_symm : C.G.transpose = C.G := by
  ext i j; exact C.G_symm_entry i j

theorem U_mul_inv : C.U_basis * C.U_inv = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using C.U_mul_inv_entry i j

/-- The isotropic vector `u` (column `0` of `U_basis`). -/
def uVec : Fin n → ℤ := fun i => C.U_basis i ⟨0, by have := C.hn; omega⟩

/-- The `k`-th orthogonal basis vector `b_k` (column `k + 1` of `U_basis`). -/
def bVec (k : Fin (n - 2)) : Fin n → ℤ :=
  fun i => C.U_basis i ⟨k.val + 1, by have := C.hn; omega⟩

/-- The complementary basis vector `e_*` (column `n - 1` of `U_basis`). -/
def eStarVec : Fin n → ℤ := fun i => C.U_basis i ⟨n - 1, by have := C.hn; omega⟩

theorem u_iso : matBilin ℤ C.G C.uVec C.uVec = 0 := by
  rw [C.matBilin_int_eq_intPair]; exact C.u_iso_int

theorem b_orth (k : Fin (n - 2)) : matBilin ℤ C.G C.uVec (C.bVec k) = 0 := by
  rw [C.matBilin_int_eq_intPair]; exact C.b_orth_int k

theorem estar_ne : matBilin ℤ C.G C.uVec C.eStarVec ≠ 0 := by
  rw [C.matBilin_int_eq_intPair]; exact C.estar_ne_int

theorem G_red_eq (a b : Fin (n - 2)) :
    C.G_red a b = -matBilin ℤ C.G (C.bVec a) (C.bVec b) := by
  rw [C.matBilin_int_eq_intPair]; exact C.G_red_eq_int a b

/-- The rational hyperbolic partner `v₀` with `Q(u, v₀) = 1`, `Q(v₀, v₀) = 0`. -/
def v0Rat : Fin n → ℚ :=
  let d : ℚ := (matBilin ℤ C.G C.uVec C.eStarVec : ℚ)
  let x : Fin n → ℚ := d⁻¹ • castVec ℚ C.eStarVec
  HGM.hyperbolicPartner (matBilin ℚ C.G) (castVec ℚ C.uVec) x

theorem matBilin_cast {R : Type*} [CommRing R] (x y : Fin n → ℤ) :
    matBilin R C.G (castVec R x) (castVec R y) = (matBilin ℤ C.G x y : R) := by
  simp [matBilin_apply, castVec]

theorem uVec_iso_rat : matBilin ℚ C.G (castVec ℚ C.uVec) (castVec ℚ C.uVec) = 0 := by
  rw [C.matBilin_cast, C.u_iso, Int.cast_zero]

theorem v0Rat_pair : matBilin ℚ C.G (castVec ℚ C.uVec) C.v0Rat = 1 := by
  unfold v0Rat
  have hd : (matBilin ℤ C.G C.uVec C.eStarVec : ℚ) ≠ 0 := Int.cast_ne_zero.mpr C.estar_ne
  apply HGM.hyperbolicPartner_pair (matBilin ℚ C.G) (castVec ℚ C.uVec) _ C.uVec_iso_rat
  simp only [BilinForm.smul_right, C.matBilin_cast]
  exact inv_mul_cancel₀ hd

theorem v0Rat_iso : matBilin ℚ C.G C.v0Rat C.v0Rat = 0 := by
  unfold v0Rat
  have hd : (matBilin ℤ C.G C.uVec C.eStarVec : ℚ) ≠ 0 := Int.cast_ne_zero.mpr C.estar_ne
  apply HGM.hyperbolicPartner_isotropic (matBilin ℚ C.G) (matBilin_isSymm ℚ C.G_symm)
    (castVec ℚ C.uVec) _ C.uVec_iso_rat
  simp only [BilinForm.smul_right, C.matBilin_cast]
  exact inv_mul_cancel₀ hd

/-- Projected basis vectors `b̃_k = b_k - Q(v₀, b_k) u ∈ ⟨u, v₀⟩^⊥`. -/
def bPerpRat (k : Fin (n - 2)) : Fin n → ℚ :=
  castVec ℚ (C.bVec k) - matBilin ℚ C.G C.v0Rat (castVec ℚ (C.bVec k)) • castVec ℚ C.uVec

theorem bPerpRat_orth_u (k : Fin (n - 2)) :
    matBilin ℚ C.G (castVec ℚ C.uVec) (C.bPerpRat k) = 0 := by
  simp only [bPerpRat, BilinForm.sub_right, BilinForm.smul_right, C.matBilin_cast,
    C.b_orth k, C.u_iso, Int.cast_zero, mul_zero, sub_self]

theorem bPerpRat_orth_v0 (k : Fin (n - 2)) :
    matBilin ℚ C.G C.v0Rat (C.bPerpRat k) = 0 := by
  have hsym := matBilin_isSymm ℚ C.G_symm
  simp only [bPerpRat, BilinForm.sub_right, BilinForm.smul_right, hsym.eq C.v0Rat (castVec ℚ C.uVec),
    C.v0Rat_pair, mul_one, sub_self]

theorem bPerpRat_gram (a b : Fin (n - 2)) :
    matBilin ℚ C.G (C.bPerpRat a) (C.bPerpRat b) = -(C.G_red a b : ℚ) := by
  have hsymZ := matBilin_isSymm ℤ C.G_symm
  simp only [bPerpRat, BilinForm.sub_left, BilinForm.sub_right, BilinForm.smul_left,
    BilinForm.smul_right, C.matBilin_cast, hsymZ.eq (C.bVec a) C.uVec, C.b_orth,
    C.u_iso, Int.cast_zero, mul_zero, sub_zero, C.G_red_eq a b, Int.cast_neg, neg_neg]

/-- Upper-triangular map `y ↦ (√(c_k/M) ∑_j U_tri k j y_j)_k` certifying positive definiteness
of `G_red` over `ℝ`. -/
def choleskyMap : (Fin (n - 2) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - 2)) where
  toFun y := WithLp.toLp 2 fun k =>
    Real.sqrt ((C.c k : ℝ) / (C.M : ℝ)) * ∑ j : Fin (n - 2), (C.U_tri k j : ℝ) * y j
  map_add' x y := by
    ext k
    simp only [PiLp.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext k
    simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have : ∀ j : Fin (n - 2), (C.U_tri k j : ℝ) * (r * x j) = r * ((C.U_tri k j : ℝ) * x j) := by
      intro j; ring
    simp_rw [this, ← Finset.mul_sum]; ring

theorem choleskyMap_inner (x y : Fin (n - 2) → ℝ) :
    inner ℝ (C.choleskyMap x) (C.choleskyMap y) =
      ∑ i : Fin (n - 2), ∑ j : Fin (n - 2), x i * (C.G_red i j : ℝ) * y j := by
  have hMpos : (0 : ℝ) < (C.M : ℝ) := Nat.cast_pos.mpr C.M_pos
  rw [PiLp.inner_apply]
  have hterm : ∀ k : Fin (n - 2),
      inner ℝ (C.choleskyMap x k) (C.choleskyMap y k) =
        ((C.c k : ℝ) / (C.M : ℝ)) *
          (∑ i : Fin (n - 2), (C.U_tri k i : ℝ) * x i) *
          (∑ j : Fin (n - 2), (C.U_tri k j : ℝ) * y j) := by
    intro k
    have hc_nn : 0 ≤ (C.c k : ℝ) / (C.M : ℝ) := div_nonneg (Nat.cast_nonneg _) hMpos.le
    simp only [choleskyMap, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial]
    have hsq : Real.sqrt ((C.c k : ℝ) / (C.M : ℝ)) * Real.sqrt ((C.c k : ℝ) / (C.M : ℝ)) =
        (C.c k : ℝ) / (C.M : ℝ) := Real.mul_self_sqrt hc_nn
    linear_combination (∑ i : Fin (n - 2), (C.U_tri k i : ℝ) * x i) *
      (∑ j : Fin (n - 2), (C.U_tri k j : ℝ) * y j) * hsq
  simp_rw [hterm]
  have hM_ne : (C.M : ℝ) ≠ 0 := hMpos.ne'
  apply mul_left_cancel₀ hM_ne
  rw [Finset.mul_sum, Finset.mul_sum]
  calc
    ∑ k : Fin (n - 2), (C.M : ℝ) * (((C.c k : ℝ) / (C.M : ℝ)) *
        (∑ i : Fin (n - 2), (C.U_tri k i : ℝ) * x i) *
        (∑ j : Fin (n - 2), (C.U_tri k j : ℝ) * y j))
        = ∑ k : Fin (n - 2), ∑ i : Fin (n - 2), ∑ j : Fin (n - 2),
            x i * ((C.c k : ℝ) * (C.U_tri k i : ℝ) * (C.U_tri k j : ℝ)) * y j := by
          apply Finset.sum_congr rfl
          intro k _
          have hcancel : (C.M : ℝ) * ((C.c k : ℝ) / (C.M : ℝ)) = (C.c k : ℝ) :=
            mul_div_cancel₀ _ hM_ne
          rw [← mul_assoc, ← mul_assoc, hcancel]
          conv_lhs => arg 1; rw [Finset.mul_sum]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = ∑ i : Fin (n - 2), ∑ j : Fin (n - 2),
          x i * (∑ k : Fin (n - 2), (C.c k : ℝ) * (C.U_tri k i : ℝ) * (C.U_tri k j : ℝ)) * y j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i : Fin (n - 2), (C.M : ℝ) * ∑ j : Fin (n - 2), x i * (C.G_red i j : ℝ) * y j := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          have hld : ((C.M : ℝ) * (C.G_red i j : ℝ)) =
              ∑ k : Fin (n - 2), (C.c k : ℝ) * (C.U_tri k i : ℝ) * (C.U_tri k j : ℝ) := by
            have := congrArg (Int.cast (R := ℝ)) (C.ldlt_eq i j)
            simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sum] using this
          rw [← hld]; ring

theorem choleskyMap_injective : Function.Injective C.choleskyMap := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  -- Back-substitution from k = (n - 2) - 1 down to 0
  have hall : ∀ d : ℕ, ∀ k : Fin (n - 2), (n - 2) - k.val ≤ d → y k = 0 := by
    intro d
    induction d with
    | zero => intro k hk; omega
    | succ d ih =>
      intro k hk
      have hrow : Real.sqrt ((C.c k : ℝ) / (C.M : ℝ)) *
          ∑ j : Fin (n - 2), (C.U_tri k j : ℝ) * y j = 0 := by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin (n - 2)) => z k) hy
        simpa [choleskyMap] using this
      have hsqrt_pos : 0 < Real.sqrt ((C.c k : ℝ) / (C.M : ℝ)) :=
        Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (C.c_pos k)) (Nat.cast_pos.mpr C.M_pos))
      have hsum0 : ∑ j : Fin (n - 2), (C.U_tri k j : ℝ) * y j = 0 :=
        (mul_eq_zero.mp hrow).resolve_left hsqrt_pos.ne'
      have hsingle : (C.U_tri k k : ℝ) * y k = 0 := by
        rw [← hsum0]
        symm
        rw [Finset.sum_eq_single k]
        · intro j _ hjk
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · rw [C.U_tri_upper k j hlt, Int.cast_zero, zero_mul]
          · rw [ih j (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_univ k)).elim
      have hdiag : (C.U_tri k k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (C.U_tri_diag k).ne'
      exact (mul_eq_zero.mp hsingle).resolve_left hdiag
  ext k
  exact hall (n - 2) k (by omega)

/-- The invertible Cholesky equivalence `(Fin (n - 2) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n - 2))`. -/
def choleskyEquiv : (Fin (n - 2) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n - 2)) :=
  LinearEquiv.ofInjective C.choleskyMap C.choleskyMap_injective |>.trans
    (LinearEquiv.ofTop _ (by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj C.choleskyMap_injective]
      simp))

/-- Every `r ∈ ℤ^n` with `Q(r, u) = 0` decomposes as `z₀ u + ∑ w_k b_k` with EXACT integers `w_k`. -/
theorem int_perp_decomp (r : Fin n → ℤ) (hr : matBilin ℤ C.G r C.uVec = 0) :
    ∃ (z0 : ℤ) (w : Fin (n - 2) → ℤ),
      r = z0 • C.uVec + ∑ k : Fin (n - 2), w k • C.bVec k := by
  have hn := C.hn
  let z : Fin n → ℤ := C.U_inv.mulVec r
  have hr_eq : r = C.U_basis.mulVec z := by
    simp only [z, Matrix.mulVec_mulVec, C.U_mul_inv, Matrix.one_mulVec]
  have hcol : r = ∑ j : Fin n, z j • (fun i => C.U_basis i j) := by
    ext i
    rw [hr_eq, Matrix.mulVec, dotProduct]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _; ring
  -- Show z (n - 1) = 0 by pairing with uVec
  have hlast : z ⟨n - 1, by omega⟩ = 0 := by
    have hpair : matBilin ℤ C.G r C.uVec =
        z ⟨n - 1, by omega⟩ * matBilin ℤ C.G C.uVec C.eStarVec := by
      have hsym := matBilin_isSymm ℤ C.G_symm
      rw [hcol, map_sum, LinearMap.sum_apply]
      rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
      · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hsym.eq _ C.uVec]
        rfl
      · intro j _ hne
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hsym.eq _ C.uVec]
        by_cases hj0 : j.val = 0
        · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj]; change z _ * matBilin ℤ C.G C.uVec C.uVec = 0; rw [C.u_iso, mul_zero]
        · have hjlt : j.val - 1 < n - 2 := by
            have : j.val ≠ n - 1 := fun h => hne (Fin.ext h)
            omega
          let k : Fin (n - 2) := ⟨j.val - 1, hjlt⟩
          have hj : j = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hj]; change z _ * matBilin ℤ C.G C.uVec (C.bVec k) = 0; rw [C.b_orth k, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hr] at hpair
    exact (mul_eq_zero.mp hpair.symm).resolve_right C.estar_ne
  refine ⟨z ⟨0, by omega⟩, fun k => z ⟨k.val + 1, by omega⟩, ?_⟩
  rw [hcol]
  -- Split Fin n into 0, 1..n-2, and n-1
  have hsplit : (∑ j : Fin n, z j • (fun i => C.U_basis i j)) =
      z ⟨0, by omega⟩ • C.uVec +
      (∑ k : Fin (n - 2), z ⟨k.val + 1, by omega⟩ • C.bVec k) +
      z ⟨n - 1, by omega⟩ • C.eStarVec := by
    let S0 : Finset (Fin n) := {⟨0, by omega⟩}
    let Slast : Finset (Fin n) := {⟨n - 1, by omega⟩}
    let Smid : Finset (Fin n) :=
      Finset.univ.image (fun k : Fin (n - 2) => (⟨k.val + 1, by omega⟩ : Fin n))
    have hdisj1 : Disjoint S0 Smid := by
      rw [Finset.disjoint_singleton_left]; simp [Smid, Fin.ext_iff]
    have hdisj2 : Disjoint (S0 ∪ Smid) Slast := by
      rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and, S0, Smid, Fin.ext_iff, not_or]
      exact ⟨by omega, by rintro ⟨k, hk⟩; omega⟩
    have huniv : Finset.univ = (S0 ∪ Smid) ∪ Slast := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        true_and, S0, Smid, Slast, Fin.ext_iff, true_iff]
      by_cases h0 : j.val = 0
      · exact Or.inl (Or.inl h0)
      · by_cases hl : j.val = n - 1
        · exact Or.inr hl
        · exact Or.inl (Or.inr ⟨⟨j.val - 1, by omega⟩, by dsimp; omega⟩)
    rw [huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_image]
    · rfl
    · intro a _ b _ hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
  rw [hsplit, hlast, zero_smul, add_zero]

/-- The rational witness vector `v ∈ ⟨u, v₀⟩^⊥` constructed from `v_coords`. -/
def witnessRat : Fin n → ℚ := ∑ k : Fin (n - 2), (C.v_coords k : ℚ) • C.bPerpRat k

theorem witnessRat_orth_u : matBilin ℚ C.G (castVec ℚ C.uVec) C.witnessRat = 0 := by
  simp only [witnessRat, map_sum, map_smul, C.bPerpRat_orth_u, smul_zero, Finset.sum_const_zero]

theorem witnessRat_orth_v0 : matBilin ℚ C.G C.v0Rat C.witnessRat = 0 := by
  simp only [witnessRat, map_sum, map_smul, C.bPerpRat_orth_v0, smul_zero, Finset.sum_const_zero]

theorem G_red_symm (a b : Fin (n - 2)) : C.G_red a b = C.G_red b a := by
  rw [C.G_red_eq, C.G_red_eq, (matBilin_isSymm ℤ C.G_symm).eq]

theorem witnessRat_neg : matBilin ℚ C.G C.witnessRat C.witnessRat < 0 := by
  have hval : (matBilin ℚ C.G C.witnessRat C.witnessRat : ℝ) =
      -inner ℝ (C.choleskyMap fun k => (C.v_coords k : ℝ))
        (C.choleskyMap fun k => (C.v_coords k : ℝ)) := by
    rw [C.choleskyMap_inner]
    simp only [witnessRat, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      C.bPerpRat_gram, smul_eq_mul]
    push_cast
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [C.G_red_symm j i]; ring
  have hne : (fun k : Fin (n - 2) => (C.v_coords k : ℝ)) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := C.v_ne
    have := congrFun h0 k
    exact hk (Int.cast_eq_zero.mp this)
  have hmap_ne : C.choleskyMap (fun k => (C.v_coords k : ℝ)) ≠ 0 := by
    intro h0; exact hne (C.choleskyMap_injective (by simpa using h0))
  have hpos : 0 < inner ℝ (C.choleskyMap fun k => (C.v_coords k : ℝ))
      (C.choleskyMap fun k => (C.v_coords k : ℝ)) := real_inner_self_pos.mpr hmap_ne
  have hltR : (matBilin ℚ C.G C.witnessRat C.witnessRat : ℝ) < 0 := by linarith
  exact_mod_cast hltR

/-- Every integral `(-2)`-root `r ∈ u^⊥ ∩ ℤ^n` is orthogonal to `C.witnessRat`! -/
theorem witnessRat_orth_all_u_roots (r : Fin n → ℤ)
    (hr2 : matBilin ℤ C.G r r = -2) (hru : matBilin ℤ C.G r C.uVec = 0) :
    matBilin ℚ C.G (castVec ℚ r) C.witnessRat = 0 := by
  have hsymQ := matBilin_isSymm ℚ C.G_symm
  have hsymZ := matBilin_isSymm ℤ C.G_symm
  obtain ⟨z0, w, rfl⟩ := C.int_perp_decomp r hru
  -- Compute wᵀ G_red w = 2 from Q(z₀ u + ∑ w_k b_k, z₀ u + ∑ w_k b_k) = -2
  have hw2 : (∑ i : Fin (n - 2), ∑ j : Fin (n - 2), w i * C.G_red i j * w j) = 2 := by
    have hcalc : matBilin ℤ C.G (z0 • C.uVec + ∑ k : Fin (n - 2), w k • C.bVec k)
        (z0 • C.uVec + ∑ k : Fin (n - 2), w k • C.bVec k) =
        -(∑ i : Fin (n - 2), ∑ j : Fin (n - 2), w i * C.G_red i j * w j) := by
      simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, C.u_iso, C.b_orth, hsymZ.eq (C.bVec _) C.uVec,
        mul_zero, add_zero, zero_add, Finset.sum_const_zero]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [C.G_red_eq i j, hsymZ.eq (C.bVec j) (C.bVec i)]; ring
    linarith
  have hv_orth : (∑ j : Fin (n - 2), w j * C.v_tilde j) = 0 :=
    checkShortVectors_sound C.G_red C.M C.c C.U_tri C.v_tilde C.c_pos C.U_tri_diag
      C.U_tri_upper C.ldlt_eq C.short_check w hw2
  -- Relate matBilin ℚ G (castVec ℚ r) witnessRat to -(∑ w_j v_tilde_j)
  have hcast_r : castVec ℚ (z0 • C.uVec + ∑ k : Fin (n - 2), w k • C.bVec k) =
      (z0 : ℚ) • castVec ℚ C.uVec + ∑ k : Fin (n - 2), (w k : ℚ) • castVec ℚ (C.bVec k) := by
    ext i; simp [castVec]
  rw [hcast_r]
  simp only [witnessRat, map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, C.bPerpRat_orth_u, mul_zero, zero_add]
  have hpair_b : ∀ i k : Fin (n - 2),
      matBilin ℚ C.G (castVec ℚ (C.bVec i)) (C.bPerpRat k) = -(C.G_red i k : ℚ) := by
    intro i k
    simp only [bPerpRat, BilinForm.sub_right, BilinForm.smul_right, C.matBilin_cast,
      hsymZ.eq (C.bVec i) C.uVec, C.b_orth i, Int.cast_zero,
      mul_zero, sub_zero, C.G_red_eq i k, Int.cast_neg, neg_neg]
  simp_rw [hpair_b]
  have hsum_eq :
      (∑ k : Fin (n - 2), (C.v_coords k : ℚ) * ∑ i : Fin (n - 2), (w i : ℚ) * -(C.G_red i k : ℚ)) =
      -((∑ i : Fin (n - 2), w i * C.v_tilde i : ℤ) : ℚ) := by
    trans ∑ k : Fin (n - 2), ∑ i : Fin (n - 2), (w i : ℚ) * (C.v_coords k : ℚ) * -(C.G_red i k : ℚ)
    · apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    · rw [Finset.sum_comm]
      push_cast
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [C.v_tilde_eq i]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro k _
      ring
  rw [hsum_eq, hv_orth, Int.cast_zero, neg_zero]

/-- Explicit real basis isomorphism `(Fin n → ℝ) ≃ₗ[ℝ] (ℝ × ℝ × (Fin (n - 2) → ℝ))`
from the hyperbolic pair `(u, v₀)` and orthogonal complement `(bPerpRat k)`. -/
def uhsSynth : (ℝ × ℝ × (Fin (n - 2) → ℝ)) →ₗ[ℝ] (Fin n → ℝ) where
  toFun p :=
    p.1 • (fun i => (C.v0Rat i : ℝ)) +
    p.2.1 • castVec ℝ C.uVec +
    ∑ k : Fin (n - 2), p.2.2 k • (fun i => (C.bPerpRat k i : ℝ))
  map_add' p q := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
    ring
  map_smul' r p := by
    ext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.sum_apply, mul_add]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring

theorem uhsSynth_pairing (p q : ℝ × ℝ × (Fin (n - 2) → ℝ)) :
    matBilin ℝ C.G (C.uhsSynth p) (C.uhsSynth q) =
      p.1 * q.2.1 + p.2.1 * q.1 - inner ℝ (C.choleskyMap p.2.2) (C.choleskyMap q.2.2) := by
  have hcast_form : ∀ x y : Fin n → ℚ,
      matBilin ℝ C.G (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) = (matBilin ℚ C.G x y : ℝ) := by
    intro x y; simp [matBilin_apply]
  have hsymR := matBilin_isSymm ℝ C.G_symm
  have hu_eq : castVec ℝ C.uVec = (fun i => (castVec ℚ C.uVec i : ℝ)) := by ext i; simp [castVec]
  have huv : matBilin ℝ C.G (fun i => (C.v0Rat i : ℝ)) (castVec ℝ C.uVec) = 1 := by
    rw [hu_eq, hcast_form, (matBilin_isSymm ℚ C.G_symm).eq, C.v0Rat_pair, Rat.cast_one]
  have hvu : matBilin ℝ C.G (castVec ℝ C.uVec) (fun i => (C.v0Rat i : ℝ)) = 1 := by
    rw [hsymR.eq, huv]
  have huu : matBilin ℝ C.G (castVec ℝ C.uVec) (castVec ℝ C.uVec) = 0 := by
    rw [hu_eq, hcast_form, C.uVec_iso_rat, Rat.cast_zero]
  have hvv : matBilin ℝ C.G (fun i => (C.v0Rat i : ℝ)) (fun i => (C.v0Rat i : ℝ)) = 0 := by
    rw [hcast_form, C.v0Rat_iso, Rat.cast_zero]
  have hub : ∀ k, matBilin ℝ C.G (castVec ℝ C.uVec) (fun i => (C.bPerpRat k i : ℝ)) = 0 := by
    intro k; rw [hu_eq, hcast_form, C.bPerpRat_orth_u k, Rat.cast_zero]
  have hbu : ∀ k, matBilin ℝ C.G (fun i => (C.bPerpRat k i : ℝ)) (castVec ℝ C.uVec) = 0 := by
    intro k; rw [hsymR.eq, hub k]
  have hvb : ∀ k, matBilin ℝ C.G (fun i => (C.v0Rat i : ℝ)) (fun i => (C.bPerpRat k i : ℝ)) = 0 := by
    intro k; rw [hcast_form, C.bPerpRat_orth_v0 k, Rat.cast_zero]
  have hbv : ∀ k, matBilin ℝ C.G (fun i => (C.bPerpRat k i : ℝ)) (fun i => (C.v0Rat i : ℝ)) = 0 := by
    intro k; rw [hsymR.eq, hvb k]
  have hbb : ∀ a b, matBilin ℝ C.G (fun i => (C.bPerpRat a i : ℝ)) (fun i => (C.bPerpRat b i : ℝ)) =
      -(C.G_red a b : ℝ) := by
    intro a b; rw [hcast_form, C.bPerpRat_gram a b]; push_cast; rfl
  simp only [uhsSynth, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    huv, hvu, huu, hvv, hub, hbu, hvb, hbv, hbb, mul_zero, mul_one, add_zero, zero_add,
    Finset.sum_const_zero]
  rw [C.choleskyMap_inner]
  have hsum_neg :
      (∑ j : Fin (n - 2), q.2.2 j * ∑ i : Fin (n - 2), p.2.2 i * -(C.G_red i j : ℝ)) =
      -(∑ i : Fin (n - 2), ∑ j : Fin (n - 2), p.2.2 i * (C.G_red i j : ℝ) * q.2.2 j) := by
    trans ∑ j : Fin (n - 2), ∑ i : Fin (n - 2), -(p.2.2 i * (C.G_red i j : ℝ) * q.2.2 j)
    · apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    · rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_neg_distrib]
  rw [hsum_neg]; ring

theorem uhsSynth_injective : Function.Injective C.uhsSynth := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hpair0 : ∀ q, matBilin ℝ C.G (C.uhsSynth p) (C.uhsSynth q) = 0 := by
    intro q; rw [hp, map_zero, LinearMap.zero_apply]
  have hp1 : p.1 = 0 := by
    have := hpair0 (0, 1, 0)
    rw [C.uhsSynth_pairing] at this
    simpa using this
  have hp21 : p.2.1 = 0 := by
    have := hpair0 (1, 0, 0)
    rw [C.uhsSynth_pairing] at this
    simpa using this
  have hp22 : p.2.2 = 0 := by
    have := hpair0 (0, 0, p.2.2)
    rw [C.uhsSynth_pairing] at this
    simp only [mul_zero, add_zero, zero_sub, neg_eq_zero] at this
    exact C.choleskyMap_injective (by simpa using inner_self_eq_zero.mp this)
  exact Prod.ext hp1 (Prod.ext hp21 hp22)

/-- Linear equivalence `(Fin n → ℝ) ≃ₗ[ℝ] (ℝ × ℝ × (Fin (n - 2) → ℝ))` (upper-half-space
coordinates `(s, t, y)` with `Q = 2 s t - ‖y‖_E²`). -/
def uhsEquiv : (Fin n → ℝ) ≃ₗ[ℝ] (ℝ × ℝ × (Fin (n - 2) → ℝ)) :=
  (LinearEquiv.ofInjective C.uhsSynth C.uhsSynth_injective |>.trans
    (LinearEquiv.ofTop _ (by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj C.uhsSynth_injective]
      have hn := C.hn
      simp [Module.finrank_prod]; omega))).symm

/-- Explicit Lorentz normal-form equivalence `(Fin n → ℝ) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n - 1)))`
sending `(s, t, y)` to `((s + t)/√2, ((s - t)/√2, choleskyMap y))`. -/
def lorentzEquiv : (Fin n → ℝ) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n - 1))) := by
  have hn := C.hn
  let s2 : ℝ := Real.sqrt 2
  have hs2 : s2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let step : (ℝ × ℝ × (Fin (n - 2) → ℝ)) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
    { toFun := fun p =>
        ((p.1 + p.2.1) / s2,
         WithLp.toLp 2 fun idx : Fin (n - 1) =>
          if h0 : idx.val = 0 then (p.1 - p.2.1) / s2
          else C.choleskyMap p.2.2 ⟨idx.val - 1, by omega⟩)
      invFun := fun z =>
        let a := z.1
        let b := z.2 ⟨0, by omega⟩
        let yE : EuclideanSpace ℝ (Fin (n - 2)) :=
          WithLp.toLp 2 fun k : Fin (n - 2) => z.2 ⟨k.val + 1, by omega⟩
        ((a + b) / s2, (a - b) / s2, C.choleskyEquiv.symm yE)
      left_inv := fun p => by
        have hs2sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · dsimp only; rw [dif_pos rfl]; field_simp [hs2]; rw [hs2sq]; ring
        · dsimp only; rw [dif_pos rfl]; field_simp [hs2]; rw [hs2sq]; ring
        · dsimp only
          have hyE : (WithLp.toLp 2 fun k : Fin (n - 2) =>
              (if h0 : (⟨k.val + 1, by omega⟩ : Fin (n - 1)).val = 0 then (p.1 - p.2.1) / s2
               else C.choleskyMap p.2.2 ⟨k.val + 1 - 1, by omega⟩)) = C.choleskyEquiv p.2.2 := by
            ext k
            simp [choleskyEquiv]
          rw [hyE, C.choleskyEquiv.symm_apply_apply]
      right_inv := fun z => by
        have hs2sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        refine Prod.ext ?_ ?_
        · dsimp only; field_simp [hs2]; rw [hs2sq]; ring
        · ext idx
          by_cases h0 : idx.val = 0
          · have hidx : idx = ⟨0, by omega⟩ := Fin.ext h0
            rw [hidx]
            have hdiv : ((z.1 + z.2.ofLp ⟨0, by omega⟩) / s2 - (z.1 - z.2.ofLp ⟨0, by omega⟩) / s2) / s2 =
                z.2.ofLp ⟨0, by omega⟩ := by
              field_simp [hs2]; rw [hs2sq]; ring
            simpa using hdiv
          · simp only [dif_neg h0]
            change C.choleskyEquiv (C.choleskyEquiv.symm _) _ = z.2 idx
            rw [C.choleskyEquiv.apply_symm_apply]
            have hidx : (⟨idx.val - 1 + 1, by omega⟩ : Fin (n - 1)) = idx := Fin.ext (by dsimp; omega)
            simp [hidx]
      map_add' := fun p q => by
        refine Prod.ext (by dsimp; ring) ?_
        ext idx
        simp only [PiLp.add_apply, Prod.snd_add, Prod.fst_add]
        by_cases h0 : idx.val = 0
        · simp only [dif_pos h0]; ring
        · simp only [dif_neg h0, map_add, PiLp.add_apply]
      map_smul' := fun r p => by
        refine Prod.ext (by dsimp; ring) ?_
        ext idx
        simp only [PiLp.smul_apply, Prod.smul_snd, Prod.smul_fst,
          smul_eq_mul, RingHom.id_apply]
        by_cases h0 : idx.val = 0
        · simp only [dif_pos h0]; ring
        · simp only [dif_neg h0, map_smul, PiLp.smul_apply, smul_eq_mul] }
  exact C.uhsEquiv.trans step

theorem lorentzEquiv_pairing (x y : Fin n → ℝ) :
    HGM.Lorentz.pairing (C.lorentzEquiv x) (C.lorentzEquiv y) = matBilin ℝ C.G x y := by
  have hn := C.hn
  let p := C.uhsEquiv x
  let q := C.uhsEquiv y
  have hx : x = C.uhsSynth p := (C.uhsEquiv.symm_apply_apply x).symm
  have hy : y = C.uhsSynth q := (C.uhsEquiv.symm_apply_apply y).symm
  have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  conv_rhs => rw [hx, hy, C.uhsSynth_pairing]
  unfold HGM.Lorentz.pairing lorentzEquiv
  simp only [LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [PiLp.inner_apply, PiLp.inner_apply]
  -- Split the Fin (n - 1) sum at index 0
  have hsum :
      (∑ idx : Fin (n - 1),
        inner ℝ
          (if h0 : idx.val = 0 then (p.1 - p.2.1) / Real.sqrt 2
           else C.choleskyMap p.2.2 ⟨idx.val - 1, by omega⟩)
          (if h0 : idx.val = 0 then (q.1 - q.2.1) / Real.sqrt 2
           else C.choleskyMap q.2.2 ⟨idx.val - 1, by omega⟩)) =
      ((p.1 - p.2.1) / Real.sqrt 2) * ((q.1 - q.2.1) / Real.sqrt 2) +
      ∑ k : Fin (n - 2), inner ℝ (C.choleskyMap p.2.2 k) (C.choleskyMap q.2.2 k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (n - 1)))]
    congr 1
    · simp [RCLike.inner_apply, mul_comm]
    · apply Finset.sum_bij (fun idx hidx => (⟨idx.val - 1, by
        have h0 : idx.val ≠ 0 := fun h => (Finset.mem_erase.mp hidx).1 (Fin.ext h)
        omega⟩ : Fin (n - 2)))
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
        have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
        have hval := congrArg Fin.val hab
        exact Fin.ext (by dsimp at hval; omega)
      · intro k _
        refine ⟨⟨k.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩, ?_⟩
        ext; simp
      · intro idx hidx
        have h0 : idx.val ≠ 0 := fun h => (Finset.mem_erase.mp hidx).1 (Fin.ext h)
        simp [h0]
  rw [hsum]
  have hs2sq' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs2_ne]
  rw [hs2sq']
  ring

/-- Horoball height bound: for any `x` with `Q(x, u) = 1` and `Q(x, x) > 2`, NO integral
`(-2)`-root `r` with `Q(r, u) ≠ 0` can satisfy `Q(x, r) = 0`. -/
theorem horoball_misses_non_u_root (x : Fin n → ℝ)
    (hxu : matBilin ℝ C.G x (castVec ℝ C.uVec) = 1)
    (hxx : 2 < matBilin ℝ C.G x x)
    (r : Fin n → ℤ) (hr2 : matBilin ℤ C.G r r = -2)
    (hru : matBilin ℤ C.G r C.uVec ≠ 0) :
    matBilin ℝ C.G x (castVec ℝ r) ≠ 0 := by
  let px := C.uhsEquiv x
  let pr := C.uhsEquiv (castVec ℝ r)
  have hx_eq : x = C.uhsSynth px := (C.uhsEquiv.symm_apply_apply x).symm
  have hr_eq : castVec ℝ r = C.uhsSynth pr := (C.uhsEquiv.symm_apply_apply _).symm
  have hu_eq : castVec ℝ C.uVec = C.uhsSynth (0, 1, 0) := by
    simp [uhsSynth]
  -- Extract px.1 = 1 and pr.1 = k ∈ ℤ \ {0}
  have hpx1 : px.1 = 1 := by
    have h := hxu
    rw [hx_eq, hu_eq, C.uhsSynth_pairing] at h
    simpa using h
  have hpr1 : pr.1 = (matBilin ℤ C.G r C.uVec : ℝ) := by
    have h1 : matBilin ℝ C.G (castVec ℝ r) (castVec ℝ C.uVec) = (matBilin ℤ C.G r C.uVec : ℝ) :=
      C.matBilin_cast r C.uVec
    rw [hr_eq, hu_eq, C.uhsSynth_pairing] at h1
    simpa using h1
  have hk_sq : (1 : ℝ) ≤ pr.1 ^ 2 := by
    rw [hpr1]
    have h1 : (1 : ℤ) ≤ (matBilin ℤ C.G r C.uVec) ^ 2 := by
      have habs : 1 ≤ |matBilin ℤ C.G r C.uVec| := Int.one_le_abs hru
      nlinarith [sq_abs (matBilin ℤ C.G r C.uVec)]
    exact_mod_cast h1
  have hpx_q : 2 * px.2.1 - ‖C.choleskyMap px.2.2‖ ^ 2 > 2 := by
    have h := hxx
    rw [hx_eq, C.uhsSynth_pairing, hpx1, real_inner_self_eq_norm_sq] at h
    linarith
  have hpr_q : 2 * pr.1 * pr.2.1 - ‖C.choleskyMap pr.2.2‖ ^ 2 = -2 := by
    have h : matBilin ℝ C.G (castVec ℝ r) (castVec ℝ r) = -2 := by
      rw [C.matBilin_cast, hr2]; norm_num
    rw [hr_eq, C.uhsSynth_pairing, real_inner_self_eq_norm_sq] at h
    linarith
  -- Compute 2 * pr.1 * Q(x, r) = pr.1^2 * (2*px.2.1 - ‖y‖^2) + ‖pr.1 • y - w‖^2 - 2 > 0!
  intro hzero
  rw [hx_eq, hr_eq, C.uhsSynth_pairing, hpx1] at hzero
  have hnorm_nn : 0 ≤ ‖pr.1 • C.choleskyMap px.2.2 - C.choleskyMap pr.2.2‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left,
    conj_trivial] at hnorm_nn
  have hcomb : 2 * pr.1 * (pr.2.1 + px.2.1 * pr.1 - inner ℝ (C.choleskyMap px.2.2) (C.choleskyMap pr.2.2)) =
      pr.1 ^ 2 * (2 * px.2.1 - ‖C.choleskyMap px.2.2‖ ^ 2) +
      (pr.1 ^ 2 * ‖C.choleskyMap px.2.2‖ ^ 2 - 2 * (pr.1 * inner ℝ (C.choleskyMap px.2.2) (C.choleskyMap pr.2.2)) +
        ‖C.choleskyMap pr.2.2‖ ^ 2) +
      (2 * pr.1 * pr.2.1 - ‖C.choleskyMap pr.2.2‖ ^ 2) := by ring
  have hgt2 : 2 < pr.1 ^ 2 * (2 * px.2.1 - ‖C.choleskyMap px.2.2‖ ^ 2) := by nlinarith
  have hzero' : pr.2.1 + px.2.1 * pr.1 - inner ℝ (C.choleskyMap px.2.2) (C.choleskyMap pr.2.2) = 0 := by
    linarith
  rw [hzero', mul_zero] at hcomb
  linarith

/-- Real extension of an element of `O(ℤ^n, G)` to `(Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)`. -/
def realExt (g : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  let M : Matrix (Fin n) (Fin n) ℚ := LinearMap.toMatrix' g.toLinearMap
  let Minv : Matrix (Fin n) (Fin n) ℚ := LinearMap.toMatrix' g.symm.toLinearMap
  let MR : Matrix (Fin n) (Fin n) ℝ := M.map (Rat.castHom ℝ)
  let MinvR : Matrix (Fin n) (Fin n) ℝ := Minv.map (Rat.castHom ℝ)
  have h1 : MR * MinvR = 1 := by
    rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe,
      LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    simp [Matrix.map_one]
  have h2 : MinvR * MR = 1 := by
    rw [← Matrix.map_mul, ← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe,
      LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    simp [Matrix.map_one]
  LinearEquiv.ofLinear (Matrix.toLin' MR) (Matrix.toLin' MinvR)
    (LinearMap.ext fun x => by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h1])
    (LinearMap.ext fun x => by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h2])

theorem realExt_cast (g : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) (x : Fin n → ℚ) :
    realExt g (fun i => (x i : ℝ)) = fun i => (g x i : ℝ) := by
  ext i
  change (∑ j : Fin n, ((LinearMap.toMatrix' g.toLinearMap) i j : ℝ) * (x j : ℝ)) = (g x i : ℝ)
  have hq : g x i = ∑ j : Fin n, (LinearMap.toMatrix' g.toLinearMap) i j * x j := by
    have := congrFun (LinearMap.toMatrix'_mulVec g.toLinearMap x) i
    simpa [Matrix.mulVec, dotProduct] using this.symm
  rw [hq]; push_cast; rfl

theorem realExt_mul (g h : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) :
    realExt (g * h) = realExt g * realExt h := by
  apply LinearEquiv.toLinearMap_injective
  change Matrix.toLin' ((LinearMap.toMatrix' (g.toLinearMap.comp h.toLinearMap)).map (Rat.castHom ℝ)) =
    (Matrix.toLin' ((LinearMap.toMatrix' g.toLinearMap).map (Rat.castHom ℝ))).comp
      (Matrix.toLin' ((LinearMap.toMatrix' h.toLinearMap).map (Rat.castHom ℝ)))
  rw [LinearMap.toMatrix'_comp, Matrix.map_mul, Matrix.toLin'_mul]

theorem realExt_one : realExt (1 : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) = 1 := by
  apply LinearEquiv.toLinearMap_injective
  change Matrix.toLin' ((LinearMap.toMatrix' LinearMap.id).map (Rat.castHom ℝ)) = LinearMap.id
  rw [LinearMap.toMatrix'_id, Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _),
    Matrix.toLin'_one]

/-- `realExt` as a group homomorphism `GL_n(ℚ) →* GL_n(ℝ)`. -/
def realExtHom : ((Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) →* ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) where
  toFun := realExt
  map_one' := realExt_one
  map_mul' := realExt_mul

theorem realExt_isometry {g : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)}
    (hg : ∀ x y, matBilin ℚ C.G (g x) (g y) = matBilin ℚ C.G x y) (x y : Fin n → ℝ) :
    matBilin ℝ C.G (realExt g x) (realExt g y) = matBilin ℝ C.G x y := by
  -- Bilinear equality on the standard basis suffices
  have hbasis : ∀ i j : Fin n,
      matBilin ℝ C.G (realExt g (Pi.single i 1)) (realExt g (Pi.single j 1)) =
        matBilin ℝ C.G (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    have hi : (Pi.single i (1 : ℝ) : Fin n → ℝ) = fun k => ((Pi.single i (1 : ℚ) : Fin n → ℚ) k : ℝ) := by
      ext k; by_cases hk : k = i <;> simp [hk, Pi.single_apply]
    have hj : (Pi.single j (1 : ℝ) : Fin n → ℝ) = fun k => ((Pi.single j (1 : ℚ) : Fin n → ℚ) k : ℝ) := by
      ext k; by_cases hk : k = j <;> simp [hk, Pi.single_apply]
    rw [hi, hj, realExt_cast, realExt_cast]
    have hq : ∀ a b : Fin n → ℚ,
        matBilin ℝ C.G (fun k => (a k : ℝ)) (fun k => (b k : ℝ)) = (matBilin ℚ C.G a b : ℝ) := by
      intro a b; simp [matBilin_apply]
    rw [hq, hq, hg]
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hy : y = ∑ j : Fin n, y j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hbasis]

theorem realExt_intRootRefl (r : Fin n → ℤ) (hr : matBilin ℤ C.G r r = -2) (x : Fin n → ℝ) :
    realExt (intRootRefl C.G_symm r hr).val x =
      HGM.Core.CoxeterTits.rootRefl (matBilin ℝ C.G) (castVec ℝ r) x := by
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum, map_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [map_smul, map_smul]
  congr 1
  have hi : (Pi.single i (1 : ℝ) : Fin n → ℝ) = fun k => ((Pi.single i (1 : ℚ) : Fin n → ℚ) k : ℝ) := by
    ext k; by_cases hk : k = i <;> simp [hk, Pi.single_apply]
  rw [hi, realExt_cast]
  ext k
  simp only [HGM.Core.CoxeterTits.rootRefl_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    castVec]
  change ((((Pi.single i (1 : ℚ) : Fin n → ℚ) k +
    matBilin ℚ C.G (Pi.single i 1) (castVec ℚ r) * (r k : ℚ)) : ℚ) : ℝ) = _
  have hq : matBilin ℝ C.G (fun j => ((Pi.single i (1 : ℚ) : Fin n → ℚ) j : ℝ))
      (castVec ℝ r) = (matBilin ℚ C.G (Pi.single i 1) (castVec ℚ r) : ℝ) := by
    simp [matBilin_apply, castVec]
  rw [hq]; push_cast; rfl


theorem uhsEquiv_uhsSynth (p : ℝ × ℝ × (Fin (n - 2) → ℝ)) :
    C.uhsEquiv (C.uhsSynth p) = p := by
  have h : C.uhsEquiv.symm p = C.uhsSynth p := rfl
  rw [← h, C.uhsEquiv.apply_symm_apply]

theorem lorentzEquiv_quad (x : Fin n → ℝ) :
    HGM.Lorentz.quadratic (C.lorentzEquiv x) = matBilin ℝ C.G x x :=
  C.lorentzEquiv_pairing x x

/-- Open future light cone in `(Fin n → ℝ)`. -/
def isTimelike (x : Fin n → ℝ) : Prop :=
  ‖(C.lorentzEquiv x).2‖ < (C.lorentzEquiv x).1

/-- Integral `(-2)`-roots of `C.G`. -/
def rootSet : Set (Fin n → ℤ) := {r | matBilin ℤ C.G r r = -2}

/-- Positive roots with respect to a generic basepoint `p₀`. -/
def posRoots (p₀ : Fin n → ℝ) : Set (Fin n → ℤ) :=
  {r | r ∈ C.rootSet ∧ 0 < matBilin ℝ C.G p₀ (castVec ℝ r)}

private theorem rootSet_neg {r : Fin n → ℤ} (hr : r ∈ C.rootSet) : -r ∈ C.rootSet := by
  change matBilin ℤ C.G (-r) (-r) = -2
  rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  exact hr

private theorem posRoots_neg {p₀ : Fin n → ℝ} {r : Fin n → ℤ} (hr : r ∈ C.rootSet)
    (hneg : matBilin ℝ C.G p₀ (castVec ℝ r) < 0) : -r ∈ C.posRoots p₀ :=
  ⟨C.rootSet_neg hr, by
    have : castVec ℝ (-r) = -castVec ℝ r := by ext i; simp [castVec]
    rw [this, map_neg]; linarith⟩

/-- Open chamber containing `p₀`. -/
def chamber (p₀ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | C.isTimelike x ∧ ∀ r ∈ C.posRoots p₀, 0 < matBilin ℝ C.G x (castVec ℝ r)}

/-- Walls of `chamber p₀`. -/
def wallSet (p₀ : Fin n → ℝ) : Set (Fin n → ℤ) :=
  {r | r ∈ C.posRoots p₀ ∧ ∃ z : Fin n → ℝ, C.isTimelike z ∧
    matBilin ℝ C.G z (castVec ℝ r) = 0 ∧
    ∀ r' ∈ C.posRoots p₀, r' ≠ r → 0 < matBilin ℝ C.G z (castVec ℝ r')}

/-- Subgroup generated by reflections in the walls of `chamber p₀`. -/
def wallSubgroup (p₀ : Fin n → ℝ) : Subgroup (IntOrthGroup C.G) :=
  Subgroup.closure {g : IntOrthGroup C.G |
    ∃ (r : Fin n → ℤ) (hrW : r ∈ C.wallSet p₀), g = intRootRefl C.G_symm r hrW.1.1}

/-- Subgroup generated by reflections in `u`-orthogonal `(-2)`-roots. -/
def uWallSubgroup : Subgroup (IntOrthGroup C.G) :=
  Subgroup.closure {g : IntOrthGroup C.G |
    ∃ (r : Fin n → ℤ) (hr : matBilin ℤ C.G r r = -2),
      matBilin ℤ C.G r C.uVec = 0 ∧ g = intRootRefl C.G_symm r hr}

/-- Separating positive roots between `p₀` and `x`. -/
def sepRoots (p₀ x : Fin n → ℝ) : Set (Fin n → ℤ) :=
  {r | r ∈ C.posRoots p₀ ∧ matBilin ℝ C.G x (castVec ℝ r) < 0}

/-- Functional `z ↦ Q(F⁻¹ z, r)` on Lorentz space. -/
def pairFunc (r : Fin n → ℤ) : (ℝ × EuclideanSpace ℝ (Fin (n - 1))) →ₗ[ℝ] ℝ :=
  ((matBilin ℝ C.G).flip (castVec ℝ r)).comp C.lorentzEquiv.symm.toLinearMap

theorem pairFunc_apply (r : Fin n → ℤ) (z : ℝ × EuclideanSpace ℝ (Fin (n - 1))) :
    C.pairFunc r z = HGM.Lorentz.pairing z (C.lorentzEquiv (castVec ℝ r)) := by
  change matBilin ℝ C.G (C.lorentzEquiv.symm z) (castVec ℝ r) = _
  rw [← C.lorentzEquiv_pairing, C.lorentzEquiv.apply_symm_apply]

theorem pairFunc_ne_zero {r : Fin n → ℤ} (hr : r ∈ C.rootSet) : C.pairFunc r ≠ 0 := by
  intro h0
  have h := congrArg (fun f : _ →ₗ[ℝ] ℝ => f (C.lorentzEquiv (castVec ℝ r))) h0
  dsimp only at h
  rw [C.pairFunc_apply, C.lorentzEquiv_pairing, C.matBilin_cast, hr] at h
  change ((-2 : ℤ) : ℝ) = 0 at h
  norm_num at h

/-- **Step 1**: Existence of a generic basepoint `p₀` in the horoball `{Q(x, u) = 1, Q(x, x) > 2}`
lying off every integral `(-2)`-root mirror. -/
private theorem exists_horoball_basepoint :
    ∃ p₀ : Fin n → ℝ,
      matBilin ℝ C.G p₀ (castVec ℝ C.uVec) = 1 ∧
      2 < matBilin ℝ C.G p₀ p₀ ∧
      C.isTimelike p₀ ∧
      ∀ r ∈ C.rootSet, matBilin ℝ C.G p₀ (castVec ℝ r) ≠ 0 := by
  classical
  have hn := C.hn
  let x_center : Fin n → ℝ := C.uhsSynth (1, 2, 0)
  have hx_center_u : matBilin ℝ C.G x_center (castVec ℝ C.uVec) = 1 := by
    have hu_eq : castVec ℝ C.uVec = C.uhsSynth (0, 1, 0) := by simp [uhsSynth]
    rw [hu_eq]; exact (C.uhsSynth_pairing (1, 2, 0) (0, 1, 0)).trans (by simp)
  have hx_center_q : matBilin ℝ C.G x_center x_center = 4 := by
    rw [C.uhsSynth_pairing (1, 2, 0) (1, 2, 0)]; norm_num
  have hx_center_tl : ‖(C.lorentzEquiv x_center).2‖ < (C.lorentzEquiv x_center).1 := by
    have h1 : (C.lorentzEquiv x_center).1 = 3 / Real.sqrt 2 := by
      change ((C.uhsEquiv x_center).1 + (C.uhsEquiv x_center).2.1) / Real.sqrt 2 = 3 / Real.sqrt 2
      rw [C.uhsEquiv_uhsSynth]; norm_num
    have hq : HGM.Lorentz.quadratic (C.lorentzEquiv x_center) = 4 := by
      rw [C.lorentzEquiv_quad, hx_center_q]
    have hpos1 : 0 < (C.lorentzEquiv x_center).1 := by
      rw [h1]; exact div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    rw [HGM.Lorentz.quadratic_eq] at hq
    nlinarith [norm_nonneg (C.lorentzEquiv x_center).2]
  let δ₀ : ℝ := min 1 (((C.lorentzEquiv x_center).1 - ‖(C.lorentzEquiv x_center).2‖) / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (by linarith)
  let ε₀ : ℝ := ((C.lorentzEquiv x_center).1 - ‖(C.lorentzEquiv x_center).2‖) / 2
  let M₀ : ℝ := (C.lorentzEquiv x_center).1 + δ₀
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; linarith
  have hball_in_region : ∀ z ∈ Metric.ball (C.lorentzEquiv x_center) δ₀, ε₀ ≤ z.1 - ‖z.2‖ ∧ z.1 ≤ M₀ := by
    intro z hz
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz
    have h1 : |z.1 - (C.lorentzEquiv x_center).1| < δ₀ := by simpa [Real.dist_eq] using hz.1
    have h2 : ‖z.2 - (C.lorentzEquiv x_center).2‖ < δ₀ := by simpa [dist_eq_norm] using hz.2
    have h2' : ‖z.2‖ - ‖(C.lorentzEquiv x_center).2‖ ≤ ‖z.2 - (C.lorentzEquiv x_center).2‖ := norm_sub_norm_le _ _
    have hδ_le : δ₀ ≤ ((C.lorentzEquiv x_center).1 - ‖(C.lorentzEquiv x_center).2‖) / 4 := min_le_right _ _
    dsimp only [ε₀, M₀]
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
  let O₀ : Set (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
    Metric.ball (C.lorentzEquiv x_center) δ₀ ∩
      ({z | 0 < HGM.Lorentz.pairing z (C.lorentzEquiv (castVec ℝ C.uVec))} ∩
       {z | 2 * (HGM.Lorentz.pairing z (C.lorentzEquiv (castVec ℝ C.uVec))) ^ 2 < HGM.Lorentz.quadratic z})
  have hO₀_open : IsOpen O₀ := by
    refine Metric.isOpen_ball.inter ((isOpen_lt continuous_const ?_).inter (isOpen_lt ?_ ?_))
    · exact HGM.Core.CollarThinness.continuous_pairing.comp (continuous_id.prodMk continuous_const)
    · exact continuous_const.mul ((HGM.Core.CollarThinness.continuous_pairing.comp
        (continuous_id.prodMk continuous_const)).pow 2)
    · exact HGM.Core.CollarThinness.continuous_quadratic
  have hO₀_ne : O₀.Nonempty := by
    refine ⟨C.lorentzEquiv x_center, Metric.mem_ball_self hδ₀_pos, ?_, ?_⟩
    · change 0 < HGM.Lorentz.pairing (C.lorentzEquiv x_center) (C.lorentzEquiv (castVec ℝ C.uVec))
      rw [C.lorentzEquiv_pairing, hx_center_u]; norm_num
    · change 2 * (HGM.Lorentz.pairing (C.lorentzEquiv x_center) (C.lorentzEquiv (castVec ℝ C.uVec))) ^ 2 <
        HGM.Lorentz.quadratic (C.lorentzEquiv x_center)
      rw [C.lorentzEquiv_pairing, C.lorentzEquiv_quad, hx_center_u, hx_center_q]; norm_num
  have hfin_O₀ := finite_int_roots_meeting_region C.lorentzEquiv ε₀ M₀ hε₀_pos
  let H₀ := hfin_O₀.toFinset.image C.pairFunc
  have hH₀_ne : ∀ f ∈ H₀, f ≠ 0 := by
    intro f hf
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hf
    have hr' := hfin_O₀.mem_toFinset.mp hr
    have hr2 : r ∈ C.rootSet := by
      have hR : (matBilin ℤ C.G r r : ℝ) = -2 := by
        rw [← C.matBilin_cast, ← C.lorentzEquiv_quad]; exact hr'.1
      exact_mod_cast hR
    exact C.pairFunc_ne_zero hr2
  obtain ⟨z_p0, hz_p0_O₀, hz_p0_off⟩ := exists_mem_open_forall_ne_zero hO₀_open hO₀_ne H₀ hH₀_ne
  let α_p0 : ℝ := HGM.Lorentz.pairing z_p0 (C.lorentzEquiv (castVec ℝ C.uVec))
  have hα_pos : 0 < α_p0 := hz_p0_O₀.2.1
  let p₀ : Fin n → ℝ := α_p0⁻¹ • C.lorentzEquiv.symm z_p0
  refine ⟨p₀, ?_, ?_, ?_, ?_⟩
  · dsimp only [p₀]
    rw [BilinForm.smul_left, ← C.lorentzEquiv_pairing, C.lorentzEquiv.apply_symm_apply]
    exact inv_mul_cancel₀ hα_pos.ne'
  · dsimp only [p₀]
    rw [BilinForm.smul_left, BilinForm.smul_right, ← C.lorentzEquiv_pairing, C.lorentzEquiv.apply_symm_apply]
    have h : 2 * α_p0 ^ 2 < HGM.Lorentz.pairing z_p0 z_p0 := hz_p0_O₀.2.2
    have hsq_pos : 0 < α_p0 ^ 2 := sq_pos_of_pos hα_pos
    have heq : α_p0⁻¹ * (α_p0⁻¹ * HGM.Lorentz.pairing z_p0 z_p0) =
        HGM.Lorentz.pairing z_p0 z_p0 / α_p0 ^ 2 := by field_simp [hα_pos.ne']
    rw [heq, lt_div_iff₀ hsq_pos]; linarith
  · have ⟨h1, _⟩ := hball_in_region z_p0 hz_p0_O₀.1
    change ‖(C.lorentzEquiv (α_p0⁻¹ • C.lorentzEquiv.symm z_p0)).2‖ <
      (C.lorentzEquiv (α_p0⁻¹ • C.lorentzEquiv.symm z_p0)).1
    rw [map_smul, C.lorentzEquiv.apply_symm_apply, Prod.smul_snd, Prod.smul_fst, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le), smul_eq_mul]
    exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hα_pos)
  · intro r hr hzero
    have hz_zero : HGM.Lorentz.pairing z_p0 (C.lorentzEquiv (castVec ℝ r)) = 0 := by
      dsimp only [p₀] at hzero
      rw [BilinForm.smul_left, ← C.lorentzEquiv_pairing, C.lorentzEquiv.apply_symm_apply] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hα_pos.ne')
    have hr_in : r ∈ hfin_O₀.toFinset := by
      rw [hfin_O₀.mem_toFinset]
      refine ⟨?_, z_p0, (hball_in_region z_p0 hz_p0_O₀.1).1, (hball_in_region z_p0 hz_p0_O₀.1).2, hz_zero⟩
      change HGM.Lorentz.quadratic (C.lorentzEquiv (castVec ℝ r)) = -2
      rw [C.lorentzEquiv_quad, C.matBilin_cast, hr]; norm_num
    exact hz_p0_off (C.pairFunc r) (Finset.mem_image.mpr ⟨r, hr_in, rfl⟩)
      (by rw [C.pairFunc_apply]; exact hz_zero)

/-- **Property I**: Distinct walls of `chamber p₀` have pairing in `{0, 1} ∪ [2, ∞)`. -/
private theorem wall_gram_cases (p₀ : Fin n → ℝ)
    (hp₀_off : ∀ r ∈ C.rootSet, matBilin ℝ C.G p₀ (castVec ℝ r) ≠ 0)
    {r₁ r₂ : Fin n → ℤ} (hr₁ : r₁ ∈ C.wallSet p₀) (hr₂ : r₂ ∈ C.wallSet p₀) (hne : r₁ ≠ r₂) :
    matBilin ℝ C.G (castVec ℝ r₁) (castVec ℝ r₂) = 0 ∨
    matBilin ℝ C.G (castVec ℝ r₁) (castVec ℝ r₂) = 1 ∨
    2 ≤ matBilin ℝ C.G (castVec ℝ r₁) (castVec ℝ r₂) := by
  have hQ_symm : (matBilin ℝ C.G).IsSymm := matBilin_isSymm ℝ C.G_symm
  rw [C.matBilin_cast r₁ r₂]
  have hnn : 0 ≤ matBilin ℤ C.G r₁ r₂ := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨hr₁P, z₁, hz₁_tl, hz₁_r1, hz₁_pos⟩ := hr₁
    obtain ⟨hr₂P, z₂, hz₂_tl, hz₂_r2, hz₂_pos⟩ := hr₂
    have hr1_norm : matBilin ℤ C.G r₁ r₁ = -2 := hr₁P.1
    have hr2_norm : matBilin ℤ C.G r₂ r₂ = -2 := hr₂P.1
    rcases eq_or_lt_of_le (show matBilin ℤ C.G r₁ r₂ ≤ -1 by omega) with hm1 | hle2
    · let r₃ : Fin n → ℤ := r₁ - r₂
      have hr₃_norm : matBilin ℤ C.G r₃ r₃ = -2 := by
        have hsymZ := matBilin_isSymm ℤ C.G_symm
        simp only [r₃, BilinForm.sub_left, BilinForm.sub_right, hr1_norm, hr2_norm,
          hsymZ.eq r₂ r₁, hm1]
        ring
      rcases lt_or_gt_of_ne (hp₀_off r₃ hr₃_norm) with hneg | hpos
      · have hmr₃_P : -r₃ ∈ C.posRoots p₀ := C.posRoots_neg hr₃_norm hneg
        have hmr₃_ne : -r₃ ≠ r₂ := by
          intro heq
          have hr1_0 : r₁ = 0 := by
            ext i; have := congrFun heq i
            simp only [r₃, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at this ⊢; omega
          rw [hr1_0, map_zero] at hr1_norm
          omega
        have hgt := hz₂_pos (-r₃) hmr₃_P hmr₃_ne
        have hcast : castVec ℝ (-r₃) = castVec ℝ r₂ - castVec ℝ r₁ := by ext i; simp [castVec, r₃]
        rw [hcast, map_sub, hz₂_r2, zero_sub] at hgt
        linarith [hz₂_pos r₁ hr₁P hne]
      · have hr₃_P : r₃ ∈ C.posRoots p₀ := ⟨hr₃_norm, hpos⟩
        have hr₃_ne : r₃ ≠ r₁ := by
          intro heq
          have hr2_0 : r₂ = 0 := by
            ext i; have := congrFun heq i
            simp only [r₃, Pi.sub_apply, Pi.zero_apply] at this ⊢; omega
          rw [hr2_0, map_zero] at hr2_norm
          omega
        have hgt := hz₁_pos r₃ hr₃_P hr₃_ne
        have hcast : castVec ℝ r₃ = castVec ℝ r₁ - castVec ℝ r₂ := by ext i; simp [castVec, r₃]
        rw [hcast, map_sub, hz₁_r1, zero_sub] at hgt
        linarith [hz₁_pos r₂ hr₂P hne.symm]
    · let v : Fin n → ℝ := castVec ℝ r₁ - castVec ℝ r₂
      have hv0 : C.lorentzEquiv v ≠ 0 := by
        intro h0
        have hv : v = 0 := C.lorentzEquiv.injective (by simpa using h0)
        apply hne; ext i
        have := congrFun hv i; dsimp [v, castVec] at this
        exact Int.cast_injective (sub_eq_zero.mp this)
      have hvq : 0 ≤ HGM.Lorentz.quadratic (C.lorentzEquiv v) := by
        rw [C.lorentzEquiv_quad]
        simp only [v, BilinForm.sub_left, BilinForm.sub_right, hQ_symm.eq (castVec ℝ r₂),
          C.matBilin_cast, hr1_norm, hr2_norm]
        have hle2R : (matBilin ℤ C.G r₁ r₂ : ℝ) ≤ -2 := by
          exact_mod_cast (show matBilin ℤ C.G r₁ r₂ ≤ -2 by omega)
        push_cast; linarith
      have h1 : HGM.Lorentz.pairing (C.lorentzEquiv z₁) (C.lorentzEquiv v) < 0 := by
        rw [C.lorentzEquiv_pairing]; simp only [v, map_sub, hz₁_r1, zero_sub]
        linarith [hz₁_pos r₂ hr₂P hne.symm]
      have h2 : 0 < HGM.Lorentz.pairing (C.lorentzEquiv z₂) (C.lorentzEquiv v) := by
        rw [C.lorentzEquiv_pairing]; simp only [v, map_sub, hz₂_r2, sub_zero]
        exact hz₂_pos r₁ hr₁P hne
      exact lorentz_nonneg_constant_sign hv0 hvq hz₁_tl hz₂_tl h1 h2
  rcases (show matBilin ℤ C.G r₁ r₂ = 0 ∨ matBilin ℤ C.G r₁ r₂ = 1 ∨ 2 ≤ matBilin ℤ C.G r₁ r₂ by omega)
    with h0 | h1 | h2
  · left; exact_mod_cast h0
  · right; left; exact_mod_cast h1
  · right; right; exact_mod_cast h2

/-- **Step 3a**: Only finitely many positive roots separate `p₀` from any timelike `x`. -/
private theorem sepRoots_finite (p₀ x : Fin n → ℝ)
    (hp₀_tl : C.isTimelike p₀) (hx_tl : C.isTimelike x) :
    (C.sepRoots p₀ x).Finite := by
  have hp0' : ‖(C.lorentzEquiv p₀).2‖ < (C.lorentzEquiv p₀).1 := hp₀_tl
  have hx' : ‖(C.lorentzEquiv x).2‖ < (C.lorentzEquiv x).1 := hx_tl
  let ε := min ((C.lorentzEquiv p₀).1 - ‖(C.lorentzEquiv p₀).2‖) ((C.lorentzEquiv x).1 - ‖(C.lorentzEquiv x).2‖)
  let M := max (C.lorentzEquiv p₀).1 (C.lorentzEquiv x).1
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  apply (finite_int_roots_meeting_region C.lorentzEquiv ε M hε).subset
  intro r ⟨hrP, hxr⟩
  refine ⟨by change HGM.Lorentz.quadratic (C.lorentzEquiv (castVec ℝ r)) = -2
             rw [C.lorentzEquiv_quad, C.matBilin_cast, hrP.1]; norm_num, ?_⟩
  let a := matBilin ℝ C.G p₀ (castVec ℝ r)
  let b := matBilin ℝ C.G x (castVec ℝ r)
  have ha : 0 < a := hrP.2
  have hb : b < 0 := hxr
  let t := a / (a - b)
  have ht0 : 0 < t := div_pos ha (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let z := (1 - t) • C.lorentzEquiv p₀ + t • C.lorentzEquiv x
  refine ⟨z, ?_, ?_, ?_⟩
  · have hz1 : z.1 = (1 - t) * (C.lorentzEquiv p₀).1 + t * (C.lorentzEquiv x).1 := rfl
    have hz2 : ‖z.2‖ ≤ (1 - t) * ‖(C.lorentzEquiv p₀).2‖ + t * ‖(C.lorentzEquiv x).2‖ := by
      calc ‖(1 - t) • (C.lorentzEquiv p₀).2 + t • (C.lorentzEquiv x).2‖
          ≤ ‖(1 - t) • (C.lorentzEquiv p₀).2‖ + ‖t • (C.lorentzEquiv x).2‖ := norm_add_le _ _
        _ = (1 - t) * ‖(C.lorentzEquiv p₀).2‖ + t * ‖(C.lorentzEquiv x).2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le]
    have he1 : ε ≤ (C.lorentzEquiv p₀).1 - ‖(C.lorentzEquiv p₀).2‖ := min_le_left _ _
    have he2 : ε ≤ (C.lorentzEquiv x).1 - ‖(C.lorentzEquiv x).2‖ := min_le_right _ _
    nlinarith
  · have hz1 : z.1 = (1 - t) * (C.lorentzEquiv p₀).1 + t * (C.lorentzEquiv x).1 := rfl
    have hm1 : (C.lorentzEquiv p₀).1 ≤ M := le_max_left _ _
    have hm2 : (C.lorentzEquiv x).1 ≤ M := le_max_right _ _
    nlinarith
  · have hz_eq : z = C.lorentzEquiv ((1 - t) • p₀ + t • x) := by simp [z, map_add, map_smul]
    change HGM.Lorentz.pairing z (C.lorentzEquiv (castVec ℝ r)) = 0
    rw [hz_eq, C.lorentzEquiv_pairing, map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    change (1 - t) * a + t * b = 0
    dsimp only [t]
    field_simp [show a - b ≠ 0 by linarith]
    ring

/-- **Step 3b**: Whenever `sepRoots p₀ x` is nonempty (for generic timelike `x`), there is a
wall `r₀ ∈ wallSet p₀ ∩ sepRoots p₀ x` whose reflection keeps `posRoots p₀ \ {r₀}` positive. -/
private theorem strip_separating_wall (p₀ x : Fin n → ℝ)
    (hp₀_tl : C.isTimelike p₀) (hp₀_off : ∀ r ∈ C.rootSet, matBilin ℝ C.G p₀ (castVec ℝ r) ≠ 0)
    (hx_tl : C.isTimelike x) (hx_off : ∀ r ∈ C.rootSet, matBilin ℝ C.G x (castVec ℝ r) ≠ 0)
    (hNx_ne : (C.sepRoots p₀ x).Nonempty) :
    ∃ r₀ ∈ C.wallSet p₀, r₀ ∈ C.sepRoots p₀ x ∧
      ∀ r ∈ C.posRoots p₀, r ≠ r₀ →
        (r + matBilin ℤ C.G r r₀ • r₀) ∈ C.posRoots p₀ := by
  classical
  have hQ_symm : (matBilin ℝ C.G).IsSymm := matBilin_isSymm ℝ C.G_symm
  have hp0' : ‖(C.lorentzEquiv p₀).2‖ < (C.lorentzEquiv p₀).1 := hp₀_tl
  have hx' : ‖(C.lorentzEquiv x).2‖ < (C.lorentzEquiv x).1 := hx_tl
  let δ : ℝ := ((C.lorentzEquiv x).1 - ‖(C.lorentzEquiv x).2‖) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let ε := min ((C.lorentzEquiv p₀).1 - ‖(C.lorentzEquiv p₀).2‖) (((C.lorentzEquiv x).1 - ‖(C.lorentzEquiv x).2‖) / 2)
  let M := max (C.lorentzEquiv p₀).1 ((C.lorentzEquiv x).1 + δ)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hRfin := finite_int_roots_meeting_region C.lorentzEquiv ε M hε_pos
  have hcross_in : ∀ x' : Fin n → ℝ, C.lorentzEquiv x' ∈ Metric.ball (C.lorentzEquiv x) δ →
      ∀ r ∈ C.sepRoots p₀ x', r ∈ hRfin.toFinset := by
    intro x' hx'b r ⟨hrP, hxr⟩
    rw [hRfin.mem_toFinset]
    refine ⟨by change HGM.Lorentz.quadratic (C.lorentzEquiv (castVec ℝ r)) = -2
               rw [C.lorentzEquiv_quad, C.matBilin_cast, hrP.1]; norm_num, ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hx'b
    have h1 : |(C.lorentzEquiv x').1 - (C.lorentzEquiv x).1| < δ := by simpa [Real.dist_eq] using hx'b.1
    have h2 : ‖(C.lorentzEquiv x').2 - (C.lorentzEquiv x).2‖ < δ := by simpa [dist_eq_norm] using hx'b.2
    have h2' : ‖(C.lorentzEquiv x').2‖ - ‖(C.lorentzEquiv x).2‖ ≤ ‖(C.lorentzEquiv x').2 - (C.lorentzEquiv x).2‖ :=
      norm_sub_norm_le _ _
    have hx'ε : ε ≤ (C.lorentzEquiv x').1 - ‖(C.lorentzEquiv x').2‖ := by
      have : ε ≤ ((C.lorentzEquiv x).1 - ‖(C.lorentzEquiv x).2‖) / 2 := min_le_right _ _
      dsimp only [δ] at h1 h2
      linarith [(abs_lt.mp h1).1]
    have hx'M : (C.lorentzEquiv x').1 ≤ M := by
      have : (C.lorentzEquiv x).1 + δ ≤ M := le_max_right _ _
      linarith [(abs_lt.mp h1).2]
    let a := matBilin ℝ C.G p₀ (castVec ℝ r)
    let b := matBilin ℝ C.G x' (castVec ℝ r)
    have ha : 0 < a := hrP.2
    have hb : b < 0 := hxr
    let t := a / (a - b)
    have ht0 : 0 < t := div_pos ha (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let z := (1 - t) • C.lorentzEquiv p₀ + t • C.lorentzEquiv x'
    refine ⟨z, ?_, ?_, ?_⟩
    · have hz2 : ‖z.2‖ ≤ (1 - t) * ‖(C.lorentzEquiv p₀).2‖ + t * ‖(C.lorentzEquiv x').2‖ := by
        calc ‖(1 - t) • (C.lorentzEquiv p₀).2 + t • (C.lorentzEquiv x').2‖
            ≤ ‖(1 - t) • (C.lorentzEquiv p₀).2‖ + ‖t • (C.lorentzEquiv x').2‖ := norm_add_le _ _
          _ = (1 - t) * ‖(C.lorentzEquiv p₀).2‖ + t * ‖(C.lorentzEquiv x').2‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le]
      have hpε : ε ≤ (C.lorentzEquiv p₀).1 - ‖(C.lorentzEquiv p₀).2‖ := min_le_left _ _
      have hz1 : z.1 = (1 - t) * (C.lorentzEquiv p₀).1 + t * (C.lorentzEquiv x').1 := rfl
      nlinarith
    · have hpM : (C.lorentzEquiv p₀).1 ≤ M := le_max_left _ _
      have hz1 : z.1 = (1 - t) * (C.lorentzEquiv p₀).1 + t * (C.lorentzEquiv x').1 := rfl
      nlinarith
    · have hz_eq : z = C.lorentzEquiv ((1 - t) • p₀ + t • x') := by simp [z, map_add, map_smul]
      change HGM.Lorentz.pairing z (C.lorentzEquiv (castVec ℝ r)) = 0
      rw [hz_eq, C.lorentzEquiv_pairing, map_add, map_smul, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      change (1 - t) * a + t * b = 0
      dsimp only [t]
      field_simp [show a - b ≠ 0 by linarith]
      ring
  let O_x : Set (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
    Metric.ball (C.lorentzEquiv x) δ ∩
      {z | ∀ r ∈ hRfin.toFinset,
        (0 < matBilin ℝ C.G x (castVec ℝ r) → 0 < C.pairFunc r z) ∧
        (matBilin ℝ C.G x (castVec ℝ r) < 0 → C.pairFunc r z < 0)}
  have hO_x_open : IsOpen O_x := by
    refine Metric.isOpen_ball.inter ?_
    have heq : {z | ∀ r ∈ hRfin.toFinset,
        (0 < matBilin ℝ C.G x (castVec ℝ r) → 0 < C.pairFunc r z) ∧
        (matBilin ℝ C.G x (castVec ℝ r) < 0 → C.pairFunc r z < 0)} =
      ⋂ r ∈ hRfin.toFinset,
        ({z | 0 < matBilin ℝ C.G x (castVec ℝ r) → 0 < C.pairFunc r z} ∩
         {z | matBilin ℝ C.G x (castVec ℝ r) < 0 → C.pairFunc r z < 0}) := by ext z; simp
    rw [heq]
    refine isOpen_biInter_finset fun r _ => IsOpen.inter ?_ ?_
    · by_cases h : 0 < matBilin ℝ C.G x (castVec ℝ r)
      · simp only [h, true_implies]
        exact isOpen_lt continuous_const (C.pairFunc r).continuous_of_finiteDimensional
      · simp only [h, false_implies, Set.setOf_true]; exact isOpen_univ
    · by_cases h : matBilin ℝ C.G x (castVec ℝ r) < 0
      · simp only [h, true_implies]
        exact isOpen_lt (C.pairFunc r).continuous_of_finiteDimensional continuous_const
      · simp only [h, false_implies, Set.setOf_true]; exact isOpen_univ
  have hO_x_ne : O_x.Nonempty := by
    refine ⟨C.lorentzEquiv x, Metric.mem_ball_self hδ_pos, fun r _ => ?_⟩
    rw [C.pairFunc_apply, C.lorentzEquiv_pairing]; exact ⟨id, id⟩
  let NxFin : Finset (Fin n → ℤ) := hRfin.toFinset.filter (fun r => r ∈ C.sepRoots p₀ x)
  have hNxFin_mem : ∀ r, r ∈ NxFin ↔ r ∈ C.sepRoots p₀ x := by
    intro r; simp only [NxFin, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hcross_in x (Metric.mem_ball_self hδ_pos) r h, h⟩⟩
  let tieFunc (p : (Fin n → ℤ) × (Fin n → ℤ)) : (ℝ × EuclideanSpace ℝ (Fin (n - 1))) →ₗ[ℝ] ℝ :=
    matBilin ℝ C.G p₀ (castVec ℝ p.1) • C.pairFunc p.2 - matBilin ℝ C.G p₀ (castVec ℝ p.2) • C.pairFunc p.1
  let pairs := (NxFin.product NxFin).filter (fun p => p.1 ≠ p.2)
  let H_tie := pairs.image tieFunc
  have hH_tie_ne : ∀ f ∈ H_tie, f ≠ 0 := by
    intro f hf h0
    obtain ⟨⟨r₁, r₂⟩, hp, rfl⟩ := Finset.mem_image.mp hf
    have hp' : (r₁ ∈ NxFin ∧ r₂ ∈ NxFin) ∧ r₁ ≠ r₂ := by
      have h1 := Finset.mem_filter.mp hp
      exact ⟨Finset.mem_product.mp h1.1, h1.2⟩
    have hr₁ := (hNxFin_mem r₁).mp hp'.1.1
    have hr₂ := (hNxFin_mem r₂).mp hp'.1.2
    let c₁ := matBilin ℝ C.G p₀ (castVec ℝ r₁)
    let c₂ := matBilin ℝ C.G p₀ (castVec ℝ r₂)
    let diff : Fin n → ℝ := c₁ • castVec ℝ r₂ - c₂ • castVec ℝ r₁
    have hdiff_orth : ∀ y : Fin n → ℝ, matBilin ℝ C.G y diff = 0 := by
      intro y
      have hy := congrArg (fun g : _ →ₗ[ℝ] ℝ => g (C.lorentzEquiv y)) h0
      simp only [tieFunc, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply, C.pairFunc_apply, C.lorentzEquiv_pairing] at hy
      simp only [diff, map_sub, map_smul, smul_eq_mul]; exact hy
    have hdiff0 : diff = 0 := by
      apply C.lorentzEquiv.injective; rw [map_zero]
      have h1 : (C.lorentzEquiv diff).1 = 0 := by
        have := hdiff_orth (C.lorentzEquiv.symm (1, 0))
        rw [← C.lorentzEquiv_pairing, C.lorentzEquiv.apply_symm_apply] at this
        simpa [HGM.Lorentz.pairing] using this
      have h2 : (C.lorentzEquiv diff).2 = 0 := by
        have := hdiff_orth (C.lorentzEquiv.symm (0, (C.lorentzEquiv diff).2))
        rw [← C.lorentzEquiv_pairing, C.lorentzEquiv.apply_symm_apply] at this
        simp only [HGM.Lorentz.pairing, zero_mul, zero_sub, neg_eq_zero] at this
        exact inner_self_eq_zero.mp this
      exact Prod.ext h1 h2
    have hc1_pos : 0 < c₁ := hr₁.1.2
    have hc2_pos : 0 < c₂ := hr₂.1.2
    have heq_r : c₁ • castVec ℝ r₂ = c₂ • castVec ℝ r₁ := sub_eq_zero.mp hdiff0
    have hsq : c₁ ^ 2 * (-2) = c₂ ^ 2 * (-2) := by
      have hq := congrArg (fun v => matBilin ℝ C.G v v) heq_r
      dsimp only at hq
      rw [BilinForm.smul_left, BilinForm.smul_right, BilinForm.smul_left, BilinForm.smul_right,
        C.matBilin_cast, C.matBilin_cast] at hq
      have hr1_n : matBilin ℤ C.G r₁ r₁ = -2 := hr₁.1.1
      have hr2_n : matBilin ℤ C.G r₂ r₂ = -2 := hr₂.1.1
      rw [hr1_n, hr2_n] at hq; push_cast at hq; linarith
    have hc_eq : c₁ = c₂ := by nlinarith
    rw [hc_eq] at heq_r
    have hr_eq : castVec ℝ r₂ = castVec ℝ r₁ := smul_right_injective _ hc2_pos.ne' heq_r
    exact hp'.2 (funext fun i => Int.cast_injective (congrFun hr_eq i).symm)
  obtain ⟨z', hz'_O, hz'_no_tie⟩ := exists_mem_open_forall_ne_zero hO_x_open hO_x_ne H_tie hH_tie_ne
  let x' : Fin n → ℝ := C.lorentzEquiv.symm z'
  have hFx' : C.lorentzEquiv x' = z' := C.lorentzEquiv.apply_symm_apply z'
  have hNx'_eq : C.sepRoots p₀ x' = C.sepRoots p₀ x := by
    ext r; constructor
    · intro hr
      have hr_in := hcross_in x' (hFx' ▸ hz'_O.1) r hr
      refine ⟨hr.1, ?_⟩
      by_contra hge; push_neg at hge
      have hpos : 0 < matBilin ℝ C.G x (castVec ℝ r) := lt_of_le_of_ne hge (hx_off r hr.1.1).symm
      have hpos' := (hz'_O.2 r hr_in).1 hpos
      rw [C.pairFunc_apply, ← hFx', C.lorentzEquiv_pairing] at hpos'
      linarith [hr.2]
    · intro hr
      have hr_in := hcross_in x (Metric.mem_ball_self hδ_pos) r hr
      have hneg' := (hz'_O.2 r hr_in).2 hr.2
      rw [C.pairFunc_apply, ← hFx', C.lorentzEquiv_pairing] at hneg'
      exact ⟨hr.1, hneg'⟩
  have hNxFin_ne : NxFin.Nonempty := by
    obtain ⟨r, hr⟩ := hNx_ne; exact ⟨r, (hNxFin_mem r).mpr hr⟩
  let t_of (r : Fin n → ℤ) : ℝ :=
    matBilin ℝ C.G p₀ (castVec ℝ r) / (matBilin ℝ C.G p₀ (castVec ℝ r) - matBilin ℝ C.G x' (castVec ℝ r))
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := NxFin.exists_min_image t_of hNxFin_ne
  have hr₀_Nx : r₀ ∈ C.sepRoots p₀ x := (hNxFin_mem r₀).mp hr₀_mem
  have hr₀_Nx' : r₀ ∈ C.sepRoots p₀ x' := hNx'_eq ▸ hr₀_Nx
  have hr₀_p0 : 0 < matBilin ℝ C.G p₀ (castVec ℝ r₀) := hr₀_Nx'.1.2
  have hr₀_x' : matBilin ℝ C.G x' (castVec ℝ r₀) < 0 := hr₀_Nx'.2
  have ht₀_pos : 0 < t_of r₀ := div_pos hr₀_p0 (by linarith)
  have ht₀_lt1 : t_of r₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let z_w : Fin n → ℝ := (1 - t_of r₀) • p₀ + t_of r₀ • x'
  have hzw_tl : C.isTimelike z_w := by
    have hx_tl' : ‖(C.lorentzEquiv x).2‖ < (C.lorentzEquiv x).1 := hx_tl
    have hp₀_tl' : ‖(C.lorentzEquiv p₀).2‖ < (C.lorentzEquiv p₀).1 := hp₀_tl
    have hx'_tl : ‖(C.lorentzEquiv x').2‖ < (C.lorentzEquiv x').1 := by
      have hx'b := hz'_O.1
      rw [← hFx', Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hx'b
      have h1 : |(C.lorentzEquiv x').1 - (C.lorentzEquiv x).1| < δ := by simpa [Real.dist_eq] using hx'b.1
      have h2 : ‖(C.lorentzEquiv x').2 - (C.lorentzEquiv x).2‖ < δ := by simpa [dist_eq_norm] using hx'b.2
      have h2' : ‖(C.lorentzEquiv x').2‖ - ‖(C.lorentzEquiv x).2‖ ≤ ‖(C.lorentzEquiv x').2 - (C.lorentzEquiv x).2‖ :=
        norm_sub_norm_le _ _
      dsimp only [δ] at h1 h2
      linarith [(abs_lt.mp h1).1]
    change ‖(C.lorentzEquiv ((1 - t_of r₀) • p₀ + t_of r₀ • x')).2‖ <
      (C.lorentzEquiv ((1 - t_of r₀) • p₀ + t_of r₀ • x')).1
    rw [map_add, map_smul, map_smul]
    have h1 : ‖(1 - t_of r₀) • (C.lorentzEquiv p₀).2 + t_of r₀ • (C.lorentzEquiv x').2‖ ≤
        (1 - t_of r₀) * ‖(C.lorentzEquiv p₀).2‖ + t_of r₀ * ‖(C.lorentzEquiv x').2‖ := by
      calc _ ≤ ‖(1 - t_of r₀) • (C.lorentzEquiv p₀).2‖ + ‖t_of r₀ • (C.lorentzEquiv x').2‖ := norm_add_le _ _
        _ = _ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg ht₀_pos.le]
    change ‖(1 - t_of r₀) • (C.lorentzEquiv p₀).2 + t_of r₀ • (C.lorentzEquiv x').2‖ <
      (1 - t_of r₀) * (C.lorentzEquiv p₀).1 + t_of r₀ * (C.lorentzEquiv x').1
    nlinarith [h1, hp₀_tl', hx'_tl, ht₀_pos, ht₀_lt1]
  have hzw_r0 : matBilin ℝ C.G z_w (castVec ℝ r₀) = 0 := by
    simp only [z_w, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, t_of]
    have hd : matBilin ℝ C.G p₀ (castVec ℝ r₀) - matBilin ℝ C.G x' (castVec ℝ r₀) ≠ 0 := by linarith
    field_simp
    ring
  have hzw_pos : ∀ r' ∈ C.posRoots p₀, r' ≠ r₀ → 0 < matBilin ℝ C.G z_w (castVec ℝ r') := by
    intro r' hr'P hr'ne
    have hr'_p0 : 0 < matBilin ℝ C.G p₀ (castVec ℝ r') := hr'P.2
    by_cases hr'N : matBilin ℝ C.G x' (castVec ℝ r') < 0
    · have hr'mem : r' ∈ NxFin := (hNxFin_mem r').mpr (hNx'_eq ▸ ⟨hr'P, hr'N⟩)
      have hle := hr₀_min r' hr'mem
      have hstrict : t_of r₀ < t_of r' := by
        apply lt_of_le_of_ne hle
        intro heq
        have hpair_mem : (r₀, r') ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr₀_mem, hr'mem⟩, hr'ne.symm⟩
        have hne0 := hz'_no_tie (tieFunc (r₀, r')) (Finset.mem_image.mpr ⟨(r₀, r'), hpair_mem, rfl⟩)
        apply hne0
        simp only [tieFunc, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          C.pairFunc_apply, ← hFx', C.lorentzEquiv_pairing]
        dsimp only [t_of] at heq
        have hd0 : matBilin ℝ C.G p₀ (castVec ℝ r₀) - matBilin ℝ C.G x' (castVec ℝ r₀) ≠ 0 := by linarith
        have hd' : matBilin ℝ C.G p₀ (castVec ℝ r') - matBilin ℝ C.G x' (castVec ℝ r') ≠ 0 := by linarith
        rw [div_eq_div_iff hd0 hd'] at heq
        linarith
      simp only [z_w, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have hd' : 0 < matBilin ℝ C.G p₀ (castVec ℝ r') - matBilin ℝ C.G x' (castVec ℝ r') := by linarith
      have hlt' : t_of r₀ * (matBilin ℝ C.G p₀ (castVec ℝ r') - matBilin ℝ C.G x' (castVec ℝ r')) <
          matBilin ℝ C.G p₀ (castVec ℝ r') := (lt_div_iff₀ hd').mp hstrict
      linarith
    · push_neg at hr'N
      simp only [z_w, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      nlinarith [hr'_p0, ht₀_pos, ht₀_lt1]
  refine ⟨r₀, ⟨hr₀_Nx.1, z_w, hzw_tl, hzw_r0, hzw_pos⟩, hr₀_Nx, ?_⟩
  intro r hrP hrne
  let r' : Fin n → ℤ := r + matBilin ℤ C.G r r₀ • r₀
  have hr'_cast : castVec ℝ r' = HGM.Core.CoxeterTits.rootRefl (matBilin ℝ C.G) (castVec ℝ r₀) (castVec ℝ r) := by
    ext i; simp [r', castVec, HGM.Core.CoxeterTits.rootRefl_apply, C.matBilin_cast]
  have hr'_phi : r' ∈ C.rootSet := by
    have hsymZ := matBilin_isSymm ℤ C.G_symm
    change matBilin ℤ C.G r' r' = -2
    have hr_n : matBilin ℤ C.G r r = -2 := hrP.1
    have hr0_n : matBilin ℤ C.G r₀ r₀ = -2 := hr₀_Nx.1.1
    simp only [r', BilinForm.add_left, BilinForm.add_right, BilinForm.smul_left,
      BilinForm.smul_right, hr_n, hr0_n, hsymZ.eq r₀ r]
    ring
  refine ⟨hr'_phi, ?_⟩
  by_contra hle; push_neg at hle
  have hneg : matBilin ℝ C.G p₀ (castVec ℝ r') < 0 := lt_of_le_of_ne hle (hp₀_off r' hr'_phi)
  have hzw_r' : 0 < matBilin ℝ C.G z_w (castVec ℝ r') := by
    have hr0_q : matBilin ℝ C.G (castVec ℝ r₀) (castVec ℝ r₀) = -2 := by
      rw [C.matBilin_cast, hr₀_Nx.1.1]; norm_num
    have hself := HGM.Core.CoxeterTits.rootRefl_self_adj hQ_symm hr0_q z_w (castVec ℝ r)
    have hfix : HGM.Core.CoxeterTits.rootRefl (matBilin ℝ C.G) (castVec ℝ r₀) z_w = z_w := by
      simp [HGM.Core.CoxeterTits.rootRefl_apply, hzw_r0]
    rw [hr'_cast, ← hself, hfix]
    exact hzw_pos r hrP hrne
  have hmr'_P : -r' ∈ C.posRoots p₀ := C.posRoots_neg hr'_phi hneg
  have hmr'_zw : matBilin ℝ C.G z_w (castVec ℝ (-r')) < 0 := by
    have : castVec ℝ (-r') = -castVec ℝ r' := by ext i; simp [castVec]
    rw [this, map_neg]; linarith
  have hmr'_ne : -r' ≠ r₀ := by intro heq; rw [heq, hzw_r0] at hmr'_zw; linarith
  linarith [hzw_pos (-r') hmr'_P hmr'_ne]

/-- Auxiliary convexity bound: the segment between two future-timelike points of norm `> 2`
stays strictly inside `{Q(z, z) > 2}`. -/
private theorem horoball_segment_gt_two (p₀ x : Fin n → ℝ)
    (hp₀_q : 2 < matBilin ℝ C.G p₀ p₀) (hp₀_tl : C.isTimelike p₀)
    (hx_q : 2 < matBilin ℝ C.G x x) (hx_tl : C.isTimelike x)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    2 < matBilin ℝ C.G ((1 - t) • p₀ + t • x) ((1 - t) • p₀ + t • x) := by
  have hQ_symm : (matBilin ℝ C.G).IsSymm := matBilin_isSymm ℝ C.G_symm
  have hpx_gt2 : 2 < matBilin ℝ C.G p₀ x := by
    have h1 : ‖(C.lorentzEquiv p₀).2‖ ^ 2 < (C.lorentzEquiv p₀).1 ^ 2 - 2 := by
      have := HGM.Lorentz.quadratic_eq (C.lorentzEquiv p₀); rw [C.lorentzEquiv_quad] at this; linarith
    have h2 : ‖(C.lorentzEquiv x).2‖ ^ 2 < (C.lorentzEquiv x).1 ^ 2 - 2 := by
      have := HGM.Lorentz.quadratic_eq (C.lorentzEquiv x); rw [C.lorentzEquiv_quad] at this; linarith
    have hcs := abs_real_inner_le_norm (C.lorentzEquiv p₀).2 (C.lorentzEquiv x).2
    have hprod : ‖(C.lorentzEquiv p₀).2‖ ^ 2 * ‖(C.lorentzEquiv x).2‖ ^ 2 <
        ((C.lorentzEquiv p₀).1 ^ 2 - 2) * ((C.lorentzEquiv x).1 ^ 2 - 2) :=
      mul_lt_mul'' h1 h2 (sq_nonneg _) (sq_nonneg _)
    have hge : 4 * (C.lorentzEquiv p₀).1 * (C.lorentzEquiv x).1 ≤
        2 * ((C.lorentzEquiv p₀).1 ^ 2 + (C.lorentzEquiv x).1 ^ 2) := by
      nlinarith [sq_nonneg ((C.lorentzEquiv p₀).1 - (C.lorentzEquiv x).1)]
    have hcs2 : (inner ℝ (C.lorentzEquiv p₀).2 (C.lorentzEquiv x).2) ^ 2 ≤
        ‖(C.lorentzEquiv p₀).2‖ ^ 2 * ‖(C.lorentzEquiv x).2‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hsq_lt : (inner ℝ (C.lorentzEquiv p₀).2 (C.lorentzEquiv x).2) ^ 2 <
        ((C.lorentzEquiv p₀).1 * (C.lorentzEquiv x).1 - 2) ^ 2 := by nlinarith
    have hp0' : ‖(C.lorentzEquiv p₀).2‖ < (C.lorentzEquiv p₀).1 := hp₀_tl
    have hx' : ‖(C.lorentzEquiv x).2‖ < (C.lorentzEquiv x).1 := hx_tl
    have hp1 : 0 < (C.lorentzEquiv p₀).1 := by linarith [norm_nonneg (C.lorentzEquiv p₀).2]
    have hx1 : 0 < (C.lorentzEquiv x).1 := by linarith [norm_nonneg (C.lorentzEquiv x).2]
    have hfp0 : 2 < (C.lorentzEquiv p₀).1 ^ 2 := by nlinarith [sq_nonneg ‖(C.lorentzEquiv p₀).2‖]
    have hfx : 2 < (C.lorentzEquiv x).1 ^ 2 := by nlinarith [sq_nonneg ‖(C.lorentzEquiv x).2‖]
    have hpos_rhs : 0 < (C.lorentzEquiv p₀).1 * (C.lorentzEquiv x).1 - 2 := by nlinarith
    rw [← C.lorentzEquiv_pairing]; unfold HGM.Lorentz.pairing
    nlinarith [sq_nonneg ((C.lorentzEquiv p₀).1 * (C.lorentzEquiv x).1 - 2 -
      inner ℝ (C.lorentzEquiv p₀).2 (C.lorentzEquiv x).2)]
  have hexpand : matBilin ℝ C.G ((1 - t) • p₀ + t • x) ((1 - t) • p₀ + t • x) =
      (1 - t) ^ 2 * matBilin ℝ C.G p₀ p₀ + 2 * (1 - t) * t * matBilin ℝ C.G p₀ x +
      t ^ 2 * matBilin ℝ C.G x x := by
    simp only [BilinForm.add_left, BilinForm.add_right, BilinForm.smul_left, BilinForm.smul_right,
      hQ_symm.eq x p₀]
    ring
  rw [hexpand]
  have h1 : (1 - t) ^ 2 * 2 < (1 - t) ^ 2 * matBilin ℝ C.G p₀ p₀ :=
    mul_lt_mul_of_pos_left hp₀_q (sq_pos_of_pos (sub_pos.mpr ht1))
  have h2 : 2 * (1 - t) * t * 2 < 2 * (1 - t) * t * matBilin ℝ C.G p₀ x :=
    mul_lt_mul_of_pos_left hpx_gt2 (by nlinarith)
  have h3 : t ^ 2 * 2 < t ^ 2 * matBilin ℝ C.G x x :=
    mul_lt_mul_of_pos_left hx_q (sq_pos_of_pos ht0)
  linarith [show (1 - t) ^ 2 * 2 + 2 * (1 - t) * t * 2 + t ^ 2 * 2 = 2 by ring]

/-- **Step 4**: Strong induction on `|sepRoots p₀ x|` bringing `x` into `chamber p₀` via
`wallSubgroup p₀`, and via `uWallSubgroup` whenever `x` lies in the horoball `{Q(x, u) = 1, Q(x, x) > 2}`. -/
private theorem move_to_chamber (p₀ : Fin n → ℝ)
    (hp₀_u : matBilin ℝ C.G p₀ (castVec ℝ C.uVec) = 1)
    (hp₀_q : 2 < matBilin ℝ C.G p₀ p₀)
    (hp₀_tl : C.isTimelike p₀)
    (hp₀_off : ∀ r ∈ C.rootSet, matBilin ℝ C.G p₀ (castVec ℝ r) ≠ 0) :
    ∀ k : ℕ, ∀ x : Fin n → ℝ,
      (hx_tl : C.isTimelike x) → (∀ r ∈ C.rootSet, matBilin ℝ C.G x (castVec ℝ r) ≠ 0) →
      (C.sepRoots_finite p₀ x hp₀_tl hx_tl).toFinset.card = k →
      (∃ w ∈ C.wallSubgroup p₀, realExt w.val x ∈ C.chamber p₀) ∧
      (matBilin ℝ C.G x (castVec ℝ C.uVec) = 1 → 2 < matBilin ℝ C.G x x →
        ∃ w ∈ C.uWallSubgroup, realExt w.val x ∈ C.chamber p₀) := by
  classical
  have hQ_symm : (matBilin ℝ C.G).IsSymm := matBilin_isSymm ℝ C.G_symm
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hx_tl hx_off hk
    by_cases hk0 : k = 0
    · have hch : x ∈ C.chamber p₀ := by
        refine ⟨hx_tl, fun r hrP => ?_⟩
        by_contra hle; push_neg at hle
        have hneg : matBilin ℝ C.G x (castVec ℝ r) < 0 := lt_of_le_of_ne hle (hx_off r hrP.1)
        have hmem : r ∈ (C.sepRoots_finite p₀ x hp₀_tl hx_tl).toFinset :=
          (C.sepRoots_finite p₀ x hp₀_tl hx_tl).mem_toFinset.mpr ⟨hrP, hneg⟩
        have hpos : 0 < (C.sepRoots_finite p₀ x hp₀_tl hx_tl).toFinset.card :=
          Finset.card_pos.mpr ⟨r, hmem⟩
        omega
      exact ⟨⟨1, (C.wallSubgroup p₀).one_mem, by simpa [realExt_one] using hch⟩,
        fun _ _ => ⟨1, C.uWallSubgroup.one_mem, by simpa [realExt_one] using hch⟩⟩
    · have hne : (C.sepRoots p₀ x).Nonempty := by
        obtain ⟨r, hr⟩ := Finset.card_pos.mp
          (by omega : 0 < (C.sepRoots_finite p₀ x hp₀_tl hx_tl).toFinset.card)
        exact ⟨r, (C.sepRoots_finite p₀ x hp₀_tl hx_tl).mem_toFinset.mp hr⟩
      obtain ⟨r₀, hr₀_wall, hr₀_Nx, hbij⟩ :=
        C.strip_separating_wall p₀ x hp₀_tl hp₀_off hx_tl hx_off hne
      let sr₀ : IntOrthGroup C.G := intRootRefl C.G_symm r₀ hr₀_wall.1.1
      have hsr₀_WS : sr₀ ∈ C.wallSubgroup p₀ := Subgroup.subset_closure ⟨r₀, hr₀_wall, rfl⟩
      let x₁ : Fin n → ℝ := realExt sr₀.val x
      have hx₁_eq : x₁ = HGM.Core.CoxeterTits.rootRefl (matBilin ℝ C.G) (castVec ℝ r₀) x :=
        C.realExt_intRootRefl r₀ hr₀_wall.1.1 x
      have hr₀_q : matBilin ℝ C.G (castVec ℝ r₀) (castVec ℝ r₀) = -2 := by
        rw [C.matBilin_cast, hr₀_wall.1.1]; norm_num
      have hx₁_tl : C.isTimelike x₁ := by
        change ‖(C.lorentzEquiv x₁).2‖ < (C.lorentzEquiv x₁).1
        have hFx₁ : C.lorentzEquiv x₁ =
            C.lorentzEquiv x + HGM.Lorentz.pairing (C.lorentzEquiv x) (C.lorentzEquiv (castVec ℝ r₀)) •
              C.lorentzEquiv (castVec ℝ r₀) := by
          rw [hx₁_eq, HGM.Core.CoxeterTits.rootRefl_apply, map_add, map_smul, C.lorentzEquiv_pairing]
        rw [hFx₁]
        exact rootRefl_preserves_futureTimelike (by rw [C.lorentzEquiv_quad, hr₀_q]) hx_tl
      have hx₁_off : ∀ r ∈ C.rootSet, matBilin ℝ C.G x₁ (castVec ℝ r) ≠ 0 := by
        intro r hr
        rw [hx₁_eq, HGM.Core.CoxeterTits.rootRefl_self_adj hQ_symm hr₀_q]
        let r' : Fin n → ℤ := r + matBilin ℤ C.G r r₀ • r₀
        have hr'_cast : HGM.Core.CoxeterTits.rootRefl (matBilin ℝ C.G) (castVec ℝ r₀) (castVec ℝ r) = castVec ℝ r' := by
          ext i; simp [r', castVec, HGM.Core.CoxeterTits.rootRefl_apply, C.matBilin_cast]
        rw [hr'_cast]
        apply hx_off r'
        have hsymZ := matBilin_isSymm ℤ C.G_symm
        change matBilin ℤ C.G r' r' = -2
        have hr_n : matBilin ℤ C.G r r = -2 := hr
        have hr0_n : matBilin ℤ C.G r₀ r₀ = -2 := hr₀_wall.1.1
        simp only [r', BilinForm.add_left, BilinForm.add_right, BilinForm.smul_left,
          BilinForm.smul_right, hr_n, hr0_n, hsymZ.eq r₀ r]
        ring
      let reflZ (r : Fin n → ℤ) : Fin n → ℤ := r + matBilin ℤ C.G r r₀ • r₀
      have hreflZ_inv : ∀ r, reflZ (reflZ r) = r := by
        intro r; ext i
        have hr0_n : matBilin ℤ C.G r₀ r₀ = -2 := hr₀_wall.1.1
        simp only [reflZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, BilinForm.add_left,
          BilinForm.smul_left, hr0_n]
        ring
      have hcard_lt : (C.sepRoots_finite p₀ x₁ hp₀_tl hx₁_tl).toFinset.card < k := by
        rw [← hk]
        have hsub : (C.sepRoots_finite p₀ x₁ hp₀_tl hx₁_tl).toFinset.image reflZ ⊆
            (C.sepRoots_finite p₀ x hp₀_tl hx_tl).toFinset.erase r₀ := by
          intro r' hr'
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
          have hr_N : r ∈ C.sepRoots p₀ x₁ :=
            (C.sepRoots_finite p₀ x₁ hp₀_tl hx₁_tl).mem_toFinset.mp hr
          have hr_ne_r0 : r ≠ r₀ := by
            intro heq
            have hq1 : matBilin ℝ C.G x₁ (castVec ℝ r₀) = -matBilin ℝ C.G x (castVec ℝ r₀) := by
              rw [hx₁_eq, HGM.Core.CoxeterTits.rootRefl_apply, map_add, map_smul,
                LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hr₀_q]; ring
            have hneg_x1 : matBilin ℝ C.G x₁ (castVec ℝ r₀) < 0 := by rw [← heq]; exact hr_N.2
            have hneg_x : matBilin ℝ C.G x (castVec ℝ r₀) < 0 := hr₀_Nx.2
            linarith
          have hr'_P : reflZ r ∈ C.posRoots p₀ := hbij r hr_N.1 hr_ne_r0
          have hr'_ne : reflZ r ≠ r₀ := by
            intro heq
            have h1 := congrArg reflZ heq
            rw [hreflZ_inv] at h1
            have hr0_n : matBilin ℤ C.G r₀ r₀ = -2 := hr₀_wall.1.1
            have hr0_neg : reflZ r₀ = -r₀ := by
              ext i; simp only [reflZ, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hr0_n]; ring
            rw [hr0_neg] at h1
            have : matBilin ℝ C.G p₀ (castVec ℝ r) = -matBilin ℝ C.G p₀ (castVec ℝ r₀) := by
              rw [h1]; have : castVec ℝ (-r₀) = -castVec ℝ r₀ := by ext i; simp [castVec]
              rw [this, map_neg]
            have h1p : 0 < matBilin ℝ C.G p₀ (castVec ℝ r) := hr_N.1.2
            have h2p : 0 < matBilin ℝ C.G p₀ (castVec ℝ r₀) := hr₀_wall.1.2
            linarith
          have hr'_neg : matBilin ℝ C.G x (castVec ℝ (reflZ r)) < 0 := by
            have hcast : castVec ℝ (reflZ r) =
                HGM.Core.CoxeterTits.rootRefl (matBilin ℝ C.G) (castVec ℝ r₀) (castVec ℝ r) := by
              ext i; simp [reflZ, castVec, HGM.Core.CoxeterTits.rootRefl_apply, C.matBilin_cast]
            rw [hcast, ← HGM.Core.CoxeterTits.rootRefl_self_adj hQ_symm hr₀_q, ← hx₁_eq]
            exact hr_N.2
          exact Finset.mem_erase.mpr ⟨hr'_ne, (C.sepRoots_finite p₀ x hp₀_tl hx_tl).mem_toFinset.mpr ⟨hr'_P, hr'_neg⟩⟩
        have hinj : Set.InjOn reflZ (C.sepRoots_finite p₀ x₁ hp₀_tl hx₁_tl).toFinset := by
          intro a _ b _ hab
          have := congrArg reflZ hab; rwa [hreflZ_inv, hreflZ_inv] at this
        calc (C.sepRoots_finite p₀ x₁ hp₀_tl hx₁_tl).toFinset.card
            = ((C.sepRoots_finite p₀ x₁ hp₀_tl hx₁_tl).toFinset.image reflZ).card :=
                (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((C.sepRoots_finite p₀ x hp₀_tl hx_tl).toFinset.erase r₀).card := Finset.card_le_card hsub
          _ < (C.sepRoots_finite p₀ x hp₀_tl hx_tl).toFinset.card :=
                Finset.card_erase_lt_of_mem ((C.sepRoots_finite p₀ x hp₀_tl hx_tl).mem_toFinset.mpr hr₀_Nx)
      have hrec := ih _ hcard_lt x₁ hx₁_tl hx₁_off rfl
      constructor
      · obtain ⟨w', hw', hch'⟩ := hrec.1
        refine ⟨w' * sr₀, (C.wallSubgroup p₀).mul_mem hw' hsr₀_WS, ?_⟩
        change realExt (w'.val * sr₀.val) x ∈ C.chamber p₀
        rw [realExt_mul, LinearEquiv.mul_apply]; exact hch'
      · intro hxu hxx
        have hr₀_u : matBilin ℤ C.G r₀ C.uVec = 0 := by
          by_contra hne0
          let a := matBilin ℝ C.G p₀ (castVec ℝ r₀)
          let b := matBilin ℝ C.G x (castVec ℝ r₀)
          have ha : 0 < a := hr₀_Nx.1.2
          have hb : b < 0 := hr₀_Nx.2
          let t := a / (a - b)
          have ht0 : 0 < t := div_pos ha (by linarith)
          have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          let z := (1 - t) • p₀ + t • x
          have hzu : matBilin ℝ C.G z (castVec ℝ C.uVec) = 1 := by
            simp only [z, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              smul_eq_mul, hp₀_u, hxu]; ring
          have hzz : 2 < matBilin ℝ C.G z z :=
            C.horoball_segment_gt_two p₀ x hp₀_q hp₀_tl hxx hx_tl t ht0 ht1
          have hzr0 : matBilin ℝ C.G z (castVec ℝ r₀) = 0 := by
            simp only [z, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
            change (1 - t) * a + t * b = 0
            dsimp only [t]
            field_simp [show a - b ≠ 0 by linarith]
            ring
          exact C.horoball_misses_non_u_root z hzu hzz r₀ hr₀_wall.1.1 hne0 hzr0
        have hsr₀_Wu : sr₀ ∈ C.uWallSubgroup := Subgroup.subset_closure ⟨r₀, hr₀_wall.1.1, hr₀_u, rfl⟩
        have hx₁_u : matBilin ℝ C.G x₁ (castVec ℝ C.uVec) = 1 := by
          rw [hx₁_eq, HGM.Core.CoxeterTits.rootRefl_apply, map_add, map_smul,
            LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hxu, C.matBilin_cast, hr₀_u,
            Int.cast_zero, mul_zero, add_zero]
        have hx₁_q : 2 < matBilin ℝ C.G x₁ x₁ := by
          rw [hx₁_eq, HGM.Core.CoxeterTits.rootRefl_isometry hQ_symm hr₀_q]; exact hxx
        obtain ⟨w', hw', hch'⟩ := hrec.2 hx₁_u hx₁_q
        refine ⟨w' * sr₀, C.uWallSubgroup.mul_mem hw' hsr₀_Wu, ?_⟩
        change realExt (w'.val * sr₀.val) x ∈ C.chamber p₀
        rw [realExt_mul, LinearEquiv.mul_apply]; exact hch'

/-- **Step 5a**: Given a positive root `rP`, construct a generic timelike point `z` on the mirror
`{Q(·, rP) = 0}` together with a nearby off-mirror timelike point `x_plus` on the positive side of
`rP` that has the exact same sign as `z` on every other positive root. -/
private theorem exists_generic_mirror_point (p₀ : Fin n → ℝ)
    (hp₀_off : ∀ r ∈ C.rootSet, matBilin ℝ C.G p₀ (castVec ℝ r) ≠ 0)
    (rP : Fin n → ℤ) (hrP_mem : rP ∈ C.posRoots p₀) :
    ∃ z x_plus : Fin n → ℝ,
      matBilin ℝ C.G z (castVec ℝ rP) = 0 ∧
      C.isTimelike z ∧
      (∀ r' ∈ C.posRoots p₀, r' ≠ rP → matBilin ℝ C.G z (castVec ℝ r') ≠ 0) ∧
      C.isTimelike x_plus ∧
      0 < matBilin ℝ C.G x_plus (castVec ℝ rP) ∧
      (∀ r' ∈ C.posRoots p₀, r' ≠ rP →
        (0 < matBilin ℝ C.G x_plus (castVec ℝ r') ↔ 0 < matBilin ℝ C.G z (castVec ℝ r')) ∧
        matBilin ℝ C.G x_plus (castVec ℝ r') ≠ 0) ∧
      (∀ r' ∈ C.rootSet, matBilin ℝ C.G x_plus (castVec ℝ r') ≠ 0) ∧
      0 < matBilin ℝ C.G z x_plus := by
  classical
  let rL := C.lorentzEquiv (castVec ℝ rP)
  have hrP_n : matBilin ℤ C.G rP rP = -2 := hrP_mem.1
  have hrL_q : rL.1 ^ 2 - ‖rL.2‖ ^ 2 = -2 := by
    have : HGM.Lorentz.quadratic rL = -2 := by rw [C.lorentzEquiv_quad, C.matBilin_cast, hrP_n]; norm_num
    rwa [HGM.Lorentz.quadratic_eq] at this
  have hrL2_pos : 0 < ‖rL.2‖ := by
    have hsq : 0 < ‖rL.2‖ ^ 2 := by nlinarith [sq_nonneg rL.1]
    exact pos_of_mul_pos_left (by nlinarith) (norm_nonneg rL.2)
  let z0L : ℝ × EuclideanSpace ℝ (Fin (n - 1)) := (‖rL.2‖ ^ 2, rL.1 • rL.2)
  have hz0_tl : ‖z0L.2‖ < z0L.1 := by
    change ‖rL.1 • rL.2‖ < ‖rL.2‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs]
    have hlt : |rL.1| < ‖rL.2‖ := by nlinarith [sq_abs rL.1, norm_nonneg rL.2, abs_nonneg rL.1]
    nlinarith
  have hz0_orth : HGM.Lorentz.pairing z0L rL = 0 := by
    unfold HGM.Lorentz.pairing
    simp only [z0L, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]; ring
  let Hr := LinearMap.ker (C.pairFunc rP)
  have hz0_Hr : z0L ∈ Hr := by change C.pairFunc rP z0L = 0; rw [C.pairFunc_apply]; exact hz0_orth
  let δ : ℝ := (z0L.1 - ‖z0L.2‖) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let ε := (z0L.1 - ‖z0L.2‖) / 2
  let M := z0L.1 + δ
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hRfin := finite_int_roots_meeting_region C.lorentzEquiv ε M hε_pos
  let R_other := hRfin.toFinset.filter (fun r' => r' ∈ C.posRoots p₀ ∧ r' ≠ rP)
  let L_res (r' : Fin n → ℤ) : Hr →ₗ[ℝ] ℝ := (C.pairFunc r').comp Hr.subtype
  let H_other := R_other.image L_res
  have hH_other_ne : ∀ f ∈ H_other, f ≠ 0 := by
    intro f hf h0
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hf
    simp only [R_other, Finset.mem_filter] at hr'
    let c : ℝ := -(C.pairFunc r' rL) / 2
    have hlin_eq : ∀ z, C.pairFunc r' z = c * C.pairFunc rP z := by
      intro z
      let w := z + (C.pairFunc rP z / 2) • rL
      have hw_Hr : w ∈ Hr := by
        change C.pairFunc rP (z + (C.pairFunc rP z / 2) • rL) = 0
        rw [map_add, map_smul, smul_eq_mul]
        have hrr : C.pairFunc rP rL = -2 := by
          rw [C.pairFunc_apply, C.lorentzEquiv_pairing, C.matBilin_cast, hrP_n]; norm_num
        rw [hrr]; ring
      have hw0 : C.pairFunc r' w = 0 := congrArg (fun g : Hr →ₗ[ℝ] ℝ => g ⟨w, hw_Hr⟩) h0
      simp only [w, map_add, map_smul, smul_eq_mul] at hw0
      dsimp only [c]; linarith
    have hdiff0 : castVec ℝ r' - c • castVec ℝ rP = 0 := by
      apply C.lorentzEquiv.injective; rw [map_zero]
      have horth : ∀ z, HGM.Lorentz.pairing z (C.lorentzEquiv (castVec ℝ r' - c • castVec ℝ rP)) = 0 := by
        intro z
        rw [← C.lorentzEquiv.apply_symm_apply z, C.lorentzEquiv_pairing, map_sub,
          map_smul, smul_eq_mul, ← C.lorentzEquiv_pairing, ← C.lorentzEquiv_pairing,
          C.lorentzEquiv.apply_symm_apply, ← C.pairFunc_apply, ← C.pairFunc_apply, hlin_eq]
        ring
      refine Prod.ext ?_ ?_
      · simpa [HGM.Lorentz.pairing] using horth (1, 0)
      · have := horth (0, (C.lorentzEquiv (castVec ℝ r' - c • castVec ℝ rP)).2)
        simp only [HGM.Lorentz.pairing, zero_mul, zero_sub, neg_eq_zero] at this
        exact inner_self_eq_zero.mp this
    have heq_r : castVec ℝ r' = c • castVec ℝ rP := sub_eq_zero.mp hdiff0
    have hc_pos : 0 < c := by
      have h := congrArg (fun v => matBilin ℝ C.G p₀ v) heq_r
      dsimp only at h
      rw [map_smul, smul_eq_mul] at h
      nlinarith [hr'.2.1.2, hrP_mem.2]
    have hsq : -2 = c ^ 2 * (-2) := by
      have h := congrArg (fun v => matBilin ℝ C.G v v) heq_r
      dsimp only at h
      have hr'_n : matBilin ℤ C.G r' r' = -2 := hr'.2.1.1
      rw [BilinForm.smul_left, BilinForm.smul_right, C.matBilin_cast, C.matBilin_cast, hr'_n, hrP_n] at h
      push_cast at h; linarith
    have hc1 : c = 1 := by nlinarith
    rw [hc1, one_smul] at heq_r
    exact hr'.2.2 (funext fun i => Int.cast_injective (congrFun heq_r i))
  let O_Hr : Set Hr := {v : Hr | (v : ℝ × EuclideanSpace ℝ (Fin (n - 1))) ∈ Metric.ball z0L δ}
  have hO_Hr_open : IsOpen O_Hr := Metric.isOpen_ball.preimage continuous_subtype_val
  have hO_Hr_ne : O_Hr.Nonempty := ⟨⟨z0L, hz0_Hr⟩, Metric.mem_ball_self hδ_pos⟩
  obtain ⟨z_sub, hz_ball, hz_off_other⟩ :=
    exists_mem_open_forall_ne_zero hO_Hr_open hO_Hr_ne H_other hH_other_ne
  let z : Fin n → ℝ := C.lorentzEquiv.symm z_sub.val
  have hFz : C.lorentzEquiv z = z_sub.val := C.lorentzEquiv.apply_symm_apply _
  have hz_rP : matBilin ℝ C.G z (castVec ℝ rP) = 0 := by
    have h0 : C.pairFunc rP z_sub.val = 0 := z_sub.property
    rwa [C.pairFunc_apply, ← hFz, C.lorentzEquiv_pairing] at h0
  have hball_props : ∀ w : ℝ × EuclideanSpace ℝ (Fin (n - 1)), w ∈ Metric.ball z0L δ →
      ε < w.1 - ‖w.2‖ ∧ w.1 < M := by
    intro w hw
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hw
    have h1 : |w.1 - z0L.1| < δ := by simpa [Real.dist_eq] using hw.1
    have h2 : ‖w.2 - z0L.2‖ < δ := by simpa [dist_eq_norm] using hw.2
    have h2' : ‖w.2‖ - ‖z0L.2‖ ≤ ‖w.2 - z0L.2‖ := norm_sub_norm_le _ _
    dsimp only [ε, M, δ] at h1 h2 ⊢
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
  have hz_tl : C.isTimelike z := by
    have h1 := (hball_props z_sub.val hz_ball).1
    change ‖(C.lorentzEquiv z).2‖ < (C.lorentzEquiv z).1
    rw [hFz]; linarith
  have hz_other_ne : ∀ r' ∈ C.posRoots p₀, r' ≠ rP → matBilin ℝ C.G z (castVec ℝ r') ≠ 0 := by
    intro r' hr'P hr'ne h0
    have hbp := hball_props z_sub.val hz_ball
    have hr'_in : r' ∈ R_other := by
      refine Finset.mem_filter.mpr ⟨hRfin.mem_toFinset.mpr ⟨?_, z_sub.val, hbp.1.le, hbp.2.le, ?_⟩, hr'P, hr'ne⟩
      · change HGM.Lorentz.quadratic (C.lorentzEquiv (castVec ℝ r')) = -2
        rw [C.lorentzEquiv_quad, C.matBilin_cast, hr'P.1]; norm_num
      · change HGM.Lorentz.pairing z_sub.val (C.lorentzEquiv (castVec ℝ r')) = 0
        rw [← hFz, C.lorentzEquiv_pairing]; exact h0
    exact hz_off_other (L_res r') (Finset.mem_image.mpr ⟨r', hr'_in, rfl⟩)
      (by change C.pairFunc r' z_sub.val = 0; rw [C.pairFunc_apply, ← hFz, C.lorentzEquiv_pairing]; exact h0)
  let d_ball : ℝ := δ - dist z_sub.val z0L
  have hd_ball : 0 < d_ball := sub_pos.mpr (Metric.mem_ball.mp hz_ball)
  let ratio (r' : Fin n → ℤ) : ℝ :=
    |matBilin ℝ C.G z (castVec ℝ r')| / (|matBilin ℝ C.G (castVec ℝ rP) (castVec ℝ r')| + 1)
  let η : ℝ :=
    min (d_ball / (2 * (‖rL‖ + 1)))
      (if hne : R_other.Nonempty then (R_other.image ratio).min' (hne.image _) / 2 else 1)
  have hη_pos : 0 < η := by
    refine lt_min (div_pos hd_ball (by positivity)) ?_
    split_ifs with hne
    · apply half_pos
      rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hy
      simp only [R_other, Finset.mem_filter] at hr'
      exact div_pos (abs_pos.mpr (hz_other_ne r' hr'.2.1 hr'.2.2)) (by positivity)
    · exact one_pos
  let x_plus : Fin n → ℝ := z - η • castVec ℝ rP
  have hFx_ball : C.lorentzEquiv x_plus ∈ Metric.ball z0L δ := by
    rw [Metric.mem_ball]
    have hdist : dist (C.lorentzEquiv x_plus) z_sub.val = η * ‖rL‖ := by
      rw [dist_eq_norm, map_sub, map_smul, hFz, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hη_pos.le]
    have hle1 : η ≤ d_ball / (2 * (‖rL‖ + 1)) := min_le_left _ _
    have hlt2 : η * ‖rL‖ < d_ball := by
      have h1 : d_ball / (2 * (‖rL‖ + 1)) * ‖rL‖ = d_ball * (‖rL‖ / (2 * (‖rL‖ + 1))) := by ring
      have h2 : ‖rL‖ / (2 * (‖rL‖ + 1)) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith [norm_nonneg rL])
      nlinarith [norm_nonneg rL]
    calc dist (C.lorentzEquiv x_plus) z0L
        ≤ dist (C.lorentzEquiv x_plus) z_sub.val + dist z_sub.val z0L := dist_triangle _ _ _
      _ = η * ‖rL‖ + dist z_sub.val z0L := by rw [hdist]
      _ < δ := by linarith
  have hx_plus_tl : C.isTimelike x_plus := by
    have h1 := (hball_props (C.lorentzEquiv x_plus) hFx_ball).1
    change ‖(C.lorentzEquiv x_plus).2‖ < (C.lorentzEquiv x_plus).1
    linarith
  have hx_plus_rP : 0 < matBilin ℝ C.G x_plus (castVec ℝ rP) := by
    simp only [x_plus, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hz_rP, C.matBilin_cast, hrP_n]
    push_cast; linarith
  have hx_plus_sign : ∀ r' ∈ C.posRoots p₀, r' ≠ rP →
      (0 < matBilin ℝ C.G x_plus (castVec ℝ r') ↔ 0 < matBilin ℝ C.G z (castVec ℝ r')) ∧
      matBilin ℝ C.G x_plus (castVec ℝ r') ≠ 0 := by
    intro r' hr'P hr'ne
    by_cases hmem : r' ∈ R_other
    · have hne : R_other.Nonempty := ⟨r', hmem⟩
      have hle_min : η ≤ ratio r' / 2 := by
        have h1 : η ≤ (R_other.image ratio).min' (hne.image _) / 2 := by
          simp [η, hne]
        have h2 : (R_other.image ratio).min' (hne.image _) ≤ ratio r' :=
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r', hmem, rfl⟩)
        linarith
      have hdiff_lt : |η * matBilin ℝ C.G (castVec ℝ rP) (castVec ℝ r')| < |matBilin ℝ C.G z (castVec ℝ r')| := by
        rw [abs_mul, abs_of_pos hη_pos]
        have hdenom_pos : 0 < |matBilin ℝ C.G (castVec ℝ rP) (castVec ℝ r')| + 1 := by positivity
        have h1 : ratio r' * |matBilin ℝ C.G (castVec ℝ rP) (castVec ℝ r')| < |matBilin ℝ C.G z (castVec ℝ r')| := by
          dsimp only [ratio]
          rw [div_mul_eq_mul_div, div_lt_iff₀ hdenom_pos]
          have hqz : 0 < |matBilin ℝ C.G z (castVec ℝ r')| := abs_pos.mpr (hz_other_ne r' hr'P hr'ne)
          nlinarith
        nlinarith [abs_nonneg (matBilin ℝ C.G (castVec ℝ rP) (castVec ℝ r'))]
      have hval : matBilin ℝ C.G x_plus (castVec ℝ r') =
          matBilin ℝ C.G z (castVec ℝ r') - η * matBilin ℝ C.G (castVec ℝ rP) (castVec ℝ r') := by
        simp only [x_plus, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hval]
      rcases lt_or_gt_of_ne (hz_other_ne r' hr'P hr'ne) with hneg | hpos
      · rw [abs_of_neg hneg] at hdiff_lt
        have hlt0 : matBilin ℝ C.G z (castVec ℝ r') - η * matBilin ℝ C.G (castVec ℝ rP) (castVec ℝ r') < 0 := by
          linarith [(abs_lt.mp hdiff_lt).1]
        exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, hlt0.ne⟩
      · rw [abs_of_pos hpos] at hdiff_lt
        have hgt0 : 0 < matBilin ℝ C.G z (castVec ℝ r') - η * matBilin ℝ C.G (castVec ℝ rP) (castVec ℝ r') := by
          linarith [(abs_lt.mp hdiff_lt).2]
        exact ⟨⟨fun _ => hpos, fun _ => hgt0⟩, hgt0.ne'⟩
    · have hno_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          matBilin ℝ C.G ((1 - t) • z + t • x_plus) (castVec ℝ r') ≠ 0 := by
        intro t ht h0
        apply hmem
        have hball_t : C.lorentzEquiv ((1 - t) • z + t • x_plus) ∈ Metric.ball z0L δ := by
          rw [map_add, map_smul, map_smul, hFz]
          exact (convex_ball z0L δ) hz_ball hFx_ball (by linarith [ht.2]) ht.1 (by ring)
        have hbp := hball_props _ hball_t
        refine Finset.mem_filter.mpr ⟨hRfin.mem_toFinset.mpr
          ⟨?_, C.lorentzEquiv ((1 - t) • z + t • x_plus), hbp.1.le, hbp.2.le, ?_⟩, hr'P, hr'ne⟩
        · change HGM.Lorentz.quadratic (C.lorentzEquiv (castVec ℝ r')) = -2
          rw [C.lorentzEquiv_quad, C.matBilin_cast, hr'P.1]; norm_num
        · change HGM.Lorentz.pairing (C.lorentzEquiv ((1 - t) • z + t • x_plus)) (C.lorentzEquiv (castVec ℝ r')) = 0
          rw [C.lorentzEquiv_pairing]; exact h0
      have hne_xp : matBilin ℝ C.G x_plus (castVec ℝ r') ≠ 0 := by
        have := hno_zero 1 ⟨zero_le_one, le_rfl⟩; simpa using this
      refine ⟨⟨fun hpos => ?_, fun hpos => ?_⟩, hne_xp⟩
      · by_contra hle; push_neg at hle
        have hneg : matBilin ℝ C.G z (castVec ℝ r') < 0 := lt_of_le_of_ne hle (hz_other_ne r' hr'P hr'ne)
        let t := -matBilin ℝ C.G z (castVec ℝ r') / (matBilin ℝ C.G x_plus (castVec ℝ r') - matBilin ℝ C.G z (castVec ℝ r'))
        have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        apply hno_zero t ht
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, t]
        have hd : matBilin ℝ C.G x_plus (castVec ℝ r') - matBilin ℝ C.G z (castVec ℝ r') ≠ 0 := by linarith
        field_simp; ring
      · by_contra hle; push_neg at hle
        have hneg : matBilin ℝ C.G x_plus (castVec ℝ r') < 0 := lt_of_le_of_ne hle hne_xp
        let t := matBilin ℝ C.G z (castVec ℝ r') / (matBilin ℝ C.G z (castVec ℝ r') - matBilin ℝ C.G x_plus (castVec ℝ r'))
        have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        apply hno_zero t ht
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, t]
        have hd : matBilin ℝ C.G z (castVec ℝ r') - matBilin ℝ C.G x_plus (castVec ℝ r') ≠ 0 := by linarith
        field_simp; ring
  have hx_plus_off : ∀ r' ∈ C.rootSet, matBilin ℝ C.G x_plus (castVec ℝ r') ≠ 0 := by
    intro r' hr'
    rcases lt_or_gt_of_ne (hp₀_off r' hr') with hneg | hpos
    · have hmr' : -r' ∈ C.posRoots p₀ := C.posRoots_neg hr' hneg
      intro h0
      have h0' : matBilin ℝ C.G x_plus (castVec ℝ (-r')) = 0 := by
        have : castVec ℝ (-r') = -castVec ℝ r' := by ext i; simp [castVec]
        rw [this, map_neg, h0, neg_zero]
      by_cases heq : -r' = rP
      · rw [heq] at h0'; linarith [hx_plus_rP]
      · exact (hx_plus_sign (-r') hmr' heq).2 h0'
    · by_cases heq : r' = rP
      · rw [heq]; exact hx_plus_rP.ne'
      · exact (hx_plus_sign r' ⟨hr', hpos⟩ heq).2
  have hz_xp_pos : 0 < matBilin ℝ C.G z x_plus := by
    simp only [x_plus, map_sub, map_smul, smul_eq_mul, hz_rP, mul_zero, sub_zero,
      ← C.lorentzEquiv_quad, HGM.Lorentz.quadratic_eq]
    have hz_tl' : ‖(C.lorentzEquiv z).2‖ < (C.lorentzEquiv z).1 := hz_tl
    nlinarith [norm_nonneg (C.lorentzEquiv z).2, hz_tl']
  exact ⟨z, x_plus, hz_rP, hz_tl, hz_other_ne, hx_plus_tl, hx_plus_rP, hx_plus_sign, hx_plus_off, hz_xp_pos⟩

/-- **Step 5b**: Every integral `(-2)`-reflection lies in `wallSubgroup p₀`. -/
private theorem reflSubgroup_le_wallSubgroup (p₀ : Fin n → ℝ)
    (hp₀_u : matBilin ℝ C.G p₀ (castVec ℝ C.uVec) = 1)
    (hp₀_q : 2 < matBilin ℝ C.G p₀ p₀)
    (hp₀_tl : C.isTimelike p₀)
    (hp₀_off : ∀ r ∈ C.rootSet, matBilin ℝ C.G p₀ (castVec ℝ r) ≠ 0) :
    reflSubgroup C.G_symm ≤ C.wallSubgroup p₀ := by
  classical
  rw [reflSubgroup, Subgroup.closure_le]
  rintro _ ⟨r, hr2, rfl⟩
  obtain ⟨rP, hrP_mem, hsr_eq⟩ : ∃ (rP : Fin n → ℤ) (hrP : rP ∈ C.posRoots p₀),
      intRootRefl C.G_symm r hr2 = intRootRefl C.G_symm rP hrP.1 := by
    rcases lt_or_gt_of_ne (hp₀_off r hr2) with hneg | hpos
    · refine ⟨-r, C.posRoots_neg hr2 hneg, ?_⟩
      apply Subtype.ext; ext x i
      change (x + matBilin ℚ C.G x (castVec ℚ r) • castVec ℚ r) i =
        (x + matBilin ℚ C.G x (castVec ℚ (-r)) • castVec ℚ (-r)) i
      have hcast : castVec ℚ (-r) = -castVec ℚ r := by ext j; simp [castVec]
      rw [hcast, map_neg, smul_neg, neg_smul, neg_neg]
    · exact ⟨r, ⟨hr2, hpos⟩, rfl⟩
  rw [hsr_eq]
  have hrP_n : matBilin ℤ C.G rP rP = -2 := hrP_mem.1
  obtain ⟨z, x_plus, hz_rP, hz_tl, hz_other_ne, hx_plus_tl, hx_plus_rP, hx_plus_sign,
    hx_plus_off, hz_xp_pos⟩ := C.exists_generic_mirror_point p₀ hp₀_off rP hrP_mem
  obtain ⟨w, hw_WS, hwx_ch⟩ := (C.move_to_chamber p₀ hp₀_u hp₀_q hp₀_tl hp₀_off _ x_plus hx_plus_tl hx_plus_off rfl).1
  have hw_lat : w.val (castVec ℚ rP) ∈ stdIntLattice n :=
    (w.property.2 _).mpr (fun i => ⟨rP i, rfl⟩)
  choose rW hrW_eq using hw_lat
  have hrW_rat : castVec ℚ rW = w.val (castVec ℚ rP) := funext fun i => hrW_eq i
  have hrW_real : castVec ℝ rW = realExt w.val (castVec ℝ rP) := by
    have h1 : castVec ℝ rW = fun i => (castVec ℚ rW i : ℝ) := by ext i; simp [castVec]
    have h2 : castVec ℝ rP = fun i => (castVec ℚ rP i : ℝ) := by ext i; simp [castVec]
    rw [h1, h2, hrW_rat, realExt_cast]
  have hrW_phi : rW ∈ C.rootSet := by
    have hq : (matBilin ℤ C.G rW rW : ℚ) = -2 := by
      rw [← C.matBilin_cast, hrW_rat, w.property.1, C.matBilin_cast, hrP_n]; norm_num
    exact_mod_cast hq
  have hw_isom : ∀ a b, matBilin ℝ C.G (realExt w.val a) (realExt w.val b) = matBilin ℝ C.G a b :=
    C.realExt_isometry w.property.1
  have hwx_rW : 0 < matBilin ℝ C.G (realExt w.val x_plus) (castVec ℝ rW) := by
    rw [hrW_real, hw_isom]; exact hx_plus_rP
  have hrW_P : rW ∈ C.posRoots p₀ := by
    refine ⟨hrW_phi, ?_⟩
    by_contra hle; push_neg at hle
    have hneg : matBilin ℝ C.G p₀ (castVec ℝ rW) < 0 := lt_of_le_of_ne hle (hp₀_off rW hrW_phi)
    have hmrW_P : -rW ∈ C.posRoots p₀ := C.posRoots_neg hrW_phi hneg
    have hgt := hwx_ch.2 (-rW) hmrW_P
    have : castVec ℝ (-rW) = -castVec ℝ rW := by ext i; simp [castVec]
    rw [this, map_neg] at hgt; linarith
  have hwz_tl : C.isTimelike (realExt w.val z) := by
    have hq : 0 < HGM.Lorentz.quadratic (C.lorentzEquiv (realExt w.val z)) := by
      rw [C.lorentzEquiv_quad, hw_isom, ← C.lorentzEquiv_quad, HGM.Lorentz.quadratic_eq]
      have hz_tl' : ‖(C.lorentzEquiv z).2‖ < (C.lorentzEquiv z).1 := hz_tl
      nlinarith [norm_nonneg (C.lorentzEquiv z).2, hz_tl']
    have hpair : 0 < HGM.Lorentz.pairing (C.lorentzEquiv (realExt w.val z)) (C.lorentzEquiv (realExt w.val x_plus)) := by
      rw [C.lorentzEquiv_pairing, hw_isom]; exact hz_xp_pos
    exact HGM.Core.CollarThinness.future_timelike_of_quadratic_pos_pairing_pos hq hwx_ch.1.le hpair
  have hrW_wall : rW ∈ C.wallSet p₀ := by
    refine ⟨hrW_P, realExt w.val z, hwz_tl, by rw [hrW_real, hw_isom]; exact hz_rP, ?_⟩
    intro r' hr'P hr'ne
    have hw_inv_lat : w.val.symm (castVec ℚ r') ∈ stdIntLattice n :=
      (w.property.2 _).mp (by rw [w.val.apply_symm_apply]; exact fun i => ⟨r' i, rfl⟩)
    choose r'' hr''_eq using hw_inv_lat
    have hr''_rat : castVec ℚ r'' = w.val.symm (castVec ℚ r') := funext fun i => hr''_eq i
    have hr'_eq : castVec ℝ r' = realExt w.val (castVec ℝ r'') := by
      have h1 : castVec ℝ r' = fun i => (castVec ℚ r' i : ℝ) := by ext i; simp [castVec]
      have h2 : castVec ℝ r'' = fun i => (castVec ℚ r'' i : ℝ) := by ext i; simp [castVec]
      rw [h1, h2, hr''_rat, realExt_cast, w.val.apply_symm_apply]
    have hr''_phi : r'' ∈ C.rootSet := by
      have hq : (matBilin ℤ C.G r'' r'' : ℚ) = -2 := by
        rw [← C.matBilin_cast, hr''_rat]
        have := w.property.1 (w.val.symm (castVec ℚ r')) (w.val.symm (castVec ℚ r'))
        have hr'_n : matBilin ℤ C.G r' r' = -2 := hr'P.1
        rw [w.val.apply_symm_apply, C.matBilin_cast, hr'_n] at this
        exact_mod_cast this.symm
      exact_mod_cast hq
    have hpos_xp : 0 < matBilin ℝ C.G x_plus (castVec ℝ r'') := by
      rw [← hw_isom, ← hr'_eq]; exact hwx_ch.2 r' hr'P
    have hr''_ne_pm : r'' ≠ rP ∧ r'' ≠ -rP := by
      constructor
      · intro heq; apply hr'ne; ext i
        have h := congrFun (hr'_eq.trans (by rw [heq, ← hrW_real])) i
        exact Int.cast_injective h
      · intro heq
        have hneg : matBilin ℝ C.G x_plus (castVec ℝ r'') = -matBilin ℝ C.G x_plus (castVec ℝ rP) := by
          rw [heq]; have : castVec ℝ (-rP) = -castVec ℝ rP := by ext j; simp [castVec]
          rw [this, map_neg]
        linarith [hx_plus_rP]
    rw [hr'_eq, hw_isom]
    rcases lt_or_gt_of_ne (hp₀_off r'' hr''_phi) with hneg | hpos
    · have hmr''_P : -r'' ∈ C.posRoots p₀ := C.posRoots_neg hr''_phi hneg
      have hmr''_ne : -r'' ≠ rP := by intro heq; apply hr''_ne_pm.2; rw [← heq, neg_neg]
      have hcast : castVec ℝ (-r'') = -castVec ℝ r'' := by ext i; simp [castVec]
      by_contra hle; push_neg at hle
      have hlt : matBilin ℝ C.G z (castVec ℝ r'') < 0 := lt_of_le_of_ne hle (by
        intro h0; apply hz_other_ne (-r'') hmr''_P hmr''_ne; rw [hcast, map_neg, h0, neg_zero])
      have := (hx_plus_sign (-r'') hmr''_P hmr''_ne).1.mpr (by rw [hcast, map_neg]; linarith)
      rw [hcast, map_neg] at this; linarith
    · exact (hx_plus_sign r'' ⟨hr''_phi, hpos⟩ hr''_ne_pm.1).1.mp hpos_xp
  have hconj : intRootRefl C.G_symm rP hrP_mem.1 =
      w⁻¹ * intRootRefl C.G_symm rW hrW_wall.1.1 * w := by
    apply Subtype.ext; ext x i
    change (intRootRefl C.G_symm rP hrP_mem.1).val x i =
      w.val.symm ((intRootRefl C.G_symm rW hrW_wall.1.1).val (w.val x)) i
    apply congrFun
    apply w.val.injective
    rw [w.val.apply_symm_apply]
    change w.val (x + matBilin ℚ C.G x (castVec ℚ rP) • castVec ℚ rP) =
      w.val x + matBilin ℚ C.G (w.val x) (castVec ℚ rW) • castVec ℚ rW
    rw [map_add, map_smul, hrW_rat, w.property.1]
  rw [hconj]
  exact (C.wallSubgroup p₀).mul_mem ((C.wallSubgroup p₀).mul_mem ((C.wallSubgroup p₀).inv_mem hw_WS)
    (Subgroup.subset_closure ⟨rW, hrW_wall, rfl⟩)) hw_WS

/-- **Step 6**: Tits chamber disjointness on `wallSubgroup p₀`. -/
private theorem wallSubgroup_chamber_disjoint (p₀ : Fin n → ℝ)
    (hp₀_tl : C.isTimelike p₀)
    (hp₀_off : ∀ r ∈ C.rootSet, matBilin ℝ C.G p₀ (castVec ℝ r) ≠ 0) :
    ∀ g ∈ C.wallSubgroup p₀, realExt g.val p₀ ∈ C.chamber p₀ → g = 1 := by
  classical
  have hQ_symm : (matBilin ℝ C.G).IsSymm := matBilin_isSymm ℝ C.G_symm
  let α : C.wallSet p₀ → (Fin n → ℝ) := fun r => castVec ℝ r.val
  have hdiag : ∀ i : C.wallSet p₀, matBilin ℝ C.G (α i) (α i) = -2 := fun i => by
    dsimp only [α]; rw [C.matBilin_cast, i.property.1.1]; norm_num
  have hoff : ∀ i j : C.wallSet p₀, i ≠ j →
      matBilin ℝ C.G (α i) (α j) = 0 ∨ matBilin ℝ C.G (α i) (α j) = 1 ∨
      2 ≤ matBilin ℝ C.G (α i) (α j) := fun i j hij =>
    C.wall_gram_cases p₀ hp₀_off i.property j.property (fun h => hij (Subtype.ext h))
  have htits := HGM.Core.CoxeterTits.chamber_disjoint_of_roots (matBilin ℝ C.G) hQ_symm α hdiag hoff
  let S_refl : Set ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :=
    Set.range fun i : C.wallSet p₀ => HGM.Core.CoxeterTits.rootReflEquiv (matBilin ℝ C.G) (α i) (hdiag i)
  let φ : IntOrthGroup C.G →* ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :=
    realExtHom.comp (IntOrthGroup C.G).subtype
  have hmap_WS : C.wallSubgroup p₀ ≤ (Subgroup.closure S_refl).comap φ := by
    rw [wallSubgroup, Subgroup.closure_le]
    rintro _ ⟨r, hrW, rfl⟩
    apply Subgroup.subset_closure
    refine ⟨⟨r, hrW⟩, ?_⟩
    apply LinearEquiv.ext
    intro x
    exact (C.realExt_intRootRefl r hrW.1.1 x).symm
  intro g hg hgp₀
  have hp₀_ch : p₀ ∈ C.chamber p₀ := ⟨hp₀_tl, fun _ hr => hr.2⟩
  have h1 := htits (realExt g.val) (hmap_WS hg)
    ⟨p₀, fun i => hp₀_ch.2 i.val i.property.1, fun i => hgp₀.2 i.val i.property.1⟩
  apply Subtype.ext; ext x i
  have hx := congrFun (congrArg (fun f : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) => f (fun j => (x j : ℝ))) h1) i
  dsimp only at hx
  rw [realExt_cast] at hx
  exact Rat.cast_injective hx

/-- **Step 7**: Every `g ∈ reflSubgroup` fixing `u` lies in `uWallSubgroup`. -/
private theorem stab_u_le_uWallSubgroup (p₀ : Fin n → ℝ)
    (hp₀_u : matBilin ℝ C.G p₀ (castVec ℝ C.uVec) = 1)
    (hp₀_q : 2 < matBilin ℝ C.G p₀ p₀)
    (hp₀_tl : C.isTimelike p₀)
    (hp₀_off : ∀ r ∈ C.rootSet, matBilin ℝ C.G p₀ (castVec ℝ r) ≠ 0) :
    ∀ g ∈ reflSubgroup C.G_symm, g.val (castVec ℚ C.uVec) = castVec ℚ C.uVec → g ∈ C.uWallSubgroup := by
  classical
  let F := C.lorentzEquiv
  let Q := matBilin ℝ C.G
  have hrefl_le_WS := C.reflSubgroup_le_wallSubgroup p₀ hp₀_u hp₀_q hp₀_tl hp₀_off
  have hchamber_free := C.wallSubgroup_chamber_disjoint p₀ hp₀_tl hp₀_off
  intro g hg hgu
  let p₁ : Fin n → ℝ := realExt g.val p₀
  have hguR : realExt g.val (castVec ℝ C.uVec) = castVec ℝ C.uVec := by
    have h1 : castVec ℝ C.uVec = fun i => (castVec ℚ C.uVec i : ℝ) := by ext i; simp [castVec]
    rw [h1, realExt_cast, hgu]
  have hg_isom : ∀ a b, Q (realExt g.val a) (realExt g.val b) = Q a b :=
    C.realExt_isometry g.property.1
  have hp₁_u : Q p₁ (castVec ℝ C.uVec) = 1 := by
    dsimp [p₁]; rw [← hguR, hg_isom, hp₀_u]
  have hp₁_q : 2 < Q p₁ p₁ := by
    dsimp [p₁]; rw [hg_isom]; exact hp₀_q
  have hp₁_tl : C.isTimelike p₁ := by
    have hq : 0 < HGM.Lorentz.quadratic (F p₁) := by rw [C.lorentzEquiv_quad]; linarith
    have hu_fut : F (castVec ℝ C.uVec) ∈ HGM.Lorentz.futureCone := by
      have h1 : (F (castVec ℝ C.uVec)).1 = 1 / Real.sqrt 2 := by
        have hu_eq : castVec ℝ C.uVec = C.uhsSynth (0, 1, 0) := by simp [uhsSynth]
        change ((C.uhsEquiv (castVec ℝ C.uVec)).1 + (C.uhsEquiv (castVec ℝ C.uVec)).2.1) / Real.sqrt 2 = _
        rw [hu_eq, C.uhsEquiv_uhsSynth]; ring
      have hq0 : HGM.Lorentz.quadratic (F (castVec ℝ C.uVec)) = 0 := by
        rw [C.lorentzEquiv_quad, C.matBilin_cast, C.u_iso]; norm_num
      rw [HGM.Lorentz.quadratic_eq] at hq0
      have hpos : 0 < (F (castVec ℝ C.uVec)).1 := by
        rw [h1]; exact div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
      change ‖(F (castVec ℝ C.uVec)).2‖ ≤ (F (castVec ℝ C.uVec)).1
      nlinarith [norm_nonneg (F (castVec ℝ C.uVec)).2]
    exact HGM.Core.CollarThinness.future_timelike_of_quadratic_pos_pairing_pos hq hu_fut
      (by rw [C.lorentzEquiv_pairing, hp₁_u]; norm_num)
  have hp₁_off : ∀ r ∈ C.rootSet, Q p₁ (castVec ℝ r) ≠ 0 := by
    intro r hr
    have hinv_lat : g.val.symm (castVec ℚ r) ∈ stdIntLattice n :=
      (g.property.2 _).mp (by simpa using (fun i => ⟨r i, rfl⟩ : castVec ℚ r ∈ stdIntLattice n))
    choose r' hr'_eq using hinv_lat
    have hr'_rat : castVec ℚ r' = g.val.symm (castVec ℚ r) := funext fun i => hr'_eq i
    have hr_eq : castVec ℝ r = realExt g.val (castVec ℝ r') := by
      have h1 : castVec ℝ r = fun i => (castVec ℚ r i : ℝ) := by ext i; simp [castVec]
      have h2 : castVec ℝ r' = fun i => (castVec ℚ r' i : ℝ) := by ext i; simp [castVec]
      rw [h1, h2, hr'_rat, realExt_cast, g.val.apply_symm_apply]
    have hr'_phi : r' ∈ C.rootSet := by
      have hq : (matBilin ℤ C.G r' r' : ℚ) = -2 := by
        rw [← C.matBilin_cast, hr'_rat]
        have := g.property.1 (g.val.symm (castVec ℚ r)) (g.val.symm (castVec ℚ r))
        have hr_n : matBilin ℤ C.G r r = -2 := hr
        rw [g.val.apply_symm_apply, C.matBilin_cast, hr_n] at this
        exact_mod_cast this.symm
      exact_mod_cast hq
    rw [hr_eq]; dsimp [p₁]; rw [hg_isom]; exact hp₀_off r' hr'_phi
  obtain ⟨w, hw_Wu, hwp₁_ch⟩ :=
    (C.move_to_chamber p₀ hp₀_u hp₀_q hp₀_tl hp₀_off _ p₁ hp₁_tl hp₁_off rfl).2 hp₁_u hp₁_q
  have hw_WS : w ∈ C.wallSubgroup p₀ := hrefl_le_WS (by
    have hWu_le : C.uWallSubgroup ≤ reflSubgroup C.G_symm :=
      Subgroup.closure_mono (by rintro _ ⟨r, hr, _, rfl⟩; exact ⟨r, hr, rfl⟩)
    exact hWu_le hw_Wu)
  have hwg1 : w * g = 1 := by
    apply hchamber_free (w * g) ((C.wallSubgroup p₀).mul_mem hw_WS (hrefl_le_WS hg))
    change realExt (w.val * g.val) p₀ ∈ C.chamber p₀
    rw [realExt_mul, LinearEquiv.mul_apply]; exact hwp₁_ch
  have hg_eq : g = w⁻¹ := eq_inv_of_mul_eq_one_right hwg1
  rw [hg_eq]
  exact C.uWallSubgroup.inv_mem hw_Wu

/-- **Vinberg's Horoball Cusp Theorem (unconditional, without Nikulin assumptions)**:
Every lattice `(ℤ^n, G)` equipped with a valid `HoroballCert n` satisfies
`|(O(ℤ^n, G)) / R_{-2}(ℤ^n, G)| = ∞`, i.e., `(reflSubgroup C.G_symm).index = 0`. -/
theorem horoball_nonreflective : (reflSubgroup C.G_symm).index = 0 := by
  obtain ⟨p₀, hp₀_u, hp₀_q, hp₀_tl, hp₀_off⟩ := C.exists_horoball_basepoint
  have hstab_u := C.stab_u_le_uWallSubgroup p₀ hp₀_u hp₀_q hp₀_tl hp₀_off
  have hWu_fix_v : ∀ w ∈ C.uWallSubgroup, w.val C.witnessRat = C.witnessRat := by
    intro w hw
    refine Subgroup.closure_induction (p := fun w _ => w.val C.witnessRat = C.witnessRat)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨r, hr2, hru, rfl⟩
      change C.witnessRat + matBilin ℚ C.G C.witnessRat (castVec ℚ r) • castVec ℚ r = C.witnessRat
      rw [(matBilin_isSymm ℚ C.G_symm).eq, C.witnessRat_orth_all_u_roots r hr2 hru, zero_smul, add_zero]
    · rfl
    · intro a b _ _ ha hb
      change a.val (b.val C.witnessRat) = C.witnessRat; rw [hb, ha]
    · intro a _ ha
      change a.val.symm C.witnessRat = C.witnessRat
      exact a.val.injective (by rw [a.val.apply_symm_apply, ha])
  have hspan_lat : Submodule.span ℚ (stdIntLattice n : Set (Fin n → ℚ)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    rw [show x = ∑ i : Fin n, x i • Pi.single i (1 : ℚ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    intro j; by_cases hj : j = i
    · exact ⟨1, by rw [hj, Pi.single_eq_same]; rfl⟩
    · exact ⟨0, by rw [Pi.single_eq_of_ne hj]; rfl⟩
  obtain ⟨nv, hnv_ne, hnv_mem⟩ :=
    HGM.exists_int_smul_mem_of_mem_span (stdIntLattice n) C.witnessRat (by rw [hspan_lat]; trivial)
  let v₀_int : Fin n → ℚ := (nv : ℚ) • C.witnessRat
  have hv₀_orth_u : matBilin ℚ C.G (castVec ℚ C.uVec) v₀_int = 0 := by
    simp [v₀_int, C.witnessRat_orth_u]
  have hint_Q : ∀ x ∈ stdIntLattice n, ∀ y ∈ stdIntLattice n,
      ∃ z : ℤ, ((1 : ℤ) : ℚ) * matBilin ℚ C.G x y = (z : ℚ) := by
    intro x hx y hy
    choose zx hzx using hx
    choose zy hzy using hy
    refine ⟨matBilin ℤ C.G zx zy, ?_⟩
    have hx' : x = castVec ℚ zx := funext fun i => (hzx i).symm
    have hy' : y = castVec ℚ zy := funext fun i => (hzy i).symm
    rw [hx', hy', C.matBilin_cast]; simp
  let w_eich : Fin n → ℚ := ((2 * (1 : ℤ) ^ 2 : ℤ) : ℚ) • v₀_int
  have hw_eich_u : matBilin ℚ C.G (castVec ℚ C.uVec) w_eich = 0 := by simp [w_eich, hv₀_orth_u]
  let T_lin : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) :=
    HGM.eichlerLinearEquiv (matBilin ℚ C.G) (matBilin_isSymm ℚ C.G_symm)
      (castVec ℚ C.uVec) w_eich C.uVec_iso_rat hw_eich_u
  have hT_mem : T_lin ∈ IntOrthGroup C.G :=
    HGM.eichler_mem_integralFormGroup (matBilin ℚ C.G) (matBilin_isSymm ℚ C.G_symm)
      (stdIntLattice n) 1 hint_Q (castVec ℚ C.uVec) v₀_int
      (fun i => ⟨C.uVec i, rfl⟩) hnv_mem C.uVec_iso_rat hv₀_orth_u
  let T : IntOrthGroup C.G := ⟨T_lin, hT_mem⟩
  by_contra hfin
  obtain ⟨d, hd_pos, _, hTd_mem⟩ := (reflSubgroup C.G_symm).exists_pow_mem_of_index_ne_zero hfin T
  have hTd_fix_u : (T ^ d).val (castVec ℚ C.uVec) = castVec ℚ C.uVec := by
    change (T_lin ^ d) (castVec ℚ C.uVec) = castVec ℚ C.uVec
    rw [HGM.eichlerLinearEquiv_pow_apply]
    exact HGM.eichler_fixed_u (matBilin ℚ C.G) (castVec ℚ C.uVec) _ C.uVec_iso_rat (by simp [hw_eich_u])
  have hTd_Wu : T ^ d ∈ C.uWallSubgroup := hstab_u (T ^ d) hTd_mem hTd_fix_u
  have hpair_zero : matBilin ℚ C.G ((T ^ d).val C.v0Rat) C.witnessRat = 0 := by
    have hfix := hWu_fix_v (T ^ d) hTd_Wu
    rw [← hfix, (T ^ d).property.1, C.witnessRat_orth_v0]
  have hpair_ne : matBilin ℚ C.G ((T ^ d).val C.v0Rat) C.witnessRat ≠ 0 := by
    change matBilin ℚ C.G ((T_lin ^ d) C.v0Rat) C.witnessRat ≠ 0
    rw [HGM.eichlerLinearEquiv_pow_apply]
    unfold HGM.eichler
    have hsymQ := matBilin_isSymm ℚ C.G_symm
    have hv0_u : matBilin ℚ C.G C.v0Rat (castVec ℚ C.uVec) = 1 := by
      rw [hsymQ.eq, C.v0Rat_pair]
    simp only [BilinForm.sub_left, BilinForm.add_left, BilinForm.smul_left,
      C.witnessRat_orth_v0, C.witnessRat_orth_u, hv0_u, w_eich, v₀_int,
      zero_add, mul_zero, sub_zero, one_mul]
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hnvQ : (nv : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnv_ne
    have hvvQ : matBilin ℚ C.G C.witnessRat C.witnessRat ≠ 0 := C.witnessRat_neg.ne
    push_cast
    exact mul_ne_zero hdQ (mul_ne_zero (by norm_num) (mul_ne_zero hnvQ hvvQ))
  exact hpair_ne hpair_zero

/-! ### Compatible cusps and fixed-cusp infinite index -/

/-- The certificate cusp is a nonzero future null vector in the real model. -/
theorem u_future_nonzero :
    C.lorentzEquiv (castVec ℝ C.uVec) ∈ HGM.Lorentz.futureCone ∧
    C.lorentzEquiv (castVec ℝ C.uVec) ≠ 0 ∧
    HGM.Lorentz.quadratic (C.lorentzEquiv (castVec ℝ C.uVec)) = 0 := by
  have h1 : (C.lorentzEquiv (castVec ℝ C.uVec)).1 = 1 / Real.sqrt 2 := by
    have hu_eq : castVec ℝ C.uVec = C.uhsSynth (0, 1, 0) := by simp [uhsSynth]
    change ((C.uhsEquiv (castVec ℝ C.uVec)).1 +
      (C.uhsEquiv (castVec ℝ C.uVec)).2.1) / Real.sqrt 2 = _
    rw [hu_eq, C.uhsEquiv_uhsSynth]; ring
  have hq0 : HGM.Lorentz.quadratic (C.lorentzEquiv (castVec ℝ C.uVec)) = 0 := by
    rw [C.lorentzEquiv_quad, C.matBilin_cast, C.u_iso]; norm_num
  have hpos : 0 < (C.lorentzEquiv (castVec ℝ C.uVec)).1 := by
    rw [h1]; exact div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨?_, ?_, hq0⟩
  · rw [HGM.Lorentz.quadratic_eq] at hq0
    change ‖(C.lorentzEquiv (castVec ℝ C.uVec)).2‖ ≤ _
    nlinarith [norm_nonneg (C.lorentzEquiv (castVec ℝ C.uVec)).2]
  · intro hz
    rw [hz] at hpos
    norm_num at hpos

/-- Positive norm and positive pairing with the certificate cusp select its future cone. -/
theorem timelike_of_pair_u_pos (x : Fin n → ℝ)
    (hxx : 0 < matBilin ℝ C.G x x)
    (hxu : 0 < matBilin ℝ C.G x (castVec ℝ C.uVec)) : C.isTimelike x :=
  HGM.Core.CollarThinness.future_timelike_of_quadratic_pos_pairing_pos
    (by rw [C.lorentzEquiv_quad]; exact hxx) C.u_future_nonzero.1
    (by rw [C.lorentzEquiv_pairing]; exact hxu)

/-- A generic horoball point can be chosen in the closure chamber of any specified
interior horoball point. All root signs that are already strict are preserved. -/
private theorem exists_horoball_basepoint_preserving_signs
    (x_center : Fin n → ℝ)
    (hx_center_u : matBilin ℝ C.G x_center (castVec ℝ C.uVec) = 1)
    (hx_center_q : 2 < matBilin ℝ C.G x_center x_center)
    (hx_center_tl : C.isTimelike x_center) :
    ∃ p₀ : Fin n → ℝ,
      matBilin ℝ C.G p₀ (castVec ℝ C.uVec) = 1 ∧
      2 < matBilin ℝ C.G p₀ p₀ ∧
      C.isTimelike p₀ ∧
      (∀ r ∈ C.rootSet, matBilin ℝ C.G p₀ (castVec ℝ r) ≠ 0) ∧
      ∀ r ∈ C.rootSet, 0 < matBilin ℝ C.G x_center (castVec ℝ r) →
        0 < matBilin ℝ C.G p₀ (castVec ℝ r) := by
  classical
  have hn := C.hn
  change ‖(C.lorentzEquiv x_center).2‖ < (C.lorentzEquiv x_center).1 at hx_center_tl
  let δ₀ : ℝ := min 1 (((C.lorentzEquiv x_center).1 - ‖(C.lorentzEquiv x_center).2‖) / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (by linarith)
  let ε₀ : ℝ := ((C.lorentzEquiv x_center).1 - ‖(C.lorentzEquiv x_center).2‖) / 2
  let M₀ : ℝ := (C.lorentzEquiv x_center).1 + δ₀
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; linarith
  have hball_in_region : ∀ z ∈ Metric.ball (C.lorentzEquiv x_center) δ₀, ε₀ ≤ z.1 - ‖z.2‖ ∧ z.1 ≤ M₀ := by
    intro z hz
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz
    have h1 : |z.1 - (C.lorentzEquiv x_center).1| < δ₀ := by simpa [Real.dist_eq] using hz.1
    have h2 : ‖z.2 - (C.lorentzEquiv x_center).2‖ < δ₀ := by simpa [dist_eq_norm] using hz.2
    have h2' : ‖z.2‖ - ‖(C.lorentzEquiv x_center).2‖ ≤ ‖z.2 - (C.lorentzEquiv x_center).2‖ := norm_sub_norm_le _ _
    have hδ_le : δ₀ ≤ ((C.lorentzEquiv x_center).1 - ‖(C.lorentzEquiv x_center).2‖) / 4 := min_le_right _ _
    dsimp only [ε₀, M₀]
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
  let O₀ : Set (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
    Metric.ball (C.lorentzEquiv x_center) δ₀ ∩
      ({z | 0 < HGM.Lorentz.pairing z (C.lorentzEquiv (castVec ℝ C.uVec))} ∩
       {z | 2 * (HGM.Lorentz.pairing z (C.lorentzEquiv (castVec ℝ C.uVec))) ^ 2 < HGM.Lorentz.quadratic z})
  have hO₀_open : IsOpen O₀ := by
    refine Metric.isOpen_ball.inter ((isOpen_lt continuous_const ?_).inter (isOpen_lt ?_ ?_))
    · exact HGM.Core.CollarThinness.continuous_pairing.comp (continuous_id.prodMk continuous_const)
    · exact continuous_const.mul ((HGM.Core.CollarThinness.continuous_pairing.comp
        (continuous_id.prodMk continuous_const)).pow 2)
    · exact HGM.Core.CollarThinness.continuous_quadratic
  have hO₀_ne : O₀.Nonempty := by
    refine ⟨C.lorentzEquiv x_center, Metric.mem_ball_self hδ₀_pos, ?_, ?_⟩
    · change 0 < HGM.Lorentz.pairing (C.lorentzEquiv x_center) (C.lorentzEquiv (castVec ℝ C.uVec))
      rw [C.lorentzEquiv_pairing, hx_center_u]; norm_num
    · change 2 * (HGM.Lorentz.pairing (C.lorentzEquiv x_center) (C.lorentzEquiv (castVec ℝ C.uVec))) ^ 2 <
        HGM.Lorentz.quadratic (C.lorentzEquiv x_center)
      rw [C.lorentzEquiv_pairing, C.lorentzEquiv_quad, hx_center_u]; simpa using hx_center_q
  have hfin_O₀ := finite_int_roots_meeting_region C.lorentzEquiv ε₀ M₀ hε₀_pos
  let H₀ := hfin_O₀.toFinset.image C.pairFunc
  have hH₀_ne : ∀ f ∈ H₀, f ≠ 0 := by
    intro f hf
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hf
    have hr' := hfin_O₀.mem_toFinset.mp hr
    have hr2 : r ∈ C.rootSet := by
      have hR : (matBilin ℤ C.G r r : ℝ) = -2 := by
        rw [← C.matBilin_cast, ← C.lorentzEquiv_quad]; exact hr'.1
      exact_mod_cast hR
    exact C.pairFunc_ne_zero hr2
  let O₁ : Set (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
    O₀ ∩ ⋂ r ∈ hfin_O₀.toFinset,
      {z | 0 < C.pairFunc r (C.lorentzEquiv x_center) → 0 < C.pairFunc r z}
  have hO₁_open : IsOpen O₁ := by
    refine hO₀_open.inter (isOpen_biInter_finset fun r _ => ?_)
    by_cases hr : 0 < C.pairFunc r (C.lorentzEquiv x_center)
    · simpa only [hr, true_implies] using
        (isOpen_lt continuous_const (C.pairFunc r).continuous_of_finiteDimensional)
    · simp only [hr, false_implies, Set.setOf_true]
      exact isOpen_univ
  have hO₁_ne : O₁.Nonempty := by
    refine ⟨C.lorentzEquiv x_center, ?_, ?_⟩
    · refine ⟨Metric.mem_ball_self hδ₀_pos, ?_, ?_⟩
      · change 0 < HGM.Lorentz.pairing (C.lorentzEquiv x_center)
          (C.lorentzEquiv (castVec ℝ C.uVec))
        rw [C.lorentzEquiv_pairing, hx_center_u]; norm_num
      · change 2 * HGM.Lorentz.pairing (C.lorentzEquiv x_center)
          (C.lorentzEquiv (castVec ℝ C.uVec)) ^ 2 <
            HGM.Lorentz.quadratic (C.lorentzEquiv x_center)
        rw [C.lorentzEquiv_pairing, C.lorentzEquiv_quad, hx_center_u]
        simpa using hx_center_q
    · simp only [Set.mem_iInter, Set.mem_setOf_eq]
      intro r _ hr
      exact hr
  obtain ⟨z_p0, hz_p0_O₁, hz_p0_off⟩ := exists_mem_open_forall_ne_zero hO₁_open hO₁_ne H₀ hH₀_ne
  have hz_p0_O₀ : z_p0 ∈ O₀ := hz_p0_O₁.1
  let α_p0 : ℝ := HGM.Lorentz.pairing z_p0 (C.lorentzEquiv (castVec ℝ C.uVec))
  have hα_pos : 0 < α_p0 := hz_p0_O₀.2.1
  let p₀ : Fin n → ℝ := α_p0⁻¹ • C.lorentzEquiv.symm z_p0
  refine ⟨p₀, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [p₀]
    rw [BilinForm.smul_left, ← C.lorentzEquiv_pairing, C.lorentzEquiv.apply_symm_apply]
    exact inv_mul_cancel₀ hα_pos.ne'
  · dsimp only [p₀]
    rw [BilinForm.smul_left, BilinForm.smul_right, ← C.lorentzEquiv_pairing, C.lorentzEquiv.apply_symm_apply]
    have h : 2 * α_p0 ^ 2 < HGM.Lorentz.pairing z_p0 z_p0 := hz_p0_O₀.2.2
    have hsq_pos : 0 < α_p0 ^ 2 := sq_pos_of_pos hα_pos
    have heq : α_p0⁻¹ * (α_p0⁻¹ * HGM.Lorentz.pairing z_p0 z_p0) =
        HGM.Lorentz.pairing z_p0 z_p0 / α_p0 ^ 2 := by field_simp [hα_pos.ne']
    rw [heq, lt_div_iff₀ hsq_pos]; linarith
  · have ⟨h1, _⟩ := hball_in_region z_p0 hz_p0_O₀.1
    change ‖(C.lorentzEquiv (α_p0⁻¹ • C.lorentzEquiv.symm z_p0)).2‖ <
      (C.lorentzEquiv (α_p0⁻¹ • C.lorentzEquiv.symm z_p0)).1
    rw [map_smul, C.lorentzEquiv.apply_symm_apply, Prod.smul_snd, Prod.smul_fst, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le), smul_eq_mul]
    exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hα_pos)
  · intro r hr hzero
    have hz_zero : HGM.Lorentz.pairing z_p0 (C.lorentzEquiv (castVec ℝ r)) = 0 := by
      dsimp only [p₀] at hzero
      rw [BilinForm.smul_left, ← C.lorentzEquiv_pairing, C.lorentzEquiv.apply_symm_apply] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hα_pos.ne')
    have hr_in : r ∈ hfin_O₀.toFinset := by
      rw [hfin_O₀.mem_toFinset]
      refine ⟨?_, z_p0, (hball_in_region z_p0 hz_p0_O₀.1).1, (hball_in_region z_p0 hz_p0_O₀.1).2, hz_zero⟩
      change HGM.Lorentz.quadratic (C.lorentzEquiv (castVec ℝ r)) = -2
      rw [C.lorentzEquiv_quad, C.matBilin_cast, hr]; norm_num
    exact hz_p0_off (C.pairFunc r) (Finset.mem_image.mpr ⟨r, hr_in, rfl⟩)
      (by rw [C.pairFunc_apply]; exact hz_zero)

  · intro r hr hrpos
    have hA : 0 < C.pairFunc r (C.lorentzEquiv x_center) := by
      rw [C.pairFunc_apply, C.lorentzEquiv_pairing]; exact hrpos
    have hB : 0 < C.pairFunc r z_p0 := by
      by_contra hB
      have hBle : C.pairFunc r z_p0 ≤ 0 := le_of_not_gt hB
      let A : ℝ := C.pairFunc r (C.lorentzEquiv x_center)
      let B : ℝ := C.pairFunc r z_p0
      let t : ℝ := A / (A - B)
      have hden : 0 < A - B := by dsimp only [A, B]; linarith
      have ht0 : 0 ≤ t := le_of_lt (div_pos hA hden)
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by dsimp only [A, B]; linarith)
      let z := (1 - t) • C.lorentzEquiv x_center + t • z_p0
      have hzball : z ∈ Metric.ball (C.lorentzEquiv x_center) δ₀ :=
        (convex_ball _ _) (Metric.mem_ball_self hδ₀_pos) hz_p0_O₀.1
          (sub_nonneg.mpr ht1) ht0 (by ring)
      have hz_zero : C.pairFunc r z = 0 := by
        simp only [z, map_add, map_smul, smul_eq_mul]
        change (1 - t) * A + t * B = 0
        dsimp only [t]
        field_simp [hden.ne']
        ring
      have hr_in : r ∈ hfin_O₀.toFinset := by
        rw [hfin_O₀.mem_toFinset]
        refine ⟨?_, z, (hball_in_region z hzball).1,
          (hball_in_region z hzball).2, ?_⟩
        · change HGM.Lorentz.quadratic (C.lorentzEquiv (castVec ℝ r)) = -2
          rw [C.lorentzEquiv_quad, C.matBilin_cast, hr]; norm_num
        · change HGM.Lorentz.pairing z (C.lorentzEquiv (castVec ℝ r)) = 0
          rw [← C.pairFunc_apply]; exact hz_zero
      have hsigns := hz_p0_O₁.2
      simp only [Set.mem_iInter, Set.mem_setOf_eq] at hsigns
      exact hB (hsigns r hr_in hA)
    dsimp only [p₀]
    rw [BilinForm.smul_left]
    exact mul_pos (inv_pos.mpr hα_pos) hB

private theorem matBilin_rat_cast (x y : Fin n → ℚ) :
    matBilin ℝ C.G (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) =
      (matBilin ℚ C.G x y : ℝ) := by
  simp [matBilin_apply]

/-- Preimages of integral roots under integral isometries are integral roots. -/
private theorem root_preimage (g : IntOrthGroup C.G) (r : Fin n → ℤ)
    (hr : r ∈ C.rootSet) :
    ∃ r' : Fin n → ℤ, r' ∈ C.rootSet ∧
      castVec ℚ r' = g.val.symm (castVec ℚ r) := by
  have hinv_lat : g.val.symm (castVec ℚ r) ∈ stdIntLattice n :=
    (g.property.2 _).mp (by
      simpa using (fun i => ⟨r i, rfl⟩ : castVec ℚ r ∈ stdIntLattice n))
  choose r' hr'_eq using hinv_lat
  have hr'_rat : castVec ℚ r' = g.val.symm (castVec ℚ r) := funext fun i => hr'_eq i
  refine ⟨r', ?_, hr'_rat⟩
  have hq : (matBilin ℤ C.G r' r' : ℚ) = -2 := by
    rw [← C.matBilin_cast, hr'_rat]
    have h := g.property.1 (g.val.symm (castVec ℚ r)) (g.val.symm (castVec ℚ r))
    have hr_n : matBilin ℤ C.G r r = -2 := hr
    rw [g.val.apply_symm_apply, C.matBilin_cast, hr_n] at h
    exact_mod_cast h.symm
  exact_mod_cast hq

/-- Closed chamber orbit uniqueness, in the integral orthogonal representation. -/
private theorem wallSubgroup_closed_orbit_unique (p₀ : Fin n → ℝ)
    (hp₀_off : ∀ r ∈ C.rootSet, matBilin ℝ C.G p₀ (castVec ℝ r) ≠ 0)
    (g : IntOrthGroup C.G) (hg : g ∈ C.wallSubgroup p₀) (x : Fin n → ℚ)
    (hx : ∀ r ∈ C.posRoots p₀, 0 ≤ matBilin ℚ C.G x (castVec ℚ r))
    (hgx : ∀ r ∈ C.posRoots p₀, 0 ≤ matBilin ℚ C.G (g.val x) (castVec ℚ r)) :
    g.val x = x := by
  classical
  have hQ_symm : (matBilin ℝ C.G).IsSymm := matBilin_isSymm ℝ C.G_symm
  let α : C.wallSet p₀ → (Fin n → ℝ) := fun r => castVec ℝ r.val
  have hdiag : ∀ i : C.wallSet p₀, matBilin ℝ C.G (α i) (α i) = -2 := fun i => by
    dsimp only [α]; rw [C.matBilin_cast, i.property.1.1]; norm_num
  have hoff : ∀ i j : C.wallSet p₀, i ≠ j →
      matBilin ℝ C.G (α i) (α j) = 0 ∨ matBilin ℝ C.G (α i) (α j) = 1 ∨
      2 ≤ matBilin ℝ C.G (α i) (α j) := fun i j hij =>
    C.wall_gram_cases p₀ hp₀_off i.property j.property (fun h => hij (Subtype.ext h))
  have htits := HGM.Core.CoxeterTits.closed_chamber_orbit_unique_of_roots
    (matBilin ℝ C.G) hQ_symm α hdiag hoff
  let S_refl : Set ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :=
    Set.range fun i : C.wallSet p₀ =>
      HGM.Core.CoxeterTits.rootReflEquiv (matBilin ℝ C.G) (α i) (hdiag i)
  let φ : IntOrthGroup C.G →* ((Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :=
    realExtHom.comp (IntOrthGroup C.G).subtype
  have hmap_WS : C.wallSubgroup p₀ ≤ (Subgroup.closure S_refl).comap φ := by
    rw [wallSubgroup, Subgroup.closure_le]
    rintro _ ⟨r, hrW, rfl⟩
    apply Subgroup.subset_closure
    refine ⟨⟨r, hrW⟩, ?_⟩
    apply LinearEquiv.ext
    intro z
    exact (C.realExt_intRootRefl r hrW.1.1 z).symm
  have hclosed : ∀ i : C.wallSet p₀,
      0 ≤ matBilin ℝ C.G (fun j => (x j : ℝ)) (α i) := by
    intro i
    have hcast : α i = fun j => (castVec ℚ i.val j : ℝ) := by ext j; simp [α, castVec]
    rw [hcast, C.matBilin_rat_cast]
    exact_mod_cast hx i.val i.property.1
  have hgclosed : ∀ i : C.wallSet p₀,
      0 ≤ matBilin ℝ C.G (realExt g.val (fun j => (x j : ℝ))) (α i) := by
    intro i
    have hcast : α i = fun j => (castVec ℚ i.val j : ℝ) := by ext j; simp [α, castVec]
    rw [realExt_cast, hcast, C.matBilin_rat_cast]
    exact_mod_cast hgx i.val i.property.1
  have hfix := htits (realExt g.val) (hmap_WS hg) (fun j => (x j : ℝ)) hclosed hgclosed
  rw [realExt_cast] at hfix
  exact funext fun j => Rat.cast_injective (congrFun hfix j)

/-- No integral root separating `u` and `c` means there is a generic horoball chamber
whose closed cone contains both cusps. -/
private theorem exists_common_closed_chamber (c : Fin n → ℤ)
    (hc0 : matBilin ℤ C.G c c = 0)
    (huc : matBilin ℤ C.G C.uVec c = 2)
    (hcompat : ∀ r ∈ C.rootSet,
      0 ≤ matBilin ℤ C.G C.uVec r * matBilin ℤ C.G c r) :
    ∃ p₀ : Fin n → ℝ,
      matBilin ℝ C.G p₀ (castVec ℝ C.uVec) = 1 ∧
      2 < matBilin ℝ C.G p₀ p₀ ∧ C.isTimelike p₀ ∧
      (∀ r ∈ C.rootSet, matBilin ℝ C.G p₀ (castVec ℝ r) ≠ 0) ∧
      ∀ r ∈ C.posRoots p₀,
        0 ≤ matBilin ℤ C.G C.uVec r ∧ 0 ≤ matBilin ℤ C.G c r := by
  have hsym := matBilin_isSymm ℝ C.G_symm
  let x : Fin n → ℝ := (1 / 2 : ℝ) • castVec ℝ c + (2 : ℝ) • castVec ℝ C.uVec
  have hu0 : matBilin ℝ C.G (castVec ℝ C.uVec) (castVec ℝ C.uVec) = 0 := by
    rw [C.matBilin_cast, C.u_iso]; norm_num
  have hc0R : matBilin ℝ C.G (castVec ℝ c) (castVec ℝ c) = 0 := by
    rw [C.matBilin_cast, hc0]; norm_num
  have hucR : matBilin ℝ C.G (castVec ℝ C.uVec) (castVec ℝ c) = 2 := by
    rw [C.matBilin_cast, huc]; norm_num
  have hcuR : matBilin ℝ C.G (castVec ℝ c) (castVec ℝ C.uVec) = 2 := by
    rw [hsym.eq, hucR]
  have hxu : matBilin ℝ C.G x (castVec ℝ C.uVec) = 1 := by
    simp only [x, BilinForm.add_left, BilinForm.smul_left, hcuR, hu0]; norm_num
  have hxx : matBilin ℝ C.G x x = 4 := by
    simp only [x, BilinForm.add_left, BilinForm.add_right,
      BilinForm.smul_left, BilinForm.smul_right, hu0, hc0R, hucR, hcuR]; norm_num
  have hxt : C.isTimelike x := C.timelike_of_pair_u_pos x (by rw [hxx]; norm_num)
    (by rw [hxu]; norm_num)
  obtain ⟨p₀, hp₀u, hp₀q, hp₀t, hp₀off, hsign⟩ :=
    C.exists_horoball_basepoint_preserving_signs x hxu (by rw [hxx]; norm_num) hxt
  refine ⟨p₀, hp₀u, hp₀q, hp₀t, hp₀off, ?_⟩
  intro r hr
  have hxr : 0 ≤ matBilin ℝ C.G x (castVec ℝ r) := by
    by_contra hneg
    have hneg' : matBilin ℝ C.G x (castVec ℝ r) < 0 := lt_of_not_ge hneg
    have hcast : castVec ℝ (-r) = -castVec ℝ r := by ext i; simp [castVec]
    have hxneg : 0 < matBilin ℝ C.G x (castVec ℝ (-r)) := by
      rw [hcast, map_neg]; linarith
    have hpneg := hsign (-r) (C.rootSet_neg hr.1) hxneg
    rw [hcast, map_neg] at hpneg
    linarith [hr.2]
  have hprod : 0 ≤ matBilin ℝ C.G (castVec ℝ C.uVec) (castVec ℝ r) *
      matBilin ℝ C.G (castVec ℝ c) (castVec ℝ r) := by
    rw [C.matBilin_cast, C.matBilin_cast]
    exact_mod_cast hcompat r hr.1
  have hxexp : matBilin ℝ C.G x (castVec ℝ r) =
      (1 / 2 : ℝ) * matBilin ℝ C.G (castVec ℝ c) (castVec ℝ r) +
        2 * matBilin ℝ C.G (castVec ℝ C.uVec) (castVec ℝ r) := by
    simp only [x, BilinForm.add_left, BilinForm.smul_left]
  have hboth : 0 ≤ matBilin ℝ C.G (castVec ℝ C.uVec) (castVec ℝ r) ∧
      0 ≤ matBilin ℝ C.G (castVec ℝ c) (castVec ℝ r) := by
    rcases mul_nonneg_iff.mp hprod with h | h
    · exact h
    · constructor <;> linarith [h.1, h.2]
  rw [C.matBilin_cast, C.matBilin_cast] at hboth
  exact_mod_cast hboth

/-- A cusp-fixing integral isometry fixing all `u`-orthogonal roots preserves the closed
chamber of any cusp compatible with `u`. -/
private theorem image_in_common_closed_chamber (c : Fin n → ℤ)
    (p₀ : Fin n → ℝ)
    (hclosed : ∀ r ∈ C.posRoots p₀,
      0 ≤ matBilin ℤ C.G C.uVec r ∧ 0 ≤ matBilin ℤ C.G c r)
    (hcompat : ∀ r ∈ C.rootSet,
      0 ≤ matBilin ℤ C.G C.uVec r * matBilin ℤ C.G c r)
    (g : IntOrthGroup C.G)
    (hgu : g.val (castVec ℚ C.uVec) = castVec ℚ C.uVec)
    (hgroot : ∀ r ∈ C.rootSet, matBilin ℤ C.G r C.uVec = 0 →
      g.val (castVec ℚ r) = castVec ℚ r) :
    ∀ r ∈ C.posRoots p₀,
      0 ≤ matBilin ℚ C.G (g.val (castVec ℚ c)) (castVec ℚ r) := by
  intro r hr
  by_cases hru : matBilin ℤ C.G r C.uVec = 0
  · rw [← hgroot r hr.1 hru, g.property.1, C.matBilin_cast]
    exact_mod_cast (hclosed r hr).2
  · obtain ⟨r', hr'root, hr'rat⟩ := C.root_preimage g r hr.1
    have hgr' : g.val (castVec ℚ r') = castVec ℚ r := by
      rw [hr'rat, g.val.apply_symm_apply]
    have haeq : matBilin ℤ C.G C.uVec r' = matBilin ℤ C.G C.uVec r := by
      have h := g.property.1 (castVec ℚ C.uVec) (castVec ℚ r')
      rw [hgu, hgr', C.matBilin_cast, C.matBilin_cast] at h
      exact_mod_cast h.symm
    have hapos : 0 < matBilin ℤ C.G C.uVec r' := by
      rw [haeq]
      have hne : matBilin ℤ C.G C.uVec r ≠ 0 := by
        rwa [(matBilin_isSymm ℤ C.G_symm).eq]
      exact lt_of_le_of_ne (hclosed r hr).1 (Ne.symm hne)
    have hb : 0 ≤ matBilin ℤ C.G c r' :=
      nonneg_of_mul_nonneg_right (hcompat r' hr'root) hapos
    rw [← hgr', g.property.1, C.matBilin_cast]
    exact_mod_cast hb
private theorem compatible_reflSubgroup_normal : (reflSubgroup C.G_symm).Normal := by
  constructor
  intro a ha g
  have hle : reflSubgroup C.G_symm ≤ (reflSubgroup C.G_symm).comap (MulAut.conj g).toMonoidHom := by
    rw [reflSubgroup, Subgroup.closure_le]
    rintro _ ⟨r, hr2, rfl⟩
    change g * intRootRefl C.G_symm r hr2 * g⁻¹ ∈ reflSubgroup C.G_symm
    have hgr_lat : g.val (castVec ℚ r) ∈ stdIntLattice n :=
      (g.property.2 _).mpr (fun i => ⟨r i, rfl⟩)
    choose r' hr'_eq using hgr_lat
    have hr'_rat : castVec ℚ r' = g.val (castVec ℚ r) := funext fun i => hr'_eq i
    have hr'2 : matBilin ℤ C.G r' r' = -2 := by
      have hq : (matBilin ℤ C.G r' r' : ℚ) = -2 := by
        rw [← show matBilin ℚ C.G (castVec ℚ r') (castVec ℚ r') = (matBilin ℤ C.G r' r' : ℚ) by
          simp [matBilin_apply, castVec], hr'_rat, g.property.1,
          show matBilin ℚ C.G (castVec ℚ r) (castVec ℚ r) = (matBilin ℤ C.G r r : ℚ) by
            simp [matBilin_apply, castVec], hr2]
        norm_num
      exact_mod_cast hq
    have heq : g * intRootRefl C.G_symm r hr2 * g⁻¹ = intRootRefl C.G_symm r' hr'2 := by
      apply Subtype.ext; ext x i
      apply congrFun
      change g.val (g.val.symm x + matBilin ℚ C.G (g.val.symm x) (castVec ℚ r) • castVec ℚ r) =
        x + matBilin ℚ C.G x (castVec ℚ r') • castVec ℚ r'
      rw [map_add, map_smul, g.val.apply_symm_apply, hr'_rat]
      have hp : matBilin ℚ C.G (g.val.symm x) (castVec ℚ r) = matBilin ℚ C.G x (g.val (castVec ℚ r)) := by
        have := g.property.1 (g.val.symm x) (castVec ℚ r)
        rw [g.val.apply_symm_apply] at this
        exact this.symm
      rw [hp]
    rw [heq]
    exact Subgroup.subset_closure ⟨r', hr'2, rfl⟩
  exact hle ha

/-- **Direct fixed-cusp infinite-index criterion.** A deficient horoball cusp `u`
compatible with an isotropic cusp `c` of pairing two forces the subgroup generated by
any vector stabilizer of `c` and all integral `(-2)`-reflections to have infinite index.
No lattice classification or virtually-abelian-quotient theorem is assumed. -/
theorem cusp_sup_reflections_index_eq_zero (c : Fin n → ℤ)
    (hc0 : matBilin ℤ C.G c c = 0)
    (huc : matBilin ℤ C.G C.uVec c = 2)
    (hcompat : ∀ r ∈ C.rootSet,
      0 ≤ matBilin ℤ C.G C.uVec r * matBilin ℤ C.G c r)
    (H : Subgroup (IntOrthGroup C.G))
    (hHfix : ∀ g ∈ H, g.val (castVec ℚ c) = castVec ℚ c) :
    (H ⊔ reflSubgroup C.G_symm).index = 0 := by
  obtain ⟨p₀, hp₀u, hp₀q, hp₀t, hp₀off, hclosed⟩ :=
    C.exists_common_closed_chamber c hc0 huc hcompat
  have hrefl_le_WS := C.reflSubgroup_le_wallSubgroup p₀ hp₀u hp₀q hp₀t hp₀off
  have hspan_lat : Submodule.span ℚ (stdIntLattice n : Set (Fin n → ℚ)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    rw [show x = ∑ i : Fin n, x i • Pi.single i (1 : ℚ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    intro j; by_cases hj : j = i
    · exact ⟨1, by rw [hj, Pi.single_eq_same]; rfl⟩
    · exact ⟨0, by rw [Pi.single_eq_of_ne hj]; rfl⟩
  obtain ⟨nv, hnv_ne, hnv_mem⟩ :=
    HGM.exists_int_smul_mem_of_mem_span (stdIntLattice n) C.witnessRat (by rw [hspan_lat]; trivial)
  let v₀_int : Fin n → ℚ := (nv : ℚ) • C.witnessRat
  have hv₀_orth_u : matBilin ℚ C.G (castVec ℚ C.uVec) v₀_int = 0 := by
    simp [v₀_int, C.witnessRat_orth_u]
  have hint_Q : ∀ x ∈ stdIntLattice n, ∀ y ∈ stdIntLattice n,
      ∃ z : ℤ, ((1 : ℤ) : ℚ) * matBilin ℚ C.G x y = (z : ℚ) := by
    intro x hx y hy
    choose zx hzx using hx
    choose zy hzy using hy
    refine ⟨matBilin ℤ C.G zx zy, ?_⟩
    have hx' : x = castVec ℚ zx := funext fun i => (hzx i).symm
    have hy' : y = castVec ℚ zy := funext fun i => (hzy i).symm
    rw [hx', hy', C.matBilin_cast]; simp
  let w_eich : Fin n → ℚ := ((2 * (1 : ℤ) ^ 2 : ℤ) : ℚ) • v₀_int
  have hw_eich_u : matBilin ℚ C.G (castVec ℚ C.uVec) w_eich = 0 := by simp [w_eich, hv₀_orth_u]
  let T_lin : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) :=
    HGM.eichlerLinearEquiv (matBilin ℚ C.G) (matBilin_isSymm ℚ C.G_symm)
      (castVec ℚ C.uVec) w_eich C.uVec_iso_rat hw_eich_u
  have hT_mem : T_lin ∈ IntOrthGroup C.G :=
    HGM.eichler_mem_integralFormGroup (matBilin ℚ C.G) (matBilin_isSymm ℚ C.G_symm)
      (stdIntLattice n) 1 hint_Q (castVec ℚ C.uVec) v₀_int
      (fun i => ⟨C.uVec i, rfl⟩) hnv_mem C.uVec_iso_rat hv₀_orth_u
  let T : IntOrthGroup C.G := ⟨T_lin, hT_mem⟩
  by_contra hfin
  obtain ⟨d, hd_pos, _, hTd_mem⟩ :=
    (H ⊔ reflSubgroup C.G_symm).exists_pow_mem_of_index_ne_zero hfin T
  have hTd_fix_u : (T ^ d).val (castVec ℚ C.uVec) = castVec ℚ C.uVec := by
    change (T_lin ^ d) (castVec ℚ C.uVec) = castVec ℚ C.uVec
    rw [HGM.eichlerLinearEquiv_pow_apply]
    exact HGM.eichler_fixed_u (matBilin ℚ C.G) (castVec ℚ C.uVec) _ C.uVec_iso_rat
      (by simp [hw_eich_u])
  have hTd_fix_roots : ∀ r ∈ C.rootSet, matBilin ℤ C.G r C.uVec = 0 →
      (T ^ d).val (castVec ℚ r) = castVec ℚ r := by
    intro r hr hru
    have hruQ : matBilin ℚ C.G (castVec ℚ r) (castVec ℚ C.uVec) = 0 := by
      rw [C.matBilin_cast, hru]; norm_num
    have hrwQ : matBilin ℚ C.G (castVec ℚ r) w_eich = 0 := by
      simp only [w_eich, v₀_int, BilinForm.smul_right,
        C.witnessRat_orth_all_u_roots r hr hru, mul_zero]
    change (T_lin ^ d) (castVec ℚ r) = castVec ℚ r
    rw [HGM.eichlerLinearEquiv_pow_apply]
    simp [HGM.eichler, hruQ, hrwQ]
  have hTd_closed := C.image_in_common_closed_chamber c p₀ hclosed hcompat
    (T ^ d) hTd_fix_u hTd_fix_roots
  haveI : (reflSubgroup C.G_symm).Normal := C.compatible_reflSubgroup_normal
  have hTd_mem' : T ^ d ∈ reflSubgroup C.G_symm ⊔ H := by
    simpa only [sup_comm] using hTd_mem
  obtain ⟨r, hr, h, hh, hrh⟩ := Subgroup.mem_sup_of_normal_left.mp hTd_mem'
  have hTdc : (T ^ d).val (castVec ℚ c) = r.val (castVec ℚ c) := by
    rw [← hrh]
    change r.val (h.val (castVec ℚ c)) = r.val (castVec ℚ c)
    rw [hHfix h hh]
  have hc_closed : ∀ a ∈ C.posRoots p₀,
      0 ≤ matBilin ℚ C.G (castVec ℚ c) (castVec ℚ a) := by
    intro a ha
    rw [C.matBilin_cast]
    exact_mod_cast (hclosed a ha).2
  have hrc_closed : ∀ a ∈ C.posRoots p₀,
      0 ≤ matBilin ℚ C.G (r.val (castVec ℚ c)) (castVec ℚ a) := by
    rw [← hTdc]
    exact hTd_closed
  have hrc := C.wallSubgroup_closed_orbit_unique p₀ hp₀off r (hrefl_le_WS hr)
    (castVec ℚ c) hc_closed hrc_closed
  have hTdc_fix : (T ^ d).val (castVec ℚ c) = castVec ℚ c := hTdc.trans hrc
  have hcuQ : matBilin ℚ C.G (castVec ℚ c) (castVec ℚ C.uVec) = 2 := by
    rw [(matBilin_isSymm ℚ C.G_symm).eq, C.matBilin_cast, huc]; norm_num
  have hpair_eq : matBilin ℚ C.G ((T ^ d).val (castVec ℚ c)) C.witnessRat =
      matBilin ℚ C.G (castVec ℚ c) C.witnessRat := by rw [hTdc_fix]
  change matBilin ℚ C.G ((T_lin ^ d) (castVec ℚ c)) C.witnessRat = _ at hpair_eq
  rw [HGM.eichlerLinearEquiv_pow_apply] at hpair_eq
  unfold HGM.eichler at hpair_eq
  simp only [BilinForm.sub_left, BilinForm.add_left, BilinForm.smul_left,
    C.witnessRat_orth_u, hcuQ, w_eich, v₀_int, mul_zero, sub_zero] at hpair_eq
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hnvQ : (nv : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnv_ne
  have hvvQ : matBilin ℚ C.G C.witnessRat C.witnessRat ≠ 0 := C.witnessRat_neg.ne
  have hnonzero : (2 : ℚ) * ((d : ℚ) * ((2 : ℚ) * ((nv : ℚ) *
      matBilin ℚ C.G C.witnessRat C.witnessRat))) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero hdQ (mul_ne_zero (by norm_num)
      (mul_ne_zero hnvQ hvvQ)))
  apply hnonzero
  push_cast at hpair_eq
  linarith


end HoroballCert

/-- Pure group-theoretic core of FMS Proposition 5.1: if `R ◁ G` has infinite index,
`X ^ ord = 1`, `U ^ 2 = 1`, and `s U s⁻¹ = X U X⁻¹` for some `s ∈ R`, then `⟨U, X⟩` has
finite image in `G / R` and therefore infinite index in `G`. -/
private theorem quotient_index_eq_zero_of_normal {G : Type*} [Group G]
    (R : Subgroup G) [R.Normal]
    (X U : G) (ord : ℕ) (hord : 0 < ord)
    (hXord : X ^ ord = 1) (hU2 : U ^ 2 = 1)
    (s : G) (hs : s ∈ R)
    (hconj : s * U * s⁻¹ = X * U * X⁻¹)
    (hnonrefl : R.index = 0) :
    (Subgroup.closure ({U, X} : Set G)).index = 0 := by
  let π := QuotientGroup.mk' R
  have hcomm : Commute (π U) (π X) := by
    have hπs : π s = 1 := (QuotientGroup.eq_one_iff s).mpr hs
    have h1 := congrArg π hconj
    simp only [map_mul, map_inv, hπs, one_mul, inv_one, mul_one] at h1
    change π U * π X = π X * π U
    calc π U * π X = (π X * π U * (π X)⁻¹) * π X := by rw [← h1]
      _ = π X * π U := by group
  let Γ := Subgroup.closure ({U, X} : Set G)
  have hmap_fin : Set.Finite (π '' (Γ : Set G)) := by
    let S : Set (G ⧸ R) :=
      {q | ∃ (a : Fin 2) (b : Fin ord), q = (π U) ^ a.val * (π X) ^ b.val}
    have hS_fin : S.Finite := by
      let f : Fin 2 × Fin ord → G ⧸ R := fun ab => (π U) ^ ab.1.val * (π X) ^ ab.2.val
      exact (Set.finite_range f).subset (by rintro q ⟨a, b, rfl⟩; exact ⟨(a, b), rfl⟩)
    apply hS_fin.subset
    rintro _ ⟨g, hg, rfl⟩
    refine Subgroup.closure_induction (p := fun g _ => π g ∈ S) ?_ ?_ ?_ ?_ hg
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact ⟨⟨1, by decide⟩, ⟨0, hord⟩, by simp only [pow_one, pow_zero, mul_one]⟩
      · rw [Set.mem_singleton_iff.mp hy]
        by_cases h1 : 1 < ord
        · exact ⟨⟨0, by decide⟩, ⟨1, h1⟩, by simp only [pow_zero, pow_one, one_mul]⟩
        · have hord1 : ord = 1 := by omega
          have hX1 : X = 1 := by rw [hord1, pow_one] at hXord; exact hXord
          exact ⟨⟨0, by decide⟩, ⟨0, hord⟩, by rw [hX1, map_one]; simp only [pow_zero, mul_one]⟩
    · exact ⟨⟨0, by decide⟩, ⟨0, hord⟩, by rw [map_one]; simp only [pow_zero, mul_one]⟩
    · intro g₁ g₂ _ _ ⟨a₁, b₁, h1⟩ ⟨a₂, b₂, h2⟩
      rw [map_mul, h1, h2]
      refine ⟨⟨(a₁.val + a₂.val) % 2, Nat.mod_lt _ (by decide)⟩,
        ⟨(b₁.val + b₂.val) % ord, Nat.mod_lt _ hord⟩, ?_⟩
      have hU2' : (π U) ^ 2 = 1 := by rw [← map_pow, hU2, map_one]
      have hXord' : (π X) ^ ord = 1 := by rw [← map_pow, hXord, map_one]
      have hc2 : (π X) ^ b₁.val * (π U) ^ a₂.val = (π U) ^ a₂.val * (π X) ^ b₁.val :=
        (hcomm.pow_pow a₂.val b₁.val).symm
      calc (π U) ^ a₁.val * (π X) ^ b₁.val * ((π U) ^ a₂.val * (π X) ^ b₂.val)
          = (π U) ^ a₁.val * ((π X) ^ b₁.val * (π U) ^ a₂.val) * (π X) ^ b₂.val := by group
        _ = (π U) ^ a₁.val * ((π U) ^ a₂.val * (π X) ^ b₁.val) * (π X) ^ b₂.val := by rw [hc2]
        _ = (π U) ^ (a₁.val + a₂.val) * (π X) ^ (b₁.val + b₂.val) := by rw [pow_add, pow_add]; group
        _ = (π U) ^ ((a₁.val + a₂.val) % 2) * (π X) ^ ((b₁.val + b₂.val) % ord) := by
              congr 1
              · conv_lhs => rw [← Nat.div_add_mod (a₁.val + a₂.val) 2, pow_add, pow_mul, hU2', one_pow, one_mul]
              · conv_lhs => rw [← Nat.div_add_mod (b₁.val + b₂.val) ord, pow_add, pow_mul, hXord', one_pow, one_mul]
    · intro g₁ _ ⟨a₁, b₁, h1⟩
      rw [map_inv, h1, mul_inv_rev]
      have hU2' : (π U) ^ 2 = 1 := by rw [← map_pow, hU2, map_one]
      have hXord' : (π X) ^ ord = 1 := by rw [← map_pow, hXord, map_one]
      have hinvU : ((π U) ^ a₁.val)⁻¹ = (π U) ^ ((2 - a₁.val) % 2) := by
        have h : (π U) ^ a₁.val * (π U) ^ ((2 - a₁.val) % 2) = 1 := by
          rw [← pow_add]
          have h2 : a₁.val + (2 - a₁.val) % 2 = 2 * ((a₁.val + (2 - a₁.val) % 2) / 2) := by omega
          rw [h2, pow_mul, hU2', one_pow]
        exact inv_eq_of_mul_eq_one_right h
      have hinvX : ((π X) ^ b₁.val)⁻¹ = (π X) ^ ((ord - b₁.val) % ord) := by
        have h : (π X) ^ b₁.val * (π X) ^ ((ord - b₁.val) % ord) = 1 := by
          rw [← pow_add]
          by_cases hb0 : b₁.val = 0
          · simp [hb0]
          · have hmod : (ord - b₁.val) % ord = ord - b₁.val := Nat.mod_eq_of_lt (by omega)
            rw [hmod, show b₁.val + (ord - b₁.val) = ord by omega, hXord']
        exact inv_eq_of_mul_eq_one_right h
      refine ⟨⟨(2 - a₁.val) % 2, Nat.mod_lt _ (by decide)⟩,
        ⟨(ord - b₁.val) % ord, Nat.mod_lt _ hord⟩, ?_⟩
      rw [hinvU, hinvX]
      exact (hcomm.pow_pow _ _).symm
  by_contra hfin
  haveI : Γ.FiniteIndex := Subgroup.finiteIndex_iff.mpr hfin
  haveI : Finite (G ⧸ Γ) := Subgroup.finite_quotient_of_finiteIndex
  have hinfQ : Infinite (G ⧸ R) := Subgroup.index_eq_zero_iff_infinite.mp hnonrefl
  let rep : (G ⧸ Γ) → G := fun q => q.out
  have hcov : (Set.univ : Set (G ⧸ R)) ⊆
      ⋃ q : G ⧸ Γ, (fun y => π (rep q) * y) '' (π '' (Γ : Set G)) := by
    intro y _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective R y
    let q : G ⧸ Γ := QuotientGroup.mk g
    have hmem : (rep q)⁻¹ * g ∈ Γ := by
      have h1 : (QuotientGroup.mk (rep q) : G ⧸ Γ) = QuotientGroup.mk g := by
        simp [rep, q]
      exact QuotientGroup.eq.mp h1
    exact Set.mem_iUnion.mpr ⟨q, π ((rep q)⁻¹ * g), ⟨(rep q)⁻¹ * g, hmem, rfl⟩, by
      dsimp only; rw [← map_mul, mul_inv_cancel_left]⟩
  have huniv_fin : (Set.univ : Set (G ⧸ R)).Finite :=
    (Set.finite_iUnion fun q => hmap_fin.image _).subset hcov
  exact hinfQ.not_finite (Set.finite_univ_iff.mp huniv_fin)

/-- **FMS Proposition 5.1 (reflection-quotient infinite index criterion)**:
Suppose `X, U ∈ O(ℤ^n, G)` with `X ^ ord = 1` (`ord > 0`), `U ^ 2 = 1`, and there exists
`s ∈ R_{-2}(ℤ^n, G)` with `s * U * s⁻¹ = X * U * X⁻¹`. If `R_{-2}(ℤ^n, G)` has infinite index
in `O(ℤ^n, G)` (in particular, via `HoroballCert.horoball_nonreflective`), then the subgroup
`Γ = ⟨U, X⟩ ≤ O(ℤ^n, G)` has infinite index in `O(ℤ^n, G)`. -/
theorem reflection_quotient_index_eq_zero {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : G.transpose = G)
    (X U : IntOrthGroup G) (ord : ℕ) (hord : 0 < ord)
    (hXord : X ^ ord = 1) (hU2 : U ^ 2 = 1)
    (s : IntOrthGroup G) (hs : s ∈ reflSubgroup hG)
    (hconj : s * U * s⁻¹ = X * U * X⁻¹)
    (hnonrefl : (reflSubgroup hG).index = 0) :
    (Subgroup.closure ({U, X} : Set (IntOrthGroup G))).index = 0 := by
  have hnorm : (reflSubgroup hG).Normal := by
    constructor
    intro a ha g
    have hle : reflSubgroup hG ≤ (reflSubgroup hG).comap (MulAut.conj g).toMonoidHom := by
      rw [reflSubgroup, Subgroup.closure_le]
      rintro _ ⟨r, hr2, rfl⟩
      change g * intRootRefl hG r hr2 * g⁻¹ ∈ reflSubgroup hG
      have hgr_lat : g.val (castVec ℚ r) ∈ stdIntLattice n :=
        (g.property.2 _).mpr (fun i => ⟨r i, rfl⟩)
      choose r' hr'_eq using hgr_lat
      have hr'_rat : castVec ℚ r' = g.val (castVec ℚ r) := funext fun i => hr'_eq i
      have hr'2 : matBilin ℤ G r' r' = -2 := by
        have hq : (matBilin ℤ G r' r' : ℚ) = -2 := by
          rw [← show matBilin ℚ G (castVec ℚ r') (castVec ℚ r') = (matBilin ℤ G r' r' : ℚ) by
            simp [matBilin_apply, castVec], hr'_rat, g.property.1,
            show matBilin ℚ G (castVec ℚ r) (castVec ℚ r) = (matBilin ℤ G r r : ℚ) by
              simp [matBilin_apply, castVec], hr2]
          norm_num
        exact_mod_cast hq
      have heq : g * intRootRefl hG r hr2 * g⁻¹ = intRootRefl hG r' hr'2 := by
        apply Subtype.ext; ext x i
        apply congrFun
        change g.val (g.val.symm x + matBilin ℚ G (g.val.symm x) (castVec ℚ r) • castVec ℚ r) =
          x + matBilin ℚ G x (castVec ℚ r') • castVec ℚ r'
        rw [map_add, map_smul, g.val.apply_symm_apply, hr'_rat]
        have hp : matBilin ℚ G (g.val.symm x) (castVec ℚ r) = matBilin ℚ G x (g.val (castVec ℚ r)) := by
          have := g.property.1 (g.val.symm x) (castVec ℚ r)
          rw [g.val.apply_symm_apply] at this
          exact this.symm
        rw [hp]
      rw [heq]
      exact Subgroup.subset_closure ⟨r', hr'2, rfl⟩
    exact hle ha
  exact quotient_index_eq_zero_of_normal (reflSubgroup hG) X U ord hord hXord hU2 s hs hconj hnonrefl

/-- Lift an invertible integer matrix preserving `G` to an element of `IntOrthGroup G`. -/
def matToIntOrth {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (M Minv : Matrix (Fin n) (Fin n) ℤ)
    (h1 : M * Minv = 1) (h2 : Minv * M = 1)
    (hisom : M.transpose * G * M = G) : IntOrthGroup G := by
  let MQ : Matrix (Fin n) (Fin n) ℚ := M.map (Int.castRingHom ℚ)
  let MinvQ : Matrix (Fin n) (Fin n) ℚ := Minv.map (Int.castRingHom ℚ)
  have hQ1 : MQ * MinvQ = 1 := by
    rw [← Matrix.map_mul, h1, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)]
  have hQ2 : MinvQ * MQ = 1 := by
    rw [← Matrix.map_mul, h2, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)]
  let e : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) :=
    LinearEquiv.ofLinear (Matrix.toLin' MQ) (Matrix.toLin' MinvQ)
      (LinearMap.ext fun x => by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hQ1])
      (LinearMap.ext fun x => by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hQ2])
  have hpres : ∀ x y, matBilin ℚ G (e x) (e y) = matBilin ℚ G x y := by
    intro x y
    have hGQ : MQ.transpose * G.map (Int.castRingHom ℚ) * MQ = G.map (Int.castRingHom ℚ) := by
      have htr : MQ.transpose = M.transpose.map (Int.castRingHom ℚ) := by ext i j; rfl
      rw [htr, ← Matrix.map_mul, ← Matrix.map_mul, hisom]
    simp only [e, LinearEquiv.ofLinear_apply, Matrix.toLin'_apply, matBilin, Matrix.toBilin'_apply']
    calc MQ.mulVec x ⬝ᵥ (G.map (Int.castRingHom ℚ)).mulVec (MQ.mulVec y)
        = (Matrix.vecMul x MQ.transpose) ⬝ᵥ ((G.map (Int.castRingHom ℚ) * MQ).mulVec y) := by
            rw [← Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ ((MQ.transpose * (G.map (Int.castRingHom ℚ) * MQ)).mulVec y) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
      _ = x ⬝ᵥ (G.map (Int.castRingHom ℚ)).mulVec y := by rw [← Matrix.mul_assoc, hGQ]
  have hlat : ∀ (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℚ),
      x ∈ stdIntLattice n →
      (A.map (Int.castRingHom ℚ)).mulVec x ∈ stdIntLattice n := by
    intro A x hx
    choose z hz using hx
    intro i
    refine ⟨∑ j : Fin n, A i j * z j, ?_⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Int.cast_sum,
      Int.cast_mul, hz]
  refine ⟨e, hpres, fun x => ⟨fun hx => ?_, hlat M x⟩⟩
  have h := hlat Minv (e x) hx
  change MinvQ.mulVec (MQ.mulVec x) ∈ stdIntLattice n at h
  rwa [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec] at h

theorem matToIntOrth_apply {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (M Minv : Matrix (Fin n) (Fin n) ℤ)
    (h1 : M * Minv = 1) (h2 : Minv * M = 1) (hisom : M.transpose * G * M = G) (x : Fin n → ℚ) :
    (matToIntOrth M Minv h1 h2 hisom).val x = (M.map (Int.castRingHom ℚ)).mulVec x := rfl

theorem intMatMul_eq_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    intMatMul A B = A * B := by
  ext i j; simp [intMatMul, Matrix.mul_apply]

theorem intMatOne_eq_one (n : ℕ) : intMatOne n = 1 := by
  ext i j; simp [intMatOne, Matrix.one_apply]

theorem intMatPow_eq_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    intMatPow A k = A ^ k := by
  induction k with
  | zero => exact intMatOne_eq_one n
  | succ k ih => rw [intMatPow, intMatMul_eq_mul, ih, pow_succ']

theorem matToIntOrth_pow {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (M Minv : Matrix (Fin n) (Fin n) ℤ)
    (h1 : M * Minv = 1) (h2 : Minv * M = 1) (hisom : M.transpose * G * M = G) (k : ℕ) (x : Fin n → ℚ) :
    ((matToIntOrth M Minv h1 h2 hisom) ^ k).val x = ((M ^ k).map (Int.castRingHom ℚ)).mulVec x := by
  induction k generalizing x with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', Subgroup.coe_mul, LinearEquiv.mul_apply, ih, matToIntOrth_apply,
      pow_succ', Matrix.map_mul, Matrix.mulVec_mulVec]

theorem intReflMat_apply {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.transpose = G)
    (r : Fin n → ℤ) (hr : matBilin ℤ G r r = -2) (x : Fin n → ℚ) :
    ((intReflMat G r).map (Int.castRingHom ℚ)).mulVec x = (intRootRefl hG r hr).val x := by
  ext i
  change ∑ j : Fin n, ((intReflMat G r i j : ℤ) : ℚ) * x j =
    x i + matBilin ℚ G x (castVec ℚ r) * (r i : ℚ)
  simp only [intReflMat, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_mul,
    Int.cast_sum, matBilin_apply, castVec, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_mul]
  conv_lhs => arg 1; rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  ring

namespace ReflPathCert

variable {n : ℕ} (P : ReflPathCert n)

/-- `X` as an element of `IntOrthGroup P.cusp.G`. -/
def X_elem : IntOrthGroup P.cusp.G := by
  have hpow : P.X_mat ^ P.X_ord = 1 := by
    ext i j
    have h := P.X_pow_one i j
    rwa [intMatPow_eq_pow, intMatOne_eq_one] at h
  have hord := P.X_ord_pos
  have h1 : P.X_mat * P.X_mat ^ (P.X_ord - 1) = 1 := by
    rw [← pow_succ', show P.X_ord - 1 + 1 = P.X_ord by omega, hpow]
  have h2 : P.X_mat ^ (P.X_ord - 1) * P.X_mat = 1 := by
    rw [← pow_succ, show P.X_ord - 1 + 1 = P.X_ord by omega, hpow]
  have hisom : P.X_mat.transpose * P.cusp.G * P.X_mat = P.cusp.G := by
    ext i j
    have h := P.X_isom i j
    rwa [intMatMul_eq_mul, intMatMul_eq_mul] at h
  exact matToIntOrth P.X_mat (P.X_mat ^ (P.X_ord - 1)) h1 h2 hisom

/-- `U` as an element of `IntOrthGroup P.cusp.G`. -/
def U_elem : IntOrthGroup P.cusp.G := by
  have hsq : P.U_mat * P.U_mat = 1 := by
    ext i j
    have h := P.U_sq_one i j
    rwa [intMatMul_eq_mul, intMatOne_eq_one] at h
  have hisom : P.U_mat.transpose * P.cusp.G * P.U_mat = P.cusp.G := by
    ext i j
    have h := P.U_isom i j
    rwa [intMatMul_eq_mul, intMatMul_eq_mul] at h
  exact matToIntOrth P.U_mat P.U_mat hsq hsq hisom

/-- Unconditional infinite index of `⟨U, X⟩` (and hence `⟨U, -X⟩`) in `O(ℤ^n, G)` from any
kernel-verified `ReflPathCert n`! -/
theorem infinite_index :
    (Subgroup.closure ({P.U_elem, P.X_elem} : Set (IntOrthGroup P.cusp.G))).index = 0 := by
  have hG : P.cusp.G.transpose = P.cusp.G := P.cusp.G_symm
  have hs_ex : ∀ rs : List (Fin n → ℤ), (∀ r ∈ rs, intPair P.cusp.G r r = -2) →
      ∃ s : IntOrthGroup P.cusp.G, s ∈ reflSubgroup hG ∧
        ∀ x : Fin n → ℚ, s.val x = ((intReflProd P.cusp.G rs).map (Int.castRingHom ℚ)).mulVec x := by
    intro rs
    induction rs with
    | nil =>
      intro _
      exact ⟨1, (reflSubgroup hG).one_mem, fun x => by
        simp [intReflProd, intMatOne_eq_one]⟩
    | cons r rs ih =>
      intro hnorms
      have hr2 : matBilin ℤ P.cusp.G r r = -2 := by
        rw [P.cusp.matBilin_int_eq_intPair]; exact hnorms r List.mem_cons_self
      obtain ⟨s', hs'_mem, hs'_eq⟩ := ih (fun r' hr' => hnorms r' (List.mem_cons_of_mem _ hr'))
      let sr := intRootRefl hG r hr2
      refine ⟨sr * s', (reflSubgroup hG).mul_mem (Subgroup.subset_closure ⟨r, hr2, rfl⟩) hs'_mem, ?_⟩
      intro x
      change sr.val (s'.val x) = _
      rw [hs'_eq, ← intReflMat_apply hG r hr2, intReflProd, intMatMul_eq_mul, Matrix.map_mul,
        Matrix.mulVec_mulVec]
  obtain ⟨s, hs_mem, hs_eq⟩ := hs_ex P.roots P.roots_norm
  have hXord : P.X_elem ^ P.X_ord = 1 := by
    apply Subtype.ext; ext x i
    change ((P.X_elem ^ P.X_ord).val x) i = x i
    unfold X_elem
    rw [matToIntOrth_pow]
    have hpow : P.X_mat ^ P.X_ord = 1 := by
      ext a b; have h := P.X_pow_one a b; rwa [intMatPow_eq_pow, intMatOne_eq_one] at h
    rw [hpow, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]
  have hU2 : P.U_elem ^ 2 = 1 := by
    apply Subtype.ext; ext x i
    change ((P.U_elem ^ 2).val x) i = x i
    unfold U_elem
    rw [matToIntOrth_pow]
    have hsq : P.U_mat ^ 2 = 1 := by
      rw [sq]; ext a b; have h := P.U_sq_one a b; rwa [intMatMul_eq_mul, intMatOne_eq_one] at h
    rw [hsq, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.one_mulVec]
  have hconj : s * P.U_elem * s⁻¹ = P.X_elem * P.U_elem * P.X_elem⁻¹ := by
    have hXinv : P.X_elem⁻¹ = P.X_elem ^ (P.X_ord - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', show P.X_ord - 1 + 1 = P.X_ord by have := P.X_ord_pos; omega, hXord]
    rw [hXinv]
    apply mul_right_cancel (b := s)
    rw [mul_assoc, inv_mul_cancel, mul_one]
    apply Subtype.ext; ext x i
    apply congrFun
    change s.val (P.U_elem.val x) = P.X_elem.val (P.U_elem.val ((P.X_elem ^ (P.X_ord - 1)).val (s.val x)))
    rw [hs_eq, hs_eq]
    have hX_app : ∀ y, P.X_elem.val y = (P.X_mat.map (Int.castRingHom ℚ)).mulVec y := fun y => by
      unfold X_elem; exact matToIntOrth_apply _ _ _ _ _ y
    have hU_app : ∀ y, P.U_elem.val y = (P.U_mat.map (Int.castRingHom ℚ)).mulVec y := fun y => by
      unfold U_elem; exact matToIntOrth_apply _ _ _ _ _ y
    have hXinv_app : ∀ y, (P.X_elem ^ (P.X_ord - 1)).val y =
        ((P.X_mat ^ (P.X_ord - 1)).map (Int.castRingHom ℚ)).mulVec y := fun y => by
      unfold X_elem; exact matToIntOrth_pow _ _ _ _ _ _ y
    rw [hU_app, hX_app, hU_app, hXinv_app]
    simp only [Matrix.mulVec_mulVec, ← Matrix.map_mul]
    have hmat : intReflProd P.cusp.G P.roots * P.U_mat =
        P.X_mat * P.U_mat * P.X_mat ^ (P.X_ord - 1) * intReflProd P.cusp.G P.roots := by
      ext a b
      have h := P.conj_eq a b
      simpa only [intMatMul_eq_mul, intMatPow_eq_pow, Matrix.mul_assoc] using h
    rw [hmat, Matrix.mul_assoc, Matrix.mul_assoc]
  exact reflection_quotient_index_eq_zero hG P.X_elem P.U_elem P.X_ord P.X_ord_pos
    hXord hU2 s hs_mem hconj P.cusp.horoball_nonreflective

end ReflPathCert

end LatticeHoroball

end HoroballGeometry

end HGM.Core.HoroballCusp
