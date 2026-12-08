import HGM.Core.Hyperbolic.HoroballShortPruning

/-!
# One-level composition of exact short-vector checks

The public certificate field remains the original `checkShortVectors = true`.
Concrete proof generators can verify small subtrees in separate opaque theorem
declarations and combine them using `checkTail_eq_true_of_children`.  The
combination theorem does not evaluate any recursive subtree.
-/

namespace HGM.Core.HoroballCusp

/-- An indexed family of individually proved interval checks suffices. -/
theorem allRangeInt_eq_true_of_fin {lo : ℤ} {n : ℕ} {f : ℤ → Bool}
    (h : ∀ i : Fin n, f (lo + (i.val : ℤ)) = true) :
    allRangeInt lo n f = true := by
  apply allRangeInt_eq_true_of_forall
  intro w hwlo hwhi
  have hbound : (w - lo).toNat < n := by omega
  have hcast : ((w - lo).toNat : ℤ) = w - lo :=
    Int.toNat_of_nonneg (by omega)
  have hw : lo + ((w - lo).toNat : ℤ) = w := by omega
  simpa only [hw] using h ⟨(w - lo).toNat, hbound⟩

/-- Compose one original branch-and-bound node from proofs of all its
feasible children.  The interval and budget are exactly those in `checkTail`;
no positivity, exhaustiveness, or geometric assertion is added as a premise. -/
theorem checkTail_eq_true_of_children {m : ℕ}
    (c : Fin m → ℕ) (U : Fin m → Fin m → ℤ) (vTilde : List ℤ)
    (k : ℕ) (hk : k + 1 ≤ m) (rem : ℕ) (tail : List ℤ)
    (hchildren :
      let idx : Fin m := ⟨k, by omega⟩
      let ck : ℕ := c idx
      let ukk : ℤ := U idx idx
      let s : ℤ := upperShift U idx (k + 1) tail
      let R : ℤ := (Nat.sqrt (rem / ck) : ℤ)
      let lo : ℤ := -((R + s) / ukk)
      let hi : ℤ := (R - s) / ukk
      let term : ℤ → ℕ := fun w => ck * (ukk * w + s).natAbs * (ukk * w + s).natAbs
      ∀ w : ℤ, lo ≤ w → w ≤ hi → term w ≤ rem →
        checkTail c U vTilde k (by omega) (rem - term w) (w :: tail) = true) :
    checkTail c U vTilde (k + 1) hk rem tail = true := by
  let idx : Fin m := ⟨k, by omega⟩
  let ck : ℕ := c idx
  let ukk : ℤ := U idx idx
  let s : ℤ := upperShift U idx (k + 1) tail
  let R : ℤ := (Nat.sqrt (rem / ck) : ℤ)
  let lo : ℤ := -((R + s) / ukk)
  let hi : ℤ := (R - s) / ukk
  let term : ℤ → ℕ := fun w => ck * (ukk * w + s).natAbs * (ukk * w + s).natAbs
  have hnext : ∀ w : ℤ, lo ≤ w → w ≤ hi → term w ≤ rem →
      checkTail c U vTilde k (by omega) (rem - term w) (w :: tail) = true := hchildren
  change (if hi < lo then true else
    allRangeInt lo ((hi - lo).toNat + 1) fun w =>
      if hle : term w ≤ rem then
        checkTail c U vTilde k (by omega) (rem - term w) (w :: tail)
      else true) = true
  split
  · rfl
  · rename_i hhi
    apply allRangeInt_eq_true_of_forall
    intro w hwlo hwlt
    have hcast : ((hi - lo).toNat : ℤ) = hi - lo :=
      Int.toNat_of_nonneg (by omega)
    have hwhi : w ≤ hi := by omega
    split
    · rename_i hterm
      exact hnext w hwlo hwhi hterm
    · rfl

/-- A small pruned subtree proves the same original subtree proposition. -/
theorem checkTail_eq_true_of_pruned {m : ℕ}
    (c : Fin m → ℕ) (U : Fin m → Fin m → ℤ) (vTilde : List ℤ)
    (k : ℕ) (hk : k ≤ m) (rem : ℕ) (tail : List ℤ)
    (h : checkTailPruned c U vTilde k hk rem tail = true) :
    checkTail c U vTilde k hk rem tail = true := by
  simpa only [checkTailPruned_eq] using h

end HGM.Core.HoroballCusp
