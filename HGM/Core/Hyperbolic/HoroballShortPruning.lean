import HGM.Core.Hyperbolic.HoroballCusp

/-!+# Exact pruning of the finite horoball short-vector check

Once all unchosen coordinates of the orthogonality witness are zero and the
already chosen coordinates pair to zero, every completion pairs to zero.  The
pruned checker therefore returns immediately on such a branch.  The theorem
`checkTailPruned_eq` proves equality with the original checker on every input;
the certificate fields and their mathematical meaning are unchanged.
-/

namespace HGM.Core.HoroballCusp

/-- Build a successful finite interval check from its individual branches. -/
theorem allRangeInt_eq_true_of_forall {lo : ℤ} {n : ℕ} {f : ℤ → Bool}
    (h : ∀ w : ℤ, lo ≤ w → w < lo + n → f w = true) :
    allRangeInt lo n f = true := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [allRangeInt, Bool.and_eq_true]
    constructor
    · exact h lo (by omega) (by omega)
    · apply ih
      intro w hw₁ hw₂
      exact h w (by omega) (by omega)

/-- A zero witness prefix cannot change the already-zero suffix pairing. -/
theorem checkTail_zero_prefix {m : ℕ}
    (c : Fin m → ℕ) (U : Fin m → Fin m → ℤ) :
    ∀ (k : ℕ) (hk : k ≤ m) (rem : ℕ) (tail v : List ℤ),
      dotList tail v = 0 →
      checkTail c U (List.replicate k 0 ++ v) k hk rem tail = true := by
  intro k
  induction k with
  | zero =>
    intro hk rem tail v hdot
    simp [checkTail, hdot]
  | succ k ih =>
    intro hk rem tail v hdot
    have hprefix : List.replicate (k + 1) (0 : ℤ) ++ v =
        List.replicate k 0 ++ (0 :: v) := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [checkTail]
    dsimp only
    split
    · rfl
    · apply allRangeInt_eq_true_of_forall
      intro w _ _
      split
      · rw [hprefix]
        exact ih (by omega) _ (w :: tail) (0 :: v) (by simp [dotList, hdot])
      · rfl

/-- The original branch-and-bound computation, with a proved zero-pairing shortcut. -/
def checkTailPruned {m : ℕ} (c : Fin m → ℕ) (U : Fin m → Fin m → ℤ)
    (vTilde : List ℤ) :
    (k : ℕ) → (hk : k ≤ m) → (rem : ℕ) → (tail : List ℤ) → Bool
  | 0, _, rem, tail =>
    if rem == 0 then dotList tail vTilde == 0 else true
  | k + 1, hk, rem, tail =>
    if vTilde.take (k + 1) = List.replicate (k + 1) 0 ∧
        dotList tail (vTilde.drop (k + 1)) = 0 then
      true
    else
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
            checkTailPruned c U vTilde k (by omega) (rem - term) (w :: tail)
          else
            true

/-- Pruning preserves the exact Boolean value of the original checker. -/
theorem checkTailPruned_eq {m : ℕ}
    (c : Fin m → ℕ) (U : Fin m → Fin m → ℤ) (vTilde : List ℤ) :
    ∀ (k : ℕ) (hk : k ≤ m) (rem : ℕ) (tail : List ℤ),
      checkTailPruned c U vTilde k hk rem tail = checkTail c U vTilde k hk rem tail := by
  intro k
  induction k with
  | zero =>
    intro hk rem tail
    rfl
  | succ k ih =>
    intro hk rem tail
    by_cases hz : vTilde.take (k + 1) = List.replicate (k + 1) 0 ∧
        dotList tail (vTilde.drop (k + 1)) = 0
    · have hcheck := checkTail_zero_prefix c U (k + 1) hk rem tail
        (vTilde.drop (k + 1)) hz.2
      have hprefix : List.replicate (k + 1) (0 : ℤ) ++ vTilde.drop (k + 1) = vTilde := by
        rw [← hz.1]
        exact List.take_append_drop _ _
      rw [hprefix] at hcheck
      rw [checkTailPruned, if_pos hz]
      exact hcheck.symm
    · rw [checkTailPruned, if_neg hz, checkTail]
      simp only [ih]

/-- Pruned top-level computation for the unchanged short-vector certificate field. -/
def checkShortVectorsPruned {m : ℕ} (M : ℕ) (c : Fin m → ℕ)
    (U : Fin m → Fin m → ℤ) (vTilde : Fin m → ℤ) : Bool :=
  checkTailPruned c U (List.ofFn vTilde) m le_rfl (2 * M) []

/-- A pure-kernel check of the faster computation proves the original certificate field. -/
theorem checkShortVectors_eq_true_of_pruned {m : ℕ} (M : ℕ) (c : Fin m → ℕ)
    (U : Fin m → Fin m → ℤ) (vTilde : Fin m → ℤ)
    (h : checkShortVectorsPruned M c U vTilde = true) :
    checkShortVectors M c U vTilde = true := by
  simpa only [checkShortVectorsPruned, checkShortVectors, checkTailPruned_eq] using h

end HGM.Core.HoroballCusp
