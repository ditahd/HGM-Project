import HGM.Lorentzian.IntrinsicADE.DilatedLatticeDefs

/-! # The sporadic seeds in integral orbit coordinates -/

namespace HGM.Lorentzian

open Classification CyclotomicTable McKeeSmyth Polynomial

/-- The first row of the unsigned orbit Gram, with denominator `Q`. -/
def sporadicMoments (s : SporadicSeed) : List ℤ :=
  let pair := seedPolyList (.inr s) false
  momentList pair.1 pair.2 s.rank

/-- The computable Toeplitz matrix in the unsigned orbit basis. -/
def sporadicGram (s : SporadicSeed) : Matrix (Fin s.rank) (Fin s.rank) ℤ :=
  fun i j => (sporadicMoments s).getD (Int.natAbs ((i.val : ℤ) - j.val)) 0

theorem sporadicGram_eq (s : SporadicSeed) :
    sporadicGram s =
      momentGram (seedPolyPair (.inr s) false).1 (seedPolyPair (.inr s) false).2 s.rank := by
  ext i j
  have hd : Int.natAbs ((i.val : ℤ) - j.val) < s.rank := by omega
  unfold sporadicGram sporadicMoments
  rw [momentList_eq (by omega), List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact hd),
    List.getElem_ofFn]
  rfl

/-- The signed cyclotomic table agrees with substitution followed by reordering.
This allows one isometry certificate per sporadic seed, independent of sign. -/
theorem sporadic_preSign (s : SporadicSeed) :
    seedPolyPair (.inr s) true =
      preSignPair s.rank (seedPolyPair (.inr s) false).1 (seedPolyPair (.inr s) false).2 := by
  have hs : s ∈ allSporadicSeeds := by cases s <;> decide
  have h := List.all_eq_true.mp sporadic_sign_variant_identities s hs
  simp only [checkSporadicSignVariant, Bool.and_eq_true, beq_iff_eq, ← Nat.even_iff] at h
  let neg (p : List ℤ) := listScale (if Even s.rank then 1 else -1) (listCompNeg p)
  let p := (seedPolyList (.inr s) false).1
  let q := (seedPolyList (.inr s) false).2
  let p' := (seedPolyList (.inr s) true).1
  let q' := (seedPolyList (.inr s) true).2
  have he : (if listEval (neg p) 1 = 0 then listEq p' (neg q) && listEq q' (neg p)
      else listEq p' (neg p) && listEq q' (neg q)) = true := h.2
  have hn (r : List ℤ) :
      polyOfList (neg r) = C (if Even s.rank then 1 else -1) * (polyOfList r).comp (-X) := by
    simp only [neg, polyOfList_listScale, polyOfList_listCompNeg]
  change (polyOfList p', polyOfList q') = preSignPair s.rank (polyOfList p) (polyOfList q)
  simp only [preSignPair, ← hn, polyOfList_eval]
  split_ifs at he ⊢ <;> rw [Bool.and_eq_true] at he <;>
    exact Prod.ext (polyOfList_eq_of_listEq he.1) (polyOfList_eq_of_listEq he.2)

end HGM.Lorentzian
