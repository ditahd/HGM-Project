import HGM.Lorentzian.OriginInterlace.Turns

/-!
# Half-turn rotation of an interlacing pair

A root at `-1` marks the new first angle. If this root belongs to the first
polynomial, pair each of its angles with the next angle of the second
polynomial before rotating the two lists.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.Classification

private theorem half_turn_index {P : ℤ[X]} {m : ℕ} (hp : P.Monic)
    (hdp : P.natDegree = m) (θ : Fin m → ℝ) (hmono : StrictMono θ)
    (hr : ∀ i, θ i ∈ Set.Ico 0 1)
    (he : ∀ i, (P.map (Int.castRingHom ℂ)).eval (turn (θ i)) = 0)
    (hx : P.eval (-1) = 0) : ∃ i, θ i = 1 / 2 := by
  have h : (P.map (Int.castRingHom ℂ)).eval (turn (1 / 2)) = 0 := by
    rw [turn_half]
    simpa [hx] using Polynomial.eval_map_apply (p := P) (Int.castRingHom ℂ) (-1 : ℤ)
  rw [turn_factor hp hdp θ hmono hr he, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, _, hi⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  exact ⟨i, turn_inj (hr i) (by norm_num) hi.symm⟩

/-- Rotate a cyclically ordered pair of lists from the indicated half-turn. -/
private theorem turns_from_half {P Q : ℤ[X]} {m : ℕ} (a : ℤ)
    (θ φ : Fin m → ℝ) (k : Fin m) (hk : θ k = 1 / 2)
    (hlt : ∀ i, θ i < φ i) (hspan : ∀ i j, φ i < θ j + 1)
    (hsep : ∀ i j, i < j → φ i < θ j)
    (hq : ∀ i, (Q.map (Int.castRingHom ℂ)).eval (turn (θ i)) = 0)
    (hp : ∀ i, (P.map (Int.castRingHom ℂ)).eval (turn (φ i)) = 0) :
    Turns (C a * P.comp (-X)) (C a * Q.comp (-X)) m := by
  let r (i : Fin m) : Fin m :=
    ⟨if i.val + k.val < m then i.val + k.val else i.val + k.val - m, by
      split_ifs <;> omega⟩
  let offset (i : Fin m) : ℝ := if i.val + k.val < m then -(1 / 2) else 1 / 2
  have heval (R : ℤ[X]) (x : ℝ) (i : Fin m)
      (he : (R.map (Int.castRingHom ℂ)).eval (turn x) = 0) :
      ((C a * R.comp (-X)).map (Int.castRingHom ℂ)).eval (turn (x + offset i)) = 0 := by
    have ho : turn (offset i) = -1 := by
      unfold offset
      split_ifs
      · have ht := turn_add (-(1 / 2)) (1 / 2)
        rw [neg_add_cancel, turn_half, mul_neg_one] at ht
        have h0 : turn 0 = 1 := by simpa using turn_nat 0
        rw [h0] at ht
        exact neg_eq_iff_eq_neg.mp ht.symm
      · exact turn_half
    simp only [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
      turn_add, ho, mul_neg_one, neg_neg, he, mul_zero]
  refine ⟨fun i => θ (r i) + offset i, fun i => φ (r i) + offset i,
    ?_, ?_, ?_, ?_, fun i => heval Q _ i (hq (r i)), fun i => heval P _ i (hp (r i))⟩
  · intro i hi
    have hir : r i = k := Fin.ext (by simp [r, hi, k.isLt])
    simp [hir, hk, offset, hi, k.isLt]
  · exact fun i => add_lt_add_left (hlt (r i)) _
  · intro i
    by_cases hi : i.val + k.val < m
    · simp only [offset, if_pos hi]
      linarith only [hk, hspan (r i) k]
    · have hir : r i < k := by
        change (r i).val < k.val
        simp only [r, if_neg hi]
        omega
      simp only [offset, if_neg hi]
      linarith only [hk, hsep _ _ hir]
  · intro i j hij
    by_cases hi : i.val + k.val < m <;> by_cases hj : j.val + k.val < m
    · have hr : r i < r j := by
        change (r i).val < (r j).val
        simp only [r, if_pos hi, if_pos hj]
        omega
      simp only [offset, if_pos hi, if_pos hj]
      exact add_lt_add_left (hsep _ _ hr) _
    · simp only [offset, if_pos hi, if_neg hj]
      linarith only [hspan (r i) (r j)]
    · omega
    · have hr : r i < r j := by
        change (r i).val < (r j).val
        simp only [r, if_neg hi, if_neg hj]
        omega
      simp only [offset, if_neg hi, if_neg hj]
      exact add_lt_add_left (hsep _ _ hr) _

/-- The signed substitution and possible exchange in `preSignPair` preserve
the cyclic ordering, with the root at one in the second polynomial. -/
theorem Turns.preSign {P Q : ℤ[X]} {m : ℕ} (h : Turns P Q m)
    (hm : 0 < m) (hp : P.Monic) (hq : Q.Monic) (hdp : P.natDegree = m)
    (hdq : Q.natDegree = m) (hor : P.eval (-1) = 0 ∨ Q.eval (-1) = 0) :
    Turns (preSignPair m P Q).1 (preSignPair m P Q).2 m := by
  obtain ⟨θ, φ, h0, hlt, htop, hsep, heq, hep⟩ := h
  let z : Fin m := ⟨0, hm⟩
  have hz : θ z = 0 := h0 z rfl
  have hθ : StrictMono θ := fun i j hij => (hlt i).trans (hsep i j hij)
  have hφ : StrictMono φ := fun i j hij => (hsep i j hij).trans (hlt j)
  have hbot (i : Fin m) : 0 ≤ θ i := by
    rw [← hz]
    exact hθ.monotone (Nat.zero_le i.val)
  have hpos (i : Fin m) := (hbot i).trans_lt (hlt i)
  dsimp only [preSignPair]
  set a : ℤ := if Even m then 1 else -1
  have ha : a ≠ 0 := by unfold a; split_ifs <;> norm_num
  have hs : (C a * P.comp (-X)).eval 1 = 0 ↔ P.eval (-1) = 0 := by
    simp [Polynomial.eval_comp, ha]
  by_cases hx : P.eval (-1) = 0
  · rw [if_pos (hs.mpr hx)]
    obtain ⟨k, hk⟩ := half_turn_index hp hdp φ hφ (fun i => ⟨(hpos i).le, htop i⟩) hep hx
    let next (i : Fin m) := if hi : i.val + 1 < m then θ ⟨i.val + 1, hi⟩ else 1
    refine turns_from_half a φ next k hk ?_ ?_ ?_ hep ?_
    · intro i
      unfold next
      split_ifs with hi
      · exact hsep i _ (Nat.lt_succ_self _)
      · exact htop i
    · intro i j
      have hle : next i ≤ 1 := by
        unfold next
        split_ifs
        · exact ((hlt _).trans (htop _)).le
        · exact le_rfl
      linarith only [hle, hpos j]
    · intro i j hij
      have hi : i.val + 1 < m := by omega
      simp only [next, dif_pos hi]
      exact (hθ.monotone (show (⟨i.val + 1, hi⟩ : Fin m) ≤ j from hij)).trans_lt (hlt j)
    · intro i
      unfold next
      split_ifs
      · exact heq _
      · have ht : turn 1 = turn 0 := by simpa using (turn_nat 1).trans (turn_nat 0).symm
        rw [ht, ← hz]
        exact heq z
  · rw [if_neg (mt hs.mp hx)]
    obtain ⟨k, hk⟩ := half_turn_index hq hdq θ hθ
      (fun i => ⟨hbot i, (hlt i).trans (htop i)⟩) heq (hor.resolve_left hx)
    exact turns_from_half a θ φ k hk hlt
      (fun i j => (htop i).trans_le (le_add_of_nonneg_left (hbot j))) hsep heq hep

end HGM.Lorentzian.Classification
