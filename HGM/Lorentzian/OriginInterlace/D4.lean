import HGM.Lorentzian.OriginInterlace.Turns

/-!
# Interlacing for the sporadic seed of type D₄

Both signs have first polynomial Φ₁₂. The other polynomial has roots at 0 and
1/2 turns together with a conjugate pair at ±1/3 or ±1/6 turns.
-/

noncomputable section

open Polynomial HGM.Lorentzian.CyclotomicTable

namespace HGM.Lorentzian.Classification

/-- Both signed rows of sporadic seed A have strictly alternating roots. -/
theorem SporadicSeed.turns_A (b : Bool) :
    Turns (seedPolyPair (.inr .A) b).1 (seedPolyPair (.inr .A) b).2 4 := by
  have hP : (seedPolyPair (.inr .A) b).1 = Polynomial.X ^ 4 - Polynomial.X ^ 2 + 1 := by
    cases b <;> change polyOfList [1, 0, -1, 0, 1] = _
    all_goals simp [polyOfList]; ring
  have hQ : (seedPolyPair (.inr .A) b).2 =
      if b then (Polynomial.X - 1) * (Polynomial.X ^ 3 + 1) else (Polynomial.X + 1) * (Polynomial.X ^ 3 - 1) := by
    cases b
    · change polyOfList [-1, -1, 0, 1, 1] = (Polynomial.X + 1) * (Polynomial.X ^ 3 - 1)
      simp [polyOfList]; ring
    · change polyOfList [-1, 1, 0, -1, 1] = (Polynomial.X - 1) * (Polynomial.X ^ 3 + 1)
      simp [polyOfList]; ring
  have hpow (x y : ℝ) (n k : ℕ) (h : x * n = k + y) : turn x ^ n = turn y := by
    rw [turn_pow, h, turn_add, turn_nat, one_mul]
  have h0 : turn 0 = 1 := by simpa using turn_nat 0
  let θ : Fin 4 → ℝ := if b then ![0, 1/6, 1/2, 5/6] else ![0, 1/3, 1/2, 2/3]
  let φ : Fin 4 → ℝ := ![1/12, 5/12, 7/12, 11/12]
  refine ⟨θ, φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have : i = 0 := Fin.ext hi
    subst i
    cases b <;> rfl
  · intro i
    cases b <;> fin_cases i <;> norm_num [θ, φ]
  · intro i
    fin_cases i <;> norm_num [φ]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals cases b <;> norm_num [θ, φ]
  · intro i
    rw [hQ]
    have h1 : turn (1/3) ^ 3 = 1 := (hpow _ _ 3 1 (by norm_num)).trans h0
    have h2 : turn (2/3) ^ 3 = 1 := (hpow _ _ 3 2 (by norm_num)).trans h0
    have h3 : turn (1/6) ^ 3 = -1 := (hpow _ _ 3 0 (by norm_num)).trans turn_half
    have h4 : turn (5/6) ^ 3 = -1 := (hpow _ _ 3 2 (by norm_num)).trans turn_half
    cases b <;> fin_cases i <;> norm_num [θ, h0, turn_half, h1, h2, h3, h4]
  · intro i
    rw [hP]
    have hsix : turn (φ i) ^ 6 = -1 := by
      rw [← turn_half]
      fin_cases i
      · exact hpow _ _ 6 0 (by norm_num [φ])
      · exact hpow _ _ 6 2 (by norm_num [φ])
      · exact hpow _ _ 6 3 (by norm_num [φ])
      · exact hpow _ _ 6 5 (by norm_num [φ])
    have htwo : turn (φ i) ^ 2 = turn (1/6) ∨ turn (φ i) ^ 2 = turn (5/6) := by
      fin_cases i
      · left; exact hpow _ _ 2 0 (by norm_num [φ])
      · right; exact hpow _ _ 2 0 (by norm_num [φ])
      · left; exact hpow _ _ 2 1 (by norm_num [φ])
      · right; exact hpow _ _ 2 1 (by norm_num [φ])
    have hne : turn (φ i) ^ 2 + 1 ≠ 0 := by
      intro h
      have he : turn (φ i) ^ 2 = turn (1/2) := (eq_neg_of_add_eq_zero_left h).trans turn_half.symm
      rcases htwo with ht | ht <;> rw [ht] at he
      all_goals have := turn_inj (by norm_num) (by norm_num) he; norm_num at this
    have he : (turn (φ i) ^ 2 + 1) * (turn (φ i) ^ 4 - turn (φ i) ^ 2 + 1) = 0 := by
      linear_combination hsix
    simpa using (mul_eq_zero.mp he).resolve_left hne

end HGM.Lorentzian.Classification
