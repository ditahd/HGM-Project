import HGM.Lorentzian.OriginInterlace.Turns

/-! Substitution by a power repeats the alternating pattern on each of the
equal arcs of the unit circle. -/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.Classification

private theorem first_nonneg {m : ℕ} {θ φ : Fin m → ℝ}
    (h0 : ∀ i, i.val = 0 → θ i = 0)
    (hlt : ∀ i, θ i < φ i) (hsep : ∀ i j, i < j → φ i < θ j) (i : Fin m) :
    0 ≤ θ i := by
  by_cases h : i.val = 0
  · exact (h0 i h).ge
  let z : Fin m := ⟨0, by omega⟩
  rw [← h0 z rfl]
  exact ((hlt z).trans (hsep z i (by change 0 < i.val; omega))).le

theorem Turns.interlacingPair {P Q : ℤ[X]} {m : ℕ} (h : Turns P Q m) (hm : 0 < m)
    (hp : P.Monic) (hq : Q.Monic) (hdp : P.natDegree = m) (hdq : Q.natDegree = m) :
    InterlacingPair P Q := by
  obtain ⟨θ, φ, h0, hlt, h1, hsep, heq, hep⟩ := h
  have hc : 0 < 2 * Real.pi := by positivity
  have hn := first_nonneg h0 hlt hsep
  refine ⟨m, hm, hp, hq, hdp, hdq, fun i => 2 * Real.pi * θ i,
    fun i => 2 * Real.pi * φ i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [h0 ⟨0, hm⟩ rfl, mul_zero]
  · exact fun i => mul_lt_mul_of_pos_left (hlt i) hc
  · intro i
    simpa only [mul_one] using mul_lt_mul_of_pos_left (h1 i) hc
  · exact fun i j hij => mul_lt_mul_of_pos_left (hsep i j hij) hc
  · exact turn_factor hq hdq θ (fun i j hij => (hlt i).trans (hsep i j hij))
      (fun i => ⟨hn i, (hlt i).trans (h1 i)⟩) heq
  · exact turn_factor hp hdp φ (fun i j hij => (hsep i j hij).trans (hlt j))
      (fun i => ⟨(hn i).trans (hlt i).le, h1 i⟩) hep

/-- On arc `a`, the root originally at turn `x` appears at turn `(a + x) / ℓ`. -/
theorem Turns.dilate {P Q : ℤ[X]} {m ℓ : ℕ} (h : Turns P Q m) (hm : 0 < m)
    (hℓ : 0 < ℓ) : Turns (P.comp (X ^ ℓ)) (Q.comp (X ^ ℓ)) (m * ℓ) := by
  obtain ⟨θ, φ, h0, hlt, h1, hsep, heq, hep⟩ := h
  have hl : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  let a (i : Fin (m * ℓ)) := i.val / m
  let b (i : Fin (m * ℓ)) : Fin m := ⟨i.val % m, Nat.mod_lt _ hm⟩
  let lift (t : Fin m → ℝ) (i : Fin (m * ℓ)) := (a i + t (b i)) / (ℓ : ℝ)
  have heval (R : ℤ[X]) (t : Fin m → ℝ)
      (he : ∀ i, (R.map (Int.castRingHom ℂ)).eval (turn (t i)) = 0) (i : Fin (m * ℓ)) :
      ((R.comp (X ^ ℓ)).map (Int.castRingHom ℂ)).eval (turn (lift t i)) = 0 := by
    simp only [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
      eval_comp, eval_pow, eval_X, turn_pow, lift, div_mul_cancel₀ _ hl.ne',
      turn_add, turn_nat, one_mul, he]
  refine ⟨lift θ, lift φ, ?_, ?_, ?_, ?_, heval Q θ heq, heval P φ hep⟩
  · intro i hi
    have ha : a i = 0 := by simp [a, hi]
    have hb : (b i).val = 0 := by simp [b, hi]
    simp [lift, ha, h0 (b i) hb]
  · exact fun i => div_lt_div_of_pos_right (add_lt_add_right (hlt (b i)) _) hl
  · intro i
    have ha : a i < ℓ := (Nat.div_lt_iff_lt_mul hm).2 (i.isLt.trans_eq (Nat.mul_comm m ℓ))
    have ha' : (a i : ℝ) + 1 ≤ ℓ := by exact_mod_cast Nat.succ_le_of_lt ha
    exact (div_lt_one hl).2 ((add_lt_add_right (h1 (b i)) _).trans_le ha')
  · intro i j hij
    have ha : a i ≤ a j := Nat.div_le_div_right hij.le
    apply div_lt_div_of_pos_right _ hl
    rcases ha.lt_or_eq with ha | ha
    · have ha' : (a i : ℝ) + 1 ≤ a j := by exact_mod_cast Nat.succ_le_of_lt ha
      linarith only [ha', h1 (b i), first_nonneg h0 hlt hsep (b j)]
    · have hb : b i < b j := by
        have hi := Nat.mod_add_div i.val m
        have hj := Nat.mod_add_div j.val m
        change i.val / m = j.val / m at ha
        change i.val % m < j.val % m
        rw [ha] at hi
        omega
      rw [ha]
      exact add_lt_add_right (hsep _ _ hb) _

end HGM.Lorentzian.Classification
