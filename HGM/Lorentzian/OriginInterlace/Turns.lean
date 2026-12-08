import HGM.Lorentzian.Classification.Basic

/-! Normalized angles for interlacing pairs. One full turn has length one. -/

noncomputable section

open Polynomial HGM.Blocks

namespace HGM.Lorentzian.Classification

/-- The unit complex number at angle `2π x`. -/
def turn (x : ℝ) : ℂ := circleRoot (2 * Real.pi * x)

theorem turn_pow (x : ℝ) (n : ℕ) : turn x ^ n = turn (x * n) := by
  simp only [turn, circleRoot, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem turn_add (x y : ℝ) : turn (x + y) = turn x * turn y := by
  simp only [turn, circleRoot, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem turn_nat (n : ℕ) : turn n = 1 := by
  have h : turn 1 = 1 := by
    simp only [turn, mul_one, circleRoot, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact Complex.exp_two_pi_mul_I
  simpa only [one_mul, h, one_pow] using (turn_pow 1 n).symm

theorem turn_half : turn (1 / 2) = -1 := by
  rw [turn, show 2 * Real.pi * (1 / 2) = Real.pi by ring, circleRoot_pi]

theorem turn_inj : Set.InjOn turn (Set.Ico 0 1) := by
  intro x hx y hy he
  have hc : 0 < 2 * Real.pi := by positivity
  have hm (t : ℝ) (ht : t ∈ Set.Ico 0 1) : 2 * Real.pi * t ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg hc.le ht.1, by simpa using mul_lt_mul_of_pos_left ht.2 hc⟩
  exact mul_left_cancel₀ hc.ne' (circleRoot_injective_on (hm x hx) (hm y hy) he)

/-- Ordered, alternating roots normalized to the interval of one turn. -/
def Turns (P Q : ℤ[X]) (m : ℕ) : Prop :=
  ∃ (θ φ : Fin m → ℝ), (∀ i, i.val = 0 → θ i = 0) ∧
    (∀ i, θ i < φ i) ∧ (∀ i, φ i < 1) ∧ (∀ i j, i < j → φ i < θ j) ∧
    (∀ i, (Q.map (Int.castRingHom ℂ)).eval (turn (θ i)) = 0) ∧
    (∀ i, (P.map (Int.castRingHom ℂ)).eval (turn (φ i)) = 0)

theorem turn_factor {P : ℤ[X]} {m : ℕ} (hp : P.Monic) (hdp : P.natDegree = m)
    (θ : Fin m → ℝ) (hi : StrictMono θ) (hr : ∀ i, θ i ∈ Set.Ico 0 1)
    (he : ∀ i, (P.map (Int.castRingHom ℂ)).eval (turn (θ i)) = 0) :
    P.map (Int.castRingHom ℂ) = ∏ i : Fin m, (X - C (turn (θ i))) := by
  have hdvd : (∏ i : Fin m, (X - C (turn (θ i)))) ∣ P.map (Int.castRingHom ℂ) := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
        fun h => hij (hi.injective (turn_inj (hr i) (hr j) h))))
    · exact fun i _ => dvd_iff_isRoot.mpr (he i)
  apply eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _) (hp.map _) hdvd
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _,
    natDegree_map_eq_of_injective Int.cast_injective, hdp]
  simp

end HGM.Lorentzian.Classification
