import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! # Generic trigonometric solutions of the quadratic recurrence

These are the dimension-two recurrence assertions in the examples subsection
of `01b-background.tex`, including the sign used by the canonical model.
-/

noncomputable section

namespace HGM.Extras.Examples

def trigSequence (θ α β : ℝ) (n : ℕ) : ℝ :=
  α * Real.cos ((n : ℝ) * θ) + β * Real.sin ((n : ℝ) * θ)

theorem cos_quadratic_step (θ x : ℝ) :
    Real.cos (x + 2 * θ) =
      2 * Real.cos θ * Real.cos (x + θ) - Real.cos x := by
  rw [show x + 2 * θ = (x + θ) + θ by ring]
  simp only [Real.cos_add, Real.sin_add]
  linear_combination -Real.cos x * (Real.sin_sq_add_cos_sq θ)

theorem sin_quadratic_step (θ x : ℝ) :
    Real.sin (x + 2 * θ) =
      2 * Real.cos θ * Real.sin (x + θ) - Real.sin x := by
  rw [show x + 2 * θ = (x + θ) + θ by ring]
  simp only [Real.cos_add, Real.sin_add]
  linear_combination -Real.sin x * (Real.sin_sq_add_cos_sq θ)

theorem trigSequence_recurrence (θ α β : ℝ) (n : ℕ) :
    trigSequence θ α β (n + 2) =
      2 * Real.cos θ * trigSequence θ α β (n + 1) - trigSequence θ α β n := by
  unfold trigSequence
  rw [show ((n + 2 : ℕ) : ℝ) * θ = (n : ℝ) * θ + 2 * θ by push_cast; ring,
    show ((n + 1 : ℕ) : ℝ) * θ = (n : ℝ) * θ + θ by push_cast; ring,
    cos_quadratic_step, sin_quadratic_step]
  ring

/-- A second-order recurrence is determined by its first two terms. -/
theorem quadratic_recurrence_ext {c : ℝ} {a b : ℕ → ℝ}
    (ha : ∀ n, a (n + 2) = c * a (n + 1) - a n)
    (hb : ∀ n, b (n + 2) = c * b (n + 1) - b n)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  funext n
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n hn hn1 => rw [ha, hb, hn, hn1]

/-- The explicit trigonometric solution has the prescribed initial values. -/
theorem quadratic_recurrence_solution {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    {a : ℕ → ℝ}
    (ha : ∀ n, a (n + 2) = 2 * Real.cos θ * a (n + 1) - a n) :
    a = trigSequence θ (a 0) ((a 1 - a 0 * Real.cos θ) / Real.sin θ) := by
  have hs : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  apply quadratic_recurrence_ext ha (trigSequence_recurrence _ _ _)
  · simp [trigSequence]
  · simp only [trigSequence, Nat.cast_one, one_mul]
    rw [div_mul_cancel₀ _ hs]
    ring

/-- Every solution, and only a solution, is a linear combination of cosine
and sine at the same arbitrary angle. -/
theorem quadratic_recurrence_iff_trigonometric {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (a : ℕ → ℝ) :
    (∀ n, a (n + 2) = 2 * Real.cos θ * a (n + 1) - a n) ↔
      ∃ α β : ℝ, a = trigSequence θ α β := by
  constructor
  · intro ha
    exact ⟨a 0, (a 1 - a 0 * Real.cos θ) / Real.sin θ,
      quadratic_recurrence_solution hθ0 hθπ ha⟩
  · rintro ⟨α, β, rfl⟩
    exact trigSequence_recurrence θ α β

def signedTrigSequence (θ α β : ℝ) (n : ℕ) : ℝ :=
  (-1) ^ n * trigSequence θ α β n

theorem signedTrigSequence_recurrence (θ α β : ℝ) (n : ℕ) :
    signedTrigSequence θ α β (n + 2) =
      -(2 * Real.cos θ) * signedTrigSequence θ α β (n + 1) -
        signedTrigSequence θ α β n := by
  simp only [signedTrigSequence, pow_add, pow_one, neg_one_sq,
    trigSequence_recurrence]
  ring

/-- Changing the sign of every other term is exactly the change from `g(x)`
to `g(-x)` in dimension two. -/
theorem signed_quadratic_recurrence_iff_trigonometric {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (a : ℕ → ℝ) :
    (∀ n, a (n + 2) = -(2 * Real.cos θ) * a (n + 1) - a n) ↔
      ∃ α β : ℝ, a = signedTrigSequence θ α β := by
  constructor
  · intro ha
    let b : ℕ → ℝ := fun n => (-1) ^ n * a n
    have hb : ∀ n, b (n + 2) = 2 * Real.cos θ * b (n + 1) - b n := by
      intro n
      simp only [b, pow_add, pow_one, neg_one_sq, ha]
      ring
    obtain ⟨α, β, h⟩ := (quadratic_recurrence_iff_trigonometric hθ0 hθπ b).mp hb
    refine ⟨α, β, ?_⟩
    funext n
    have hn := congrFun h n
    change (-1 : ℝ) ^ n * a n = trigSequence θ α β n at hn
    rw [signedTrigSequence, ← hn]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · rintro ⟨α, β, rfl⟩
    exact signedTrigSequence_recurrence θ α β

def trigSequenceInt (θ α β : ℝ) (n : ℤ) : ℝ :=
  α * Real.cos ((n : ℝ) * θ) + β * Real.sin ((n : ℝ) * θ)

theorem trigSequenceInt_recurrence (θ α β : ℝ) (n : ℤ) :
    trigSequenceInt θ α β (n + 2) =
      2 * Real.cos θ * trigSequenceInt θ α β (n + 1) - trigSequenceInt θ α β n := by
  unfold trigSequenceInt
  rw [show ((n + 2 : ℤ) : ℝ) * θ = (n : ℝ) * θ + 2 * θ by push_cast; ring,
    show ((n + 1 : ℤ) : ℝ) * θ = (n : ℝ) * θ + θ by push_cast; ring,
    cos_quadratic_step, sin_quadratic_step]
  ring

/-- Uniqueness holds on the full bilateral sequence space. -/
theorem quadratic_recurrence_int_ext {c : ℝ} {a b : ℤ → ℝ}
    (ha : ∀ n, a (n + 2) = c * a (n + 1) - a n)
    (hb : ∀ n, b (n + 2) = c * b (n + 1) - b n)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  have hp (n : ℤ) : a n = b n ∧ a (n + 1) = b (n + 1) := by
    induction n using Int.induction_on with
    | zero => simpa using And.intro h0 h1
    | succ n ih =>
      constructor
      · exact ih.2
      · rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by omega, ha, hb, ih.1, ih.2]
    | pred n ih =>
      constructor
      · have hA := ha (-(n : ℤ) - 1)
        have hB := hb (-(n : ℤ) - 1)
        rw [show -(n : ℤ) - 1 + 2 = -(n : ℤ) + 1 by omega,
          show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at hA hB
        rw [ih.1, ih.2] at hA
        linarith
      · simpa only [sub_add_cancel] using ih.1
  funext n
  exact (hp n).1

theorem quadratic_recurrence_int_solution {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) {a : ℤ → ℝ}
    (ha : ∀ n, a (n + 2) = 2 * Real.cos θ * a (n + 1) - a n) :
    a = trigSequenceInt θ (a 0) ((a 1 - a 0 * Real.cos θ) / Real.sin θ) := by
  have hs : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  apply quadratic_recurrence_int_ext ha (trigSequenceInt_recurrence _ _ _)
  · simp [trigSequenceInt]
  · simp only [trigSequenceInt, Int.cast_one, one_mul]
    rw [div_mul_cancel₀ _ hs]
    ring

theorem quadratic_recurrence_int_iff_trigonometric {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (a : ℤ → ℝ) :
    (∀ n, a (n + 2) = 2 * Real.cos θ * a (n + 1) - a n) ↔
      ∃ α β : ℝ, a = trigSequenceInt θ α β := by
  constructor
  · intro ha
    exact ⟨a 0, (a 1 - a 0 * Real.cos θ) / Real.sin θ,
      quadratic_recurrence_int_solution hθ0 hθπ ha⟩
  · rintro ⟨α, β, rfl⟩
    exact trigSequenceInt_recurrence θ α β

def signedTrigSequenceInt (θ α β : ℝ) (n : ℤ) : ℝ :=
  (-1) ^ n * trigSequenceInt θ α β n

theorem signedTrigSequenceInt_recurrence (θ α β : ℝ) (n : ℤ) :
    signedTrigSequenceInt θ α β (n + 2) =
      -(2 * Real.cos θ) * signedTrigSequenceInt θ α β (n + 1) -
        signedTrigSequenceInt θ α β n := by
  simp only [signedTrigSequenceInt, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
    zpow_ofNat, neg_one_sq, trigSequenceInt_recurrence]
  ring

theorem signed_quadratic_recurrence_int_iff_trigonometric {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (a : ℤ → ℝ) :
    (∀ n, a (n + 2) = -(2 * Real.cos θ) * a (n + 1) - a n) ↔
      ∃ α β : ℝ, a = signedTrigSequenceInt θ α β := by
  constructor
  · intro ha
    let b : ℤ → ℝ := fun n => (-1) ^ n * a n
    have hb : ∀ n, b (n + 2) = 2 * Real.cos θ * b (n + 1) - b n := by
      intro n
      simp only [b, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
        zpow_ofNat, neg_one_sq, ha]
      ring
    obtain ⟨α, β, h⟩ := (quadratic_recurrence_int_iff_trigonometric hθ0 hθπ b).mp hb
    refine ⟨α, β, ?_⟩
    funext n
    have hn := congrFun h n
    change (-1 : ℝ) ^ n * a n = trigSequenceInt θ α β n at hn
    rw [signedTrigSequenceInt, ← hn]
    have hs : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by
      rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]
    rw [← mul_assoc, hs, one_mul]
  · rintro ⟨α, β, rfl⟩
    exact signedTrigSequenceInt_recurrence θ α β

end HGM.Extras.Examples
