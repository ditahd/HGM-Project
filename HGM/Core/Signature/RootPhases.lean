import HGM.Core.Signature.Signs
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Complex.Trigonometric

/-!
# The common phase in the signature residues

Differences of unit-circle parameters factor into a nonzero phase and a
real sine.  The finite products have a common phase quotient, independent
of the selected first parameter.
-/

noncomputable section

open scoped BigOperators

namespace HGM.SignaturePhases

open Complex Finset

/-- Exponential phase of a real angle in radians. -/
def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

@[simp] theorem phase_ne_zero (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _

theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp [phase, add_mul, Complex.exp_add]

theorem phase_sub (s t : ℝ) : phase (s - t) = phase s / phase t := by
  simp [phase, sub_mul, Complex.exp_sub]

/-- The unit-circle parameter corresponding to an angle in turns. -/
def circleRoot (t : ℝ) : ℂ := phase (2 * Real.pi * t)

@[simp] theorem circleRoot_ne_zero (t : ℝ) : circleRoot t ≠ 0 := phase_ne_zero _

/-- The unit-circle exponential, using the name of the spectral parameters. -/
abbrev rootExp (t : ℝ) : ℂ := circleRoot t

theorem star_phase_mul_self (t : ℝ) : star (phase t) * phase t = 1 := by
  unfold phase
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

theorem star_rootExp_mul_self (t : ℝ) : star (rootExp t) * rootExp t = 1 :=
  star_phase_mul_self _

theorem exp_double_difference (x y : ℂ) :
    Complex.exp (2 * x * Complex.I) - Complex.exp (2 * y * Complex.I) =
      (-2 * Complex.I) * Complex.exp ((x + y) * Complex.I) * Complex.sin (y - x) := by
  calc
    Complex.exp (2 * x * Complex.I) - Complex.exp (2 * y * Complex.I) =
        Complex.exp ((x + y) * Complex.I) *
          (Complex.exp (-(y - x) * Complex.I) - Complex.exp ((y - x) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 1 <;> congr 1 <;> ring
    _ = (-2 * Complex.I) * Complex.exp ((x + y) * Complex.I) *
        Complex.sin (y - x) := by
      rw [Complex.sin]
      ring_nf
      simp [Complex.I_sq, sub_eq_add_neg]

/-- Euler's difference identity in the orientation needed by `sineRatio`. -/
theorem circleRoot_sub (a b : ℝ) :
    circleRoot a - circleRoot b =
      (-2 * Complex.I) * phase (Real.pi * (a + b)) *
        (Real.sin (Real.pi * (b - a)) : ℂ) := by
  have h := exp_double_difference ((Real.pi * a : ℝ) : ℂ) ((Real.pi * b : ℝ) : ℂ)
  simpa only [circleRoot, phase, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_sin, mul_add, mul_sub, mul_assoc] using h

/-- Distinct normalized parameters give distinct complex roots. -/
theorem rootExp_ne_of_ne {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 ≤ b) (hb1 : b < 1) (hne : a ≠ b) : rootExp a ≠ rootExp b := by
  apply sub_ne_zero.mp
  rw [circleRoot_sub]
  apply mul_ne_zero
  · exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (phase_ne_zero _)
  · exact Complex.ofReal_ne_zero.mpr
      (SignatureSigns.sine_difference_ne_zero ha ha1 hb hb1 hne.symm)

theorem rootExp_injOn_Ico : Set.InjOn rootExp (Set.Ico (0 : ℝ) 1) := by
  intro a ha b hb hab
  by_contra hne
  exact rootExp_ne_of_ne ha.1 ha.2 hb.1 hb.2 hne hab

theorem prod_phase {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ k ∈ s, phase (f k)) = phase (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, phase_add, ih]

/-- The full finite-product version of Euler's difference identity. -/
theorem prod_circleRoot_sub {ι : Type*} (s : Finset ι) (a : ℝ) (b : ι → ℝ) :
    (∏ k ∈ s, (circleRoot a - circleRoot (b k))) =
      (-2 * Complex.I) ^ s.card * phase (∑ k ∈ s, Real.pi * (a + b k)) *
        (∏ k ∈ s, Real.sin (Real.pi * (b k - a)) : ℝ) := by
  simp only [circleRoot_sub, Finset.prod_mul_distrib, Finset.prod_const, prod_phase,
    Complex.ofReal_prod, mul_pow]

/-- The phases of the two products differ by a factor independent of `j`. -/
theorem phase_telescope {d : ℕ} (α β : Fin d → ℝ) (j : Fin d) :
    phase (∑ k, Real.pi * (α j + β k)) =
      phase (Real.pi * ((∑ k, β k) - ∑ k, α k)) * circleRoot (α j) *
        phase (∑ k ∈ Finset.univ.erase j, Real.pi * (α j + α k)) := by
  have hsum : (∑ k, Real.pi * (α j + β k)) =
      Real.pi * ((∑ k, β k) - ∑ k, α k) +
        (2 * Real.pi * α j + ∑ k ∈ Finset.univ.erase j, Real.pi * (α j + α k)) := by
    have herase := Finset.add_sum_erase Finset.univ
      (fun k => Real.pi * (α j + α k)) (Finset.mem_univ j)
    have hdiff : (∑ k, Real.pi * (α j + β k)) =
        Real.pi * ((∑ k, β k) - ∑ k, α k) +
          ∑ k, Real.pi * (α j + α k) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hdiff, ← herase]
    ring
  rw [hsum, phase_add, phase_add]
  unfold circleRoot
  ring

/-- The common nonzero complex scalar in the residue formula. -/
def residuePhase {d : ℕ} (α β : Fin d → ℝ) : ℂ :=
  (-2 * Complex.I) * phase (Real.pi * ((∑ k, β k) - ∑ k, α k))

@[simp] theorem residuePhase_ne_zero {d : ℕ} (α β : Fin d → ℝ) :
    residuePhase α β ≠ 0 := by
  unfold residuePhase
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (phase_ne_zero _)

/-- The complex residue quotient is one common phase times the real sine
quotient.  No separation hypotheses are needed for this identity. -/
theorem rootExp_quotient_eq_sineRatio {d : ℕ} (α β : Fin d → ℝ) (j : Fin d) :
    (∏ k, (rootExp (α j) - rootExp (β k))) /
        (rootExp (α j) * ∏ k ∈ Finset.univ.erase j, (rootExp (α j) - rootExp (α k))) =
      residuePhase α β * (SignatureSigns.sineRatio α β j : ℂ) := by
  classical
  let N : ℂ := (∏ k, Real.sin (Real.pi * (β k - α j)) : ℝ)
  let D : ℂ := (∏ k ∈ Finset.univ.erase j, Real.sin (Real.pi * (α k - α j)) : ℝ)
  let C : ℂ := (-2 * Complex.I) ^ (Finset.univ.erase j).card *
    circleRoot (α j) * phase (∑ k ∈ Finset.univ.erase j, Real.pi * (α j + α k))
  have hC : C ≠ 0 := by
    dsimp [C]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) Complex.I_ne_zero))
        (circleRoot_ne_zero _)) (phase_ne_zero _)
  have hcard : (Finset.univ : Finset (Fin d)).card = (Finset.univ.erase j).card + 1 :=
    (Finset.card_erase_add_one (Finset.mem_univ j)).symm
  have hnum : (∏ k, (circleRoot (α j) - circleRoot (β k))) =
      C * (residuePhase α β * N) := by
    rw [prod_circleRoot_sub, phase_telescope α β j, hcard, pow_succ]
    dsimp [C, residuePhase, N]
    ring
  have hden : circleRoot (α j) *
      (∏ k ∈ Finset.univ.erase j, (circleRoot (α j) - circleRoot (α k))) = C * D := by
    rw [prod_circleRoot_sub]
    dsimp [C, D]
    ring
  change (∏ k, (circleRoot (α j) - circleRoot (β k))) /
    (circleRoot (α j) * ∏ k ∈ Finset.univ.erase j,
      (circleRoot (α j) - circleRoot (α k))) = _
  rw [hnum, hden, mul_div_mul_left _ _ hC, mul_div_assoc]
  congr 1
  simp only [N, D, SignatureSigns.sineRatio, Complex.ofReal_div, Complex.ofReal_prod]

end HGM.SignaturePhases
