import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic
import HGM.Core.Meyer.OddSymbolScale

/-!
# Signed squarefree representatives of rational square classes

Every nonzero integer is a signed squarefree integer times a nonzero
integer square. For a nonzero rational `q`, apply this to `q.num*q.den`;
division by the square of the denominator then gives a signed squarefree
integer representative of its rational square class.

These are explicit algebraic normalization statements, independent of any
local-to-global or Hilbert-product assertion.
-/

namespace HGM.Core.MeyerHilbert

/-- A nonzero integer is a signed squarefree integer times a nonzero
integer square. The sign is carried entirely by the squarefree factor. -/
theorem integer_squarefree_mul_square (m : ℤ) (hm : m ≠ 0) :
    ∃ a b : ℤ, Squarefree a ∧ a ≠ 0 ∧ b ≠ 0 ∧ m = a * b ^ 2 := by
  obtain ⟨a, b, ha, hb, hab, hsf⟩ :=
    Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr hm)
  have hab' : (b : ℤ) ^ 2 * (a : ℤ) = (m.natAbs : ℤ) := by
    exact_mod_cast hab
  have hsign : m.sign.natAbs = 1 := Int.natAbs_sign_of_ne_zero hm
  have hsf' : Squarefree (m.sign * (a : ℤ)) := by
    rw [← Int.squarefree_natAbs, Int.natAbs_mul, hsign, Int.natAbs_natCast, one_mul]
    exact hsf
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  have heq : m = (m.sign * (a : ℤ)) * (b : ℤ) ^ 2 := by
    calc
      m = m.sign * (m.natAbs : ℤ) := (Int.sign_mul_natAbs m).symm
      _ = (m.sign * (a : ℤ)) * (b : ℤ) ^ 2 := by
        rw [← hab']
        ring
  refine ⟨m.sign * (a : ℤ), (b : ℤ), hsf', ?_, hb', heq⟩
  intro hz
  apply hm
  rw [heq, hz, zero_mul]

/-- Every nonzero rational has a nonzero signed squarefree integer
representative modulo multiplication by nonzero rational squares. -/
theorem rational_squarefree_mul_square (q : ℚ) (hq : q ≠ 0) :
    ∃ (a : ℤ) (c : ℚ), Squarefree a ∧ a ≠ 0 ∧ c ≠ 0 ∧
      q = (a : ℚ) * c ^ 2 := by
  have hn : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hdZ : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hdQ : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  obtain ⟨a, b, hsf, ha, hb, hab⟩ := integer_squarefree_mul_square
    (q.num * (q.den : ℤ)) (mul_ne_zero hn hdZ)
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  refine ⟨a, (b : ℚ) / (q.den : ℚ), hsf, ha, div_ne_zero hbQ hdQ, ?_⟩
  have habQ : (q.num : ℚ) * (q.den : ℚ) = (a : ℚ) * (b : ℚ) ^ 2 := by
    exact_mod_cast hab
  calc
    q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
    _ = (a : ℚ) * ((b : ℚ) / (q.den : ℚ)) ^ 2 := by
      field_simp [hdQ]
      nlinarith [habQ]

/-- Normalization by a nonzero square retains each coefficient's sign. -/
theorem square_class_sign {q a c : ℚ} (hc : c ≠ 0) (h : q = a * c ^ 2) :
    (0 < a ↔ 0 < q) ∧ (a < 0 ↔ q < 0) := by
  rw [h]
  have hsq : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  refine ⟨(mul_pos_iff_of_pos_right hsq).symm, ?_⟩
  simpa only [zero_mul] using
    (mul_lt_mul_iff_of_pos_right hsq : a * c ^ 2 < 0 * c ^ 2 ↔ a < 0).symm

/-- The same rational square-class normalization preserves ternary
isotropy over every characteristic-zero field, including all completions
of the rationals. This reuses the explicit coordinate-rescaling theorem. -/
theorem ternary_rational_square_classes_iff {K : Type*} [Field K] [CharZero K]
    (a b c : ℤ) (u v w : ℚ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    HGM.Core.MeyerDescent.TernaryIsotropic
        ((((a : ℚ) * u ^ 2) : ℚ) : K)
        ((((b : ℚ) * v ^ 2) : ℚ) : K)
        ((((c : ℚ) * w ^ 2) : ℚ) : K) ↔
      HGM.Core.MeyerDescent.TernaryIsotropic (a : K) (b : K) (c : K) := by
  have huK : (u : K) ≠ 0 := by exact_mod_cast hu
  have hvK : (v : K) ≠ 0 := by exact_mod_cast hv
  have hwK : (w : K) ≠ 0 := by exact_mod_cast hw
  simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast] using
    HGM.Core.MeyerOddSymbol.ternary_square_scale_iff
      (a : K) (b : K) (c : K) (u : K) (v : K) (w : K) huK hvK hwK

/-- Three arbitrary nonzero rational coefficients can be replaced by
signed squarefree integers without changing their ternary isotropy over
any chosen characteristic-zero field. -/
theorem rational_ternary_squarefree {K : Type*} [Field K] [CharZero K]
    (A B C : ℚ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    ∃ a b c : ℤ, Squarefree a ∧ a ≠ 0 ∧ Squarefree b ∧ b ≠ 0 ∧
      Squarefree c ∧ c ≠ 0 ∧
      (HGM.Core.MeyerDescent.TernaryIsotropic (A : K) (B : K) (C : K) ↔
        HGM.Core.MeyerDescent.TernaryIsotropic (a : K) (b : K) (c : K)) := by
  obtain ⟨a, u, ha, ha0, hu, hAu⟩ := rational_squarefree_mul_square A hA
  obtain ⟨b, v, hb, hb0, hv, hBv⟩ := rational_squarefree_mul_square B hB
  obtain ⟨c, w, hc, hc0, hw, hCw⟩ := rational_squarefree_mul_square C hC
  refine ⟨a, b, c, ha, ha0, hb, hb0, hc, hc0, ?_⟩
  rw [hAu, hBv, hCw]
  exact ternary_rational_square_classes_iff a b c u v w hu hv hw

end HGM.Core.MeyerHilbert
