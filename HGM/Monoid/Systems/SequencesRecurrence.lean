import HGM.Monoid.Systems.SequencesBasic
import HGM.Core.Reversible.Sequence

/-! The usual finite dimensional recurrence spaces supply reversible recurrence sequences. -/

noncomputable section

namespace HGM.Reversible

theorem shiftSpan_le_recurrence {d : ℕ} {Δ : ℕ → ℝ}
    (a : HGM.Sequence.space d Δ) :
    shiftSpan (a : ℤ → ℝ) ≤ HGM.Sequence.space d Δ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact (HGM.Sequence.translate d Δ k a).property

/-- A normalized reciprocal solution of any finite dimensional bilateral
recurrence is a reversible recurrence sequence in the intrinsic shift-span definition. -/
def Sequence.of_recurrence {ν : ℝ} {d : ℕ} {Δ : ℕ → ℝ}
    [FiniteDimensional ℝ (HGM.Sequence.space d Δ)]
    (a : HGM.Sequence.space d Δ) (hν : ν * ν = 1) (h0 : a 0 = 1)
    (hr : ∀ n : ℤ, a (-1 - n) = -ν * a n) : Sequence ν where
  coeff := a
  type_sq := hν
  normalized := h0
  reciprocal := hr
  finite := Submodule.finiteDimensional_of_le (shiftSpan_le_recurrence a)

@[simp] theorem Sequence.of_recurrence_coeff {ν : ℝ} {d : ℕ} {Δ : ℕ → ℝ}
    [FiniteDimensional ℝ (HGM.Sequence.space d Δ)]
    (a : HGM.Sequence.space d Δ) (hν : ν * ν = 1) (h0 : a 0 = 1)
    (hr : ∀ n : ℤ, a (-1 - n) = -ν * a n) :
    (Sequence.of_recurrence a hν h0 hr).coeff = (a : ℤ → ℝ) := rfl

end HGM.Reversible
