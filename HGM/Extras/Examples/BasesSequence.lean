import HGM.Extras.Examples.Bases
import HGM.Extras.Examples.RotationSequence

/-! The signed trigonometric formula on the actual canonical rotation base. -/

noncomputable section
namespace HGM.Extras.Examples

theorem rotationBase_delta (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (rotationBase θ hθ0 hθπ).delta = signedRotationPolynomial θ := by
  rw [HGM.Triple.delta, rotationBase_g]
  rfl

/-- The canonical sequence space of each actual dimension-two base consists
exactly of the signed trigonometric sequences, on every integer index. -/
theorem rotationBase_sequence_iff (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (a : ℤ → ℝ) :
    a ∈ (rotationBase θ hθ0 hθπ).ModelSpace ↔
      ∃ α β : ℝ, a = signedTrigSequenceInt θ α β := by
  change a ∈ HGM.Sequence.space 2 (rotationBase θ hθ0 hθπ).delta.coeff ↔ _
  rw [rotationBase_delta]
  exact mem_signed_rotation_space_iff_trigonometric hθ0 hθπ a

end HGM.Extras.Examples
