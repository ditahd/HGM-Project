import HGM.Extras.DworkGeometry.Examples
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! Identification of the literal quintic denominator with `Phi5`. -/

noncomputable section
namespace HGM.Extras.Examples

open Polynomial HGM.ProductExamples HGM.PositiveBaseFamilies

theorem quintic_denominator_cyclotomic : base5.g = cyclotomic 5 ℝ := by
  rw [base5_g, ← quintic_geometric_polynomial]
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [cyclotomic_prime]
  rfl

end HGM.Extras.Examples
