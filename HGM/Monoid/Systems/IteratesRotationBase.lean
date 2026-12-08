import HGM.Monoid.Systems.IteratesRotation
import HGM.Monoid.Systems.IteratesOrbit
import HGM.Monoid.Triples.ProductExamples

/-! # Identification of the rotation example with its stated base

The coordinate map is the actual initial-value map of the canonical
recurrence system of `(1, Φ₄, 2)` and transports the displayed cone exactly.
-/

noncomputable section

namespace HGM.Reversible.FiniteOrderRotation

open HGM.ProductExamples Polynomial

theorem base_data : base4.p.poly = 1 ∧
    base4.q.poly = (Polynomial.X ^ 2 + 1 : ℝ[X]) ∧ base4.d = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- Initial observations in the canonical recurrence model of the stated base. -/
def baseCoordinates : base4.ModelSpace ≃ₗ[ℝ] (ℝ × ℝ) :=
  base4.modelInitialEquiv.trans (LinearEquiv.finTwoArrow ℝ ℝ)

@[simp] theorem baseCoordinates_apply (a : base4.ModelSpace) :
    baseCoordinates a = (a 0, a 1) := rfl

private theorem base_antiperiod (a : base4.ModelSpace) (j : ℤ) :
    a (j + 2) = -a j := by
  have hh := congrArg (fun f : Module.End ℝ base4.ModelSpace => (f a) j)
    base4System.antiperiod
  simpa [pow_succ, Module.End.mul_apply, Triple.modelX_apply, add_assoc] using hh

private theorem base_seed_one : base4.e 1 = 1 := by
  have hh := base4.model_c_X_e
  change base4.e 1 = base4.traceDifference - 1 at hh
  rw [hh]
  rw [Triple.traceDifference, base4_g, base4_f]
  change phi4.coeff 1 - ((Polynomial.X - 1) ^ 2 : ℝ[X]).coeff 1 - 1 = 1
  norm_num [phi4, sub_sq, Polynomial.coeff_mul]

/-- The explicit coordinate realization is isomorphic to the reversible linear system
of the base specified in the example. -/
def baseIso : Iso base4.system system where
  toLinearEquiv := baseCoordinates
  map_X := by
    intro a
    change (a (0 + 1), a (1 + 1)) = (a 1, -a 0)
    exact Prod.ext rfl (by simpa using base_antiperiod a 0)
  map_E := by
    intro a
    change (-a (-1), -a (-2)) = (a 1, a 0)
    have h1 : a 1 = -a (-1) := by simpa using base_antiperiod a (-1)
    have h0 : a 0 = -a (-2) := by simpa using base_antiperiod a (-2)
    exact Prod.ext h1.symm h0.symm
  map_e := by
    change (base4.e 0, base4.e 1) = (1, 1)
    exact Prod.ext base4.model_c_e base_seed_one
  map_c := fun _ => rfl

/-- The canonical certificate and the displayed quadrant wedge have exactly
the same coordinate image, not merely some abstract cone isomorphism. -/
theorem base_cone_iff (a : base4.ModelSpace) :
    a ∈ base4System.C ↔ baseCoordinates a ∈ cone := by
  exact base4System_cone_iff a

theorem base_cone_image : baseCoordinates '' (base4System.C : Set base4.ModelSpace) = cone := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (base_cone_iff b).mp hb
  · intro ha
    obtain ⟨b, rfl⟩ := baseCoordinates.surjective a
    exact ⟨b, (base_cone_iff b).mpr ha, rfl⟩

theorem not_pathPositive : ¬ PathPositive system := phasedPositive.not_pathPositive

end HGM.Reversible.FiniteOrderRotation
