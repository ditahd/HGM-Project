import HGM.Monoid.Triples.Examples
import HGM.Core.Model.Topology
import HGM.Core.Reversible.OddOrbitCone
import HGM.Monoid.Products.Composition
import HGM.Monoid.Products.FirstLift

/-! # The actual first-lift cone formula

The invariant orbit cone of the elementary lifting factor is precisely
the nonnegative constant sequences.  Substituting that genuine cone in
the odd--even product construction gives the cone in `cor:lifts` (b).
-/

noncomputable section

namespace HGM.LiftCone

/-- Positivity of the actual elementary system, on its full signed group. -/
theorem elementary_positive : Triple.elementary.system.PositiveOdd :=
  fun g hg => Examples.lifting_positive g hg

/-- The actual orbit cone used for the elementary first factor. -/
def elementaryOrbitCone : PointedCone ℝ Triple.elementary.ModelSpace :=
  Triple.elementary.system.oddOrbitCone

/-- Every elementary state is the corresponding multiple of the seed. -/
theorem elementary_eq_smul_seed (z : Triple.elementary.ModelSpace) :
    z = z 0 • Triple.elementary.system.e := by
  calc
    z = Examples.constant (z 0) := Examples.lifting_eq_constant z
    _ = z 0 • Examples.constant 1 := by
      apply Subtype.ext
      funext n
      change z 0 = z 0 * (1 : ℝ)
      rw [mul_one]
    _ = z 0 • Triple.elementary.system.e := by rw [Examples.lifting_e]

/-- The elementary orbit cone is exactly the nonnegative constant ray. -/
theorem mem_elementaryOrbitCone_iff (z : Triple.elementary.ModelSpace) :
    z ∈ elementaryOrbitCone ↔ 0 ≤ z 0 := by
  constructor
  · intro hz
    exact Triple.elementary.system.c_nonneg_oddOrbitCone elementary_positive z hz
  · intro hz
    rw [elementary_eq_smul_seed z]
    exact elementaryOrbitCone.smul_mem hz Triple.elementary.system.e_mem_oddOrbitCone

@[simp] theorem elementary_c_constant (z : ℝ) :
    Triple.elementary.system.c (Examples.constant z) = z := rfl

@[simp] theorem elementary_h_constant (z : ℝ) :
    Triple.elementary.system.h (Examples.constant z) = z := by
  change Examples.liftingSystem.h (Examples.constant z) = z
  rw [← Examples.lifting_c_eq_h]
  rfl

/-- The cone in `cor:lifts` (b), obtained from the actual elementary
orbit cone rather than an assumed scalar-factor cone. -/
theorem mem_firstLiftCone_iff (T : Triple) (C : PointedCone ℝ T.ModelSpace)
    (z : ℝ) (w : T.ModelSpace) :
    (Examples.constant z, w) ∈
      Composition.oddEvenC Triple.elementary.system T.system elementaryOrbitCone C ↔
        0 ≤ z ∧ w + z • T.e ∈ C ∧ -T.system.E w + z • T.e ∈ C := by
  simp only [Composition.mem_oddEvenC, mem_elementaryOrbitCone_iff,
    Examples.constant_apply, elementary_c_constant, elementary_h_constant,
    Triple.system_e]

/-- The constructed first-lift cone in the canonical lifted sequence
space, using the actual first-lift coordinate equivalence. -/
def constructedLiftCone (T : Triple) (C : PointedCone ℝ T.ModelSpace) :
    PointedCone ℝ T.lift.ModelSpace :=
  (Composition.oddEvenC Coupled.constantFactor T.system
    Composition.constantInvariant.Z C).map T.firstLiftEquiv.toLinearMap

/-- The exact formula of `cor:lifts` (b) in the actual canonical
first-lift coordinates.  Membership in the genuine image cone is
equivalent to the three conditions in the manuscript. -/
theorem mem_constructedLiftCone_iff (T : Triple) (C : PointedCone ℝ T.ModelSpace)
    (z : ℝ) (w : T.ModelSpace) :
    T.firstLiftEquiv (z, w) ∈ constructedLiftCone T C ↔
      0 ≤ z ∧ w + z • T.e ∈ C ∧ -T.system.E w + z • T.e ∈ C := by
  change T.firstLiftEquiv (z, w) ∈
    (Composition.oddEvenC Coupled.constantFactor T.system
      Composition.constantInvariant.Z C).map T.firstLiftEquiv.toLinearMap ↔ _
  rw [PointedCone.mem_map]
  constructor
  · rintro ⟨v, hv, heq⟩
    have hv_eq : v = (z, w) := T.firstLiftEquiv.injective heq
    subst v
    exact (Composition.firstLift_C T.system C z w).mp hv
  · intro hv
    exact ⟨(z, w), (Composition.firstLift_C T.system C z w).mpr hv, rfl⟩

end HGM.LiftCone
