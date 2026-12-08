import HGM.Extras.PuncturedSphere.GenerationRepresentation
import HGM.Extras.PuncturedSphere.GenerationOrbifold

/-! # The marked orbifold representation attached to a reflection pair -/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Generation

variable {G : Type*} [Group G]

/-- When the marked local-one monodromy is a reflection, the actual
three-point representation descends to the marked cone-point group. -/
def representationFromAB_cone (A B : G) (h : (A * B⁻¹) ^ 2 = 1) :
    MarkedConeOrbifoldFundamentalGroup →* G :=
  coneFactor (representationFromAB A B) (by simpa only [representationFromAB_one] using h)

@[simp] theorem representationFromAB_cone_meridian (A B : G) (h : (A * B⁻¹) ^ 2 = 1) :
    representationFromAB_cone A B h coneMeridian = A * B⁻¹ := by
  simp [representationFromAB_cone]

@[simp] theorem representationFromAB_cone_infinity (A B : G) (h : (A * B⁻¹) ^ 2 = 1) :
    representationFromAB_cone A B h coneInfinity = B := by
  simp [representationFromAB_cone]

end HGM.Extras.PuncturedSphere.Generation
