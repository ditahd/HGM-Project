import HGM.Extras.PuncturedSphere.Basic
import HGM.Extras.DworkGeometry.CohomologyManifoldCharts

/-!
# The native three-punctured complex projective line

The projective line below is the actual `Projectivization` of `ℂ²`, with
its original quotient topology.  The punctures are the literal homogeneous
lines `[0:1]`, `[1:1]`, and `[1:0]`.  Restricting the checked affine ratio
chart gives a pointed homeomorphism from the actual twice-punctured plane.
-/

noncomputable section

open scoped LinearAlgebra.Projectivization

namespace HGM.Extras.PuncturedSphere.Projective

abbrev Line := ℙ ℂ (Fin 2 → ℂ)

theorem finiteVector_ne_zero (z : ℂ) : (![z, 1] : Fin 2 → ℂ) ≠ 0 := by
  intro h
  have h₁ := congrFun h (1 : Fin 2)
  norm_num at h₁

/-- The standard homogeneous affine chart `z ↦ [z:1]`. -/
def point (z : ℂ) : Line :=
  Projectivization.mk ℂ ![z, 1] (finiteVector_ne_zero z)

def zero : Line := point 0
def one : Line := point 1
def infinity : Line := Projectivization.mk ℂ ![1, 0] (by
  intro h
  have h₀ := congrFun h (0 : Fin 2)
  norm_num at h₀)

/-- The actual subset of the native projective line with three lines deleted. -/
abbrev Space := {p : Line // p ≠ zero ∧ p ≠ one ∧ p ≠ infinity}

def coordinate (p : Line) : ℂ := HGM.Extras.DworkGeometry.affineCoordinates (1 : Fin 2) p (0 : Fin 1)
def infinityCoordinate (p : Line) : ℂ :=
  HGM.Extras.DworkGeometry.affineCoordinates (0 : Fin 2) p (0 : Fin 1)

theorem point_eq_affineInverse (z : ℂ) :
    point z = HGM.Extras.DworkGeometry.affineInverse (1 : Fin 2) (fun _ : Fin 1 => z) := by
  have hv : HGM.Extras.DworkGeometry.affineInsert (1 : Fin 2) (fun _ : Fin 1 => z) = ![z, 1] := by
    funext i
    fin_cases i
    · simpa using HGM.Extras.DworkGeometry.affineInsert_succAbove (1 : Fin 2) (fun _ : Fin 1 => z) (0 : Fin 1)
    · simp [HGM.Extras.DworkGeometry.affineInsert_same]
  unfold point HGM.Extras.DworkGeometry.affineInverse
  apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
  exact ⟨1, by simpa only [one_smul] using hv⟩

@[simp] theorem coordinate_point (z : ℂ) : coordinate (point z) = z := by
  rw [point_eq_affineInverse]
  simp [coordinate]

theorem point_injective : Function.Injective point := by
  intro z w h
  simpa only [coordinate_point] using congrArg coordinate h

theorem point_mem_chart (z : ℂ) : point z ∈ HGM.Extras.DworkGeometry.affineSource (1 : Fin 2) := by
  rw [point_eq_affineInverse]
  exact HGM.Extras.DworkGeometry.affineInverse_mem_source _ _

theorem infinity_not_mem_chart : infinity ∉ HGM.Extras.DworkGeometry.affineSource (1 : Fin 2) := by
  unfold infinity
  rw [HGM.Extras.DworkGeometry.mk_mem_affineSource_iff]
  norm_num

theorem point_ne_infinity (z : ℂ) : point z ≠ infinity := by
  intro h
  exact infinity_not_mem_chart (h ▸ point_mem_chart z)

theorem zero_ne_one : zero ≠ one := by
  intro h
  have hc : (0 : ℂ) = 1 := point_injective h
  norm_num at hc
theorem zero_ne_infinity : zero ≠ infinity := point_ne_infinity 0
theorem one_ne_infinity : one ≠ infinity := point_ne_infinity 1

theorem point_mem_infinityChart (z : ℂ) (hz : z ≠ 0) :
    point z ∈ HGM.Extras.DworkGeometry.affineSource (0 : Fin 2) := by
  unfold point
  apply (HGM.Extras.DworkGeometry.mk_mem_affineSource_iff _ _ _).mpr
  exact hz

theorem infinity_mem_infinityChart :
    infinity ∈ HGM.Extras.DworkGeometry.affineSource (0 : Fin 2) := by
  unfold infinity
  apply (HGM.Extras.DworkGeometry.mk_mem_affineSource_iff _ _ _).mpr
  norm_num

@[simp] theorem infinityCoordinate_point (z : ℂ) : infinityCoordinate (point z) = z⁻¹ := by
  simp [infinityCoordinate, point]

@[simp] theorem infinityCoordinate_infinity : infinityCoordinate infinity = 0 := by
  norm_num [infinityCoordinate, infinity]

theorem mem_chart_iff (p : Line) : p ∈ HGM.Extras.DworkGeometry.affineSource (1 : Fin 2) ↔ p ≠ infinity := by
  constructor
  · intro hp h
    exact infinity_not_mem_chart (h ▸ hp)
  · intro hp
    induction p using Projectivization.ind with
    | h x hx =>
      apply (HGM.Extras.DworkGeometry.mk_mem_affineSource_iff (1 : Fin 2) x hx).mpr
      intro hx₁
      have hx₀ : x 0 ≠ 0 := by
        intro hz
        apply hx
        funext i
        fin_cases i
        · exact hz
        · exact hx₁
      apply hp
      unfold infinity
      apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
      refine ⟨Units.mk0 (x 0) hx₀, ?_⟩
      funext i
      fin_cases i
      · simp [Pi.smul_apply, smul_eq_mul]
      · simpa [Pi.smul_apply, smul_eq_mul] using hx₁.symm

theorem point_coordinate (p : Line) (hp : p ≠ infinity) : point (coordinate p) = p := by
  rw [point_eq_affineInverse]
  have hc : (fun _ : Fin 1 => coordinate p) = HGM.Extras.DworkGeometry.affineCoordinates (1 : Fin 2) p := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  rw [hc]
  exact HGM.Extras.DworkGeometry.affineInverse_coordinates _ p ((mem_chart_iff p).mpr hp)

def fromAffine (z : HGM.Extras.PuncturedSphere.Space) : Space :=
  ⟨point z.1,
    (fun h => z.2.1 (point_injective h)),
    (fun h => z.2.2 (point_injective h)),
    point_ne_infinity z.1⟩

def toAffine (p : Space) : HGM.Extras.PuncturedSphere.Space :=
  ⟨coordinate p.1, (by
    intro h
    apply p.2.1
    calc
      p.1 = point (coordinate p.1) := (point_coordinate p.1 p.2.2.2).symm
      _ = zero := congrArg point h), (by
    intro h
    apply p.2.2.1
    calc
      p.1 = point (coordinate p.1) := (point_coordinate p.1 p.2.2.2).symm
      _ = one := congrArg point h)⟩

@[simp] theorem toAffine_fromAffine (z : HGM.Extras.PuncturedSphere.Space) :
    toAffine (fromAffine z) = z := by
  apply Subtype.ext
  exact coordinate_point z.1

@[simp] theorem fromAffine_toAffine (p : Space) : fromAffine (toAffine p) = p := by
  apply Subtype.ext
  exact point_coordinate p.1 p.2.2.2

theorem continuous_point : Continuous point := by
  have he : point = fun z : ℂ => HGM.Extras.DworkGeometry.affineInverse (1 : Fin 2) (fun _ : Fin 1 => z) :=
    funext point_eq_affineInverse
  rw [he]
  exact (HGM.Extras.DworkGeometry.continuous_affineInverse _).comp (continuous_pi fun _ => continuous_id)

theorem continuous_fromAffine : Continuous fromAffine := by
  apply Continuous.subtype_mk
  exact continuous_point.comp continuous_subtype_val

theorem continuous_toAffine : Continuous toAffine := by
  have hc : Continuous (fun p : Space => HGM.Extras.DworkGeometry.affineCoordinates (1 : Fin 2) p.1) :=
    (HGM.Extras.DworkGeometry.continuousOn_affineCoordinates _).comp_continuous continuous_subtype_val
      (fun p => (mem_chart_iff p.1).mpr p.2.2.2)
  apply Continuous.subtype_mk
  exact (continuous_apply (0 : Fin 1)).comp hc

/-- The literal affine-chart homeomorphism to the native projective deletion. -/
def affineHomeomorph : HGM.Extras.PuncturedSphere.Space ≃ₜ Space where
  toFun := fromAffine
  invFun := toAffine
  left_inv := toAffine_fromAffine
  right_inv := fromAffine_toAffine
  continuous_toFun := continuous_fromAffine
  continuous_invFun := continuous_toAffine

def basepoint : Space := affineHomeomorph HGM.Extras.PuncturedSphere.basepoint

@[simp] theorem basepoint_homogeneous :
    (basepoint : Line) = point (1 / 2) := rfl

@[simp] theorem affineHomeomorph_basepoint :
    affineHomeomorph HGM.Extras.PuncturedSphere.basepoint = basepoint := rfl

@[simp] theorem affineHomeomorph_symm_basepoint :
    affineHomeomorph.symm basepoint = HGM.Extras.PuncturedSphere.basepoint :=
  affineHomeomorph.symm_apply_apply _

/-- Actual projective positive meridians obtained through the proved chart. -/
def localZero : Path basepoint basepoint :=
  HGM.Extras.PuncturedSphere.localZero.map affineHomeomorph.continuous
def localOne : Path basepoint basepoint :=
  HGM.Extras.PuncturedSphere.localOne.map affineHomeomorph.continuous
def positiveInfinity : Path basepoint basepoint :=
  HGM.Extras.PuncturedSphere.positiveInfinity.map affineHomeomorph.continuous

def outerWhisker : Path basepoint (affineHomeomorph HGM.Extras.PuncturedSphere.outerBasepoint) :=
  HGM.Extras.PuncturedSphere.outerWhisker.map affineHomeomorph.continuous
def outerCircle : Path (affineHomeomorph HGM.Extras.PuncturedSphere.outerBasepoint)
    (affineHomeomorph HGM.Extras.PuncturedSphere.outerBasepoint) :=
  HGM.Extras.PuncturedSphere.clockwiseOuterCircle.map affineHomeomorph.continuous

theorem positiveInfinity_decomposition :
    positiveInfinity = (outerWhisker.trans outerCircle).trans outerWhisker.symm := by
  simp only [positiveInfinity, outerWhisker, outerCircle,
    HGM.Extras.PuncturedSphere.positiveInfinity, Path.map_trans, Path.map_symm]

@[simp] theorem localZero_homogeneous (t : unitInterval) :
    (localZero t : Line) = point (HGM.Extras.PuncturedSphere.localZero t : ℂ) := rfl
@[simp] theorem localOne_homogeneous (t : unitInterval) :
    (localOne t : Line) = point (HGM.Extras.PuncturedSphere.localOne t : ℂ) := rfl
@[simp] theorem positiveInfinity_homogeneous (t : unitInterval) :
    (positiveInfinity t : Line) = point (HGM.Extras.PuncturedSphere.positiveInfinity t : ℂ) := rfl

theorem localZero_coordinate (t : unitInterval) :
    coordinate (localZero t : Line) = circleMap 0 (1 / 2) (2 * Real.pi * (t : ℝ)) := by
  rw [localZero_homogeneous, coordinate_point]
  exact HGM.Extras.PuncturedSphere.localZero_apply t

theorem localOne_coordinate (t : unitInterval) :
    coordinate (localOne t : Line) =
      circleMap 1 (1 / 2) (Real.pi + 2 * Real.pi * (t : ℝ)) := by
  rw [localOne_homogeneous, coordinate_point]
  exact HGM.Extras.PuncturedSphere.localOne_positive_formula t

theorem outerCircle_mem_infinityChart (t : unitInterval) :
    (outerCircle t : Line) ∈ HGM.Extras.DworkGeometry.affineSource (0 : Fin 2) :=
  point_mem_infinityChart _ (HGM.Extras.PuncturedSphere.clockwiseOuterCircle t).2.1

/-- In the actual second affine projective chart, the chosen infinity
meridian is a positive circle around the distinguished line `[1:0]`. -/
theorem outerCircle_infinityCoordinate (t : unitInterval) :
    infinityCoordinate (outerCircle t : Line) =
      circleMap 0 (1 / 2) (Real.pi / 2 + 2 * Real.pi * (t : ℝ)) := by
  change infinityCoordinate (point (HGM.Extras.PuncturedSphere.clockwiseOuterCircle t : ℂ)) = _
  rw [infinityCoordinate_point]
  exact HGM.Extras.PuncturedSphere.clockwiseOuterCircle_reciprocal t

end HGM.Extras.PuncturedSphere.Projective
