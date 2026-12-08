import HGM.Extras.PuncturedSphere.Projective
import HGM.Extras.PuncturedSphere.GenerationOrbifoldModel

/-! # The actual quadratic cone chart in the native projective line -/

noncomputable section

namespace HGM.Extras.PuncturedSphere.Projective.ConeModel

/-- The native projective sphere with only zero and infinity deleted. -/
abbrev Surface := {p : Line // p ≠ zero ∧ p ≠ infinity}

def fromAffine (z : Generation.OrbifoldModel.Underlying) : Surface :=
  ⟨point z.1, (fun h => z.2 (point_injective h)), point_ne_infinity z.1⟩

def toAffine (p : Surface) : Generation.OrbifoldModel.Underlying :=
  ⟨coordinate p.1, by
    intro h
    apply p.2.1
    calc
      p.1 = point (coordinate p.1) := (point_coordinate p.1 p.2.2).symm
      _ = zero := congrArg point h⟩

def affineHomeomorph : Generation.OrbifoldModel.Underlying ≃ₜ Surface where
  toFun := fromAffine
  invFun := toAffine
  left_inv z := by apply Subtype.ext; exact coordinate_point z.1
  right_inv p := by apply Subtype.ext; exact point_coordinate p.1 p.2.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_point.comp continuous_subtype_val
  continuous_invFun := by
    have hc : Continuous (fun p : Surface =>
        HGM.Extras.DworkGeometry.affineCoordinates (1 : Fin 2) p.1) :=
      (HGM.Extras.DworkGeometry.continuousOn_affineCoordinates _).comp_continuous
        continuous_subtype_val (fun p => (mem_chart_iff p.1).mpr p.2.2)
    apply Continuous.subtype_mk
    exact (continuous_apply (0 : Fin 1)).comp hc

def conePoint : Surface := affineHomeomorph Generation.OrbifoldModel.conePoint

@[simp] theorem conePoint_homogeneous : (conePoint : Line) = one := rfl

def regularSet : Set Surface := {p | (p : Line) ≠ one}

/-- The actual regular locus of this native marked surface is the same
literal three-punctured projective subset used for its fundamental group. -/
def regularHomeomorph : regularSet ≃ₜ Projective.Space where
  toFun p := ⟨p.1.1, p.1.2.1, p.2, p.1.2.2⟩
  invFun p := ⟨⟨p.1, p.2.1, p.2.2.2⟩, p.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop

def targetDisc : Set Surface := affineHomeomorph '' Generation.OrbifoldModel.targetDisc

theorem targetDisc_isOpen : IsOpen targetDisc :=
  affineHomeomorph.isOpenMap _ Generation.OrbifoldModel.targetDisc_isOpen

theorem conePoint_mem : conePoint ∈ targetDisc :=
  ⟨Generation.OrbifoldModel.conePoint, Generation.OrbifoldModel.conePoint_mem, rfl⟩

def targetHomeomorph : Generation.OrbifoldModel.targetDisc ≃ₜ targetDisc :=
  affineHomeomorph.subtype (fun p => by
    constructor
    · intro hp
      exact ⟨p, hp, rfl⟩
    · rintro ⟨q, hq, he⟩
      have hqp : q = p := affineHomeomorph.injective he
      simpa only [hqp] using hq)

def uniformizer (w : Generation.OrbifoldModel.Disc) : Surface :=
  affineHomeomorph (Generation.OrbifoldModel.uniformizer w)

theorem uniformizer_continuous : Continuous uniformizer :=
  affineHomeomorph.continuous.comp Generation.OrbifoldModel.uniformizer_continuous

@[simp] theorem uniformizer_homogeneous (w : Generation.OrbifoldModel.Disc) :
    (uniformizer w : Line) = point (1 + w.1 ^ 2) := rfl

theorem uniformizer_zero : uniformizer ⟨0, by norm_num⟩ = conePoint :=
  congrArg affineHomeomorph Generation.OrbifoldModel.uniformizer_zero

/-- The quotient by the actual faithful continuous negation action is
homeomorphic to an actual open neighborhood of the native point `[1:1]`. -/
def discQuotient : Quotient (Setoid.ker Generation.OrbifoldModel.toTargetDisc) ≃ₜ targetDisc :=
  Generation.OrbifoldModel.discQuotient.trans targetHomeomorph

@[simp] theorem discQuotient_mk (w : Generation.OrbifoldModel.Disc) :
    (discQuotient (Quotient.mk _ w) : Surface) = uniformizer w := rfl

theorem uniformizer_C2orbits (u v : Generation.OrbifoldModel.Disc) :
    uniformizer u = uniformizer v ↔ ∃ g, Generation.OrbifoldModel.inertiaHom g v = u := by
  have he : Generation.OrbifoldModel.uniformizer u = Generation.OrbifoldModel.uniformizer v ↔
      Generation.OrbifoldModel.toTargetDisc u = Generation.OrbifoldModel.toTargetDisc v :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  change affineHomeomorph (Generation.OrbifoldModel.uniformizer u) =
    affineHomeomorph (Generation.OrbifoldModel.uniformizer v) ↔ _
  rw [affineHomeomorph.injective.eq_iff]
  exact he.trans (Generation.OrbifoldModel.discQuotient_C2orbits u v)

theorem regular_uniformizer (w : Generation.OrbifoldChart.SourceDisc) :
    uniformizer ⟨w.1, w.2.1⟩ ∈ regularSet := by
  intro h
  apply Generation.OrbifoldModel.regular_uniformizer w
  exact point_injective h

theorem regular_uniformizer_eq (w : Generation.OrbifoldChart.SourceDisc) :
    regularHomeomorph ⟨uniformizer ⟨w.1, w.2.1⟩, regular_uniformizer w⟩ =
      Projective.affineHomeomorph (Generation.OrbifoldChart.sourceChart w) := rfl

end HGM.Extras.PuncturedSphere.Projective.ConeModel
