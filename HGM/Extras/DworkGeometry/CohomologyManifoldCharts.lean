import HGM.Extras.DworkGeometry.CohomologyManifoldChartData
import HGM.Extras.DworkGeometry.CohomologyCompact
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Affine projective charts in the actual quotient topology

The topology used here is the existing quotient topology from nonzero vectors.
Each normalized coordinate chart is an open partial homeomorphism onto `ℂⁿ`.
-/

noncomputable section
open Topology Set
open scoped LinearAlgebra.Projectivization

namespace HGM.Extras.DworkGeometry

variable {n : ℕ}

theorem affineSource_isOpen (i : Fin (n + 1)) : IsOpen (affineSource i) := by
  have hq : IsQuotientMap (Projectivization.mk' ℂ :
      {x : Fin (n + 1) → ℂ // x ≠ 0} → ℙ ℂ (Fin (n + 1) → ℂ)) :=
    isQuotientMap_quotient_mk'
  apply hq.isOpen_preimage.mp
  have he : (Projectivization.mk' ℂ :
      {x : Fin (n + 1) → ℂ // x ≠ 0} → ℙ ℂ (Fin (n + 1) → ℂ)) ⁻¹'
        affineSource i = {x | x.val i ≠ 0} := by
    ext x
    exact mk_mem_affineSource_iff i x.val x.property
  rw [he]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

theorem continuous_affineInsert (i : Fin (n + 1)) : Continuous (affineInsert i) :=
  continuous_const.finInsertNth i continuous_id

theorem continuous_affineInverse (i : Fin (n + 1)) : Continuous (affineInverse i) := by
  exact (continuous_projective_mk (n + 1)).comp
    ((continuous_affineInsert i).subtype_mk (affineInsert_ne_zero i))

theorem continuousOn_affineCoordinates (i : Fin (n + 1)) :
    ContinuousOn (affineCoordinates i) (affineSource i) := by
  have hq : IsQuotientMap (Projectivization.mk' ℂ :
      {x : Fin (n + 1) → ℂ // x ≠ 0} → ℙ ℂ (Fin (n + 1) → ℂ)) :=
    isQuotientMap_quotient_mk'
  apply (hq.continuousOn_isOpen_iff (affineSource_isOpen i)).mpr
  change ContinuousOn
    (fun x : {x : Fin (n + 1) → ℂ // x ≠ 0} =>
      fun j => x.val (i.succAbove j) / x.val i) _
  apply continuousOn_pi.mpr
  intro j
  exact ((continuous_apply (i.succAbove j)).comp continuous_subtype_val).continuousOn.div
    ((continuous_apply i).comp continuous_subtype_val).continuousOn
    (fun x hx => (mk_mem_affineSource_iff i x.val x.property).mp hx)

/-- The actual affine coordinate homeomorphism of projective space. -/
def projectiveAffineChart (i : Fin (n + 1)) :
    OpenPartialHomeomorph (ℙ ℂ (Fin (n + 1) → ℂ)) (Fin n → ℂ) where
  toFun := affineCoordinates i
  invFun := affineInverse i
  source := affineSource i
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun z _ => affineInverse_mem_source i z
  left_inv' := fun p hp => affineInverse_coordinates i p hp
  right_inv' := fun z _ => affineCoordinates_inverse i z
  open_source := affineSource_isOpen i
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_affineCoordinates i
  continuousOn_invFun := (continuous_affineInverse i).continuousOn

@[simp] theorem projectiveAffineChart_source (i : Fin (n + 1)) :
    (projectiveAffineChart i).source = affineSource i := rfl

@[simp] theorem projectiveAffineChart_target (i : Fin (n + 1)) :
    (projectiveAffineChart i).target = univ := rfl

@[simp] theorem projectiveAffineChart_apply (i : Fin (n + 1))
    (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    projectiveAffineChart i p = affineCoordinates i p := rfl

@[simp] theorem projectiveAffineChart_symm_apply (i : Fin (n + 1)) (z : Fin n → ℂ) :
    (projectiveAffineChart i).symm z = affineInverse i z := rfl

theorem projectiveAffineChart_change_source (i j : Fin (n + 1)) :
    ((projectiveAffineChart i).symm.trans (projectiveAffineChart j)).source =
      {z | affineInsert i z j ≠ 0} := by
  ext z
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    projectiveAffineChart_target, projectiveAffineChart_source, mem_inter_iff,
    mem_univ, true_and, mem_preimage, projectiveAffineChart_symm_apply]
  exact mk_mem_affineSource_iff j _ _

theorem projectiveAffineChart_change_fun (i j : Fin (n + 1)) :
    ((projectiveAffineChart i).symm.trans (projectiveAffineChart j) :
      (Fin n → ℂ) → (Fin n → ℂ)) = affineTransition i j := by
  funext z
  exact affineCoordinates_inverse_change i j z

/-- Choose a coordinate that is nonzero at the given genuine projective point. -/
def projectiveChartIndex (p : ℙ ℂ (Fin (n + 1) → ℂ)) : Fin (n + 1) :=
  (exists_affineSource p).choose

/-- The affine chart atlas is placed on the existing quotient topology. -/
instance projectiveChartedSpace (n : ℕ) :
    ChartedSpace (Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ)) where
  atlas := range projectiveAffineChart
  chartAt := fun p => projectiveAffineChart (projectiveChartIndex p)
  mem_chart_source := fun p => (exists_affineSource p).choose_spec
  chart_mem_atlas := fun p => ⟨projectiveChartIndex p, rfl⟩

/-- Compactness and the genuine affine atlas give second countability. -/
instance projectiveSecondCountable (n : ℕ) :
    SecondCountableTopology (ℙ ℂ (Fin (n + 1) → ℂ)) :=
  ChartedSpace.secondCountable_of_sigmaCompact (Fin n → ℂ) _

end HGM.Extras.DworkGeometry
