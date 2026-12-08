import HGM.Extras.DworkGeometry.Geometry
import Mathlib.Topology.Constructions
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Instances.Complex
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Tactic.FunProp

/-!
# The actual complex topology of the Dwork hypersurface

The topology on projectivization is its usual quotient topology from the
nonzero vectors. The Dwork fiber is the actual polynomial zero locus with
the induced topology. In particular, it is not replaced by an abstract
space with prescribed cohomology.
-/

noncomputable section

namespace HGM.Extras.DworkGeometry

open Topology
open scoped LinearAlgebra.Projectivization

/-- The standard quotient topology of complex projective space. -/
instance projectiveTopology (N : ℕ) : TopologicalSpace (ℙ ℂ (Fin N → ℂ)) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid ℂ (Fin N → ℂ))))

theorem continuous_projective_mk (N : ℕ) :
    Continuous (Projectivization.mk' ℂ : {x : Fin N → ℂ // x ≠ 0} →
      ℙ ℂ (Fin N → ℂ)) :=
  continuous_quotient_mk'

theorem projective_mk_mem_fiber_iff (N : ℕ) (ψ : ℂ)
    (x : Fin N → ℂ) (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ projectiveFiber N ψ ↔ dworkForm N ψ x = 0 := by
  constructor
  · rintro ⟨y, hy, hxy, hFy⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ x y hx hy).mp hxy
    change (c : ℂ) • y = x at hc
    rw [← hc, dworkForm_smul, hFy, mul_zero]
  · intro hFx
    exact ⟨x, hx, rfl, hFx⟩

theorem continuous_dworkForm (N : ℕ) (ψ : ℂ) : Continuous (dworkForm N ψ) := by
  unfold dworkForm
  fun_prop

/-- The projective Dwork fiber is closed in the actual complex quotient
topology. -/
theorem projectiveFiber_isClosed (N : ℕ) (ψ : ℂ) : IsClosed (projectiveFiber N ψ) := by
  have hq : IsQuotientMap (Projectivization.mk' ℂ :
      {x : Fin N → ℂ // x ≠ 0} → ℙ ℂ (Fin N → ℂ)) :=
    isQuotientMap_quotient_mk'
  apply hq.isClosed_preimage.mp
  have heq : (Projectivization.mk' ℂ : {x : Fin N → ℂ // x ≠ 0} →
      ℙ ℂ (Fin N → ℂ)) ⁻¹' projectiveFiber N ψ =
      (fun x : {x : Fin N → ℂ // x ≠ 0} => dworkForm N ψ x) ⁻¹' {0} := by
    ext x
    exact projective_mk_mem_fiber_iff N ψ x x.property
  rw [heq]
  exact isClosed_singleton.preimage ((continuous_dworkForm N ψ).comp continuous_subtype_val)

/-- The complex projective Dwork hypersurface as a topological space. -/
def fiberSpace (N : ℕ) (ψ : ℂ) : TopCat.{0} := TopCat.of (projectiveFiber N ψ)

theorem continuous_projective_map {N : ℕ} (e : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (he : Continuous e) : Continuous (Projectivization.map e.toLinearMap e.injective) := by
  unfold Projectivization.map
  apply Continuous.quotient_map'
  exact (he.comp continuous_subtype_val).subtype_mk _

/-- An actual continuous linear automorphism induces an actual homeomorphism
on complex projective space. -/
def projectiveHomeomorph {N : ℕ} (e : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (he : Continuous e) (hei : Continuous e.symm) :
    (ℙ ℂ (Fin N → ℂ)) ≃ₜ (ℙ ℂ (Fin N → ℂ)) where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv := by
    intro p
    induction p using Projectivization.ind with
    | h x hx => simp only [Projectivization.map_mk, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
  right_inv := by
    intro p
    induction p using Projectivization.ind with
    | h x hx => simp only [Projectivization.map_mk, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
  continuous_toFun := continuous_projective_map e he
  continuous_invFun := continuous_projective_map e.symm hei

end HGM.Extras.DworkGeometry
