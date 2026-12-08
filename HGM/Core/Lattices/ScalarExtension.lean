import HGM.Core.Lattices.Commensurable
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Basis.Submodule

/-! # Scalar extension of every rational automorphism of a full lattice span -/

noncomputable section
namespace HGM.Core.Lattices

section Extension

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]
local instance : Module ℚ V := rationalModule V
variable {U : Submodule ℚ V}

def rationalExtensionMap (br : Module.Basis ι ℝ V) (bq : Module.Basis ι ℚ U)
    (f : U →ₗ[ℚ] U) : V →ₗ[ℝ] V := br.constr ℝ (fun i => (f (bq i) : V))

theorem rationalExtensionMap_apply (br : Module.Basis ι ℝ V) (bq : Module.Basis ι ℚ U)
    (hb : ∀ i, (bq i : V) = br i) (f : U →ₗ[ℚ] U) (x : U) :
    rationalExtensionMap br bq f x = (f x : V) := by
  have h : ((rationalExtensionMap br bq f).restrictScalars ℚ).comp U.subtype =
      U.subtype.comp f := by
    apply bq.ext
    intro i
    change rationalExtensionMap br bq f (bq i : V) = (f (bq i) : V)
    rw [hb i, rationalExtensionMap, Module.Basis.constr_basis]
  exact LinearMap.congr_fun h x

theorem rationalExtensionMap_comp_symm (br : Module.Basis ι ℝ V)
    (bq : Module.Basis ι ℚ U) (hb : ∀ i, (bq i : V) = br i) (f : U ≃ₗ[ℚ] U) :
    (rationalExtensionMap br bq f.toLinearMap).comp
      (rationalExtensionMap br bq f.symm.toLinearMap) = LinearMap.id := by
  apply br.ext
  intro i
  change rationalExtensionMap br bq f.toLinearMap
    (rationalExtensionMap br bq f.symm.toLinearMap (br i)) = br i
  rw [← hb i, rationalExtensionMap_apply br bq hb,
    rationalExtensionMap_apply br bq hb]
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hb i]

def extendRationalAut (br : Module.Basis ι ℝ V) (bq : Module.Basis ι ℚ U)
    (hb : ∀ i, (bq i : V) = br i) (f : U ≃ₗ[ℚ] U) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofLinear (rationalExtensionMap br bq f.toLinearMap)
    (rationalExtensionMap br bq f.symm.toLinearMap)
    (rationalExtensionMap_comp_symm br bq hb f)
    (by simpa using rationalExtensionMap_comp_symm br bq hb f.symm)

@[simp] theorem extendRationalAut_apply (br : Module.Basis ι ℝ V)
    (bq : Module.Basis ι ℚ U) (hb : ∀ i, (bq i : V) = br i)
    (f : U ≃ₗ[ℚ] U) (x : U) : extendRationalAut br bq hb f x = (f x : V) :=
  rationalExtensionMap_apply br bq hb f.toLinearMap x

end Extension

variable {V n : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype n] [DecidableEq n]
local instance : Module ℚ V := rationalModule V

variable (M : Submodule ℤ V) [DiscreteTopology M] [IsZLattice ℝ M]

abbrev LatticeBasisIndex := Module.Free.ChooseBasisIndex ℤ M

def fullRealBasis : Module.Basis (LatticeBasisIndex M) ℝ V :=
  Module.Basis.ofZLatticeBasis (K := ℝ) (L := M) (b := Module.Free.chooseBasis ℤ M)

theorem fullRealBasis_integerSpan : Submodule.span ℤ (Set.range (fullRealBasis M)) = M :=
  Module.Basis.ofZLatticeBasis_span (K := ℝ) (L := M) (b := Module.Free.chooseBasis ℤ M)

theorem fullRealBasis_rationalSpan :
    Submodule.span ℚ (Set.range (fullRealBasis M)) = rationalSpan M := by
  unfold rationalSpan
  conv_rhs => rw [← fullRealBasis_integerSpan M]
  rw [Submodule.span_span_of_tower]

def fullRationalBasis : Module.Basis (LatticeBasisIndex M) ℚ (rationalSpan M) :=
  ((fullRealBasis M).restrictScalars ℚ).map
    (LinearEquiv.ofEq _ _ (fullRealBasis_rationalSpan M))

@[simp] theorem fullRationalBasis_apply (i : LatticeBasisIndex M) :
    (fullRationalBasis M i : V) = fullRealBasis M i := by
  change ((fullRealBasis M).restrictScalars ℚ i : V) = fullRealBasis M i
  exact Module.Basis.restrictScalars_apply _ _ _

/-- Actual real scalar extension of an arbitrary rational automorphism of
the rational span of a full lattice. -/
def rationalAutExtension (f : rationalSpan M ≃ₗ[ℚ] rationalSpan M) : V ≃ₗ[ℝ] V :=
  extendRationalAut (fullRealBasis M) (fullRationalBasis M) (fullRationalBasis_apply M) f

@[simp] theorem rationalAutExtension_apply
    (f : rationalSpan M ≃ₗ[ℚ] rationalSpan M) (x : rationalSpan M) :
    rationalAutExtension M f x = (f x : V) :=
  extendRationalAut_apply _ _ _ f x

end HGM.Core.Lattices
