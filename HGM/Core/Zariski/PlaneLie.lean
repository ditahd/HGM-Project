import HGM.Core.Zariski.ReflectionPlane
import HGM.Core.Zariski.ModelDensity

/-!
# The Lie generator of the actual consecutive-plane torus

These identities connect the explicit split-plane torus with the wedge
endomorphisms in the manuscript's infinitesimal generation calculation.
-/

namespace HGM.Core.ZariskiPlane

open LinearMap (BilinForm)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A null-pair torus generator is the normalized wedge of its two null
directions, as an actual endomorphism of the entire ambient space. -/
theorem nullPlane_generator_eq_wedge (B : BilinForm K V) (a b : V)
    (haa : B a a = 0) (hbb : B b b = 0)
    (hab : B a b ≠ 0) (hba : B b a = B a b) :
    (nullPlane B a b haa hbb hab hba).generator =
      (B a b)⁻¹ • HGM.Density.wedge B a b := by
  ext x
  simp only [SplitPlane.generator_apply, nullPlane, HGM.Density.wedge_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_sub, smul_smul]

/-- The wedge of the two explicit null eigenvectors is a nonzero scalar
multiple of the original consecutive-vector wedge. -/
theorem null_wedge_eq (B : BilinForm K V) (u v : V) (r : Kˣ) :
    HGM.Density.wedge B (leftNull u v r) (rightNull u v r) =
      (-((r : K) - ((r⁻¹ : Kˣ) : K))) • HGM.Density.wedge B u v := by
  ext x
  simp only [HGM.Density.wedge_apply, leftNull, rightNull, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  module

/-- Normalizing the null eigenvectors yields exactly the consecutive wedge
divided by the difference of the two reciprocal eigenparameters. -/
theorem reflectionPlane_generator_eq_wedge (B : BilinForm K V) (hB : B.IsSymm)
    (u v : V) (hu : B u u = 2) (hv : B v v = 2) (r : Kˣ)
    (huv : B u v = (r : K) + ((r⁻¹ : Kˣ) : K))
    (hr : (r : K) - ((r⁻¹ : Kˣ) : K) ≠ 0) :
    (reflectionPlane B hB u v hu hv r huv hr).generator =
      ((r : K) - ((r⁻¹ : Kˣ) : K))⁻¹ • HGM.Density.wedge B u v := by
  rw [reflectionPlane, nullPlane_generator_eq_wedge,
    null_pairing B hB u v hu hv r huv, null_wedge_eq, smul_smul]
  congr 1
  field_simp

/-- Every submodule containing the actual torus generator contains the
consecutive wedge required by `Density.orthogonal_generation`. -/
theorem wedge_mem_of_reflectionPlane_generator (B : BilinForm K V) (hB : B.IsSymm)
    (u v : V) (hu : B u u = 2) (hv : B v v = 2) (r : Kˣ)
    (huv : B u v = (r : K) + ((r⁻¹ : Kˣ) : K))
    (hr : (r : K) - ((r⁻¹ : Kˣ) : K) ≠ 0)
    (L : Submodule K (Module.End K V))
    (hL : (reflectionPlane B hB u v hu hv r huv hr).generator ∈ L) :
    HGM.Density.wedge B u v ∈ L := by
  rw [reflectionPlane_generator_eq_wedge B hB u v hu hv r huv hr] at hL
  have h := L.smul_mem ((r : K) - ((r⁻¹ : Kˣ) : K)) hL
  simpa only [smul_smul, mul_inv_cancel₀ hr, one_smul] using h

end HGM.Core.ZariskiPlane
