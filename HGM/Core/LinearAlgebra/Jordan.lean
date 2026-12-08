import HGM.Core.Lattices.Arithmetic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Isotropy from a nonsemisimple isometry

The rational Jordan-decomposition argument in manuscript Proposition `prop:index`(b)
can be replaced by an invariant-complement argument. An isometry of an anisotropic
symmetric form is semisimple: every invariant subspace has an invariant orthogonal
complement. The contrapositive supplies the rational isotropic vector directly.

This avoids any assumption on the eigenvalues, and does not require the
construction or uniqueness of multiplicative Jordan decomposition.
-/

namespace HGM.Core.Jordan

open LinearMap (BilinForm)

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- The orthogonal complement of an invariant subspace is invariant under an
isometry. Finite dimension is used to show that the isometry maps the invariant
subspace onto itself. -/
theorem orthogonal_mem_invtSubmodule (Q : BilinForm K V)
    (g : V ≃ₗ[K] V) (hg : ∀ x y, Q (g x) (g y) = Q x y)
    (W : Submodule K V) (hW : W ∈ Module.End.invtSubmodule g.toLinearMap) :
    Q.orthogonal W ∈ Module.End.invtSubmodule g.toLinearMap := by
  have hsurj : Function.Surjective (g.toLinearMap.restrict hW) :=
    LinearMap.surjective_of_injective (by
      intro x y hxy
      apply Subtype.ext
      exact g.injective (congrArg Subtype.val hxy))
  intro x hx y hy
  obtain ⟨z, hz⟩ := hsurj ⟨y, hy⟩
  have he : g z = y := congrArg Subtype.val hz
  change Q y (g x) = 0
  rw [← he, hg]
  exact hx z z.property

/-- Every isometry of an anisotropic symmetric bilinear form is semisimple.
The hypothesis uses the diagonal of the bilinear form directly, so callers do
not need to convert between bilinear and quadratic forms. -/
theorem isSemisimple_of_anisotropic (Q : BilinForm K V) (hQ : Q.IsSymm)
    (haniso : ∀ x : V, Q x x = 0 → x = 0)
    (g : V ≃ₗ[K] V) (hg : ∀ x y, Q (g x) (g y) = Q x y) :
    Module.End.IsSemisimple g.toLinearMap := by
  rw [Module.End.isSemisimple_iff]
  intro W hW
  refine ⟨Q.orthogonal W, orthogonal_mem_invtSubmodule Q g hg W hW, ?_⟩
  apply (Q.isCompl_orthogonal_iff_disjoint hQ.isRefl).mpr
  rw [disjoint_iff]
  apply le_antisymm
  · intro x hx
    have hzero : x = 0 := haniso x (hx.2 x hx.1)
    simpa only [Submodule.mem_bot] using hzero
  · exact bot_le

/-- A nonsemisimple isometry of a symmetric form over a field forces a nonzero
isotropic vector. In particular this is a rational isotropy theorem when
`K = ℚ`, with no restrictions on the spectrum of the isometry. -/
theorem nonsemisimple_isometry_isotropic (Q : BilinForm K V) (hQ : Q.IsSymm)
    (g : V ≃ₗ[K] V) (hg : ∀ x y, Q (g x) (g y) = Q x y)
    (hns : ¬ Module.End.IsSemisimple g.toLinearMap) :
    ∃ u : V, u ≠ 0 ∧ Q u u = 0 := by
  by_contra! h
  apply hns
  apply isSemisimple_of_anisotropic Q hQ _ g hg
  intro x hx
  by_contra hx0
  exact h x hx0 hx

/-- A repeated factor in the minimal polynomial is another exact certificate
for the nonsemisimplicity needed by the isotropy argument. -/
theorem not_squarefree_minpoly_isometry_isotropic (Q : BilinForm K V) (hQ : Q.IsSymm)
    (g : V ≃ₗ[K] V) (hg : ∀ x y, Q (g x) (g y) = Q x y)
    (hmin : ¬ Squarefree (minpoly K g.toLinearMap)) :
    ∃ u : V, u ≠ 0 ∧ Q u u = 0 := by
  exact nonsemisimple_isometry_isotropic Q hQ g hg fun hs ↦ hmin hs.minpoly_squarefree

end Field

section ScalarExtension

variable {K V : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Semisimplicity survives extension of a perfect base field. The proof maps
the separable minimal polynomial, rather than assuming a Jordan normal form. -/
theorem isSemisimple_baseChange (L : Type*) [Field L] [Algebra K L]
    (f : Module.End K V) (hf : f.IsSemisimple) :
    Module.End.IsSemisimple (f.baseChange L) := by
  have hp : ((minpoly K f).map (algebraMap K L)).Separable :=
    (PerfectField.separable_iff_squarefree.mpr hf.minpoly_squarefree).map
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  rw [Polynomial.aeval_map_algebraMap]
  change Polynomial.aeval ((Module.End.baseChangeHom K L V) f) (minpoly K f) = 0
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

/-- A nonsemisimple scalar extension of an isometry forces isotropy over the
original perfect field. In particular `K = ℚ`, `L = ℂ` gives a rational vector
from a complex nonsemisimplicity hypothesis. -/
theorem nonsemisimple_baseChange_isometry_isotropic
    (L : Type*) [Field L] [Algebra K L] (Q : BilinForm K V) (hQ : Q.IsSymm)
    (g : V ≃ₗ[K] V) (hg : ∀ x y, Q (g x) (g y) = Q x y)
    (hns : ¬ Module.End.IsSemisimple (g.toLinearMap.baseChange L)) :
    ∃ u : V, u ≠ 0 ∧ Q u u = 0 := by
  apply nonsemisimple_isometry_isotropic Q hQ g hg
  exact fun hs ↦ hns (isSemisimple_baseChange L g.toLinearMap hs)

end ScalarExtension

section Arithmetic

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- The full arithmetic obstruction needed for manuscript `prop:index`(b),
using an arbitrary nonsemisimple rational isometry. The dimension bound four
is the precise bound of the existing isotropic orthogonal obstruction; the
manuscript applies it in odd dimension at least five. -/
theorem orthogonal_index_eq_zero_of_nonsemisimple (Q : BilinForm ℚ V)
    (hQ : Q.IsSymm) (hnd : Q.Nondegenerate)
    (hdim : 4 ≤ Module.finrank ℚ V) (Λ : Submodule ℤ V) (hfg : Λ.FG)
    (hspan : Submodule.span ℚ (Λ : Set V) = ⊤)
    (g : V ≃ₗ[ℚ] V) (hg : ∀ x y, Q (g x) (g y) = Q x y)
    (hns : ¬ Module.End.IsSemisimple g.toLinearMap)
    (H : Subgroup (HGM.integralFormGroup Q Λ))
    (hH : ∀ f : Multiplicative (ℤ × ℤ) →* H, ¬ Function.Injective f) :
    H.index = 0 := by
  obtain ⟨u, hu, hiso⟩ := nonsemisimple_isometry_isotropic Q hQ g hg hns
  by_contra hi
  obtain ⟨f, hf⟩ := HGM.orthogonal_finiteIndex_contains_zTwo
    Q hQ hnd hdim Λ hfg hspan u hu hiso H hi
  exact hH f hf

end Arithmetic

end HGM.Core.Jordan
