import HGM.Core.Zariski.ConsecutivePlane
import HGM.Core.Zariski.PlaneEuler
import HGM.Core.Zariski.PlaneLie
import HGM.Core.LinearAlgebra.OrthogonalTori

/-!
# Actual orthogonal Zariski density from consecutive norm-two reflections

The Lie algebra here is the stabilizer of the actual matrix polynomial
vanishing ideal.  Consecutive indefinite planes supply its wedge generators;
the wedge calculation supplies every infinitesimal isometry; algebraic Euler
integration supplies every null-plane torus; reflection generation then
supplies the full orthogonal group.  No connected-component principle is
assumed.
-/

noncomputable section

namespace HGM.Core.ZariskiPlane

open Module HGM.Zariski
open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A consecutive indefinite pair supplies its wedge in the genuine
vanishing-ideal Lie algebra of the matrix group. -/
theorem consecutive_wedge_mem_linearVanishingLie {n : Type*}
    [Fintype n] [DecidableEq n] (b : Basis n ℂ V)
    (Γ : Subgroup (V ≃ₗ[ℂ] V))
    (B : BilinForm ℂ V) (hB : B.IsSymm)
    (u v : V) (hu : B u u = 2) (hv : B v v = 2)
    (δ : ℝ) (hδ : 2 < |δ|) (hpair : B u v = (δ : ℂ))
    (hU : normTwoReflection B u hu ∈ Γ)
    (hV : normTwoReflection B v hv ∈ Γ) :
    HGM.Density.wedge B u v ∈ linearVanishingLie b Γ := by
  obtain ⟨r, huv, hr, _, _, htorus⟩ :=
    exists_consecutive_plane_torus b Γ B hB u v hu hv δ hδ hpair hU hV
  apply wedge_mem_of_reflectionPlane_generator B hB u v hu hv r huv hr
    (linearVanishingLie b Γ).toSubmodule
  exact SplitPlane.generator_mem_linearVanishingLie _ b Γ htorus

/-- The displayed consecutive-vector induction in `prop:density` is
applied to the genuine ideal-preserving Lie algebra. -/
theorem skew_mem_linearVanishingLie_of_connected_basis {d : ℕ}
    (b : Basis (Fin d) ℂ V) (Γ : Subgroup (V ≃ₗ[ℂ] V))
    (B : BilinForm ℂ V) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hnorm : ∀ i, B (b i) (b i) = 2)
    (hgen : ∀ i, normTwoReflection B (b i) (hnorm i) ∈ Γ)
    (δ : ℝ) (hδ : 2 < |δ|)
    (hconsec : ∀ i j : Fin d, i.val + 1 = j.val → B (b i) (b j) = (δ : ℂ))
    (T : Module.End ℂ V) (hT : HGM.Density.Skew B T) :
    T ∈ linearVanishingLie b Γ := by
  apply HGM.Density.orthogonal_generation B hB hnd b (linearVanishingLie b Γ)
    (by norm_num) (fun i => by rw [hnorm i]; norm_num) _ T hT
  intro i j hij
  exact consecutive_wedge_mem_linearVanishingLie b Γ B hB (b i) (b j)
    (hnorm i) (hnorm j) δ hδ (hconsec i j hij) (hgen i) (hgen j)

/-- All actual null-plane tori are obtained from the full skew algebra by
algebraic Euler integration. -/
theorem nullPlane_scale_mem_linearClosure_of_connected_basis {d : ℕ}
    (b : Basis (Fin d) ℂ V) (Γ : Subgroup (V ≃ₗ[ℂ] V))
    (B : BilinForm ℂ V) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hnorm : ∀ i, B (b i) (b i) = 2)
    (hgen : ∀ i, normTwoReflection B (b i) (hnorm i) ∈ Γ)
    (δ : ℝ) (hδ : 2 < |δ|)
    (hconsec : ∀ i j : Fin d, i.val + 1 = j.val → B (b i) (b j) = (δ : ℂ))
    (a c : V) (haa : B a a = 0) (hcc : B c c = 0) (hac : B a c ≠ 0)
    (t : ℂˣ) :
    (nullPlane B a c haa hcc hac (hB.eq c a)).scale t ∈ linearClosure b Γ := by
  apply SplitPlane.scale_mem_linearClosure_of_generator
  rw [nullPlane_generator_eq_wedge]
  apply (linearVanishingLie b Γ).smul_mem
  exact skew_mem_linearVanishingLie_of_connected_basis b Γ B hB hnd hnorm hgen δ hδ hconsec
    (HGM.Density.wedge B a c) (HGM.Density.wedge_skew B hB a c)

/-- Full actual complex orthogonal closure from a norm-two cyclic basis
with an indefinite consecutive plane.  All hypotheses have direct
counterparts in the orthogonal half of `prop:density`. -/
theorem linearClosure_eq_orthogonalGroup_of_connected_basis {d : ℕ}
    (hd : 0 < d) (b : Basis (Fin d) ℂ V) (Γ : Subgroup (V ≃ₗ[ℂ] V))
    (B : BilinForm ℂ V) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hΓ : Γ ≤ HGM.OrthogonalGeneration.orthogonalGroup B)
    (hnorm : ∀ i, B (b i) (b i) = 2)
    (hgen : ∀ i, normTwoReflection B (b i) (hnorm i) ∈ Γ)
    (δ : ℝ) (hδ : 2 < |δ|)
    (hconsec : ∀ i j : Fin d, i.val + 1 = j.val → B (b i) (b j) = (δ : ℂ)) :
    linearClosure b Γ = HGM.OrthogonalGeneration.orthogonalGroup B := by
  letI := b.finiteDimensional_of_finite
  apply le_antisymm
  · intro g hg
    exact linearClosure_preserves_bilinear b Γ B (fun h hh => hΓ hh) hg
  · exact HGM.Core.OrthogonalTori.orthogonalGroup_le_of_nullTori_normTwoReflection
      B hB hnd (linearClosure b Γ)
      (fun a c haa hcc hac t =>
        nullPlane_scale_mem_linearClosure_of_connected_basis b Γ B hB hnd
          hnorm hgen δ hδ hconsec a c haa hcc hac t)
      (b ⟨0, hd⟩) (hnorm ⟨0, hd⟩) (le_linearClosure b Γ (hgen ⟨0, hd⟩))

end HGM.Core.ZariskiPlane
