import HGM.Core.Zariski.PlaneClosure
import HGM.Core.Zariski.HyperbolicParameter

/-!
# The consecutive-plane torus from the manuscript's real trace inequality

This statement has exactly the real inequality and the norm-two
reflection hypotheses.  In particular, an infinite-order eigenvalue is
a conclusion, not an additional spectral assumption.
-/

noncomputable section

namespace HGM.Core.ZariskiPlane

open Module HGM.Zariski
open LinearMap (BilinForm)

variable {V n : Type*} [AddCommGroup V] [Module ℂ V]
  [Fintype n] [DecidableEq n]

/-- The entire actual complex split torus of a consecutive indefinite
reflection plane lies in the subgroup's polynomial-vanishing closure. -/
theorem exists_consecutive_plane_torus (b : Basis n ℂ V)
    (Γ : Subgroup (V ≃ₗ[ℂ] V))
    (B : BilinForm ℂ V) (hB : B.IsSymm)
    (u v : V) (hu : B u u = 2) (hv : B v v = 2)
    (δ : ℝ) (hδ : 2 < |δ|) (hpair : B u v = (δ : ℂ))
    (hU : normTwoReflection B u hu ∈ Γ)
    (hV : normTwoReflection B v hv ∈ Γ) :
    ∃ (r : ℂˣ) (huv : B u v = (r : ℂ) + ((r⁻¹ : ℂˣ) : ℂ))
      (hr : (r : ℂ) - ((r⁻¹ : ℂˣ) : ℂ) ≠ 0),
      ¬ IsOfFinOrder (r ^ 2) ∧
      normTwoReflection B u hu * normTwoReflection B v hv =
        (reflectionPlane B hB u v hu hv r huv hr).scale (r ^ 2) ∧
      ∀ t : ℂˣ, (reflectionPlane B hB u v hu hv r huv hr).scale t ∈
        linearClosure b Γ := by
  obtain ⟨r, hsum, hgap, hinfinite⟩ := exists_complex_parameter δ hδ
  have huv : B u v = (r : ℂ) + ((r⁻¹ : ℂˣ) : ℂ) := hpair.trans hsum.symm
  refine ⟨r, huv, hgap, hinfinite, reflection_pair_eq_scale B hB u v hu hv r huv hgap, ?_⟩
  intro t
  exact reflectionPlane_scale_mem_linearClosure b Γ B hB u v hu hv r huv hinfinite hU hV t

end HGM.Core.ZariskiPlane
