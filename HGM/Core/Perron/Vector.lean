import HGM.Core.Perron.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Passing a nonnegative invariant observation back to the primal cone

Finite-dimensional algebraic reflexivity represents a continuous bidual
observation by evaluation at a vector. Separation then places the vector in
the original closed cone.
-/

noncomputable section

namespace HGM.Perron

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- In finite dimensions, every continuous bidual observation is evaluation
at a vector in the original space. -/
theorem exists_bidual_representation (L : StrongDual ℝ (StrongDual ℝ E)) :
    ∃ v : E, ∀ l : StrongDual ℝ E, L l = l v := by
  let e : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap
  let F : Module.Dual ℝ (Module.Dual ℝ E) := L.toLinearMap.comp e.toLinearMap
  let v := (Module.evalEquiv ℝ E).symm F
  refine ⟨v, ?_⟩
  intro l
  have hv : (Module.evalEquiv ℝ E) v = F := (Module.evalEquiv ℝ E).apply_symm_apply F
  have h := congrArg (fun Φ : Module.Dual ℝ (Module.Dual ℝ E) => Φ l.toLinearMap) hv
  change l v = L (e l.toLinearMap) at h
  have he : e l.toLinearMap = l := by ext x; rfl
  rw [he] at h
  exact h.symm

/-- A nonzero nonnegative invariant observation on the dual cone is a
nonzero fixed vector in the original closed cone. -/
theorem exists_fixed_vector_of_bidually_invariant (K : ProperCone ℝ E)
    (T : E →L[ℝ] E) (L : StrongDual ℝ (StrongDual ℝ E))
    (hL0 : L ≠ 0)
    (hLpos : ∀ l ∈ nonnegativeDual (K : Set E), 0 ≤ L l)
    (hLT : L.comp (pullback T) = L) :
    ∃ v : E, v ∈ K ∧ v ≠ 0 ∧ T v = v := by
  obtain ⟨v, hv⟩ := exists_bidual_representation L
  have hvK : v ∈ K := by
    by_contra hvK
    obtain ⟨l, hl, hlv⟩ := K.hyperplane_separation_point hvK
    have hnonneg := hLpos l hl
    rw [hv] at hnonneg
    exact (not_lt_of_ge hnonneg) hlv
  have hv0 : v ≠ 0 := by
    intro hv0
    apply hL0
    ext l
    simp only [hv, hv0, map_zero, ContinuousLinearMap.zero_apply]
  refine ⟨v, hvK, hv0, ?_⟩
  apply (Module.evalEquiv ℝ E).injective
  ext f
  let l : StrongDual ℝ E := LinearMap.toContinuousLinearMap f
  have h := congrArg (fun F : StrongDual ℝ E →L[ℝ] ℝ => F l) hLT
  change L (l.comp T) = L l at h
  rw [hv, hv] at h
  exact h

end HGM.Perron
