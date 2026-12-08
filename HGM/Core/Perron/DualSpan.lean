import HGM.Core.Perron.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! # The dual of a salient cone spans

This finite-dimensional separation argument supplies the spanning condition
needed to select a nondecaying nonnegative observation in the Perron argument.
-/

namespace HGM.Perron

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonnegative observations on a closed salient cone separate every nonzero
vector from zero. -/
theorem eq_zero_of_nonnegative_dual_vanishes (K : ProperCone ℝ E)
    (hK : ∀ x : E, x ∈ K → -x ∈ K → x = 0)
    (x : E) (hx : ∀ l ∈ nonnegativeDual (K : Set E), l x = 0) : x = 0 := by
  apply hK x
  · by_contra hxK
    obtain ⟨l, hl, hlx⟩ := K.hyperplane_separation_point hxK
    rw [hx l hl] at hlx
    exact (lt_self_iff_false 0).mp hlx
  · by_contra hxK
    obtain ⟨l, hl, hlx⟩ := K.hyperplane_separation_point hxK
    rw [map_neg, hx l hl, neg_zero] at hlx
    exact (lt_self_iff_false 0).mp hlx

/-- The continuous observations nonnegative on a closed salient cone span
the continuous dual space. No interior assumption is necessary here. -/
theorem nonnegativeDual_span_eq_top [FiniteDimensional ℝ E]
    (K : ProperCone ℝ E)
    (hK : ∀ x : E, x ∈ K → -x ∈ K → x = 0) :
    Submodule.span ℝ (nonnegativeDual (K : Set E) : Set (StrongDual ℝ E)) = ⊤ := by
  let A : Set (Module.Dual ℝ E) :=
    (fun l : StrongDual ℝ E => l.toLinearMap) ''
      (nonnegativeDual (K : Set E) : Set (StrongDual ℝ E))
  let W : Submodule ℝ (Module.Dual ℝ E) := Submodule.span ℝ A
  have hcoann : W.dualCoannihilator = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply eq_zero_of_nonnegative_dual_vanishes K hK x
    intro l hl
    have hlW : l.toLinearMap ∈ W := Submodule.subset_span ⟨l, hl, rfl⟩
    exact (Submodule.mem_dualCoannihilator x).mp hx l.toLinearMap hlW
  have hW : W = ⊤ := by
    have hdouble : W.dualCoannihilator.dualAnnihilator = W :=
      Subspace.dualCoannihilator_dualAnnihilator_eq
    rw [hcoann, Submodule.dualAnnihilator_bot] at hdouble
    exact hdouble.symm
  let C : Submodule ℝ (StrongDual ℝ E) :=
    Submodule.span ℝ (nonnegativeDual (K : Set E) : Set (StrongDual ℝ E))
  let e : Module.Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap
  have he (l : StrongDual ℝ E) : e l.toLinearMap = l := by
    ext x
    rfl
  have hle : W ≤ C.comap e.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩
    change e l.toLinearMap ∈ C
    rw [he]
    exact Submodule.subset_span hl
  apply top_unique
  intro l _
  have hlW : l.toLinearMap ∈ W := by rw [hW]; trivial
  have hmem := hle hlW
  change e l.toLinearMap ∈ C at hmem
  rwa [he] at hmem

/-- The nonnegative dual of a closed salient cone has nonempty interior in
the finite-dimensional continuous dual. -/
theorem nonnegativeDual_interior_nonempty [FiniteDimensional ℝ E]
    (K : ProperCone ℝ E)
    (hK : ∀ x : E, x ∈ K → -x ∈ K → x = 0) :
    (interior (nonnegativeDual (K : Set E) : Set (StrongDual ℝ E))).Nonempty := by
  let C := nonnegativeDual (K : Set E)
  apply C.convex.interior_nonempty_iff_affineSpan_eq_top.mpr
  have ha : (affineSpan ℝ (C : Set (StrongDual ℝ E)) : Set (StrongDual ℝ E)) =
      Set.univ := by
    calc
      (affineSpan ℝ (C : Set (StrongDual ℝ E)) : Set (StrongDual ℝ E)) =
          Submodule.span ℝ (C : Set (StrongDual ℝ E)) := by
        simpa only [Set.insert_eq_of_mem C.zero_mem] using
          affineSpan_insert_zero (k := ℝ) (C : Set (StrongDual ℝ E))
      _ = Set.univ := by rw [nonnegativeDual_span_eq_top K hK]; rfl
  exact SetLike.coe_injective ha

/-- The nonnegative dual as a bundled closed cone. -/
def properNonnegativeDual (K : Set E) : ProperCone ℝ (StrongDual ℝ E) where
  toSubmodule := nonnegativeDual K
  isClosed' := nonnegativeDual_closed K

open Filter
open scoped Topology

/-- Pointwise decay of forward powers extends from a spanning set to the
whole vector space. -/
theorem tendsto_pow_apply_zero_of_span (T : E →L[ℝ] E) (S : Set E)
    (hspan : Submodule.span ℝ S = ⊤)
    (hdecay : ∀ x ∈ S, Tendsto (fun n : ℕ => (T ^ n) x) atTop (𝓝 0))
    (x : E) : Tendsto (fun n : ℕ => (T ^ n) x) atTop (𝓝 0) := by
  have hx : x ∈ Submodule.span ℝ S := by rw [hspan]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact hdecay x hx
  | zero => simpa only [map_zero] using tendsto_const_nhds (x := (0 : E))
  | add x y _ _ hx hy =>
    simpa only [map_add, zero_add] using hx.add hy
  | smul r x _ hx =>
    simpa only [map_smul, smul_zero] using hx.const_smul r

/-- If an operator has any nondecaying orbit, then one of its orbits starting
in a spanning set is nondecaying. -/
theorem exists_nondecaying_of_span (T : E →L[ℝ] E) (S : Set E)
    (hspan : Submodule.span ℝ S = ⊤)
    (hnot : ∃ x : E, ¬Tendsto (fun n : ℕ => (T ^ n) x) atTop (𝓝 0)) :
    ∃ x ∈ S, ¬Tendsto (fun n : ℕ => (T ^ n) x) atTop (𝓝 0) := by
  by_contra! h
  obtain ⟨x, hx⟩ := hnot
  exact hx (tendsto_pow_apply_zero_of_span T S hspan h x)

/-- Closed primal salience guarantees a nonnegative nondecaying observation
as soon as the transpose operator has any nondecaying orbit. -/
theorem exists_nonnegative_nondecaying [FiniteDimensional ℝ E]
    (K : ProperCone ℝ E)
    (hK : ∀ x : E, x ∈ K → -x ∈ K → x = 0)
    (T : StrongDual ℝ E →L[ℝ] StrongDual ℝ E)
    (hnot : ∃ l : StrongDual ℝ E,
      ¬Tendsto (fun n : ℕ => (T ^ n) l) atTop (𝓝 0)) :
    ∃ l ∈ nonnegativeDual (K : Set E),
      ¬Tendsto (fun n : ℕ => (T ^ n) l) atTop (𝓝 0) :=
  exists_nondecaying_of_span T _ (nonnegativeDual_span_eq_top K hK) hnot

end HGM.Perron
