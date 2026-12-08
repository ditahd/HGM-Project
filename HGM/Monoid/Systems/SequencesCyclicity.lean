import HGM.Monoid.Systems.Core
import HGM.Core.Reversible.TransferMinimality
import HGM.Core.Reversible.Duality
import HGM.Core.Reversible.InvariantForm
import Mathlib.LinearAlgebra.Projection

/-!
# Cyclicity and the invariant covector of a reduced reversible linear system

This is `lem:levelt-cyclicity` of Part I.  Only finite
dimensionality and reducedness are used; there is no spectral exclusion.
-/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] {S : System V}

/-- Reachability already makes the distinguished point cyclic for `X`. -/
theorem Reduced.cyclic_X (h : Reduced S) :
    Companion.Cyclic S.X.toLinearMap S.e := by
  change Companion.cyclicSpan S.X.toLinearMap S.e = ⊤
  rw [← TransferMinimality.reachable_eq_forward]
  exact h.reachable

/-- The rank-one relation `A = -UX` transfers cyclicity to `A`. -/
theorem Reduced.cyclic_A (h : Reduced S) :
    Companion.Cyclic S.A.toLinearMap S.e := by
  let P := Companion.cyclicSpan S.A.toLinearMap S.e
  have he : S.e ∈ P := Companion.self_mem_cyclicSpan _ _
  have hA : ∀ v ∈ P, S.A v ∈ P := Companion.cyclicSpan_invariant _ _
  have hUi : ∀ v ∈ P, S.U.symm v ∈ P := by
    intro v hv
    rw [S.U_symm_apply]
    exact P.sub_mem hv (P.smul_mem _ he)
  have hX : ∀ v ∈ P, S.X v ∈ P := by
    intro v hv
    have hp := P.neg_mem (hUi _ (hA _ hv))
    simpa only [S.A_apply, map_neg, LinearEquiv.symm_apply_apply, neg_neg] using hp
  change P = ⊤
  apply top_unique
  rw [← h.reachable]
  exact Observation.reachable_le_of_shift_mem S.X S.e P he hX

/-- Cyclicity in the Laurent coordinates used by the invariant form. -/
theorem Reduced.laurentCyclic (h : Reduced S) : S.LaurentCyclic :=
  S.laurentCyclic_of_cyclic h.cyclic_A

/-- Every `A`-invariant covector is its value at `e` times `c`. -/
theorem Reduced.invariant_covector (h : Reduced S) (l : Module.Dual ℝ V)
    (hl : l.comp S.A.toLinearMap = l) : l = (l S.e) • S.c := by
  exact Duality.invariant_observation_unique S.A.toLinearMap S.e h.cyclic_A
    S.c l S.c_e (LinearMap.ext S.c_A) hl

omit [FiniteDimensional ℝ V] in
/-- The image of `A-I` is annihilated by the distinguished covector. -/
theorem generator_range_le_ker (S : System V) :
    LinearMap.range (S.A.toLinearMap - LinearMap.id) ≤ LinearMap.ker S.c := by
  rintro _ ⟨v, rfl⟩
  change S.c (S.A v - v) = 0
  rw [map_sub, S.c_A, sub_self]

/-- Cyclicity supplies the sum of the distinguished line and `(A-I)V`. -/
theorem Reduced.e_sup_generator_range (h : Reduced S) :
    (ℝ ∙ S.e) ⊔ LinearMap.range (S.A.toLinearMap - LinearMap.id) = ⊤ := by
  apply Companion.eq_top_of_cyclic h.cyclic_A
  · intro v hv
    have hd : S.A v - v ∈
        (ℝ ∙ S.e) ⊔ LinearMap.range (S.A.toLinearMap - LinearMap.id) :=
      (show LinearMap.range (S.A.toLinearMap - LinearMap.id) ≤
        (ℝ ∙ S.e) ⊔ LinearMap.range (S.A.toLinearMap - LinearMap.id)
        from le_sup_right) ⟨v, rfl⟩
    convert ((ℝ ∙ S.e) ⊔
      LinearMap.range (S.A.toLinearMap - LinearMap.id)).add_mem hv hd using 1
    abel
  · exact (show (ℝ ∙ S.e) ≤
      (ℝ ∙ S.e) ⊔ LinearMap.range (S.A.toLinearMap - LinearMap.id)
      from le_sup_left) (Submodule.mem_span_singleton_self S.e)

/-- The hyperplane `ker c` is exactly `(A-I)V`. -/
theorem Reduced.ker_c_eq_range (h : Reduced S) :
    LinearMap.ker S.c = LinearMap.range (S.A.toLinearMap - LinearMap.id) := by
  apply le_antisymm
  · intro v hv
    have hv' : v ∈ (ℝ ∙ S.e) ⊔
        LinearMap.range (S.A.toLinearMap - LinearMap.id) := by
      rw [h.e_sup_generator_range]
      trivial
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hv'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    have hwc : S.c w = 0 := generator_range_le_ker S hw
    have ha : a = 0 := by
      have heq := congrArg S.c huw
      simpa only [map_add, map_smul, S.c_e, smul_eq_mul, mul_one,
        hwc, add_zero, show S.c v = 0 from hv] using heq
    have hwv : w = v := by simpa only [ha, zero_smul, zero_add] using huw
    exact hwv ▸ hw
  · exact generator_range_le_ker S

/-- The direct-sum assertion `V = ℝ e ⊕ (A-I)V`. -/
theorem Reduced.isCompl_e_range (h : Reduced S) :
    IsCompl (ℝ ∙ S.e) (LinearMap.range (S.A.toLinearMap - LinearMap.id)) := by
  apply IsCompl.of_eq
  · apply le_antisymm
    · intro v hv
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv.1
      have hc : S.c v = 0 := generator_range_le_ker S hv.2
      have hz : a = 0 := by
        have hh := congrArg S.c ha
        simpa only [map_smul, S.c_e, smul_eq_mul, mul_one, hc] using hh
      rw [← ha, hz, zero_smul]
      exact Submodule.zero_mem _
    · exact bot_le
  · exact h.e_sup_generator_range

omit [FiniteDimensional ℝ V] in
/-- The rank-one displacement always takes values in the distinguished line. -/
theorem transvection_range_le_e (S : System V) :
    LinearMap.range (S.U.toLinearMap - LinearMap.id) ≤ ℝ ∙ S.e := by
  rintro _ ⟨v, rfl⟩
  change S.U v - v ∈ ℝ ∙ S.e
  rw [S.U_apply, add_sub_cancel_left]
  exact Submodule.mem_span_singleton.mpr ⟨S.φ v, rfl⟩

omit [FiniteDimensional ℝ V] in
/-- When `rank (U-I)=1`, its image is exactly the distinguished line. -/
theorem transvection_range_eq_e (S : System V)
    (hrank : Module.finrank ℝ
      (LinearMap.range (S.U.toLinearMap - LinearMap.id)) = 1) :
    LinearMap.range (S.U.toLinearMap - LinearMap.id) = ℝ ∙ S.e := by
  apply Submodule.eq_of_le_of_finrank_eq (transvection_range_le_e S)
  rw [hrank, finrank_span_singleton S.e_ne_zero]

/-- The quotient map identifies `im(U-I)` with `V/(A-I)V`. -/
def Reduced.rankOneQuotientEquiv (h : Reduced S)
    (hrank : Module.finrank ℝ
      (LinearMap.range (S.U.toLinearMap - LinearMap.id)) = 1) :
    LinearMap.range (S.U.toLinearMap - LinearMap.id) ≃ₗ[ℝ]
      V ⧸ LinearMap.range (S.A.toLinearMap - LinearMap.id) :=
  (Submodule.quotientEquivOfIsCompl _ _ (by
    rw [transvection_range_eq_e S hrank]
    exact h.isCompl_e_range.symm)).symm

/-- The identification is the restriction of the ordinary quotient map. -/
@[simp] theorem Reduced.rankOneQuotientEquiv_apply (h : Reduced S)
    (hrank : Module.finrank ℝ
      (LinearMap.range (S.U.toLinearMap - LinearMap.id)) = 1)
    (v : LinearMap.range (S.U.toLinearMap - LinearMap.id)) :
    h.rankOneQuotientEquiv hrank v =
      (Submodule.Quotient.mk (v : V) :
        V ⧸ LinearMap.range (S.A.toLinearMap - LinearMap.id)) := rfl

end HGM.Reversible
