import HGM.Core.Signature.ComplexPerturb
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A sequence of simple complex spectra with fixed signature counts

Every term of this sequence satisfies the simple-spectrum hypotheses.  The
finite cross-color comparisons are preserved from its first term onward,
while its angle lists and complex spectral coefficients converge to the
original lists and coefficients.
-/

noncomputable section

open Filter Topology

namespace HGM.Core.ComplexSignaturePerturb

/-- A repeated ordered angle list is the limit of strictly ordered lists
with the same cross-color cumulative multiplicity counts at every term. -/
theorem exists_simple_sequence {d m : ℕ} (α : Fin d → ℝ) (β : Fin m → ℝ)
    (hmono : Monotone α) (hα : ∀ i, 0 ≤ α i ∧ α i < 1)
    (hdisjoint : ∀ i k, β k ≠ α i) :
    ∃ αn : ℕ → Fin d → ℝ, Tendsto αn atTop (𝓝 α) ∧
      ∀ n, StrictMono (αn n) ∧
        (∀ i, 0 ≤ αn n i ∧ αn n i < 1) ∧
        (∀ i k, β k ≠ αn n i) ∧
        (∀ i, Blocks.countBelow β (αn n i) = Blocks.countBelow β (α i)) := by
  have hevent : ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∀ i k, β k ≠ split α ε i) ∧
      (∀ i, Blocks.countBelow β (split α ε i) = Blocks.countBelow β (α i)) :=
    (eventually_disjoint α β hdisjoint).and (eventually_countBelow α β hdisjoint)
  obtain ⟨r, hr, hsmall⟩ := HGM.Core.SignatureSplit.exists_pos_radius hevent
  let δ : ℝ := min r 1
  have hδ : 0 < δ := lt_min hr (by norm_num)
  have hδr : δ ≤ r := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  let ε : ℕ → ℝ := fun n => δ / ((n + 2 : ℕ) : ℝ)
  have hε : ∀ n, 0 < ε n := by
    intro n
    exact div_pos hδ (by positivity)
  have hεδ : ∀ n, ε n < δ := by
    intro n
    apply div_lt_self hδ
    exact_mod_cast (show 1 < n + 2 by omega)
  have hεlim : Tendsto ε atTop (𝓝 (0 : ℝ)) :=
    (tendsto_const_div_atTop_nhds_zero_nat δ).comp (tendsto_add_atTop_nat 2)
  refine ⟨fun n => split α (ε n), ?_, ?_⟩
  · have hc : ContinuousAt (split α) 0 := (continuous_split α).continuousAt
    simpa only [split_zero] using hc.tendsto.comp hεlim
  · intro n
    have hn := hsmall (ε n) (hε n) ((hεδ n).trans_le hδr)
    have hε1 : ε n ≤ 1 := (hεδ n).le.trans hδ1
    exact ⟨split_strictMono α hmono (hε n) hε1,
      fun i => ⟨(split_mem_Ioo α hα (hε n) hε1 i).1.le,
        (split_mem_Ioo α hα (hε n) hε1 i).2⟩, hn.1, hn.2⟩

/-- Convergence of complete angle lists implies convergence of each complex
spectral coefficient, with no distinctness hypothesis at the limit. -/
theorem tendsto_rootPolynomial_coeff_of_tendsto {S : Type*} {l : Filter S}
    {d : ℕ} {αs : S → Fin d → ℝ} {α : Fin d → ℝ}
    (hαs : Tendsto αs l (𝓝 α)) (k : ℕ) :
    Tendsto (fun s => (rootPolynomial (αs s)).coeff k) l
      (𝓝 ((rootPolynomial α).coeff k)) := by
  have hc : Continuous (fun a : Fin d → ℝ => (rootPolynomial a).coeff k) :=
    continuous_rootPolynomial_coeff (fun a => a) (fun i => continuous_apply i) k
  exact hc.continuousAt.tendsto.comp hαs

end HGM.Core.ComplexSignaturePerturb
