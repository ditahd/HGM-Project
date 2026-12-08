import HGM.Core.Reversible.FiniteCertificates
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Independent generating subsets for finite cones

The elimination argument is the conical version of Carathéodory's theorem:
a nontrivial relation allows a nonnegative coefficient to be reduced to zero.
-/

noncomputable section
namespace HGM.ReversibleChecks

open Finset
open HGM.FiniteCertificates

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Finite cone membership using coefficients on the specified finite set. -/
theorem mem_finiteCone_sum (M : Finset V) (x : V) :
    x ∈ finiteCone M ↔ ∃ f : V → ℝ,
      (∀ v ∈ M, 0 ≤ f v) ∧ ∑ v ∈ M, f v • v = x := by
  classical
  constructor
  · intro hx
    obtain ⟨a, ha, hnonneg, hsum⟩ := (mem_finiteCone M x).mp hx
    refine ⟨a, fun v _ => hnonneg v, ?_⟩
    calc
      ∑ v ∈ M, a v • v = ∑ v ∈ a.support, a v • v := by
        symm
        apply Finset.sum_subset ha
        intro v _ hv
        simp [Finsupp.notMem_support_iff.mp hv]
      _ = x := hsum
  · rintro ⟨f, hf, rfl⟩
    apply Submodule.sum_mem
    intro v hv
    exact (finiteCone M).smul_mem (hf v hv) (PointedCone.subset_span hv)

/-- A dependence allows one generator to be erased from a conic combination. -/
theorem mem_finiteCone_erase [DecidableEq V] {M : Finset V}
    (h : ¬ LinearIndependent ℝ ((↑) : M → V)) {x : V}
    (hx : x ∈ finiteCone M) :
    ∃ v ∈ M, x ∈ finiteCone (M.erase v) := by
  classical
  obtain ⟨f, hf, hsum⟩ := (mem_finiteCone_sum M x).mp hx
  have hn : ¬ LinearIndepOn ℝ (fun v : V => v) (M : Set V) := h
  obtain ⟨g, hg, i, hi, hgi⟩ := not_linearIndepOn_finset_iff.mp hn
  have hex : ∃ g : V → ℝ, (∑ v ∈ M, g v • v) = 0 ∧ ∃ i ∈ M, 0 < g i := by
    rcases lt_or_gt_of_ne hgi with hneg | hpos
    · refine ⟨fun v => -g v, ?_, i, hi, neg_pos.mpr hneg⟩
      simp only [neg_smul, sum_neg_distrib, hg, neg_zero]
    · exact ⟨g, hg, i, hi, hpos⟩
  obtain ⟨g, hg, i, hi, hgi⟩ := hex
  let S := M.filter fun v => 0 < g v
  obtain ⟨i₀, hi₀S, hmin⟩ :
      ∃ i₀ ∈ S, ∀ i ∈ S, f i₀ / g i₀ ≤ f i / g i :=
    S.exists_min_image (fun v => f v / g v) ⟨i, mem_filter.mpr ⟨hi, hgi⟩⟩
  have hi₀ : i₀ ∈ M := (mem_filter.mp hi₀S).1
  have hg₀ : 0 < g i₀ := (mem_filter.mp hi₀S).2
  let k : V → ℝ := fun v => f v - f i₀ / g i₀ * g v
  have hk₀ : k i₀ = 0 := by simp [k, ne_of_gt hg₀]
  refine ⟨i₀, hi₀, (mem_finiteCone_sum (M.erase i₀) x).mpr ⟨k, ?_, ?_⟩⟩
  · intro v hv
    have hvM : v ∈ M := (mem_erase.mp hv).2
    change 0 ≤ f v - f i₀ / g i₀ * g v
    rw [sub_nonneg]
    by_cases hvg : 0 < g v
    · rw [← le_div_iff₀ hvg]
      exact hmin v (mem_filter.mpr ⟨hvM, hvg⟩)
    · exact le_trans
        (mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (hf i₀ hi₀) hg₀.le) (le_of_not_gt hvg)) (hf v hvM)
  · calc
      ∑ v ∈ M.erase i₀, k v • v = ∑ v ∈ M, k v • v :=
        Finset.sum_erase _ (by rw [hk₀, zero_smul])
      _ = ∑ v ∈ M, (f v - f i₀ / g i₀ * g v) • v := rfl
      _ = x := by
        simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hg,
          smul_zero, sub_zero, hsum]

/-- Every point of a finite cone belongs to the cone on an independent subset. -/
theorem exists_independent_finiteCone_subset (M : Finset V) {x : V}
    (hx : x ∈ finiteCone M) :
    ∃ N : Finset V, N ⊆ M ∧ LinearIndependent ℝ ((↑) : N → V) ∧
      x ∈ finiteCone N := by
  classical
  let S := M.powerset.filter fun N => x ∈ finiteCone N
  have hS : S.Nonempty := ⟨M, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl M), hx⟩⟩
  obtain ⟨N, hNS, hmin⟩ := S.exists_min_image Finset.card hS
  have hNM : N ⊆ M := mem_powerset.mp (mem_filter.mp hNS).1
  have hxN : x ∈ finiteCone N := (mem_filter.mp hNS).2
  refine ⟨N, hNM, ?_, hxN⟩
  by_contra hdep
  obtain ⟨v, hv, hxE⟩ := mem_finiteCone_erase hdep hxN
  have hES : N.erase v ∈ S := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans (erase_subset v N) hNM), hxE⟩
  have hc := hmin (N.erase v) hES
  exact (not_lt_of_ge hc) (card_erase_lt_of_mem hv)

end HGM.ReversibleChecks
