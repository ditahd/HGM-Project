import HGM.Core.Meyer.TwoAdicUnits
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Fintype.EquivFin

/-! A normalized two-adic five-variable case with at least three unit coefficients. -/

noncomputable section

namespace HGM.Core.MeyerTwoAdic

open scoped BigOperators Classical

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A diagonal zero extends by zero along an injective coordinate map. -/
theorem diagonal_sum_extend {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommSemiring R] (f : ι ↪ κ) (a : κ → R) (x : ι → R) :
    (∑ i, a (f i) * x i ^ 2) =
      ∑ j, a j * (Function.extend f x (fun _ => 0) j) ^ 2 := by
  classical
  apply Fintype.sum_of_injective f f.injective
  · intro j hj
    rw [Function.extend_apply' x (fun _ => 0) j hj]
    simp
  · intro i
    rw [f.injective.extend_apply]

/-- Five coefficients, each a unit or twice a unit, have a primitive
two-adic zero whenever at least three coefficients are units. -/
theorem normalized_five_isotropic (a : Fin 5 → ℤ_[2])
    (ha : ∀ i, IsUnit (a i) ∨ ∃ u : ℤ_[2], IsUnit u ∧ a i = 2 * u)
    (hcount : 3 ≤ (Finset.univ.filter (fun i => IsUnit (a i))).card) :
    ∃ y : Fin 5 → ℤ_[2], (∃ j, IsUnit (y j)) ∧ (∑ i, a i * y i ^ 2) = 0 := by
  classical
  by_cases hall : ∀ i, IsUnit (a i)
  · exact five_unit_coefficients_isotropic a hall
  push_neg at hall
  obtain ⟨k, hk⟩ := hall
  let U : Finset (Fin 5) := Finset.univ.filter (fun i => IsUnit (a i))
  have hUcard : Fintype.card (Fin 3) ≤ Fintype.card U := by
    simpa only [Fintype.card_fin, Fintype.card_coe, U] using hcount
  let e : Fin 3 ↪ U := Classical.choice (Function.Embedding.nonempty_of_card_le hUcard)
  let f : Fin 3 ↪ Fin 5 :=
    ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij)⟩
  have hfunit (i : Fin 3) : IsUnit (a (f i)) := by
    exact (Finset.mem_filter.mp (e i).property).2
  have hknot : k ∉ Set.range f := by
    rintro ⟨i, hi⟩
    exact hk (hi ▸ hfunit i)
  let g : Fin 4 ↪ Fin 5 := Fin.Embedding.snoc f hknot
  have hgunit (i : Fin 3) : IsUnit (a (g i.castSucc)) := by
    simpa only [g, Fin.Embedding.snoc_castSucc] using hfunit i
  have hgeven : ∃ u : ℤ_[2], IsUnit u ∧ a (g 3) = 2 * u := by
    simpa only [g, Fin.Embedding.snoc_last] using (ha k).resolve_left hk
  obtain ⟨x, hxunit, hxzero⟩ := three_units_one_twice_unit_isotropic
    (fun i => a (g i)) hgunit hgeven
  let y : Fin 5 → ℤ_[2] := Function.extend g x (fun _ => 0)
  have hpoint (i : Fin 4) : y (g i) = x i := g.injective.extend_apply x (fun _ => 0) i
  refine ⟨y, ⟨g 0, ?_⟩, ?_⟩
  · rw [hpoint]
    exact hxunit
  · have hs := diagonal_sum_extend g a x
    exact hs.symm.trans hxzero

/-- The normalized primitive zero is in particular a nonzero isotropic vector. -/
theorem normalized_five_nonzero_isotropic (a : Fin 5 → ℤ_[2])
    (ha : ∀ i, IsUnit (a i) ∨ ∃ u : ℤ_[2], IsUnit u ∧ a i = 2 * u)
    (hcount : 3 ≤ (Finset.univ.filter (fun i => IsUnit (a i))).card) :
    ∃ y : Fin 5 → ℤ_[2], y ≠ 0 ∧ (∑ i, a i * y i ^ 2) = 0 := by
  obtain ⟨y, ⟨j, hj⟩, hyzero⟩ := normalized_five_isotropic a ha hcount
  refine ⟨y, ?_, hyzero⟩
  intro hy
  exact hj.ne_zero (by simp only [hy, Pi.zero_apply])

end HGM.Core.MeyerTwoAdic
