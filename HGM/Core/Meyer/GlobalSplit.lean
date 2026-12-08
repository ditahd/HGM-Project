import HGM.Core.Meyer.GlobalBasic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Splitting an indefinite diagonal form into two positive-value subforms

Only the sign arrangement is proved here. A coordinate permutation puts a
positive coefficient on the binary side and a negative coefficient on the
other side. Negating the latter side gives two forms that each represent
positive real values.
-/

namespace HGM.Core.Meyer

open scoped BigOperators

/-- A real diagonal form with strictly positive coefficients is anisotropic. -/
theorem not_isotropic_of_positive_coefficients {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) : ¬ Isotropic a := by
  classical
  rintro ⟨x, hx, hz⟩
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hsum : 0 < diagonal a x := by
    apply Finset.sum_pos'
    · intro j hj
      exact mul_nonneg (ha j).le (sq_nonneg _)
    · exact ⟨i, Finset.mem_univ i, mul_pos (ha i) (sq_pos_of_ne_zero hi)⟩
  exact (ne_of_gt hsum) hz

/-- A nondegenerate rational form isotropic at the real place has both
positive and negative coefficients. -/
theorem signs_of_real_isotropic {ι : Type*} [Fintype ι]
    (a : ι → ℚ) (ha : ∀ i, a i ≠ 0)
    (hreal : Isotropic (fun i => (a i : ℝ))) :
    (∃ i, 0 < a i) ∧ (∃ i, a i < 0) := by
  constructor
  · by_contra! h
    have hneg : ∀ i, 0 < -(a i : ℝ) := by
      intro i
      have hi : a i < 0 := lt_of_le_of_ne (h i) (ha i)
      exact_mod_cast neg_pos.mpr hi
    apply not_isotropic_of_positive_coefficients (fun i => -(a i : ℝ)) hneg
    obtain ⟨x, hx, hz⟩ := hreal
    exact ⟨x, hx, by simpa [diagonal, Finset.sum_neg_distrib] using congrArg Neg.neg hz⟩
  · by_contra! h
    have hpos : ∀ i, 0 < (a i : ℝ) := by
      intro i
      have hi : 0 < a i := lt_of_le_of_ne (h i) (Ne.symm (ha i))
      exact_mod_cast hi
    exact not_isotropic_of_positive_coefficients _ hpos hreal

/-- The explicit permutation used by the four- and five-variable proof.
Its two parts have a positive coefficient after writing the form as their
difference. No arithmetic isotropy input is used. -/
theorem exists_reindexed_difference (m : ℕ) (hm : 0 < m)
    (a : Fin (2 + m) → ℚ) (ha : ∀ i, a i ≠ 0)
    (hpos : ∃ i, 0 < a i) (hneg : ∃ i, a i < 0) :
    ∃ (g : Fin 2 → ℚ) (h : Fin m → ℚ)
      (e : Fin 2 ⊕ Fin m ≃ Fin (2 + m)),
      difference g h = (fun i => a (e i)) ∧
      (∀ i, g i ≠ 0) ∧ (∀ j, h j ≠ 0) ∧
      (∃ i, 0 < g i) ∧ (∃ j, 0 < h j) := by
  classical
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  have hij : i ≠ j := by intro h; subst j; exact (not_lt_of_gt hi) hj
  let e₀ : Fin (2 + m) ≃ Fin (2 + m) := Equiv.swap 0 i
  let j' : Fin (2 + m) := e₀ j
  have hj' : j' ≠ 0 := by
    intro he
    have hh : e₀ j = e₀ i := by simpa [e₀, j'] using he
    exact hij (e₀.injective hh).symm
  let k : Fin (2 + m) := ⟨2, by omega⟩
  have hk : k ≠ 0 := by
    intro he
    have := congrArg Fin.val he
    norm_num [k] at this
  let e₁ : Fin (2 + m) ≃ Fin (2 + m) := Equiv.swap k j'
  let e : Fin 2 ⊕ Fin m ≃ Fin (2 + m) := finSumFinEquiv.trans (e₁.trans e₀)
  let g : Fin 2 → ℚ := fun l => a (e (.inl l))
  let h : Fin m → ℚ := fun l => -a (e (.inr l))
  have heleft : e (.inl (0 : Fin 2)) = i := by
    change e₀ (e₁ (0 : Fin (2 + m))) = i
    rw [show e₁ 0 = 0 from Equiv.swap_apply_of_ne_of_ne hk.symm hj'.symm]
    exact Equiv.swap_apply_left _ _
  let z : Fin m := ⟨0, hm⟩
  have heright : e (.inr z) = j := by
    change e₀ (e₁ k) = j
    rw [show e₁ k = j' from Equiv.swap_apply_left _ _]
    exact Equiv.swap_apply_self _ _ _
  refine ⟨g, h, e, ?_, ?_, ?_, ?_, ?_⟩
  · funext l
    cases l <;> simp [difference, g, h]
  · intro l
    exact ha _
  · intro l
    exact neg_ne_zero.mpr (ha _)
  · exact ⟨0, by simpa [g, heleft] using hi⟩
  · exact ⟨z, by simpa [h, heright] using neg_pos.mpr hj⟩

end HGM.Core.Meyer
