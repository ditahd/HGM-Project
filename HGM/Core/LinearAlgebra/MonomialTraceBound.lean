import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A trace bound for column-sparse rank-one perturbations

The main theorem is purely a matrix statement.  It assumes neither invertibility
nor a reflection, and it does not assume that a rank-one factor is nonzero.
The diagonal norm hypotheses are the only spectral input it needs.

For monomial matrices with unit-circle spectra, every nonzero diagonal entry is
an eigenvalue, so those hypotheses follow from the spectral assumption.  That
bridge, and the higher-dimensional block argument for group primitivity, are
separate from this module.
-/

namespace HGM.MonomialTrace

variable {ι : Type*}

/-- Each column has at most one nonzero entry.  Zero columns are allowed. -/
def ColumnSparse (A : Matrix ι ι ℂ) : Prop :=
  ∀ j i k, A i j ≠ 0 → A k j ≠ 0 → i = k

private theorem column_entry_eq_zero {A : Matrix ι ι ℂ}
    (hA : ColumnSparse A) {j r i : ι} (hr : A r j ≠ 0) (hir : i ≠ r) :
    A i j = 0 := by
  by_contra hi
  exact hir (hA j i r hi hr)

/-- If two rows of the left rank-one factor are nonzero, all other rows vanish.
This only uses one nonzero coordinate of the right factor. -/
private theorem left_factor_supported_on_two
    {A B : Matrix ι ι ℂ} {u v : ι → ℂ}
    (hA : ColumnSparse A) (hB : ColumnSparse B)
    (hfactor : ∀ i j, A i j - B i j = u i * v j)
    {j r s : ι} (hvj : v j ≠ 0) (hur : u r ≠ 0) (hus : u s ≠ 0)
    (hrs : r ≠ s) :
    ∀ i, i ≠ r → i ≠ s → u i = 0 := by
  have hdr : A r j - B r j ≠ 0 := by
    rw [hfactor r j]
    exact mul_ne_zero hur hvj
  have hds : A s j - B s j ≠ 0 := by
    rw [hfactor s j]
    exact mul_ne_zero hus hvj
  intro i hir his
  by_cases har : A r j = 0
  · have hbr : B r j ≠ 0 := by
      intro hbr
      apply hdr
      rw [har, hbr, sub_self]
    have hbs : B s j = 0 := column_entry_eq_zero hB hbr (Ne.symm hrs)
    have has : A s j ≠ 0 := by
      intro has
      apply hds
      rw [has, hbs, sub_self]
    have hai : A i j = 0 := column_entry_eq_zero hA has his
    have hbi : B i j = 0 := column_entry_eq_zero hB hbr hir
    have hz : u i * v j = 0 := by
      rw [← hfactor i j, hai, hbi, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right hvj
  · have has : A s j = 0 := column_entry_eq_zero hA har (Ne.symm hrs)
    have hbs : B s j ≠ 0 := by
      intro hbs
      apply hds
      rw [has, hbs, sub_self]
    have hai : A i j = 0 := column_entry_eq_zero hA har hir
    have hbi : B i j = 0 := column_entry_eq_zero hB hbs his
    have hz : u i * v j = 0 := by
      rw [← hfactor i j, hai, hbi, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right hvj

/-- A nonzero second row of the left factor improves the first diagonal
difference bound from two to one.  If both diagonal entries are nonzero,
column sparsity forces that whole difference column to vanish. -/
private theorem diagonal_difference_norm_le_one
    {A B : Matrix ι ι ℂ} {u v : ι → ℂ}
    (hA : ColumnSparse A) (hB : ColumnSparse B)
    (hfactor : ∀ i j, A i j - B i j = u i * v j)
    (hAdiag : ∀ i, ‖A i i‖ ≤ 1) (hBdiag : ∀ i, ‖B i i‖ ≤ 1)
    {r s : ι} (hsr : s ≠ r) (hus : u s ≠ 0) :
    ‖A r r - B r r‖ ≤ 1 := by
  by_cases har : A r r = 0
  · simpa only [har, zero_sub, norm_neg] using hBdiag r
  by_cases hbr : B r r = 0
  · simpa only [hbr, sub_zero] using hAdiag r
  have hasr : A s r = 0 := column_entry_eq_zero hA har hsr
  have hbsr : B s r = 0 := column_entry_eq_zero hB hbr hsr
  have hz : u s * v r = 0 := by
    rw [← hfactor s r, hasr, hbsr, sub_self]
  have hvr : v r = 0 := (mul_eq_zero.mp hz).resolve_left hus
  have hdr : A r r - B r r = 0 := by
    rw [hfactor r r, hvr, mul_zero]
  rw [hdr, norm_zero]
  exact zero_le_one

section Finite

variable [Fintype ι]

private theorem trace_difference_single
    {A B : Matrix ι ι ℂ} {u v : ι → ℂ}
    (hfactor : ∀ i j, A i j - B i j = u i * v j)
    (r : ι) (hu : ∀ i, i ≠ r → u i = 0) :
    Matrix.trace A - Matrix.trace B = A r r - B r r := by
  classical
  rw [← Matrix.trace_sub]
  change (∑ i, (A i i - B i i)) = A r r - B r r
  apply Finset.sum_eq_single r
  · intro i _ hir
    rw [hfactor i i, hu i hir, zero_mul]
  · intro hr
    exact (hr (Finset.mem_univ r)).elim

private theorem trace_difference_pair
    {A B : Matrix ι ι ℂ} {u v : ι → ℂ}
    (hfactor : ∀ i j, A i j - B i j = u i * v j)
    (r s : ι) (hrs : r ≠ s)
    (hu : ∀ i, i ≠ r → i ≠ s → u i = 0) :
    Matrix.trace A - Matrix.trace B =
      (A r r - B r r) + (A s s - B s s) := by
  classical
  rw [← Matrix.trace_sub]
  change (∑ i, (A i i - B i i)) = _
  calc
    (∑ i, (A i i - B i i)) = ∑ i ∈ ({r, s} : Finset ι), (A i i - B i i) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hir : i ≠ r := by
        intro hir
        apply hi
        simp only [hir, Finset.mem_insert, true_or]
      have his : i ≠ s := by
        intro his
        apply hi
        simp only [his, Finset.mem_insert, Finset.mem_singleton, or_true]
      rw [hfactor i i, hu i hir his, zero_mul]
    _ = (A r r - B r r) + (A s s - B s s) := Finset.sum_pair hrs

/-- A column-sparse rank-one perturbation whose diagonal entries have norm at
most one has trace difference of norm at most two.

The hypotheses permit zero columns, zero rank-one factors, and an empty index
type.  In applications to monomial matrices, invertibility and unit-circle
spectra establish the stated column and diagonal conditions separately. -/
theorem norm_trace_sub_le_two
    (A B : Matrix ι ι ℂ) (u v : ι → ℂ)
    (hA : ColumnSparse A) (hB : ColumnSparse B)
    (hAdiag : ∀ i, ‖A i i‖ ≤ 1) (hBdiag : ∀ i, ‖B i i‖ ≤ 1)
    (hfactor : ∀ i j, A i j - B i j = u i * v j) :
    ‖Matrix.trace A - Matrix.trace B‖ ≤ 2 := by
  classical
  by_cases hu : ∃ r, u r ≠ 0
  · obtain ⟨r, hur⟩ := hu
    by_cases hv : ∃ j, v j ≠ 0
    · obtain ⟨j, hvj⟩ := hv
      by_cases hs : ∃ s, s ≠ r ∧ u s ≠ 0
      · obtain ⟨s, hsr, hus⟩ := hs
        have hrs : r ≠ s := Ne.symm hsr
        have hsupport := left_factor_supported_on_two hA hB hfactor hvj hur hus hrs
        rw [trace_difference_pair hfactor r s hrs hsupport]
        calc
          ‖(A r r - B r r) + (A s s - B s s)‖ ≤
              ‖A r r - B r r‖ + ‖A s s - B s s‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add
            (diagonal_difference_norm_le_one hA hB hfactor hAdiag hBdiag hsr hus)
            (diagonal_difference_norm_le_one hA hB hfactor hAdiag hBdiag hrs hur)
          _ = 2 := one_add_one_eq_two
      · have hsupport : ∀ i, i ≠ r → u i = 0 := by
          intro i hir
          by_contra hui
          exact hs ⟨i, hir, hui⟩
        rw [trace_difference_single hfactor r hsupport]
        calc
          ‖A r r - B r r‖ ≤ ‖A r r‖ + ‖B r r‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hAdiag r) (hBdiag r)
          _ = 2 := one_add_one_eq_two
    · have hvzero : ∀ j, v j = 0 := by
        intro j
        by_contra hvj
        exact hv ⟨j, hvj⟩
      have hAB : A = B := by
        ext i j
        apply sub_eq_zero.mp
        rw [hfactor i j, hvzero j, mul_zero]
      rw [hAB, sub_self, norm_zero]
      exact zero_le_two
  · have huzero : ∀ i, u i = 0 := by
      intro i
      by_contra hui
      exact hu ⟨i, hui⟩
    have hAB : A = B := by
      ext i j
      apply sub_eq_zero.mp
      rw [hfactor i j, huzero i, zero_mul]
    rw [hAB, sub_self, norm_zero]
    exact zero_le_two

end Finite

end HGM.MonomialTrace
