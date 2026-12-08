import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Characteristic-polynomial residues for a rank-one perturbation

The signature calculation uses a diagonal matrix multiplied by a rank-one
reflection.  Its characteristic polynomial at a diagonal eigenvalue is
computed here by determinant-preserving row operations.  The formula works
over every commutative ring, without distinctness or nonvanishing assumptions.
-/

noncomputable section

open scoped BigOperators

namespace HGM.SignatureResidues

open Matrix Finset

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- If all off-diagonal entries occur in one row, only the diagonal term
contributes to the determinant. -/
theorem det_eq_prod_diag_of_one_row (M : Matrix ι ι R) (j : ι)
    (hzero : ∀ i k, i ≠ j → i ≠ k → M i k = 0) :
    M.det = ∏ i, M i i := by
  classical
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro σ _ hσ
    have hex : ∃ i, i ≠ j ∧ σ i ≠ i := by
      by_contra h
      have hfix : ∀ i, i ≠ j → σ i = i := by
        intro i hi
        by_contra hni
        exact h ⟨i, hi, hni⟩
      have hfixj : σ j = j := by
        by_contra hj
        exact hj (σ.injective (hfix (σ j) hj))
      apply hσ
      ext i
      by_cases hi : i = j
      · simpa [hi] using hfixj
      · exact hfix i hi
    obtain ⟨i, hij, hσi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    exact hzero i (σ i) hij (Ne.symm hσi)
  · simp

/-- Add the same row vector to every row of a diagonal matrix. -/
def rowConstantPerturbation (D v : ι → R) : Matrix ι ι R :=
  fun i k => (if i = k then D k else 0) + v k

/-- When one diagonal entry vanishes, subtracting that row from all other
rows leaves a matrix whose off-diagonal entries occur in just that row. -/
theorem det_rowConstantPerturbation (D v : ι → R) (j : ι) (hj : D j = 0) :
    (rowConstantPerturbation D v).det = v j * ∏ k ∈ Finset.univ.erase j, D k := by
  classical
  let N : Matrix ι ι R := fun i k =>
    if i = j then v k else if i = k then D k else 0
  have hdet : (rowConstantPerturbation D v).det = N.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun i => if i = j then 0 else 1) j
    · simp
    · intro i k
      by_cases hij : i = j
      · subst i
        by_cases hjk : j = k
        · subst k
          simp [rowConstantPerturbation, N, hj]
        · simp [rowConstantPerturbation, N, hjk]
      · simp [rowConstantPerturbation, N, hij]
  rw [hdet, det_eq_prod_diag_of_one_row N j]
  · rw [← Finset.mul_prod_erase Finset.univ (fun i => N i i) (Finset.mem_univ j)]
    simp only [N, if_pos rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    simp [(Finset.mem_erase.mp hk).1]
  · intro i k hij hik
    simp [N, hij, hik]

/-- The matrix `(Id - ones ⊗ w) * diagonal a`, written entrywise. -/
def rankOnePerturbation (a w : ι → R) : Matrix ι ι R :=
  fun i k => (if i = k then a i else 0) - a k * w k

/-- Exact characteristic-polynomial evaluation at a diagonal parameter.
This is the polynomial residue identity used in the signature calculation. -/
theorem eval_charpoly_rankOnePerturbation (a w : ι → R) (j : ι) :
    (rankOnePerturbation a w).charpoly.eval (a j) =
      a j * w j * ∏ k ∈ Finset.univ.erase j, (a j - a k) := by
  rw [Matrix.eval_charpoly]
  have hmatrix : Matrix.scalar ι (a j) - rankOnePerturbation a w =
      rowConstantPerturbation (fun k => a j - a k) (fun k => a k * w k) := by
    ext i k
    by_cases hik : i = k
    · subst i
      simp [rankOnePerturbation, rowConstantPerturbation, Matrix.scalar_apply]
      ring
    · simp [rankOnePerturbation, rowConstantPerturbation, Matrix.scalar_apply, hik]
  rw [hmatrix]
  exact det_rowConstantPerturbation (fun k => a j - a k) (fun k => a k * w k) j
    (sub_self (a j))

end HGM.SignatureResidues
