import HGM.Core.Hyperbolic.HoroballCusp

/-!
# Factoring finite horoball Gram checks

This module leaves `HoroballCert` and its mathematical conditions unchanged.
An explicitly supplied intermediate matrix `W = G * U` allows the reduced Gram
condition to be checked by two cubic matrix computations instead of expanding
every bilinear pairing as a separate double sum.  Both finite computations can
still be discharged by `decide +kernel`.
-/

namespace HGM.Core.HoroballCusp

/-- Derive the existing reduced-Gram certificate field from two exact matrix
products.  No invertibility or symmetry hypothesis is needed for this identity. -/
theorem reducedGram_of_mul {n : ℕ}
    (G U : Matrix (Fin n) (Fin n) ℤ)
    (Gred : Fin (n - 2) → Fin (n - 2) → ℤ)
    (W : Matrix (Fin n) (Fin n) ℤ)
    (hMul : ∀ i j : Fin n, (∑ k : Fin n, G i k * U k j) = W i j)
    (hRed : ∀ a b : Fin (n - 2),
      Gred a b = -(∑ i : Fin n,
        U i ⟨a.val + 1, by omega⟩ * W i ⟨b.val + 1, by omega⟩)) :
    ∀ a b : Fin (n - 2),
      Gred a b = -intPair G
        (fun i => U i ⟨a.val + 1, by omega⟩)
        (fun i => U i ⟨b.val + 1, by omega⟩) := by
  intro a b
  rw [hRed a b]
  unfold intPair
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  rw [← hMul i ⟨b.val + 1, by omega⟩, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (mul_assoc _ _ _).symm

end HGM.Core.HoroballCusp
