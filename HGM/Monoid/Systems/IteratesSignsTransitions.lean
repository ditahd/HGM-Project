import HGM.Monoid.Systems.Iterates
import HGM.Monoid.Products.CompositionFiniteReturn

/-!
# Reversal and reverse returns for symplectic phases

Reversal exchanges the two constituent cones of complementary phases.
Consequently the reverse rank-one returns are consequences of the stated
negative returns, rather than additional table assumptions.
-/

namespace HGM.Reversible

open HGM.ConeSystems

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
variable {S : System V} {n : ℕ}

/-- Reversal sends a phase to the negative of its complementary phase. -/
theorem SymplecticPhasedTable.reversal_phase
    (L : SymplecticPhasedTable S n) (k : ℕ) (hk : k ≤ n) :
    S.E '' evenPhase S.X.toLinearMap S.E.toLinearMap L.C k =
      (fun v : V => -v) ''
        evenPhase S.X.toLinearMap S.E.toLinearMap L.C (n - k) := by
  apply Set.Subset.antisymm
  · rintro y ⟨v, hv, rfl⟩
    rcases hv with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · refine ⟨(S.X.toLinearMap ^ (n-k)) (S.E a), Or.inr ⟨a, ha, rfl⟩, ?_⟩
      rw [← HGM.Coupled.equiv_pow_toLinearMap,
        ← HGM.Coupled.equiv_pow_toLinearMap]
      exact (HGM.CompositionFiniteReturn.E_phase S L k hk a).symm
    · refine ⟨(S.X.toLinearMap ^ (n-k)) a, Or.inl ⟨a, ha, rfl⟩, ?_⟩
      rw [← HGM.Coupled.equiv_pow_toLinearMap,
        ← HGM.Coupled.equiv_pow_toLinearMap]
      simpa only [S.E_involutive] using
        (HGM.CompositionFiniteReturn.E_phase S L k hk (S.E a)).symm
  · rintro y ⟨v, hv, rfl⟩
    rcases hv with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · refine ⟨(S.X.toLinearMap ^ k) (S.E a), Or.inr ⟨a, ha, rfl⟩, ?_⟩
      rw [← HGM.Coupled.equiv_pow_toLinearMap,
        ← HGM.Coupled.equiv_pow_toLinearMap]
      simpa only [S.E_involutive] using
        HGM.CompositionFiniteReturn.E_phase S L k hk (S.E a)
    · refine ⟨(S.X.toLinearMap ^ k) a, Or.inl ⟨a, ha, rfl⟩, ?_⟩
      rw [← HGM.Coupled.equiv_pow_toLinearMap,
        ← HGM.Coupled.equiv_pow_toLinearMap]
      exact HGM.CompositionFiniteReturn.E_phase S L k hk a

/-- The image under `UE` is exactly the negative `U` image of the
complementary phase. -/
theorem SymplecticPhasedTable.reverse_return_image
    (L : SymplecticPhasedTable S n) (k : ℕ) (hk : k ≤ n) :
    S.U '' (S.E '' evenPhase S.X.toLinearMap S.E.toLinearMap L.C k) =
      (fun v : V => -(S.U v)) ''
        evenPhase S.X.toLinearMap S.E.toLinearMap L.C (n-k) := by
  rw [L.reversal_phase k hk, Set.image_image]
  congr 1
  funext v
  exact map_neg S.U v

/-- The reverse transitions of every proper symplectic phase follow from
the table's stated transitions. -/
theorem SymplecticPhasedTable.UE_phase
    (L : SymplecticPhasedTable S n) (k : ℕ) (hk : 0 < k) (hkn : k < n)
    {v : V} (hv : v ∈ evenPhase S.X.toLinearMap S.E.toLinearMap L.C k) :
    S.U (S.E v) ∈ L.C := by
  have hE : S.E v ∈ (fun w : V => -w) ''
      evenPhase S.X.toLinearMap S.E.toLinearMap L.C (n-k) := by
    rw [← L.reversal_phase k (le_of_lt hkn)]
    exact ⟨v, hv, rfl⟩
  rcases hE with ⟨w, hw, heq⟩
  rw [← heq, map_neg]
  exact L.negU_Y (n-k) (by omega) (by omega) w hw

end HGM.Reversible
