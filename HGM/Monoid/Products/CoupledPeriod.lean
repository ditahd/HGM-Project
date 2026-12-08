import HGM.Core.Reversible.Coupled
import HGM.Monoid.Products.CompositionPeriod

/-! # Coupled-system iteration and period

The concrete rank-one realization of `eq:pair-iterate` and the period
calculation in the proof of `thm:products` (b).
-/

namespace HGM.Coupled

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

theorem shift_toLinearMap (S : RankOneSystem V) (T : RankOneSystem W) :
    (shift S T).toLinearMap =
      CompositionPeriod.block S.X.toLinearMap T.X.toLinearMap
        (S.c.smulRight (T.e + T.X T.e)) := by
  ext p <;> rfl

theorem equiv_pow_toLinearMap {M : Type*} [AddCommGroup M] [Module ℝ M]
    (A : M ≃ₗ[ℝ] M) (n : ℕ) :
    (A ^ n).toLinearMap = A.toLinearMap ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change (A ^ n).toLinearMap * A.toLinearMap = _
    rw [ih]

/-- The ordered coupled shift has period dividing `2*n` if the first
factor has period dividing `n` and the second has antiperiod `n`. -/
theorem shift_pow_two_mul (S : RankOneSystem V) (T : RankOneSystem W)
    (n : ℕ) (hS : S.X.toLinearMap ^ n = 1)
    (hT : T.X.toLinearMap ^ n = -1) :
    shift S T ^ (2 * n) = 1 := by
  apply LinearEquiv.toLinearMap_injective
  rw [equiv_pow_toLinearMap, shift_toLinearMap]
  exact CompositionPeriod.block_pow_two_mul _ _ _ n hS hT

/-- The same period statement for the shift of the constructed system. -/
theorem coupled_X_pow_two_mul (S : RankOneSystem V) (T : RankOneSystem W)
    (n : ℕ) (hS : S.X.toLinearMap ^ n = 1)
    (hT : T.X.toLinearMap ^ n = -1) :
    (coupled S T).X ^ (2 * n) = 1 := shift_pow_two_mul S T n hS hT

/-- The explicit positive-iterate formula `eq:pair-iterate`. -/
theorem shift_pair_iterate (S : RankOneSystem V) (T : RankOneSystem W)
    (m : ℕ) (z : V) (w : W) :
    (shift S T ^ (m + 1)) (z, w) =
      ((S.X ^ (m + 1)) z,
        CompositionPeriod.pairY S.X.toLinearMap T.X.toLinearMap S.c T.e z w m +
          S.c ((S.X ^ m) z) • T.e) := by
  have h := CompositionPeriod.pair_iterate S.X.toLinearMap T.X.toLinearMap
    S.c T.e m z w
  have hshift : CompositionPeriod.block S.X.toLinearMap T.X.toLinearMap
      (S.c.smulRight (T.e + T.X.toLinearMap T.e)) = (shift S T).toLinearMap := by
    exact (shift_toLinearMap S T).symm
  rw [hshift, ← equiv_pow_toLinearMap,
    ← equiv_pow_toLinearMap, ← equiv_pow_toLinearMap] at h
  exact h

end HGM.Coupled
