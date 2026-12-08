import HGM.Monoid.Systems.DihedralGroup
import HGM.Core.Reversible.Observation

/-! # The dihedral action of every reversible linear system

This uses the actual infinite and finite dihedral groups in Mathlib.  No
reducedness, finite-dimensionality, or spectral exclusion is required.
-/

noncomputable section

namespace HGM.RankOneSystem

open DihedralGroup

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : RankOneSystem V)

theorem E_mul_E : S.E * S.E = 1 := by
  apply LinearEquiv.ext
  intro v
  exact S.E_involutive v

theorem E_mul_X_zpow (i : ℤ) : S.E * S.X ^ i = S.X ^ (-i) * S.E := by
  apply LinearEquiv.ext
  intro v
  exact S.E_zpow i v

/-- The actual infinite dihedral action determined by the shift and reversal. -/
def dihedralAction : DihedralGroup 0 →* (V ≃ₗ[ℝ] V) :=
  HGM.ReversibleDihedral.infiniteAction S.X S.E S.E_mul_E S.E_mul_X_zpow

@[simp] theorem dihedralAction_r (i : ℤ) :
    S.dihedralAction (r i) = S.X ^ i :=
  HGM.ReversibleDihedral.infiniteAction_r S.X S.E S.E_mul_E S.E_mul_X_zpow i

@[simp] theorem dihedralAction_sr (i : ℤ) :
    S.dihedralAction (sr i) = S.E * S.X ^ i :=
  HGM.ReversibleDihedral.infiniteAction_sr S.X S.E S.E_mul_E S.E_mul_X_zpow i

@[simp] theorem dihedralAction_r_one : S.dihedralAction (r 1) = S.X := by simp

@[simp] theorem dihedralAction_sr_zero : S.dihedralAction (sr 0) = S.E := by simp

@[simp] theorem dihedralAction_sr_one : S.dihedralAction (sr 1) = S.E * S.X := by simp

/-- The distinguished point is semi-invariant under the actual reflection. -/
theorem dihedral_reflection_e : S.dihedralAction (sr 0) S.e = S.ν • S.e := by
  rw [S.dihedralAction_sr_zero, S.E_e]

/-- The observable is anti-invariant under the reflection `EX`. -/
theorem c_E_X (v : V) : S.c (S.E (S.X v)) = -S.c v := by
  rw [S.c_E, S.X.symm_apply_apply]

theorem dihedral_observable_reflection (v : V) :
    S.c (S.dihedralAction (sr 1) v) = -S.c v := by
  rw [S.dihedralAction_sr_one, LinearEquiv.mul_apply, S.c_E_X]

/-- Exact factorization through the canonical quotient `D∞ → D_n`. -/
theorem dihedralAction_factor_iff (n : ℕ) :
    (∃ f : DihedralGroup n →* (V ≃ₗ[ℝ] V),
      f.comp (HGM.ReversibleDihedral.quotient n) = S.dihedralAction) ↔ S.X ^ n = 1 :=
  HGM.ReversibleDihedral.exists_factor_iff_pow_eq_one S.X S.E S.E_mul_E S.E_mul_X_zpow n

/-- The prose assertion: the action factors through a finite dihedral group
if and only if the shift has finite order. -/
theorem dihedralAction_factorsThroughFinite_iff :
    HGM.ReversibleDihedral.FactorsThroughFinite S.dihedralAction ↔ IsOfFinOrder S.X :=
  HGM.ReversibleDihedral.infiniteAction_factorsThroughFinite_iff
    S.X S.E S.E_mul_E S.E_mul_X_zpow

/-- A concrete finite factor uses exactly the order of the shift. -/
theorem dihedralAction_factor_orderOf (hX : IsOfFinOrder S.X) :
    0 < orderOf S.X ∧
      ∃ f : DihedralGroup (orderOf S.X) →* (V ≃ₗ[ℝ] V),
        f.comp (HGM.ReversibleDihedral.quotient (orderOf S.X)) = S.dihedralAction :=
  HGM.ReversibleDihedral.factor_orderOf S.X S.E S.E_mul_E S.E_mul_X_zpow hX

end HGM.RankOneSystem
