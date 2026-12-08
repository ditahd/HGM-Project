import HGM.Monoid.Systems.Lifting
import Mathlib.Analysis.Normed.Module.Basic

/-! # Arbitrarily many literal first lifts

The carrier records each additional scalar coordinate.  Standing hypotheses
are preserved at each stage, and every stage has precisely the expected
dimension, before any quotient is taken.
-/

noncomputable section

namespace HGM.Reversible

variable (V : Type*)

/-- The state space after `n` first lifts. -/
def FirstLiftSpace : ℕ → Type _
  | 0 => V
  | n+1 => ℝ × FirstLiftSpace n

instance firstLiftSpaceAddCommGroup [AddCommGroup V] :
    (n : ℕ) → AddCommGroup (FirstLiftSpace V n)
  | 0 => inferInstanceAs (AddCommGroup V)
  | n+1 => by
      letI := firstLiftSpaceAddCommGroup n
      exact inferInstanceAs (AddCommGroup (ℝ × FirstLiftSpace V n))

instance firstLiftSpaceModule [AddCommGroup V] [Module ℝ V] :
    (n : ℕ) → Module ℝ (FirstLiftSpace V n)
  | 0 => inferInstanceAs (Module ℝ V)
  | n+1 => by
      letI := firstLiftSpaceModule n
      exact inferInstanceAs (Module ℝ (ℝ × FirstLiftSpace V n))

instance firstLiftSpaceFiniteDimensional [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] : (n : ℕ) → FiniteDimensional ℝ (FirstLiftSpace V n)
  | 0 => inferInstanceAs (FiniteDimensional ℝ V)
  | n+1 => by
      letI := firstLiftSpaceFiniteDimensional n
      exact inferInstanceAs (FiniteDimensional ℝ (ℝ × FirstLiftSpace V n))

/-- An induced norm preserves the previously defined algebraic operations,
also at a symbolic iteration index. -/
instance firstLiftSpaceNormedAddCommGroup [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) : NormedAddCommGroup (FirstLiftSpace V n) :=
  NormedAddCommGroup.induced _ _ (Module.finBasis ℝ (FirstLiftSpace V n)).equivFun
    (Module.finBasis ℝ (FirstLiftSpace V n)).equivFun.injective

instance firstLiftSpaceNormedSpace [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) : NormedSpace ℝ (FirstLiftSpace V n) :=
  NormedSpace.induced ℝ _ _ (Module.finBasis ℝ (FirstLiftSpace V n)).equivFun

variable {V} [AddCommGroup V] [Module ℝ V]

/-- The actual iterated full coupled systems. -/
def iteratedFirstLift (S : System V) : (n : ℕ) → System (FirstLiftSpace V n)
  | 0 => S
  | n+1 => firstLift (iteratedFirstLift S n)

@[simp] theorem iteratedFirstLift_zero (S : System V) : iteratedFirstLift S 0 = S := rfl

@[simp] theorem iteratedFirstLift_succ (S : System V) (n : ℕ) :
    iteratedFirstLift S (n+1) = firstLift (iteratedFirstLift S n) := rfl

theorem iteratedFirstLift_standing [FiniteDimensional ℝ V] (S : System V)
    (hS : Standing S) (n : ℕ) : Standing (iteratedFirstLift S n) := by
  induction n with
  | zero => exact hS
  | succ n ih => exact firstLift_standing _ ih

theorem iteratedFirstLift_reduced [FiniteDimensional ℝ V] (S : System V)
    (hS : Standing S) (n : ℕ) : Reduced (iteratedFirstLift S n) :=
  (iteratedFirstLift_standing S hS n).reduced

theorem firstLiftSpace_finrank [FiniteDimensional ℝ V] (n : ℕ) :
    Module.finrank ℝ (FirstLiftSpace V n) = Module.finrank ℝ V + n := by
  induction n with
  | zero => simp [FirstLiftSpace]
  | succ n ih =>
      change Module.finrank ℝ (ℝ × FirstLiftSpace V n) = Module.finrank ℝ V + (n+1)
      rw [Module.finrank_prod, Module.finrank_self, ih]
      omega

end HGM.Reversible
