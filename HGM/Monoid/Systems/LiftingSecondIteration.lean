import HGM.Monoid.Systems.LiftingTransport
import Mathlib.Analysis.Normed.Module.Basic

/-! # Arbitrarily many literal second lifts -/

noncomputable section

namespace HGM.Reversible

variable (V : Type*)

def SecondLiftSpace : ℕ → Type _
  | 0 => V
  | n+1 => SecondLiftSpace n × ℝ

instance secondLiftSpaceAddCommGroup [AddCommGroup V] :
    (n : ℕ) → AddCommGroup (SecondLiftSpace V n)
  | 0 => inferInstanceAs (AddCommGroup V)
  | n+1 => by
      letI := secondLiftSpaceAddCommGroup n
      exact inferInstanceAs (AddCommGroup (SecondLiftSpace V n × ℝ))

instance secondLiftSpaceModule [AddCommGroup V] [Module ℝ V] :
    (n : ℕ) → Module ℝ (SecondLiftSpace V n)
  | 0 => inferInstanceAs (Module ℝ V)
  | n+1 => by
      letI := secondLiftSpaceModule n
      exact inferInstanceAs (Module ℝ (SecondLiftSpace V n × ℝ))

instance secondLiftSpaceFiniteDimensional [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] : (n : ℕ) → FiniteDimensional ℝ (SecondLiftSpace V n)
  | 0 => inferInstanceAs (FiniteDimensional ℝ V)
  | n+1 => by
      letI := secondLiftSpaceFiniteDimensional n
      exact inferInstanceAs (FiniteDimensional ℝ (SecondLiftSpace V n × ℝ))

instance secondLiftSpaceNormedAddCommGroup [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) : NormedAddCommGroup (SecondLiftSpace V n) :=
  NormedAddCommGroup.induced _ _ (Module.finBasis ℝ (SecondLiftSpace V n)).equivFun
    (Module.finBasis ℝ (SecondLiftSpace V n)).equivFun.injective

instance secondLiftSpaceNormedSpace [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) : NormedSpace ℝ (SecondLiftSpace V n) :=
  NormedSpace.induced ℝ _ _ (Module.finBasis ℝ (SecondLiftSpace V n)).equivFun

variable {V} [AddCommGroup V] [Module ℝ V]

def iteratedSecondLift (S : System V) : (n : ℕ) → System (SecondLiftSpace V n)
  | 0 => S
  | n+1 => secondLift (iteratedSecondLift S n)

@[simp] theorem iteratedSecondLift_zero (S : System V) : iteratedSecondLift S 0 = S := rfl

@[simp] theorem iteratedSecondLift_succ (S : System V) (n : ℕ) :
    iteratedSecondLift S (n+1) = secondLift (iteratedSecondLift S n) := rfl

theorem iteratedSecondLift_standing [FiniteDimensional ℝ V] (S : System V)
    (hS : Standing S) (n : ℕ) : Standing (iteratedSecondLift S n) := by
  induction n with
  | zero => exact hS
  | succ n ih => exact secondLift_standing _ ih

theorem iteratedSecondLift_reduced [FiniteDimensional ℝ V] (S : System V)
    (hS : Standing S) (n : ℕ) : Reduced (iteratedSecondLift S n) :=
  (iteratedSecondLift_standing S hS n).reduced

theorem secondLiftSpace_finrank [FiniteDimensional ℝ V] (n : ℕ) :
    Module.finrank ℝ (SecondLiftSpace V n) = Module.finrank ℝ V + n := by
  induction n with
  | zero => simp [SecondLiftSpace]
  | succ n ih =>
      change Module.finrank ℝ (SecondLiftSpace V n × ℝ) = Module.finrank ℝ V + (n+1)
      rw [Module.finrank_prod, Module.finrank_self, ih]
      omega

end HGM.Reversible
