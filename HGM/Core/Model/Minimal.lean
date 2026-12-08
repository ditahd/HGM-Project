import HGM.Core.Model.Basic
import HGM.Core.Reversible.Observation
import HGM.Core.Model.Companion

/-! # Observability and reachability of the canonical sequence model -/

noncomputable section

namespace HGM.RankOneSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Cyclicity for `B=-X` implies reachability under the bilateral shift. -/
theorem reachable_eq_top_of_B_cyclic (S : HGM.RankOneSystem V)
    (hcyc : Companion.Cyclic S.B.toLinearMap S.e) : S.reachable = ⊤ := by
  apply Companion.eq_top_of_cyclic hcyc
  · intro a ha
    change -S.X a ∈ S.reachable
    exact S.reachable.neg_mem (S.X_mem_reachable ha)
  · exact S.e_mem_reachable

end HGM.RankOneSystem

namespace HGM.Triple

/-- For the canonical state space, bilateral observation is the sequence itself. -/
theorem system_observation (T : HGM.Triple) (a : T.ModelSpace) :
    T.system.observation a = a := by
  ext n
  change ((Sequence.shift T.d T.delta.coeff ^ n) a) 0 = a n
  simp only [Sequence.shift_zpow_apply, zero_add]

/-- The genuine sequence realization has no invisible states. -/
theorem system_observable (T : HGM.Triple) : T.system.invisible = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro a ha
  apply Subtype.ext
  have hh : T.system.observation a = 0 := ha
  rwa [T.system_observation] at hh

/-- The actual distinguished response generates the entire canonical sequence space. -/
theorem system_reachable (T : HGM.Triple) : T.system.reachable = ⊤ :=
  T.system.reachable_eq_top_of_B_cyclic T.model_cyclic_A_B.2

/-- The canonical observed reachable realization is exactly the prescribed
recurrence submodule of bilateral sequences. -/
theorem system_observedReachable (T : HGM.Triple) :
    T.system.observedReachable = Sequence.space T.d T.delta.coeff := by
  ext a
  rw [RankOneSystem.mem_observedReachable]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [T.system_observation]
    exact v.property
  · intro ha
    refine ⟨⟨a, ha⟩, ?_, ?_⟩
    · rw [T.system_reachable]
      exact Submodule.mem_top
    · exact T.system_observation ⟨a, ha⟩

end HGM.Triple
