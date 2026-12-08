import HGM.Core.Reversible.Duality
import HGM.Core.Model.Basic
import HGM.Core.Reversible.SequenceSeries

/-!
# The canonical dual observation

The formula in `lem:dual-data` (a) is evaluated on the actual generating
numerator of the bilateral sequence model. The abstract algebra and cone
transport are in `HGM.Duality`.
-/

noncomputable section

namespace HGM.Triple

open Polynomial

/-- Evaluation at one of the distinguished numerator, in the normalization
used by `lem:dual-data`. -/
theorem responseNumerator_eval_one (T : Triple) :
    2 * T.responseNumerator.eval 1 = T.nu * T.f.eval (-1) := by
  have h := congrArg (fun P : ℝ[X] => P.eval 1) T.responseNumerator_mul
  simpa only [eval_mul, eval_add, eval_one, eval_X, eval_C, eval_comp, eval_neg,
    one_add_one_eq_two] using h

/-- The normalized `X`-invariant form `c*(a)=2ν â(1)/f(-1)` from
`lem:dual-data`. -/
def dualObservation (T : Triple) : Module.Dual ℝ T.ModelSpace :=
  ((2 * T.nu) / T.f.eval (-1)) • Sequence.numeratorEval T.d T.delta.coeff 1

@[simp] theorem dualObservation_apply (T : Triple) (a : T.ModelSpace) :
    T.dualObservation a = (2 * T.nu / T.f.eval (-1)) *
      (Sequence.numerator T.d T.delta.coeff a : ℝ[X]).eval 1 := rfl

/-- The normalization `c*(e)=1` in `lem:dual-data` (a). -/
@[simp] theorem dualObservation_e (T : Triple) : T.dualObservation T.e = 1 := by
  rw [dualObservation_apply, T.numerator_e]
  change (2 * T.nu / T.f.eval (-1)) * T.responseNumerator.eval 1 = 1
  have hν : T.nu * T.nu = 1 := by nlinarith [T.nu_sq]
  calc
    (2 * T.nu / T.f.eval (-1)) * T.responseNumerator.eval 1 =
        (T.nu * (2 * T.responseNumerator.eval 1)) / T.f.eval (-1) := by ring
    _ = (T.nu * (T.nu * T.f.eval (-1))) / T.f.eval (-1) := by
      rw [T.responseNumerator_eval_one]
    _ = 1 := by
      rw [← mul_assoc, hν, one_mul, div_self T.f_eval_neg_one_ne_zero]

/-- The reversing identity `c*E=νc*` in `lem:dual-data` (a). -/
@[simp] theorem dualObservation_E (T : Triple) (a : T.ModelSpace) :
    T.dualObservation (T.modelE a) = T.nu * T.dualObservation a := by
  change (2 * T.nu / T.f.eval (-1)) *
      Sequence.numeratorEval T.d T.delta.coeff 1 (T.modelE a) =
    T.nu * ((2 * T.nu / T.f.eval (-1)) * Sequence.numeratorEval T.d T.delta.coeff 1 a)
  rw [modelE, Sequence.numeratorEval_reversal_one T.d T.delta.coeff T.dimension_pos T.nu
    (by nlinarith [T.nu_sq]) (fun _ hi => T.delta_coeff_reciprocity hi)]
  ring

/-- The fixed denominator vanishes at one exactly in the admissible case. -/
@[simp] theorem delta_eval_one (T : Triple) (ha : T.Admissible) : T.delta.eval 1 = 0 := by
  simpa only [delta, eval_comp, eval_neg, eval_X] using T.g_eval_neg_one ha

/-- The invariant-observation identity `c*X=c*` in `lem:dual-data` (a). -/
@[simp] theorem dualObservation_X (T : Triple) (ha : T.Admissible) (a : T.ModelSpace) :
    T.dualObservation (T.modelX a) = T.dualObservation a := by
  change (2 * T.nu / T.f.eval (-1)) *
      Sequence.numeratorEval T.d T.delta.coeff 1 (T.modelX a) =
    (2 * T.nu / T.f.eval (-1)) * Sequence.numeratorEval T.d T.delta.coeff 1 a
  rw [modelX, Sequence.numeratorEval_shift_one T.delta T.d
    T.delta_natDegree.le (T.delta_eval_one ha)]

/-- The canonical starred rank-one system of `lem:dual-data` (b), realized
on the original bilateral recurrence space. -/
def starredSystem (T : Triple) (ha : T.Admissible) : RankOneSystem T.ModelSpace :=
  Duality.dualSystem T.system T.dualObservation
    (T.dualObservation_X ha) T.dualObservation_e T.dualObservation_E

@[simp] theorem starredSystem_X (T : Triple) (ha : T.Admissible) :
    (T.starredSystem ha).X = T.system.A := rfl

@[simp] theorem starredSystem_E (T : Triple) (ha : T.Admissible) (a : T.ModelSpace) :
    (T.starredSystem ha).E a = T.nu • T.system.U (T.modelE a) := rfl

@[simp] theorem starredSystem_U (T : Triple) (ha : T.Admissible) (a : T.ModelSpace) :
    (T.starredSystem ha).U a = T.system.U.symm a :=
  Duality.dualSystem_U T.system T.dualObservation
    (T.dualObservation_X ha) T.dualObservation_e T.dualObservation_E a

@[simp] theorem starredSystem_A (T : Triple) (ha : T.Admissible) (a : T.ModelSpace) :
    (T.starredSystem ha).A a = T.modelX a :=
  Duality.dualSystem_A T.system T.dualObservation
    (T.dualObservation_X ha) T.dualObservation_e T.dualObservation_E a

@[simp] theorem starredSystem_φ (T : Triple) (ha : T.Admissible) (a : T.ModelSpace) :
    (T.starredSystem ha).φ a = -T.nu * T.system.φ a :=
  Duality.dualSystem_φ T.system T.dualObservation
    (T.dualObservation_X ha) T.dualObservation_e T.dualObservation_E a

end HGM.Triple
