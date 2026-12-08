import HGM.Core.Model.SignatureGeneral
import HGM.Core.Signature.RealComplexification

/-!
# The full signature lemma for the actual real canonical form

The intrinsic indices of the real manuscript form `Q_d` are identified with
those of its genuine Hermitian extension. The checked repeated-root formula,
finite adjacent-sign rule, block classification, and `p=1` calculation then
give the real signature statement without an additional signature premise.
-/

noncomputable section

namespace HGM.Triple

/-- The actual Hermitian extension has exactly the intrinsic positive and
negative indices of the manuscript's real `Q_d`. -/
theorem signature_real_indices (T : HGM.Triple) (hodd : Odd T.d) :
    HGM.SignatureInertia.positiveIndex T.signatureForm =
        HGM.realPositiveIndex T.orthogonalForm ∧
      HGM.SignatureInertia.negativeIndex T.signatureForm =
        HGM.Core.SignatureReal.realNegativeIndex T.orthogonalForm := by
  exact HGM.Core.SignatureReal.gramComplexForm_inertia T.orthogonalForm
    (T.system.orthogonalForm_symmetric T.modelLaurentCyclic (T.system_sign_odd hodd))
    T.modelBasis

end HGM.Triple

namespace HGM.BlockConverse.RootAngles

variable {T : HGM.Triple} (R : HGM.BlockConverse.RootAngles T)

include R

/-- The full formula of `lem:signature`, including arbitrary repeated roots
of either color, for the actual real canonical form. -/
theorem real_signature_formula (hodd : Odd T.d) :
    |(HGM.realPositiveIndex T.orthogonalForm : ℤ) -
        HGM.Core.SignatureReal.realNegativeIndex T.orthogonalForm| = |R.signedSum| := by
  obtain ⟨hp, hn⟩ := T.signature_real_indices hodd
  simpa only [hp, hn] using R.signature_formula hodd

/-- Both directions of part (a), expressed with the genuine intrinsic
signature of the real canonical form. -/
theorem isHyperbolicBlock_iff_real_signature (hodd : Odd T.d) (hd : 3 ≤ T.d)
    (hadm : T.Admissible) :
    HGM.Blocks.IsHyperbolicBlock T ↔
      |(HGM.realPositiveIndex T.orthogonalForm : ℤ) -
        HGM.Core.SignatureReal.realNegativeIndex T.orthogonalForm| = (T.d : ℤ) - 2 := by
  rw [R.real_signature_formula hodd]
  exact R.isHyperbolicBlock_iff hodd hd hadm

/-- Part (b) of the signature lemma for the actual real form. -/
theorem real_signature_difference_of_p_one (hodd : Odd T.d) (hpone : T.p.poly = 1) :
    |(HGM.realPositiveIndex T.orthogonalForm : ℤ) -
        HGM.Core.SignatureReal.realNegativeIndex T.orthogonalForm| = 1 := by
  obtain ⟨hp, hn⟩ := T.signature_real_indices hodd
  simpa only [hp, hn] using R.signature_difference_of_p_one hodd hpone

end HGM.BlockConverse.RootAngles

namespace HGM.Triple

/-- The original unit-circle core polynomial hypotheses supply the complete source
lists, so the signature classification requires no additional root data. -/
theorem isHyperbolicBlock_iff_real_signature (T : HGM.Triple)
    (hodd : Odd T.d) (hd : 3 ≤ T.d) (hadm : T.Admissible)
    (hp : HGM.UnitCircle.UnitCircleRoots T.p.poly)
    (hq : HGM.UnitCircle.UnitCircleRoots T.q.poly) :
    HGM.Blocks.IsHyperbolicBlock T ↔
      |(HGM.realPositiveIndex T.orthogonalForm : ℤ) -
        HGM.Core.SignatureReal.realNegativeIndex T.orthogonalForm| = (T.d : ℤ) - 2 := by
  obtain ⟨R⟩ := T.exists_signature_rootAngles hp hq
  exact R.isHyperbolicBlock_iff_real_signature hodd hd hadm

/-- The original `p=1` assertion with only the remaining unit-circle core polynomial
hypothesis, specialized to the actual real recurrence form. -/
theorem real_signature_difference_of_p_one (T : HGM.Triple) (hodd : Odd T.d)
    (hpone : T.p.poly = 1) (hq : HGM.UnitCircle.UnitCircleRoots T.q.poly) :
    |(HGM.realPositiveIndex T.orthogonalForm : ℤ) -
        HGM.Core.SignatureReal.realNegativeIndex T.orthogonalForm| = 1 := by
  have hp : HGM.UnitCircle.UnitCircleRoots T.p.poly := by
    intro z hz
    simp [hpone] at hz
  obtain ⟨R⟩ := T.exists_signature_rootAngles hp hq
  exact R.real_signature_difference_of_p_one hodd hpone

end HGM.Triple
