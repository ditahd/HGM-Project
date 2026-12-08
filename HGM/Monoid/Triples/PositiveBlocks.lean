import HGM.Core.Model.BlockSignature
import HGM.Core.Model.Lorentz
import HGM.Core.Signature.RealLorentz
import HGM.Core.Signature.RealComplexification

/-!
# Positivity of every actual hyperbolic block

The canonical form's checked complex inertia calculation is transferred to
its intrinsic real indices. The real Lorentz normal form then supplies the
signature hypothesis of `prop:lorentz`, whose cone theorem proves `cor:blocks`.
Both endpoint multiplicities are included in the block signature theorem.
-/

noncomputable section

open Module LinearMap

namespace HGM.PositiveBlocks

private theorem form_symm (T : HGM.Triple) (hodd : Odd T.d) :
    T.orthogonalForm.IsSymm :=
  T.system.orthogonalForm_symmetric T.modelLaurentCyclic (T.system_sign_odd hodd)

private theorem form_nondegenerate (T : HGM.Triple) : T.orthogonalForm.Nondegenerate := by
  obtain ⟨_, hirred, hAB⟩ := T.system.invariantForm_data_of_coprime_charpoly
    T.model_charpoly_coprime
  exact T.system.orthogonalForm_nondegenerate T.modelLaurentCyclic hirred hAB

/-- Nondegeneracy makes the actual canonical complex inertia indices partition
its full dimension. -/
theorem inertia_sum (T : HGM.Triple) (hodd : Odd T.d) :
    SignatureInertia.positiveIndex T.signatureForm +
      SignatureInertia.negativeIndex T.signatureForm = T.d := by
  have h := SignatureMatrixInertia.inertia_sum_of_isHermitian
    (SignatureComplexification.complexMatrix (T.signatureMomentMatrix T.d))
    (T.complex_signatureMomentMatrix_hermitian T.d)
    (SignatureComplexification.complexMatrix_det_ne_zero _
      (T.signatureMomentMatrix_det_ne_zero hodd))
  change SignatureInertia.positiveIndex (T.signatureMomentForm T.d) +
    SignatureInertia.negativeIndex (T.signatureMomentForm T.d) =
      Fintype.card (Fin T.d) at h
  obtain ⟨hp, hn⟩ := T.signatureMomentForm_indices hodd
  simpa only [hp, hn, Fintype.card_fin] using h

/-- The actual canonical Hermitian extension has the intrinsic real inertia
of the manuscript's real form, in its actual model basis. -/
theorem real_inertia (T : HGM.Triple) (hodd : Odd T.d) :
    SignatureInertia.positiveIndex T.signatureForm = HGM.realPositiveIndex T.orthogonalForm ∧
      SignatureInertia.negativeIndex T.signatureForm =
        HGM.Core.SignatureReal.realNegativeIndex T.orthogonalForm := by
  exact HGM.Core.SignatureReal.gramComplexForm_inertia T.orthogonalForm
    (form_symm T hodd) T.modelBasis

end HGM.PositiveBlocks

namespace HGM.Blocks.IsHyperbolicBlock

variable {T : HGM.Triple} (hblock : HGM.Blocks.IsHyperbolicBlock T)

include hblock

/-- Absolute inertia difference `d-2` forces one of the actual complex indices
to equal one. -/
theorem unit_index :
    SignatureInertia.positiveIndex T.signatureForm = 1 ∨
      SignatureInertia.negativeIndex T.signatureForm = 1 := by
  have hsum := PositiveBlocks.inertia_sum T hblock.dimension_odd
  have hdiff := hblock.signature_difference
  rcases le_total (SignatureInertia.positiveIndex T.signatureForm : ℤ)
      (SignatureInertia.negativeIndex T.signatureForm : ℤ) with hle | hle
  · have hnonpos : (SignatureInertia.positiveIndex T.signatureForm : ℤ) -
        SignatureInertia.negativeIndex T.signatureForm ≤ 0 := by omega
    rw [abs_of_nonpos hnonpos] at hdiff
    left
    omega
  · have hnonneg : 0 ≤ (SignatureInertia.positiveIndex T.signatureForm : ℤ) -
        SignatureInertia.negativeIndex T.signatureForm := by omega
    rw [abs_of_nonneg hnonneg] at hdiff
    right
    omega

/-- Every block has an actual real Lorentz normal form, before choosing its
canonical positive normalization. -/
theorem lorentz_signature : T.HasLorentzSignature 1 ∨ T.HasLorentzSignature (-1) := by
  have hsymm := PositiveBlocks.form_symm T hblock.dimension_odd
  have hnd := PositiveBlocks.form_nondegenerate T
  obtain ⟨hp, hn⟩ := PositiveBlocks.real_inertia T hblock.dimension_odd
  rcases hblock.unit_index with hpos | hneg
  · left
    have hreal : HGM.realPositiveIndex T.orthogonalForm = 1 := hp.symm.trans hpos
    have h := HGM.Core.SignatureReal.exists_lorentz_normal_form
      T.orthogonalForm hsymm hnd hreal
    rw [T.model_finrank] at h
    simpa only [HGM.Triple.HasLorentzSignature, HGM.Triple.LorentzSpatial,
      T.model_finrank, one_mul] using h
  · right
    have hreal : HGM.Core.SignatureReal.realNegativeIndex T.orthogonalForm = 1 :=
      hn.symm.trans hneg
    have h := HGM.Core.SignatureReal.exists_negative_lorentz_normal_form
      T.orthogonalForm hsymm hnd hreal
    rw [T.model_finrank] at h
    simpa only [HGM.Triple.HasLorentzSignature, HGM.Triple.LorentzSpatial,
      T.model_finrank, neg_one_mul] using h

/-- The canonical form of an actual hyperbolic block has normalized Lorentzian
signature, and the triple is positive. -/
theorem lorentzian_and_positive : T.Lorentzian ∧ T.Positive := by
  have hunit : T.UnitCircle := ⟨hblock.p_unitCircleRoots, hblock.q_unitCircleRoots⟩
  have h := T.lorentz hblock.admissible hblock.dimension_odd
    hblock.dimension_ge_three hunit hblock.lorentz_signature
  exact ⟨h.1, h.2.1⟩

/-- Every hyperbolic block is Lorentzian, including both triple endpoints. -/
theorem lorentzian : T.Lorentzian := hblock.lorentzian_and_positive.1

/-- `cor:blocks`: every actual hyperbolic block is positive and admissible. -/
theorem positiveAdmissible : T.PositiveAdmissible := by
  rcases hblock.lorentzian_and_positive.2 with hp | hb
  · exact hp
  · have ha := hblock.admissible
    have hbase := hb.1
    change 0 < T.kappa2 at ha
    change T.kappa2 = 0 at hbase
    omega

/-- The original positivity predicate also holds for every block. -/
theorem positive : T.Positive := Or.inl hblock.positiveAdmissible

end HGM.Blocks.IsHyperbolicBlock

namespace HGM.Blocks.AngleBlock

/-- The explicit angle-block triple satisfies `cor:blocks` unconditionally. -/
theorem toTriple_positiveAdmissible {s : ℕ} (B : HGM.Blocks.AngleBlock s) :
    B.toTriple.PositiveAdmissible := B.toTriple_isHyperbolicBlock.positiveAdmissible

end HGM.Blocks.AngleBlock
