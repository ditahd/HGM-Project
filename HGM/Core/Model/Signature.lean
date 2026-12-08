import HGM.Core.Model.Form
import HGM.Core.Blocks.Roots
import HGM.Core.Blocks.Triples
import HGM.Core.Signature.Basic
import HGM.Core.Signature.RootPhases
import HGM.Core.Signature.Complexification
import HGM.Core.Signature.MatrixInertia

/-!
# The canonical model's simple-root signature calculation

All operators and forms are the actual recurrence model in its initial-value
basis. This file is an intermediate simple-first-root integration for
`lem:signature`; it does not assert the repeated-root or real-signature transfer.
-/

noncomputable section

open Module LinearMap Polynomial Matrix Finset

namespace HGM.Triple

/-- Canonical complex coordinates, obtained from the actual model basis. -/
abbrev SignatureSpace (T : Triple) := Fin T.d → ℂ

/-- Inclusion of real recurrence vectors in these complex coordinates. -/
def signatureCast (T : Triple) (v : T.ModelSpace) : T.SignatureSpace :=
  fun i => (T.modelBasis.repr v i : ℂ)

/-- Scalar extension of an actual model operator in its fixed real basis. -/
def signatureOperator (T : Triple) (f : T.ModelSpace →ₗ[ℝ] T.ModelSpace) :
    T.SignatureSpace →ₗ[ℂ] T.SignatureSpace :=
  (LinearMap.toMatrix T.modelBasis T.modelBasis f |>.map Complex.ofRealHom).toLin'

def signatureA (T : Triple) := T.signatureOperator T.system.A.toLinearMap
def signatureB (T : Triple) := T.signatureOperator T.system.B.toLinearMap
def signatureSeed (T : Triple) : T.SignatureSpace := T.signatureCast T.e

/-- The Gram matrix of the manuscript's actual real form `Q_d`. -/
def signatureGram (T : Triple) : Matrix (Fin T.d) (Fin T.d) ℝ :=
  LinearMap.toMatrix₂ T.modelBasis T.modelBasis T.orthogonalForm

/-- The actual Hermitian extension of `Q_d`, in canonical coordinates. -/
def signatureForm (T : Triple) : Signature.ComplexForm T.SignatureSpace :=
  SignatureComplexification.complexForm T.signatureGram

@[simp] theorem signatureCast_basis (T : Triple) (j : Fin T.d) :
    T.signatureCast (T.modelBasis j) = Pi.single j 1 := by
  ext i
  by_cases h : j = i <;> simp [signatureCast, Pi.single_apply, h]

theorem signatureOperator_cast (T : Triple)
    (f : T.ModelSpace →ₗ[ℝ] T.ModelSpace) (v : T.ModelSpace) :
    T.signatureOperator f (T.signatureCast v) = T.signatureCast (f v) := by
  ext i
  change ((LinearMap.toMatrix T.modelBasis T.modelBasis f).map Complex.ofRealHom *ᵥ
    (Complex.ofRealHom ∘ T.modelBasis.repr v)) i = _
  rw [← RingHom.map_mulVec, LinearMap.toMatrix_mulVec_repr]
  rfl

/-- Restriction to the genuine real model is exactly `Q_d`. -/
theorem signatureForm_cast (T : Triple) (v w : T.ModelSpace) :
    T.signatureForm (T.signatureCast v) (T.signatureCast w) =
      (T.orthogonalForm v w : ℂ) := by
  change SignatureComplexification.complexForm T.signatureGram
    (fun i => (T.modelBasis.repr v i : ℂ))
    (fun i => (T.modelBasis.repr w i : ℂ)) = _
  rw [SignatureComplexification.complexForm_real_bilinear, Matrix.toLinearMap₂'_apply']
  congr 1
  simpa only [Function.comp_def, RingHom.id_apply] using
    (apply_eq_dotProduct_toMatrix₂_mulVec T.modelBasis T.modelBasis
      T.orthogonalForm v w).symm

theorem signatureGram_symm (T : Triple) (hodd : Odd T.d) : T.signatureGram.IsSymm := by
  ext i j
  simp only [signatureGram, Matrix.transpose_apply, LinearMap.toMatrix₂_apply]
  exact (T.system.orthogonalForm_symmetric T.modelLaurentCyclic
    (T.system_sign_odd hodd)).eq (T.modelBasis j) (T.modelBasis i)

theorem signatureForm_symm (T : Triple) (hodd : Odd T.d) : T.signatureForm.IsSymm :=
  SignatureComplexification.complexForm_isSymm _ (T.signatureGram_symm hodd)

theorem signatureForm_nondegenerate (T : Triple) : T.signatureForm.Nondegenerate := by
  obtain ⟨_, hirred, hAB⟩ := T.system.invariantForm_data_of_coprime_charpoly
    T.model_charpoly_coprime
  have hnd := T.system.orthogonalForm_nondegenerate T.modelLaurentCyclic hirred hAB
  apply SignatureComplexification.complexForm_nondegenerate
  exact (LinearMap.nondegenerate_iff_det_ne_zero T.modelBasis).mp hnd

/-- Invariance of the actual real form gives its exact matrix congruence. -/
theorem signatureGram_operator (T : Triple) (f : T.ModelSpace →ₗ[ℝ] T.ModelSpace)
    (hf : ∀ v w, T.orthogonalForm (f v) (f w) = T.orthogonalForm v w) :
    (LinearMap.toMatrix T.modelBasis T.modelBasis f).transpose * T.signatureGram *
      LinearMap.toMatrix T.modelBasis T.modelBasis f = T.signatureGram := by
  have hform : T.orthogonalForm.compl₁₂ f f = T.orthogonalForm := by
    ext v w
    exact hf v w
  have hm := congrArg (LinearMap.toMatrix₂ T.modelBasis T.modelBasis) hform
  rw [LinearMap.toMatrix₂_compl₁₂ T.modelBasis T.modelBasis T.modelBasis T.modelBasis] at hm
  exact hm

theorem signatureForm_A (T : Triple) (x y : T.SignatureSpace) :
    T.signatureForm (T.signatureA x) (T.signatureA y) = T.signatureForm x y := by
  exact SignatureComplexification.complexForm_invariant _ _
    (T.signatureGram_operator T.system.A.toLinearMap
      (T.system.orthogonalForm_A T.modelLaurentCyclic)) x y

@[simp] theorem signatureA_charpoly (T : Triple) :
    T.signatureA.charpoly = T.f.map Complex.ofRealHom := by
  rw [signatureA, signatureOperator, Matrix.charpoly_toLin', Matrix.charpoly_map,
    LinearMap.charpoly_toMatrix, T.model_A_charpoly]

@[simp] theorem signatureB_charpoly (T : Triple) :
    T.signatureB.charpoly = T.g.map Complex.ofRealHom := by
  rw [signatureB, signatureOperator, Matrix.charpoly_toLin', Matrix.charpoly_map,
    LinearMap.charpoly_toMatrix, T.model_B_charpoly]

theorem signature_charpoly_coprime (T : Triple) :
    IsCoprime T.signatureA.charpoly T.signatureB.charpoly := by
  rw [signatureA_charpoly, signatureB_charpoly]
  exact T.f_g_coprime.map (Polynomial.mapRingHom Complex.ofRealHom)

/-- The reflection relation is derived from the canonical real system. -/
theorem signature_reflectedOperator (T : Triple) (hodd : Odd T.d) :
    Signature.reflectedOperator T.signatureForm T.signatureSeed T.signatureA = T.signatureB := by
  have hreal (v : T.ModelSpace) : T.system.B v = T.system.A v -
      T.orthogonalForm T.e (T.system.A v) • T.e := by
    rw [T.system.B_eq_U_symm_A, T.system.U_symm_apply, T.system_sign_odd hodd,
      T.orthogonalForm_e_left]
    simp [RankOneSystem.φ]
  apply (Pi.basisFun ℂ (Fin T.d)).ext
  intro j
  rw [Pi.basisFun_apply, ← T.signatureCast_basis j]
  simp only [Signature.reflectedOperator_apply, signatureA, signatureB,
    signatureOperator_cast, signatureSeed, signatureForm_cast]
  calc
    T.signatureCast (T.system.A (T.modelBasis j)) -
        (T.orthogonalForm T.e (T.system.A (T.modelBasis j)) : ℂ) • T.signatureCast T.e =
        T.signatureCast (T.system.A (T.modelBasis j) -
          T.orthogonalForm T.e (T.system.A (T.modelBasis j)) • T.e) := by
      ext i
      simp [signatureCast]
    _ = T.signatureCast (T.system.B (T.modelBasis j)) :=
      congrArg T.signatureCast (hreal (T.modelBasis j)).symm

/-- Complex cyclicity follows from the actual reflected pair and actual
coprime characteristic polynomials. -/
theorem signature_cyclic (T : Triple) (hodd : Odd T.d) :
    Companion.Cyclic T.signatureA T.signatureSeed := by
  apply (Companion.cyclic_and_irreducible_of_coprime_charpoly
    T.signatureA T.signatureB T.signatureSeed
    ((T.signatureForm T.signatureSeed).comp T.signatureA) ?_ T.signature_charpoly_coprime).1
  intro x
  have h := congrArg (fun F : T.SignatureSpace →ₗ[ℂ] T.SignatureSpace => F x)
    (T.signature_reflectedOperator hodd)
  simp only [Signature.reflectedOperator_apply] at h
  rw [← h]
  simp

/-- Complete spectral root lists in turns, with multiplicity. These are the
lists `θ/(2π)` from `lem:signature`; the second list may be permuted since
`countBelow` counts all indices. No form or signature statement is assumed. -/
structure SignatureRootAngles (T : Triple) where
  red : Fin T.d → ℝ
  blue : Fin T.d → ℝ
  red_mem : ∀ i, 0 ≤ red i ∧ red i < 1
  blue_mem : ∀ i, 0 ≤ blue i ∧ blue i < 1
  f_roots : T.f.map Complex.ofRealHom =
    ∏ i, (X - C (SignaturePhases.rootExp (red i)))
  g_roots : T.g.map Complex.ofRealHom =
    ∏ i, (X - C (SignaturePhases.rootExp (blue i)))

namespace SignatureRootAngles

/-- Cross-color separation is derived from the triple's coprimality. -/
theorem disjoint (T : Triple) (R : T.SignatureRootAngles) :
    ∀ i k, R.blue k ≠ R.red i := by
  intro i k hsame
  have hf : eval (SignaturePhases.rootExp (R.red i)) (T.f.map Complex.ofRealHom) = 0 := by
    rw [R.f_roots, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hg : eval (SignaturePhases.rootExp (R.red i)) (T.g.map Complex.ofRealHom) = 0 := by
    rw [R.g_roots, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hsame])
  rcases T.f_g_coprime.map (Polynomial.mapRingHom Complex.ofRealHom) with ⟨p, q, hpq⟩
  have hh := congrArg (eval (SignaturePhases.rootExp (R.red i))) hpq
  simp only [eval_add, eval_mul, Polynomial.coe_mapRingHom, hf, hg, mul_zero,
    add_zero, eval_one] at hh
  exact zero_ne_one hh

end SignatureRootAngles

/-- The exact simple-first-root signature formula for the Hermitian extension
of the actual canonical `Q_d`. This is an intermediate theorem, not the full
repeated-root statement `lem:signature` or a real-signature transfer. -/
theorem simple_signature_real (T : Triple) (hodd : Odd T.d)
    (R : T.SignatureRootAngles) (hstrict : StrictMono R.red) :
    |(SignatureInertia.positiveIndex T.signatureForm : ℝ) -
        SignatureInertia.negativeIndex T.signatureForm| =
      |∑ j, (Blocks.rootSign (j.val + 1) (Blocks.countBelow R.blue (R.red j)) : ℝ)| := by
  classical
  letI : Nonempty (Fin T.d) := ⟨⟨0, T.dimension_pos⟩⟩
  let a : Fin T.d → ℂ := fun i => SignaturePhases.rootExp (R.red i)
  have hinj : Function.Injective a := by
    intro i j hij
    apply hstrict.injective
    exact SignaturePhases.rootExp_injOn_Ico (R.red_mem i) (R.red_mem j) hij
  have ha (i : Fin T.d) : a i ≠ 0 := SignaturePhases.circleRoot_ne_zero _
  have hunit (i : Fin T.d) : star (a i) * a i = 1 :=
    SignaturePhases.star_rootExp_mul_self _
  have hcard : Fintype.card (Fin T.d) = Module.finrank ℂ T.SignatureSpace := by simp
  obtain ⟨e₀, he₀⟩ := Signature.exists_eigenbasis_of_charpoly T.signatureA a hinj hcard
    (T.signatureA_charpoly.trans R.f_roots)
  obtain ⟨e, he, hu⟩ := Signature.exists_normalized_eigenbasis T.signatureA e₀ a he₀
    T.signatureSeed (T.signature_cyclic hodd)
  have ho := Signature.eigenbasis_orthogonal T.signatureForm T.signatureA T.signatureForm_A
    e a he hunit hinj
  have hs := T.signatureForm_symm hodd
  have hw (j : Fin T.d) : T.signatureForm (e j) (e j) =
      SignaturePhases.residuePhase R.red R.blue *
        (SignatureSigns.sineRatio R.red R.blue j : ℂ) := by
    rw [Signature.reflectedOperator_diagonal_residue T.signatureForm T.signatureA e a he ho
      T.signatureSeed hu ha hinj j, T.signature_reflectedOperator hodd,
      T.signatureB_charpoly, R.g_roots, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact SignaturePhases.rootExp_quotient_eq_sineRatio R.red R.blue j
  have hr (j : Fin T.d) : SignatureSigns.sineRatio R.red R.blue j ≠ 0 :=
    SignatureSigns.sineRatio_ne_zero R.red R.blue j R.red_mem R.blue_mem hstrict (SignatureRootAngles.disjoint T R)
  have hreal (j : Fin T.d) : ((T.signatureForm (e j) (e j)).re : ℂ) =
      SignaturePhases.residuePhase R.red R.blue *
        (SignatureSigns.sineRatio R.red R.blue j : ℂ) :=
    (Signature.self_eq_re T.signatureForm hs (e j)).symm.trans (hw j)
  obtain ⟨c, hc, hcweights⟩ := Signature.real_scalar_of_real_residues
    (SignaturePhases.residuePhase R.red R.blue)
    (SignaturePhases.residuePhase_ne_zero R.red R.blue)
    (SignatureSigns.sineRatio R.red R.blue) (fun j => (T.signatureForm (e j) (e j)).re) hr hreal
  have hd := SignatureInertia.real_diagonal_of_complex T.signatureForm e
    (fun j => (T.signatureForm (e j) (e j)).re)
    (Signature.orthogonal_self_expansion T.signatureForm e ho hs)
  calc
    |(SignatureInertia.positiveIndex T.signatureForm : ℝ) -
        SignatureInertia.negativeIndex T.signatureForm| =
        |∑ j, Real.sign (SignatureSigns.sineRatio R.red R.blue j)| :=
      Signature.abs_inertia_difference_of_real_scalar T.signatureForm e _ _ hd c hc hcweights
    _ = _ := SignatureSigns.abs_sum_sineRatio_sign R.red R.blue R.red_mem R.blue_mem
      hstrict (SignatureRootAngles.disjoint T R)

/-- Integer-valued version, matching the manuscript's `|u-v|` convention. -/
theorem simple_signature (T : Triple) (hodd : Odd T.d)
    (R : T.SignatureRootAngles) (hstrict : StrictMono R.red) :
    |(SignatureInertia.positiveIndex T.signatureForm : ℤ) -
        SignatureInertia.negativeIndex T.signatureForm| =
      |∑ j, Blocks.rootSign (j.val + 1) (Blocks.countBelow R.blue (R.red j))| := by
  have h := T.simple_signature_real hodd R hstrict
  exact_mod_cast h

end HGM.Triple

namespace HGM.Blocks.AngleBlock

variable {s : ℕ} (B : HGM.Blocks.AngleBlock s)

private theorem rootExp_normalize (t : ℝ) :
    HGM.SignaturePhases.rootExp (t / (2 * Real.pi)) = HGM.Blocks.circleRoot t := by
  have hc : 2 * Real.pi ≠ 0 := ne_of_gt (mul_pos (by norm_num) Real.pi_pos)
  have ht : (2 * Real.pi) * (t / (2 * Real.pi)) = t := by field_simp
  change Complex.exp (((2 * Real.pi * (t / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) = _
  rw [ht]
  rfl

/-- The actual block factorization supplies complete canonical source angle
lists, including multiplicity at the endpoints. -/
def signatureRootAngles : B.toTriple.SignatureRootAngles where
  red j := B.sortedRedAngle j / (2 * Real.pi)
  blue j := B.blueListAngle j / (2 * Real.pi)
  red_mem j := by
    constructor
    · exact div_nonneg (B.redAngle_nonneg _) (mul_pos (by norm_num) Real.pi_pos).le
    · exact (div_lt_one (mul_pos (by norm_num) Real.pi_pos)).mpr (B.redAngle_lt_two_pi _)
  blue_mem j := by
    constructor
    · exact div_nonneg (B.blueAngle_pos _).le (mul_pos (by norm_num) Real.pi_pos).le
    · exact (div_lt_one (mul_pos (by norm_num) Real.pi_pos)).mpr (B.blueAngle_lt_two_pi _)
  f_roots := by
    rw [B.toTriple_f, B.f_map_complex_sorted]
    apply Finset.prod_congr rfl
    intro j _
    rw [rootExp_normalize]
  g_roots := by
    rw [B.toTriple_g, B.g_map_complex_list]
    apply Finset.prod_congr rfl
    intro j _
    rw [rootExp_normalize]

theorem signatureRootAngles_strict (hfirst : B.a B.first ≠ 0) :
    StrictMono B.signatureRootAngles.red := by
  have hi : Function.Injective B.sortedRedAngle := by
    intro i j hij
    apply B.redOrderEquiv.symm.injective
    exact B.redAngle_injective hfirst hij
  have hm := B.sortedRedAngle_monotone.strictMono_of_injective hi
  intro i j hij
  exact div_lt_div_of_pos_right (hm hij) (mul_pos (by norm_num) Real.pi_pos)

/-- The canonical block form has the manuscript's Lorentzian index difference
when the first spectral roots are simple. The blue endpoint may still repeat.
This is only the simple-first-root part of `lem:signature`(a). -/
theorem simple_signature_difference (hfirst : B.a B.first ≠ 0) :
    |(HGM.SignatureInertia.positiveIndex B.toTriple.signatureForm : ℤ) -
        HGM.SignatureInertia.negativeIndex B.toTriple.signatureForm| = (B.toTriple.d : ℤ) - 2 := by
  have hodd : Odd B.toTriple.d := by
    change Odd (2 * s + 1)
    exact ⟨s, by omega⟩
  have h := B.toTriple.simple_signature hodd B.signatureRootAngles
    (B.signatureRootAngles_strict hfirst)
  have hcount (t : ℝ) : HGM.Blocks.countBelow
      (fun j : Fin (2 * s + 1) => B.blueListAngle j / (2 * Real.pi))
      (t / (2 * Real.pi)) = HGM.Blocks.countBelow B.blueListAngle t := by
    unfold HGM.Blocks.countBelow
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact div_lt_div_iff_of_pos_right (mul_pos (by norm_num) Real.pi_pos)
  change |(HGM.SignatureInertia.positiveIndex B.toTriple.signatureForm : ℤ) -
      HGM.SignatureInertia.negativeIndex B.toTriple.signatureForm| =
    |∑ j : Fin (2 * s + 1), HGM.Blocks.rootSign (j.val + 1)
      (HGM.Blocks.countBelow (fun k => B.blueListAngle k / (2 * Real.pi))
        (B.sortedRedAngle j / (2 * Real.pi)))| at h
  simp_rw [hcount] at h
  rw [B.abs_sum_rootSigns_finite] at h
  rw [h, B.toTriple_dim]
  push_cast
  ring

end HGM.Blocks.AngleBlock
