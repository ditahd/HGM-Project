import HGM.Core.Model.SignatureMoments
import HGM.Core.Model.Signature
import HGM.Core.Signature.Complexification
import HGM.Core.Signature.Continuity
import Mathlib.Data.Nat.Dist

/-!
# The actual cyclic Gram matrix and its response moments

The canonical odd form has a symmetric Toeplitz Gram matrix in the actual
`B`-cyclic basis. Its entries use finitely many response coefficients, giving
a continuous matrix family without making any eigenvector choices.
This does not assert the repeated-root signature formula.
-/

noncomputable section

open Module LinearMap Matrix Filter Topology

namespace HGM.Triple

/-- The moments of the normalized odd canonical form, written entirely using
the actual distinguished response sequence. -/
def signatureMoment (T : Triple) : ℕ → ℝ
  | 0 => 2
  | n + 1 => (-1 : ℝ) ^ (n + 1) * (T.e ((n + 1 : ℕ) : ℤ) + T.e (n : ℤ))

@[simp] theorem signatureMoment_zero (T : Triple) : T.signatureMoment 0 = 2 := rfl

@[simp] theorem signatureMoment_succ (T : Triple) (n : ℕ) :
    T.signatureMoment (n + 1) =
      (-1 : ℝ) ^ (n + 1) * (T.e ((n + 1 : ℕ) : ℤ) + T.e (n : ℤ)) := rfl

/-- Positive orbit moments follow directly from the literal signed shift and
the literal observation functional `μ`. -/
theorem orthogonalForm_e_B_pow_succ (T : Triple) (n : ℕ) :
    T.orthogonalForm T.e ((T.system.B.toLinearMap ^ (n + 1)) T.e) =
      (-1 : ℝ) ^ (n + 1) * (T.e ((n + 1 : ℕ) : ℤ) + T.e (n : ℤ)) := by
  rw [T.orthogonalForm_e_left]
  change ((T.system.B.toLinearMap ^ (n + 1)) T.e) 0 +
    ((T.system.B.toLinearMap ^ (n + 1)) T.e) (-1) = _
  rw [T.model_B_pow_apply, T.model_B_pow_apply]
  rw [show (0 : ℤ) + (n + 1 : ℕ) = (n + 1 : ℕ) by omega,
    show (-1 : ℤ) + (n + 1 : ℕ) = (n : ℤ) by omega]
  ring

/-- The zero moment is the actual normalization `Q(e,e)=2`. -/
theorem orthogonalForm_e_B_pow (T : Triple) (hodd : Odd T.d) (n : ℕ) :
    T.orthogonalForm T.e ((T.system.B.toLinearMap ^ n) T.e) = T.signatureMoment n := by
  cases n with
  | zero => simpa only [pow_zero, Module.End.one_apply, signatureMoment_zero] using
      T.orthogonalForm_e_e hodd
  | succ n => exact T.orthogonalForm_e_B_pow_succ n

/-- Invariance under every nonnegative power of the actual generator `B`. -/
theorem orthogonalForm_B_pow (T : Triple) (n : ℕ) (v w : T.ModelSpace) :
    T.orthogonalForm ((T.system.B.toLinearMap ^ n) v)
      ((T.system.B.toLinearMap ^ n) w) = T.orthogonalForm v w := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply]
    exact (T.system.orthogonalForm_B T.modelLaurentCyclic _ _).trans ih

private theorem orthogonalForm_B_powers_of_le (T : Triple) (hodd : Odd T.d)
    {i j : ℕ} (hij : i ≤ j) :
    T.orthogonalForm ((T.system.B.toLinearMap ^ i) T.e)
      ((T.system.B.toLinearMap ^ j) T.e) = T.signatureMoment (j - i) := by
  have hji : i + (j - i) = j := by omega
  calc
    T.orthogonalForm ((T.system.B.toLinearMap ^ i) T.e)
        ((T.system.B.toLinearMap ^ j) T.e) =
        T.orthogonalForm ((T.system.B.toLinearMap ^ i) T.e)
          ((T.system.B.toLinearMap ^ i) ((T.system.B.toLinearMap ^ (j - i)) T.e)) := by
      rw [← Module.End.mul_apply, ← pow_add, hji]
    _ = T.orthogonalForm T.e ((T.system.B.toLinearMap ^ (j - i)) T.e) :=
      T.orthogonalForm_B_pow i _ _
    _ = T.signatureMoment (j - i) := T.orthogonalForm_e_B_pow hodd _

/-- The full orbit Gram identity is Toeplitz, including repeated roots. -/
theorem orthogonalForm_B_powers (T : Triple) (hodd : Odd T.d) (i j : ℕ) :
    T.orthogonalForm ((T.system.B.toLinearMap ^ i) T.e)
      ((T.system.B.toLinearMap ^ j) T.e) = T.signatureMoment (Nat.dist i j) := by
  by_cases hij : i ≤ j
  · rw [Nat.dist_eq_sub_of_le hij]
    exact T.orthogonalForm_B_powers_of_le hodd hij
  · have hji : j ≤ i := by omega
    rw [Nat.dist_eq_sub_of_le_right hji]
    exact ((T.system.orthogonalForm_symmetric T.modelLaurentCyclic
      (T.system_sign_odd hodd)).eq _ _).trans
        (T.orthogonalForm_B_powers_of_le hodd hji)

/-- The genuine first `d` powers of `B`, with the canonical dimension index. -/
def signatureOrbitBasis (T : Triple) : Basis (Fin T.d) ℝ T.ModelSpace :=
  (Companion.cyclicBasis T.system.B.toLinearMap T.e T.model_cyclic_A_B.2).reindex
    (finCongr T.model_finrank)

@[simp] theorem signatureOrbitBasis_apply (T : Triple) (i : Fin T.d) :
    T.signatureOrbitBasis i = (T.system.B.toLinearMap ^ (i : ℕ)) T.e := by
  simp [signatureOrbitBasis, Basis.reindex_apply]

/-- A fixed-sized moment matrix, defined even while the parameter's model
space varies. When its size is `d`, it is the actual cyclic Gram matrix. -/
def signatureMomentMatrix (T : Triple) (D : ℕ) : Matrix (Fin D) (Fin D) ℝ :=
  fun i j => T.signatureMoment (Nat.dist i.val j.val)

theorem signatureMomentMatrix_symm (T : Triple) (D : ℕ) :
    (T.signatureMomentMatrix D).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, signatureMomentMatrix, Nat.dist_comm]

/-- Identification with the actual canonical `Q_d`, without a simple-spectrum
hypothesis or an independently chosen invariant form. -/
theorem signatureMomentMatrix_eq_gram (T : Triple) (hodd : Odd T.d) :
    T.signatureMomentMatrix T.d =
      LinearMap.toMatrix₂ T.signatureOrbitBasis T.signatureOrbitBasis T.orthogonalForm := by
  ext i j
  simp only [signatureMomentMatrix, LinearMap.toMatrix₂_apply, signatureOrbitBasis_apply]
  exact (T.orthogonalForm_B_powers hodd i.val j.val).symm

/-- The actual moment matrix is nonsingular, also at repeated spectral roots. -/
theorem signatureMomentMatrix_det_ne_zero (T : Triple) (hodd : Odd T.d) :
    (T.signatureMomentMatrix T.d).det ≠ 0 := by
  rw [T.signatureMomentMatrix_eq_gram hodd]
  apply (LinearMap.nondegenerate_iff_det_ne_zero T.signatureOrbitBasis).mp
  obtain ⟨_, hirred, hAB⟩ := T.system.invariantForm_data_of_coprime_charpoly
    T.model_charpoly_coprime
  exact T.system.orthogonalForm_nondegenerate T.modelLaurentCyclic hirred hAB

private theorem signature_positiveIndex_le_of_equiv
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (F G : Signature.ComplexForm V) (E : V ≃ₗ[ℂ] V)
    (hE : ∀ x y, G (E x) (E y) = F x y) :
    SignatureInertia.positiveIndex F ≤ SignatureInertia.positiveIndex G := by
  apply SignatureInertia.positiveIndex_le
  intro U hU
  let W := U.map E.toLinearMap
  have hp : SignatureInertia.PositiveOn G W := by
    intro x hx
    rcases x.property with ⟨v, hv, hvx⟩
    have hvne : v ≠ 0 := by
      intro hz
      apply hx
      apply Subtype.ext
      rw [← hvx, hz]
      exact E.map_zero
    have hpos := hU ⟨v, hv⟩ (by
      intro hz
      exact hvne (congrArg Subtype.val hz))
    change 0 < (G (x : V) (x : V)).re
    rw [← hvx]
    change 0 < (G (E v) (E v)).re
    rw [hE]
    exact hpos
  have hdim : Module.finrank ℂ U = Module.finrank ℂ W :=
    (Submodule.equivMapOfInjective E.toLinearMap E.injective U).finrank_eq
  rw [hdim]
  exact SignatureInertia.finrank_le_positiveIndex G W hp

private theorem signature_indices_eq_of_equiv
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (F G : Signature.ComplexForm V) (E : V ≃ₗ[ℂ] V)
    (hE : ∀ x y, G (E x) (E y) = F x y) :
    SignatureInertia.positiveIndex F = SignatureInertia.positiveIndex G ∧
      SignatureInertia.negativeIndex F = SignatureInertia.negativeIndex G := by
  have hp (F G : Signature.ComplexForm V) (E : V ≃ₗ[ℂ] V)
      (hE : ∀ x y, G (E x) (E y) = F x y) :
      SignatureInertia.positiveIndex F = SignatureInertia.positiveIndex G := by
    apply le_antisymm (signature_positiveIndex_le_of_equiv F G E hE)
    apply signature_positiveIndex_le_of_equiv G F E.symm
    intro x y
    simpa only [E.apply_symm_apply] using (hE (E.symm x) (E.symm y)).symm
  exact ⟨hp F G E hE, hp (-F) (-G) E (by
    intro x y
    simp only [LinearMap.neg_apply, hE])⟩

theorem continuous_signatureMoment {S : Type*} [TopologicalSpace S]
    (T : S → Triple)
    (hN : ∀ n, Continuous (fun s => (T s).responseNumerator.coeff n))
    (hδ : ∀ n, Continuous (fun s => (T s).delta.coeff n)) (n : ℕ) :
    Continuous (fun s => (T s).signatureMoment n) := by
  cases n with
  | zero => exact continuous_const
  | succ n =>
    exact continuous_const.mul
      ((continuous_e_nat T hN hδ (n + 1)).add (continuous_e_nat T hN hδ n))

/-- Coefficientwise continuity gives continuity in one fixed matrix space. -/
theorem continuous_signatureMomentMatrix {S : Type*} [TopologicalSpace S]
    (T : S → Triple)
    (hN : ∀ n, Continuous (fun s => (T s).responseNumerator.coeff n))
    (hδ : ∀ n, Continuous (fun s => (T s).delta.coeff n)) (D : ℕ) :
    Continuous (fun s => (T s).signatureMomentMatrix D) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_signatureMoment T hN hδ (Nat.dist i.val j.val)

/-- The moment matrix extends to a genuine Hermitian form. -/
def signatureMomentForm (T : Triple) (D : ℕ) :=
  SignatureComplexification.complexForm (T.signatureMomentMatrix D)

/-- Both coordinate forms are the complexification of the very same actual
real `Q_d`, so their intrinsic indices agree. -/
theorem signatureMomentForm_indices (T : Triple) (hodd : Odd T.d) :
    SignatureInertia.positiveIndex (T.signatureMomentForm T.d) =
        SignatureInertia.positiveIndex T.signatureForm ∧
      SignatureInertia.negativeIndex (T.signatureMomentForm T.d) =
        SignatureInertia.negativeIndex T.signatureForm := by
  let P := T.modelBasis.toMatrix T.signatureOrbitBasis
  have hreal : P.transpose * T.signatureGram * P = T.signatureMomentMatrix T.d := by
    exact (LinearMap.toMatrix₂_mul_basis_toMatrix T.modelBasis T.modelBasis
      T.signatureOrbitBasis T.signatureOrbitBasis T.orthogonalForm).trans
        (T.signatureMomentMatrix_eq_gram hodd).symm
  have hPQ : P * T.signatureOrbitBasis.toMatrix T.modelBasis = 1 := by
    simp only [P, Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]
  have hP : P.det ≠ 0 := by
    have h := congrArg Matrix.det hPQ
    rw [Matrix.det_mul, Matrix.det_one] at h
    intro hz
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  let PC := SignatureComplexification.complexMatrix P
  have hPC : IsUnit PC.det := isUnit_iff_ne_zero.mpr
    (SignatureComplexification.complexMatrix_det_ne_zero P hP)
  let E := PC.toLinearEquiv' (Matrix.invertibleOfIsUnitDet PC hPC)
  have hE (x : T.SignatureSpace) : E x = PC *ᵥ x := by
    change (PC.toLinearEquiv' _).toLinearMap x = _
    rw [Matrix.toLinearEquiv'_apply, Matrix.toLin'_apply]
  have htranspose : PC.conjTranspose =
      SignatureComplexification.complexMatrix P.transpose := by
    ext i j
    simp [PC, SignatureComplexification.complexMatrix, Matrix.conjTranspose_apply]
  have hcomplex : PC.conjTranspose *
      SignatureComplexification.complexMatrix T.signatureGram * PC =
        SignatureComplexification.complexMatrix (T.signatureMomentMatrix T.d) := by
    rw [htranspose]
    have h := congrArg (fun M : Matrix (Fin T.d) (Fin T.d) ℝ =>
      M.map Complex.ofRealHom) hreal
    simpa only [Matrix.map_mul] using h
  apply signature_indices_eq_of_equiv _ _ E
  intro x y
  change SignatureMatrixInertia.matrixForm
      (SignatureComplexification.complexMatrix T.signatureGram) (E x) (E y) = _
  rw [hE, hE, SignatureMatrixInertia.matrixForm_congruence, hcomplex]
  rfl

theorem complex_signatureMomentMatrix_hermitian (T : Triple) (D : ℕ) :
    (SignatureComplexification.complexMatrix (T.signatureMomentMatrix D)).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, SignatureComplexification.complexMatrix,
    signatureMomentMatrix, Nat.dist_comm]

/-- The normalized canonical cyclic Gram family has locally constant actual
intrinsic inertia at every odd target, including repeated spectral roots. -/
theorem signatureMomentForm_inertia_locally_constant {S : Type*} [TopologicalSpace S]
    (T : S → Triple)
    (hN : ∀ n, Continuous (fun s => (T s).responseNumerator.coeff n))
    (hδ : ∀ n, Continuous (fun s => (T s).delta.coeff n))
    (s₀ : S) (hodd : Odd (T s₀).d) :
    ∀ᶠ s in 𝓝 s₀,
      SignatureInertia.positiveIndex ((T s).signatureMomentForm (T s₀).d) =
          SignatureInertia.positiveIndex ((T s₀).signatureMomentForm (T s₀).d) ∧
      SignatureInertia.negativeIndex ((T s).signatureMomentForm (T s₀).d) =
          SignatureInertia.negativeIndex ((T s₀).signatureMomentForm (T s₀).d) := by
  have hc : Continuous (fun s => SignatureComplexification.complexMatrix
      ((T s).signatureMomentMatrix (T s₀).d)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact Complex.continuous_ofReal.comp
      (continuous_signatureMoment T hN hδ (Nat.dist i.val j.val))
  exact SignatureContinuity.matrix_inertia_locally_constant _ hc s₀
    ((T s₀).complex_signatureMomentMatrix_hermitian _)
    (SignatureComplexification.complexMatrix_det_ne_zero _
      ((T s₀).signatureMomentMatrix_det_ne_zero hodd))

/-- The actual canonical Hermitian forms have locally constant inertia in a
fixed-dimensional coefficientwise continuous family of spectral triples.
There is no simple-root assumption at the target or nearby parameters. -/
theorem signatureForm_inertia_locally_constant {S : Type*} [TopologicalSpace S]
    (T : S → Triple)
    (hN : ∀ n, Continuous (fun s => (T s).responseNumerator.coeff n))
    (hδ : ∀ n, Continuous (fun s => (T s).delta.coeff n))
    (s₀ : S) (hodd : Odd (T s₀).d)
    (hd : ∀ s, (T s).d = (T s₀).d) :
    ∀ᶠ s in 𝓝 s₀,
      SignatureInertia.positiveIndex (T s).signatureForm =
          SignatureInertia.positiveIndex (T s₀).signatureForm ∧
      SignatureInertia.negativeIndex (T s).signatureForm =
          SignatureInertia.negativeIndex (T s₀).signatureForm := by
  have he (s : S) :
      SignatureInertia.positiveIndex ((T s).signatureMomentForm (T s₀).d) =
          SignatureInertia.positiveIndex (T s).signatureForm ∧
      SignatureInertia.negativeIndex ((T s).signatureMomentForm (T s₀).d) =
          SignatureInertia.negativeIndex (T s).signatureForm := by
    have hodd' : Odd (T s).d := by rw [hd s]; exact hodd
    have hs := (T s).signatureMomentForm_indices hodd'
    have hp := congrArg (fun D => SignatureInertia.positiveIndex
      ((T s).signatureMomentForm D)) (hd s)
    have hn := congrArg (fun D => SignatureInertia.negativeIndex
      ((T s).signatureMomentForm D)) (hd s)
    exact ⟨hp.symm.trans hs.1, hn.symm.trans hs.2⟩
  filter_upwards [signatureMomentForm_inertia_locally_constant T hN hδ s₀ hodd] with s hs
  exact ⟨(he s).1.symm.trans (hs.1.trans (he s₀).1),
    (he s).2.symm.trans (hs.2.trans (he s₀).2)⟩

/-- In particular, coefficientwise continuous `f` and `g` of fixed dimension
give local constancy for the actual canonical form, even as multiplicities
or endpoint endpoint multiplicities change. -/
theorem signatureForm_inertia_locally_constant_of_spectral_coeff
    {S : Type*} [TopologicalSpace S] (T : S → Triple)
    (D : ℕ) (hd : ∀ s, (T s).d = D)
    (hF : ∀ n, Continuous (fun s => (T s).f.coeff n))
    (hG : ∀ n, Continuous (fun s => (T s).g.coeff n))
    (s₀ : S) (hodd : Odd (T s₀).d) :
    ∀ᶠ s in 𝓝 s₀,
      SignatureInertia.positiveIndex (T s).signatureForm =
          SignatureInertia.positiveIndex (T s₀).signatureForm ∧
      SignatureInertia.negativeIndex (T s).signatureForm =
          SignatureInertia.negativeIndex (T s₀).signatureForm := by
  exact signatureForm_inertia_locally_constant T
    (continuous_responseNumerator_coeff T D hd hF) (continuous_delta_coeff T hG)
    s₀ hodd (fun s => (hd s).trans (hd s₀).symm)

end HGM.Triple
