import HGM.Core.Reversible.InvariantForm
import HGM.Core.Signature.Signs
import HGM.Core.Signature.Residues
import HGM.Core.Signature.Inertia
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Algebraic input to the signature calculation

The manuscript's `lem:signature` uses Beukers--Heckman Theorem 4.5.
This file develops independent ingredients of its proof: orthogonality
of distinct unit-circle eigenspaces, cyclic eigenbasis normalization, the
exact rank-one characteristic-polynomial residue identity, and intrinsic
inertia counts.  The complete signature formula and its repeated-root
continuity step are not asserted here.
-/

noncomputable section

namespace HGM.Signature

open LinearMap Finset Module
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A Hermitian form is conjugate-linear in the first variable and linear
in the second variable, as in the primary BH signature calculation. -/
abbrev ComplexForm (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ

/-- Unit-circle eigenvectors for different eigenvalues are orthogonal under
an invariant sesquilinear form; Hermitian symmetry is not needed here. -/
theorem eigenvectors_orthogonal (B : ComplexForm V) (A : V →ₗ[ℂ] V)
    (hinv : ∀ x y, B (A x) (A y) = B x y)
    {x y : V} {a b : ℂ} (hx : A x = a • x) (hy : A y = b • y)
    (ha : star a * a = 1) (hab : a ≠ b) : B x y = 0 := by
  have hstar : star a ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at ha
    exact zero_ne_one ha
  have hab' : star a * b ≠ 1 := by
    intro hh
    apply hab
    exact mul_left_cancel₀ hstar (ha.trans hh.symm)
  have h := hinv x y
  rw [hx, hy] at h
  simp only [map_smulₛₗ, starRingEnd_apply, LinearMap.smul_apply,
    smul_eq_mul, RingHom.id_apply] at h
  have hz : (star a * b - 1) * B x y = 0 := by
    calc
      (star a * b - 1) * B x y = star a * (b * B x y) - B x y := by ring
      _ = b * (star a * B x y) - B x y := by ring
      _ = 0 := by rw [h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab')

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- With simple unit-circle spectrum, every eigenbasis is an orthogonal basis
for an invariant Hermitian form. -/
theorem eigenbasis_orthogonal (B : ComplexForm V) (A : V →ₗ[ℂ] V)
    (hinv : ∀ x y, B (A x) (A y) = B x y)
    (e : Basis ι ℂ V) (a : ι → ℂ)
    (he : ∀ i, A (e i) = a i • e i)
    (ha : ∀ i, star (a i) * a i = 1) (hinj : Function.Injective a) :
    B.IsOrthoᵢ e := by
  intro i j hij
  exact eigenvectors_orthogonal B A hinv (he i) (he j) (ha i)
    (fun h => hij (hinj h))

/-- Every diagonal value of a Hermitian form is real. -/
theorem self_eq_re (B : ComplexForm V) (hsymm : B.IsSymm) (x : V) :
    B x x = ((B x x).re : ℂ) := by
  have h : star (B x x) = B x x := hsymm.eq x x
  have hi : (B x x).im = 0 := by
    have hh := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at hh
    linarith
  exact Complex.ext rfl (by simpa using hi)

/-- Orthogonal expansion, including its normalization factors. -/
theorem orthogonal_expansion (B : ComplexForm V) (e : Basis ι ℂ V)
    (horth : B.IsOrthoᵢ e) (x y : V) :
    B x y = ∑ i, star (e.repr x i) * (e.repr y i) * B (e i) (e i) := by
  classical
  rw [apply_eq_star_dotProduct_toMatrix₂_mulVec e]
  simp only [dotProduct, Matrix.mulVec, LinearMap.toMatrix₂_apply, Pi.star_apply,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hji
    rw [horth hji.symm]
    simp
  · simp

omit [Fintype ι] [DecidableEq ι] in
/-- Orthogonal eigenbasis weights are nonzero for a nondegenerate form. -/
theorem orthogonal_weight_ne_zero (B : ComplexForm V) (e : Basis ι ℂ V)
    (horth : B.IsOrthoᵢ e) (hnd : B.SeparatingLeft) (i : ι) :
    B (e i) (e i) ≠ 0 :=
  horth.not_isOrtho_basis_self_of_separatingLeft hnd i

/-- The actual Hermitian quadratic expression in an orthogonal basis is a
weighted sum of complex norm squares, with real weights. -/
theorem orthogonal_self_expansion (B : ComplexForm V) (e : Basis ι ℂ V)
    (horth : B.IsOrthoᵢ e) (hsymm : B.IsSymm) (x : V) :
    B x x = ∑ i, ((B (e i) (e i)).re : ℂ) *
      (star (e.repr x i) * e.repr x i) := by
  rw [orthogonal_expansion B e horth]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [self_eq_re B hsymm (e i)]
  ring

omit [Fintype ι] in
/-- Coordinates in an eigenbasis diagonalize the operator itself. -/
theorem eigenbasis_repr_apply (A : V →ₗ[ℂ] V) (e : Basis ι ℂ V)
    (a : ι → ℂ) (he : ∀ i, A (e i) = a i • e i) (x : V) (i : ι) :
    e.repr (A x) i = a i * e.repr x i := by
  have hm : (e.coord i).comp A = a i • e.coord i := by
    apply e.ext
    intro j
    simp only [LinearMap.comp_apply, he, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Basis.coord_apply, Basis.repr_self_apply]
    by_cases h : j = i <;> simp [h]
  exact congrArg (fun F : V →ₗ[ℂ] ℂ => F x) hm

omit [Fintype ι] in
/-- Every projection of a cyclic vector onto a simple eigenspace is nonzero.
This justifies the normalization used in the BH residue calculation. -/
theorem cyclic_eigenbasis_coordinate_ne_zero (A : V →ₗ[ℂ] V) (e : Basis ι ℂ V)
    (a : ι → ℂ) (he : ∀ i, A (e i) = a i • e i)
    (v : V) (hcyc : HGM.Companion.Cyclic A v) (i : ι) : e.repr v i ≠ 0 := by
  intro hzero
  have hp (n : ℕ) : e.repr ((A ^ n) v) i = a i ^ n * e.repr v i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, eigenbasis_repr_apply A e a he, ih, pow_succ]
      ring
  have hs : HGM.Companion.cyclicSpan A v ≤ LinearMap.ker (e.coord i) := by
    apply Submodule.span_le.mpr
    rintro w ⟨n, rfl⟩
    change e.repr ((A ^ n) v) i = 0
    rw [hp, hzero, mul_zero]
  have hi : e i ∈ LinearMap.ker (e.coord i) := hs (by rw [hcyc]; trivial)
  have hh : (1 : ℂ) = 0 := by simpa only [LinearMap.mem_ker, Basis.coord_apply,
    Basis.repr_self_apply, if_pos rfl] using hi
  exact one_ne_zero hh

/-- A cyclic vector can be written as the sum of eigenbasis vectors, with all
normalizations incorporated into the basis rather than into the form. -/
theorem exists_normalized_eigenbasis (A : V →ₗ[ℂ] V) (e : Basis ι ℂ V)
    (a : ι → ℂ) (he : ∀ i, A (e i) = a i • e i)
    (v : V) (hcyc : HGM.Companion.Cyclic A v) :
    ∃ e' : Basis ι ℂ V, (∀ i, A (e' i) = a i • e' i) ∧ ∑ i, e' i = v := by
  let u : ι → ℂˣ := fun i => Units.mk0 (e.repr v i)
    (cyclic_eigenbasis_coordinate_ne_zero A e a he v hcyc i)
  refine ⟨e.unitsSMul u, ?_, ?_⟩
  · intro i
    simp only [Basis.unitsSMul_apply, Units.smul_def, map_smul, he, smul_smul]
    rw [mul_comm]
  · simpa only [Basis.unitsSMul_apply, Units.smul_def, u, Units.val_mk0] using e.sum_repr v

omit [DecidableEq ι] in
/-- A complete list of distinct characteristic roots supplies an actual
eigenbasis, rather than a diagonalizability assumption. -/
theorem exists_eigenbasis_of_charpoly [FiniteDimensional ℂ V] [Nonempty ι]
    (A : V →ₗ[ℂ] V) (a : ι → ℂ) (hinj : Function.Injective a)
    (hcard : Fintype.card ι = Module.finrank ℂ V)
    (hpoly : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (a i))) :
    ∃ e : Basis ι ℂ V, ∀ i, A (e i) = a i • e i := by
  have hex : ∀ i, ∃ x, Module.End.HasEigenvector A (a i) x := by
    intro i
    apply Module.End.HasEigenvalue.exists_hasEigenvector
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly A (a i)).mpr
    rw [hpoly]
    change Polynomial.eval (a i) (∏ j, (Polynomial.X - Polynomial.C (a j))) = 0
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  choose v hv using hex
  let e := basisOfLinearIndependentOfCardEqFinrank
    (Module.End.eigenvectors_linearIndependent' A a hinj v hv) hcard
  refine ⟨e, ?_⟩
  intro i
  have hei : e i = v i := congrFun
    (coe_basisOfLinearIndependentOfCardEqFinrank
      (Module.End.eigenvectors_linearIndependent' A a hinj v hv) hcard) i
  rw [hei]
  exact (Module.End.mem_eigenspace_iff.mp (hv i).1)

/-- The rank-one correction appearing in an odd hypergeometric pair. -/
def reflectedOperator (F : ComplexForm V) (u : V) (A : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  (LinearMap.id - (F u).smulRight u).comp A

@[simp] theorem reflectedOperator_apply (F : ComplexForm V) (u : V)
    (A : V →ₗ[ℂ] V) (x : V) : reflectedOperator F u A x = A x - F u (A x) • u := rfl

omit [DecidableEq ι] in
/-- When `u` is the sum of orthogonal eigenvectors, its pairing with one
basis vector is the corresponding diagonal weight. -/
theorem sum_basis_pairing (F : ComplexForm V) (e : Basis ι ℂ V)
    (horth : F.IsOrthoᵢ e) (u : V) (hu : ∑ i, e i = u) (j : ι) :
    F u (e j) = F (e j) (e j) := by
  rw [← hu]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_single j (fun i _ hij => horth hij) (by simp)

/-- In the normalized eigenbasis, the reflected operator is the exact
rank-one diagonal perturbation used in the residue computation. -/
theorem toMatrix_reflectedOperator (F : ComplexForm V) (A : V →ₗ[ℂ] V)
    (e : Basis ι ℂ V) (a : ι → ℂ) (he : ∀ i, A (e i) = a i • e i)
    (horth : F.IsOrthoᵢ e) (u : V) (hu : ∑ i, e i = u) :
    LinearMap.toMatrix e e (reflectedOperator F u A) =
      SignatureResidues.rankOnePerturbation a (fun j => F (e j) (e j)) := by
  have hcoord (i : ι) : e.repr u i = 1 := by
    rw [← hu]
    simp
  ext i j
  simp only [LinearMap.toMatrix_apply, reflectedOperator_apply, he, map_smul,
    map_sub, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    Basis.repr_self_apply, sum_basis_pairing F e horth u hu,
    hcoord, mul_one, SignatureResidues.rankOnePerturbation]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- The invariant form's diagonal entries satisfy the genuine residue
identity; no signature or residue formula is assumed. -/
theorem reflectedOperator_charpoly_eval [FiniteDimensional ℂ V]
    (F : ComplexForm V) (A : V →ₗ[ℂ] V) (e : Basis ι ℂ V)
    (a : ι → ℂ) (he : ∀ i, A (e i) = a i • e i)
    (horth : F.IsOrthoᵢ e) (u : V) (hu : ∑ i, e i = u) (j : ι) :
    (reflectedOperator F u A).charpoly.eval (a j) =
      a j * F (e j) (e j) * ∏ k ∈ Finset.univ.erase j, (a j - a k) := by
  rw [← LinearMap.charpoly_toMatrix _ e, toMatrix_reflectedOperator F A e a he horth u hu]
  exact SignatureResidues.eval_charpoly_rankOnePerturbation _ _ _

/-- Nonzero distinct eigenvalues allow division in the exact residue identity. -/
theorem reflectedOperator_diagonal_residue [FiniteDimensional ℂ V]
    (F : ComplexForm V) (A : V →ₗ[ℂ] V) (e : Basis ι ℂ V)
    (a : ι → ℂ) (he : ∀ i, A (e i) = a i • e i)
    (horth : F.IsOrthoᵢ e) (u : V) (hu : ∑ i, e i = u)
    (ha : ∀ i, a i ≠ 0) (hinj : Function.Injective a) (j : ι) :
    F (e j) (e j) = (reflectedOperator F u A).charpoly.eval (a j) /
      (a j * ∏ k ∈ Finset.univ.erase j, (a j - a k)) := by
  have hp : (∏ k ∈ Finset.univ.erase j, (a j - a k)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (hinj h).symm)
  apply (eq_div_iff (mul_ne_zero (ha j) hp)).mpr
  rw [reflectedOperator_charpoly_eval F A e a he horth u hu j]
  ring

/-- The intrinsic inertia of an invariant form with simple unit-circle
spectrum is counted by the signs of its eigenbasis diagonal weights. -/
theorem eigenbasis_inertia [FiniteDimensional ℂ V]
    (F : ComplexForm V) (A : V →ₗ[ℂ] V)
    (hinv : ∀ x y, F (A x) (A y) = F x y) (hsymm : F.IsSymm)
    (e : Basis ι ℂ V) (a : ι → ℂ) (he : ∀ i, A (e i) = a i • e i)
    (ha : ∀ i, star (a i) * a i = 1) (hinj : Function.Injective a) :
    SignatureInertia.positiveIndex F =
      (Finset.univ.filter fun i => 0 < (F (e i) (e i)).re).card ∧
    SignatureInertia.negativeIndex F =
      (Finset.univ.filter fun i => (F (e i) (e i)).re < 0).card := by
  have ho := eigenbasis_orthogonal F A hinv e a he ha hinj
  have hd := SignatureInertia.real_diagonal_of_complex F e
    (fun i => (F (e i) (e i)).re) (orthogonal_self_expansion F e ho hsymm)
  constructor
  · simpa only [Fintype.card_subtype] using SignatureInertia.positiveIndex_eq_card F e _ hd
  · simpa only [Fintype.card_subtype] using SignatureInertia.negativeIndex_eq_card F e _ hd

omit [DecidableEq ι] in
/-- Intrinsic inertia difference is the sum of the signs in any real
weighted diagonal expression, including when some weights vanish. -/
theorem inertia_difference_eq_sum_sign [FiniteDimensional ℂ V]
    (F : ComplexForm V) (e : Basis ι ℂ V) (w : ι → ℝ)
    (hd : ∀ x, (F x x).re = ∑ i, w i * Complex.normSq (e.repr x i)) :
    (SignatureInertia.positiveIndex F : ℝ) - SignatureInertia.negativeIndex F =
      ∑ i, Real.sign (w i) := by
  classical
  have hs (r : ℝ) : Real.sign r = (if 0 < r then 1 else 0) -
      (if r < 0 then 1 else 0) := by
    rcases lt_trichotomy r 0 with hr | hr | hr
    · simp [Real.sign_of_neg hr, hr, not_lt_of_ge hr.le]
    · subst r; simp
    · simp [Real.sign_of_pos hr, hr, not_lt_of_ge hr.le]
  rw [SignatureInertia.positiveIndex_eq_card F e w hd,
    SignatureInertia.negativeIndex_eq_card F e w hd]
  simp_rw [hs]
  simp only [Finset.sum_sub_distrib, Fintype.card_subtype, Finset.sum_boole]

omit [Fintype ι] [DecidableEq ι] in
/-- If one common complex phase turns nonzero real residues into real
Hermitian diagonal entries, that phase is itself a nonzero real scalar. -/
theorem real_scalar_of_real_residues [Nonempty ι]
    (C : ℂ) (hC : C ≠ 0) (r w : ι → ℝ)
    (hr : ∀ i, r i ≠ 0) (hw : ∀ i, (w i : ℂ) = C * (r i : ℂ)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i, w i = c * r i := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have him : C.im = 0 := by
    have h := congrArg Complex.im (hw j)
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (hr j)
  refine ⟨C.re, ?_, ?_⟩
  · intro hzero
    apply hC
    exact Complex.ext hzero him
  · intro i
    have h := congrArg Complex.re (hw i)
    simpa only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero] using h

omit [DecidableEq ι] in
/-- A common nonzero real scalar does not affect the absolute inertia
difference. This is the normalization independence in the BH formula. -/
theorem abs_inertia_difference_of_real_scalar [FiniteDimensional ℂ V]
    (F : ComplexForm V) (e : Basis ι ℂ V) (w r : ι → ℝ)
    (hd : ∀ x, (F x x).re = ∑ i, w i * Complex.normSq (e.repr x i))
    (c : ℝ) (hc : c ≠ 0) (hw : ∀ i, w i = c * r i) :
    |(SignatureInertia.positiveIndex F : ℝ) - SignatureInertia.negativeIndex F| =
      |∑ i, Real.sign (r i)| := by
  rw [inertia_difference_eq_sum_sign F e w hd]
  simp_rw [hw, SignatureSigns.realSign_mul]
  rw [← Finset.mul_sum, abs_mul]
  have habs : |Real.sign c| = 1 := by
    rcases lt_or_gt_of_ne hc with h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  rw [habs, one_mul]

/-- The reflection determined by a form and a vector of squared length two. -/
def formReflection (F : ComplexForm V) (u : V) : V →ₗ[ℂ] V :=
  LinearMap.id - (F u).smulRight u

@[simp] theorem formReflection_apply (F : ComplexForm V) (u x : V) :
    formReflection F u x = x - F u x • u := rfl

/-- Reflection invariance fixes the pairing with the distinguished vector,
up to the one scalar given by its squared length. -/
theorem invariant_reflection_pairing (F G : ComplexForm V) (u : V)
    (hu : F u u = 2)
    (hG : ∀ x y, G (formReflection F u x) (formReflection F u y) = G x y)
    (v : V) : G u v = (G u u / 2) * F u v := by
  have hru : formReflection F u u = -u := by
    rw [formReflection_apply, hu, two_smul]
    abel
  have h := hG u v
  rw [hru, formReflection_apply] at h
  simp only [map_neg, LinearMap.neg_apply, map_sub, map_smulₛₗ,
    RingHom.id_apply, smul_eq_mul] at h
  have heq : (2 : ℂ) * G u v = F u v * G u u := by
    linear_combination -h
  calc
    G u v = (2 * G u v) / 2 := by ring
    _ = (F u v * G u u) / 2 := by rw [heq]
    _ = (G u u / 2) * F u v := by ring

/-- An invariant form is determined by its pairing against a cyclic vector. -/
theorem invariant_form_ext_of_cyclic (F G : ComplexForm V) (A : V ≃ₗ[ℂ] V)
    (hF : ∀ x y, F (A x) (A y) = F x y)
    (hG : ∀ x y, G (A x) (A y) = G x y)
    (u : V) (hcyc : HGM.Companion.Cyclic A.toLinearMap u)
    (hu : ∀ y, F u y = G u y) : F = G := by
  let D : ComplexForm V := F - G
  have hD (x y : V) : D (A x) (A y) = D x y := by
    simp only [D, LinearMap.sub_apply, hF, hG]
  have hstable : ∀ x ∈ LinearMap.ker D, A.toLinearMap x ∈ LinearMap.ker D := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    ext y
    have h := hD x (A.symm y)
    rw [A.apply_symm_apply] at h
    change D (A x) y = 0
    exact h.trans (congrArg (fun l : V →ₗ[ℂ] ℂ => l (A.symm y))
      (LinearMap.mem_ker.mp hx))
  have hue : u ∈ LinearMap.ker D := by
    apply LinearMap.mem_ker.mpr
    ext y
    exact sub_eq_zero.mpr (hu y)
  have htop := HGM.Companion.eq_top_of_cyclic hcyc hstable hue
  ext x y
  have hx : x ∈ LinearMap.ker D := by rw [htop]; trivial
  have hxy := congrArg (fun l : V →ₗ[ℂ] ℂ => l y) (LinearMap.mem_ker.mp hx)
  exact sub_eq_zero.mp hxy

/-- Uniqueness up to scalar of forms invariant under a cyclic operator and
its distinguished reflection. This replaces the Schur-lemma uniqueness step
by a direct argument and also applies to repeated eigenvalues. -/
theorem invariant_form_eq_scalar (F G : ComplexForm V) (A : V ≃ₗ[ℂ] V)
    (hF : ∀ x y, F (A x) (A y) = F x y)
    (hG : ∀ x y, G (A x) (A y) = G x y)
    (u : V) (hcyc : HGM.Companion.Cyclic A.toLinearMap u) (hu : F u u = 2)
    (hGU : ∀ x y, G (formReflection F u x) (formReflection F u y) = G x y) :
    G = (G u u / 2) • F := by
  refine invariant_form_ext_of_cyclic G ((G u u / 2) • F) A hG ?_ u hcyc ?_
  · intro x y
    simp only [LinearMap.smul_apply, hF]
  · intro y
    exact invariant_reflection_pairing F G u hu hGU y

end HGM.Signature
