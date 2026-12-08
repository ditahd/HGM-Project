import HGM.Core.Reversible.Spectral
import HGM.Core.Reversible.SequenceNumerator
import HGM.Core.Reversible.RankOne
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # The canonical response attached to a spectral triple

This file constructs the actual numerator in Definition `def:data` from the
spectral polynomials. It is kept separate from the abstract rank-one axioms.
-/

noncomputable section
open Polynomial

namespace HGM

private theorem neg_one_pow_sub_real {n i : ℕ} (hi : i ≤ n) :
    (-1 : ℝ) ^ (n - i) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ i := by
  have hs : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - i) * (-1 : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  have hsq : ((-1 : ℝ) ^ i) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [hs, mul_assoc, ← pow_two, hsq, mul_one]

/-- Substitution of `-t` on coefficients. -/
theorem coeff_comp_neg_X_real (P : ℝ[X]) (i : ℕ) :
    (P.comp (-X)).coeff i = P.coeff i * (-1 : ℝ) ^ i := by
  rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp]
  exact comp_C_mul_X_coeff

/-- An even-degree reciprocal polynomial stays reciprocal under `t ↦ -t`. -/
theorem reciprocal_comp_neg_X_real (P : ℝ[X]) (hP : P.reverse = P)
    (heven : Even P.natDegree) : (P.comp (-X)).reverse = P.comp (-X) := by
  ext i
  have hd : (P.comp (-X)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  rw [coeff_reverse, hd]
  by_cases hi : i ≤ P.natDegree
  · have hc := congrArg (fun Q : ℝ[X] => Q.coeff i) hP
    simp only [coeff_reverse, revAt_le hi] at hc
    rw [revAt_le hi, coeff_comp_neg_X_real, coeff_comp_neg_X_real, hc,
      neg_one_pow_sub_real hi, heven.neg_one_pow, one_mul]
  · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)]

namespace Triple

/-- The fixed recurrence denominator `Δ(t)=g(-t)`. -/
def delta (T : Triple) : ℝ[X] := T.g.comp (-X)

/-- The polynomial numerator `ν f(-t)/(1+t)`, constructed without division. -/
def responseNumerator (T : Triple) : ℝ[X] :=
  (X + 1) ^ (T.kappa1 - 1) * T.p.poly.comp (-X)

@[simp] theorem delta_natDegree (T : Triple) : T.delta.natDegree = T.d := by
  simp only [delta, natDegree_comp, natDegree_neg, natDegree_X, mul_one, g_natDegree]

@[simp] theorem delta_coeff_zero (T : Triple) : T.delta.coeff 0 = 1 := by
  rw [delta, coeff_comp_neg_X_real]
  simpa only [pow_zero, mul_one, coeff_zero_eq_eval_zero] using T.g_eval_zero

@[simp] theorem delta_coeff_top (T : Triple) : T.delta.coeff T.d = T.nu := by
  rw [delta, coeff_comp_neg_X_real, ← T.g_natDegree, coeff_natDegree,
    T.g_monic.leadingCoeff]
  simp [nu]

/-- Coefficient reciprocity of the actual recurrence denominator (`eq:delta-reciprocity`). -/
theorem delta_coeff_reciprocity (T : Triple) {i : ℕ} (hi : i ≤ T.d) :
    T.delta.coeff (T.d - i) = T.nu * T.delta.coeff i := by
  have hc := congrArg (fun Q : ℝ[X] => Q.coeff i) T.g_reverse
  change T.g.reverse.coeff i = T.g.coeff i at hc
  rw [coeff_reverse, T.g_natDegree, revAt_le hi] at hc
  rw [delta, coeff_comp_neg_X_real, coeff_comp_neg_X_real, hc,
    neg_one_pow_sub_real hi]
  unfold nu
  ring

@[simp] theorem responseNumerator_coeff_zero (T : Triple) :
    T.responseNumerator.coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [responseNumerator]

/-- The numerator has precisely the degree stated in Definition `def:data`. -/
theorem responseNumerator_monic (T : Triple) : T.responseNumerator.Monic := by
  have hp : (T.p.poly.comp (-X)).Monic := by
    unfold Monic
    rw [comp_neg_X_leadingCoeff_eq, T.p.even_degree.neg_one_pow,
      T.p.monic.leadingCoeff, one_mul]
  have hl : (X + 1 : ℝ[X]).Monic := by simpa using monic_X_add_C (1 : ℝ)
  exact (hl.pow _).mul hp

@[simp] theorem responseNumerator_natDegree (T : Triple) :
    T.responseNumerator.natDegree = T.d - 1 := by
  have hp : T.p.poly.comp (-X) ≠ 0 := by simp [T.p.ne_zero]
  have hl : (X + 1 : ℝ[X]) ≠ 0 := by
    exact (show (X + 1 : ℝ[X]).Monic by simpa using monic_X_add_C (1 : ℝ)).ne_zero
  rw [responseNumerator, natDegree_mul (pow_ne_zero _ hl) hp, natDegree_pow,
    show (X + 1 : ℝ[X]).natDegree = 1 by simpa using natDegree_X_add_C (1 : ℝ),
    mul_one, natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  have hk := T.kappa1_pos
  have hd := T.kappa1_add_degree
  omega

@[simp] theorem responseNumerator_coeff_top (T : Triple) :
    T.responseNumerator.coeff (T.d - 1) = 1 := by
  rw [← T.responseNumerator_natDegree, coeff_natDegree, T.responseNumerator_monic.leadingCoeff]

/-- The division-free construction is exactly the distinguished response numerator. -/
theorem responseNumerator_mul (T : Triple) :
    (1 + X) * T.responseNumerator = C T.nu * T.f.comp (-X) := by
  have hk : T.kappa1 - 1 + 1 = T.kappa1 := Nat.sub_add_cancel T.kappa1_pos
  have hn : C T.nu * C ((-1 : ℝ) ^ T.kappa1) = 1 := by
    rw [T.neg_one_pow_kappa1, ← C_mul]
    have hsq : T.nu * T.nu = 1 := by nlinarith [T.nu_sq]
    rw [hsq, C_1]
  rw [f, mul_comp, pow_comp]
  have hx : (X - 1 : ℝ[X]).comp (-X) = C (-1 : ℝ) * (X + 1) := by simp; ring
  rw [hx, mul_pow, ← C_pow]
  simp only [← mul_assoc, hn, one_mul]
  rw [responseNumerator, ← mul_assoc, show (1 + X : ℝ[X]) = X + 1 by ring,
    ← pow_succ', hk]

/-- The distinguished numerator is reciprocal, as required for `Ee=νe`. -/
theorem responseNumerator_reverse (T : Triple) :
    T.responseNumerator.reverse = T.responseNumerator := by
  have hl : (X + 1 : ℝ[X]).reverse = X + 1 := by
    have hx : (X : ℝ[X]).reverse = 1 := by
      simpa only [Polynomial.reverse, natDegree_X] using (Polynomial.reflect_one_X (R := ℝ))
    change (X + C (1 : ℝ)).reverse = X + 1
    rw [reverse_add_C, hx, natDegree_X, pow_one]
    simp [add_comm]
  have hp := reciprocal_comp_neg_X_real T.p.poly T.p.reciprocal T.p.even_degree
  have hpow : ∀ n : ℕ, ((X + 1 : ℝ[X]) ^ n).reverse = (X + 1) ^ n := by
    intro n
    induction n with
    | zero => simp only [pow_zero, ← C_1, reverse_C]
    | succ n ih => rw [pow_succ, reverse_mul_of_domain, ih, hl]
  rw [responseNumerator, reverse_mul_of_domain, hpow, hp]

/-- The manuscript's trace difference, expressed before any companion basis is chosen. -/
def traceDifference (T : Triple) : ℝ :=
  T.g.coeff (T.d - 1) - T.f.coeff (T.d - 1)

/-- Reciprocity identifies the trace difference with the first Taylor coefficient of `W`. -/
theorem traceDifference_eq_low_coeff (T : Triple) :
    T.traceDifference = T.g.coeff 1 - T.nu * T.f.coeff 1 := by
  have hd : 1 ≤ T.d := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) T.p_degree_lt)
  have hf := congrArg (fun Q : ℝ[X] => Q.coeff 1) T.f_reverse
  have hg := congrArg (fun Q : ℝ[X] => Q.coeff 1) T.g_reverse
  change T.f.reverse.coeff 1 = (C T.nu * T.f).coeff 1 at hf
  change T.g.reverse.coeff 1 = T.g.coeff 1 at hg
  rw [coeff_reverse, T.f_natDegree, revAt_le hd, coeff_C_mul] at hf
  rw [coeff_reverse, T.g_natDegree, revAt_le hd] at hg
  simp only [traceDifference, hf, hg]

/-- The first coefficient of the distinguished numerator. -/
theorem responseNumerator_coeff_one (T : Triple) :
    T.responseNumerator.coeff 1 = -T.nu * T.f.coeff 1 - 1 := by
  have h := congrArg (fun Q : ℝ[X] => Q.coeff 1) T.responseNumerator_mul
  change ((1 + X) * T.responseNumerator).coeff 1 = (C T.nu * T.f.comp (-X)).coeff 1 at h
  rw [mul_coeff_one, coeff_C_mul, coeff_comp_neg_X_real] at h
  simp only [coeff_add, coeff_one, coeff_X_zero, coeff_X_one,
    if_neg one_ne_zero, zero_add, add_zero, one_mul, pow_one,
    T.responseNumerator_coeff_zero] at h
  norm_num at h
  linarith

/-- The response coefficient relation `c(Xe)=δ−1` at the polynomial level. -/
theorem response_first_coefficient (T : Triple) :
    T.responseNumerator.coeff 1 - T.delta.coeff 1 = T.traceDifference - 1 := by
  rw [T.responseNumerator_coeff_one, delta, coeff_comp_neg_X_real,
    T.traceDifference_eq_low_coeff]
  simp only [pow_one]
  ring

/-- The coefficient definition of `δ` is exactly the difference of the sums
of the complex roots, counted with multiplicity (`lem:identities(d)`). -/
theorem traceDifference_eq_sum_roots (T : Triple) :
    (T.traceDifference : ℂ) =
      (T.f.map (algebraMap ℝ ℂ)).roots.sum - (T.g.map (algebraMap ℝ ℂ)).roots.sum := by
  have hd : 0 < T.d := lt_of_le_of_lt (Nat.zero_le _) T.p_degree_lt
  have hfd : (T.f.map (algebraMap ℝ ℂ)).natDegree = T.d := by
    rw [T.f_monic.natDegree_map, T.f_natDegree]
  have hgd : (T.g.map (algebraMap ℝ ℂ)).natDegree = T.d := by
    rw [T.g_monic.natDegree_map, T.g_natDegree]
  have hf := (IsAlgClosed.splits (T.f.map (algebraMap ℝ ℂ))).nextCoeff_eq_neg_sum_roots_of_monic
    (T.f_monic.map (algebraMap ℝ ℂ))
  have hg := (IsAlgClosed.splits (T.g.map (algebraMap ℝ ℂ))).nextCoeff_eq_neg_sum_roots_of_monic
    (T.g_monic.map (algebraMap ℝ ℂ))
  rw [nextCoeff_of_natDegree_pos (hfd.symm ▸ hd), hfd, coeff_map] at hf
  rw [nextCoeff_of_natDegree_pos (hgd.symm ▸ hd), hgd, coeff_map] at hg
  change (T.f.coeff (T.d - 1) : ℂ) = -_ at hf
  change (T.g.coeff (T.d - 1) : ℂ) = -_ at hg
  push_cast [traceDifference]
  rw [hf, hg]
  ring

/-- The distinguished forward response `W/(1+t)` as an actual formal power series. -/
def responseSeries (T : Triple) : PowerSeries ℝ :=
  (T.responseNumerator : PowerSeries ℝ) * (T.delta : PowerSeries ℝ)⁻¹

/-- The function `W` of Definition `def:data`, expanded at the origin. -/
def functionSeries (T : Triple) : PowerSeries ℝ :=
  ((C T.nu * T.f.comp (-X) : ℝ[X]) : PowerSeries ℝ) * (T.delta : PowerSeries ℝ)⁻¹

@[simp] theorem delta_series_constantCoeff (T : Triple) :
    PowerSeries.constantCoeff (T.delta : PowerSeries ℝ) = 1 := by
  simpa only [Polynomial.constantCoeff_coe] using T.delta_coeff_zero

@[simp] theorem responseSeries_constantCoeff (T : Triple) :
    PowerSeries.constantCoeff T.responseSeries = 1 := by
  simp only [responseSeries, map_mul, PowerSeries.constantCoeff_inv,
    T.delta_series_constantCoeff, inv_one, mul_one, Polynomial.constantCoeff_coe,
    T.responseNumerator_coeff_zero]

theorem delta_mul_responseSeries (T : Triple) :
    (T.delta : PowerSeries ℝ) * T.responseSeries = (T.responseNumerator : PowerSeries ℝ) := by
  rw [responseSeries, mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp), mul_one]

/-- The formal series construction has the prescribed distinguished numerator. -/
theorem one_add_X_mul_responseSeries (T : Triple) :
    (1 + PowerSeries.X) * T.responseSeries = T.functionSeries := by
  rw [responseSeries, functionSeries, ← mul_assoc]
  congr 1
  have hm := congrArg (fun P : ℝ[X] => (P : PowerSeries ℝ)) T.responseNumerator_mul
  simpa only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_X] using hm

@[simp] theorem responseSeries_coeff_one (T : Triple) :
    PowerSeries.coeff 1 T.responseSeries = T.traceDifference - 1 := by
  have h := congrArg (fun P : PowerSeries ℝ => PowerSeries.coeff 1 P) T.delta_mul_responseSeries
  change PowerSeries.coeff 1 ((T.delta : PowerSeries ℝ) * T.responseSeries) =
    PowerSeries.coeff 1 (T.responseNumerator : PowerSeries ℝ) at h
  rw [PowerSeries.coeff_one_mul, T.responseSeries_constantCoeff,
    T.delta_series_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_coe,
    mul_one, mul_one] at h
  have ht := T.response_first_coefficient
  linarith

@[simp] theorem functionSeries_constantCoeff (T : Triple) :
    PowerSeries.constantCoeff T.functionSeries = 1 := by
  rw [← T.one_add_X_mul_responseSeries, map_mul, map_add]
  simp

/-- The coefficient `δ` in `W=1+δt+O(t²)` is the trace/root-sum difference. -/
theorem functionSeries_coeff_one (T : Triple) :
    PowerSeries.coeff 1 T.functionSeries = T.traceDifference := by
  rw [← T.one_add_X_mul_responseSeries, PowerSeries.coeff_one_mul]
  simp only [map_add, map_one, PowerSeries.constantCoeff_X, add_zero,
    T.responseSeries_constantCoeff, T.responseSeries_coeff_one,
    map_add, PowerSeries.coeff_one, PowerSeries.coeff_one_X,
    if_neg one_ne_zero, zero_add, mul_one]
  ring

/-- The actual bilateral recurrence space supplied by the triple. -/
abbrev ModelSpace (T : Triple) := Sequence.space T.d T.delta.coeff

theorem dimension_pos (T : Triple) : 0 < T.d :=
  lt_of_le_of_lt (Nat.zero_le _) T.p_degree_lt

/-- The last recurrence coefficient is a unit, so both time directions exist. -/
def signUnit (T : Triple) : ℝˣ := Units.mk0 T.nu (by unfold nu; exact pow_ne_zero _ (by norm_num))

/-- The actual initial-value coordinates of the recurrence space. -/
def modelInitialEquiv (T : Triple) : T.ModelSpace ≃ₗ[ℝ] (Fin T.d → ℝ) :=
  Sequence.initialEquiv T.d T.delta.coeff T.dimension_pos T.delta_coeff_zero
    T.signUnit T.delta_coeff_top

instance modelFiniteDimensional (T : Triple) : FiniteDimensional ℝ T.ModelSpace :=
  FiniteDimensional.of_injective T.modelInitialEquiv.toLinearMap T.modelInitialEquiv.injective

@[simp] theorem model_finrank (T : Triple) : Module.finrank ℝ T.ModelSpace = T.d := by
  rw [T.modelInitialEquiv.finrank_eq, Module.finrank_fin_fun]

/-- The initial-value and triangular convolution isomorphisms applied to a triple. -/
def modelNumeratorEquiv (T : Triple) : T.ModelSpace ≃ₗ[ℝ] Polynomial.degreeLT ℝ T.d :=
  Sequence.numeratorEquiv T.d T.delta.coeff T.dimension_pos T.delta_coeff_zero
    T.signUnit T.delta_coeff_top

@[simp] theorem modelNumeratorEquiv_apply (T : Triple) (a : T.ModelSpace) :
    T.modelNumeratorEquiv a = Sequence.numerator T.d T.delta.coeff a := by
  apply Sequence.numeratorEquiv_apply

/-- The distinguished numerator as a member of the prescribed degree-bounded space. -/
def distinguishedPolynomial (T : Triple) : Polynomial.degreeLT ℝ T.d :=
  ⟨T.responseNumerator, Polynomial.mem_degreeLT.mpr
    ((Polynomial.natDegree_lt_iff_degree_lt T.responseNumerator_monic.ne_zero).mp
      (by rw [T.responseNumerator_natDegree]; exact Nat.sub_lt T.dimension_pos (by norm_num)))⟩

/-- The actual distinguished bilateral sequence, obtained from its fixed numerator. -/
def e (T : Triple) : T.ModelSpace := T.modelNumeratorEquiv.symm T.distinguishedPolynomial

@[simp] theorem numerator_e (T : Triple) :
    Sequence.numerator T.d T.delta.coeff T.e = T.distinguishedPolynomial := by
  rw [← T.modelNumeratorEquiv_apply]
  exact T.modelNumeratorEquiv.apply_symm_apply _

/-- Shift and signed reversal on the triple's recurrence space. -/
def modelX (T : Triple) : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace :=
  Sequence.shift T.d T.delta.coeff

def modelE (T : Triple) : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace :=
  Sequence.reversal T.d T.delta.coeff T.nu (fun _ hi => T.delta_coeff_reciprocity hi)

@[simp] theorem modelX_apply (T : Triple) (a : T.ModelSpace) (n : ℤ) :
    T.modelX a n = a (n + 1) := rfl

@[simp] theorem modelE_apply (T : Triple) (a : T.ModelSpace) (n : ℤ) :
    T.modelE a n = -a (-1 - n) := rfl

@[simp] theorem model_c_e (T : Triple) : Sequence.c T.e = 1 := by
  have hn := Sequence.numerator_eval_zero T.d T.delta.coeff T.dimension_pos T.delta_coeff_zero T.e
  rw [T.numerator_e] at hn
  change T.responseNumerator.eval 0 = Sequence.c T.e at hn
  rw [← hn, ← coeff_zero_eq_eval_zero, T.responseNumerator_coeff_zero]

/-- Reciprocity of the actual numerator gives the distinguished bilateral symmetry. -/
theorem modelE_e (T : Triple) : T.modelE T.e = T.nu • T.e := by
  apply T.modelNumeratorEquiv.injective
  rw [T.modelNumeratorEquiv_apply, T.modelNumeratorEquiv_apply]
  apply Subtype.ext
  change ((Sequence.numerator T.d T.delta.coeff (T.modelE T.e) :
      Polynomial.degreeLT ℝ T.d) : ℝ[X]) = _
  rw [modelE, Sequence.numerator_reversal T.d T.delta.coeff T.dimension_pos T.nu
    (by nlinarith [T.nu_sq]), map_smul, T.numerator_e]
  change C T.nu * reflect (T.d - 1) T.responseNumerator = T.nu • T.responseNumerator
  rw [← T.responseNumerator_natDegree]
  change C T.nu * T.responseNumerator.reverse = T.nu • T.responseNumerator
  rw [T.responseNumerator_reverse, Polynomial.smul_eq_C_mul]

/-- Definition `def:data` really supplies a rank-one system; none of the system
axioms are assumed as additional hypotheses on the triple. -/
def system (T : Triple) : RankOneSystem T.ModelSpace where
  ν := T.nu
  ν_sq := by nlinarith [T.nu_sq]
  X := T.modelX
  E := T.modelE
  e := T.e
  c := Sequence.c
  E_involutive a := by ext n; simp
  reverse a := by
    ext n
    change - -a (-1 - (-1 - n + 1)) = a (n - 1)
    simp only [neg_neg]
    rw [show (-1 : ℤ) - (-1 - n + 1) = n - 1 by omega]
  c_E a := by simp [Sequence.c, modelE, modelX, Sequence.shift, Sequence.translate]
  c_e := T.model_c_e
  E_e := T.modelE_e

@[simp] theorem system_e (T : Triple) : T.system.e = T.e := rfl
@[simp] theorem system_X (T : Triple) : T.system.X = T.modelX := rfl
@[simp] theorem system_E (T : Triple) : T.system.E = T.modelE := rfl
@[simp] theorem system_c (T : Triple) : T.system.c = Sequence.c := rfl
@[simp] theorem system_sign (T : Triple) : T.system.ν = T.nu := rfl

/-- The symmetry of the distinguished sequence stated after `lem:identities`. -/
theorem e_negative (T : Triple) (n : ℤ) : T.e (-1 - n) = -T.nu * T.e n := by
  have h := congrArg (fun a : T.ModelSpace => a n) T.modelE_e
  change -T.e (-1-n) = T.nu * T.e n at h
  linarith

end Triple
end HGM
