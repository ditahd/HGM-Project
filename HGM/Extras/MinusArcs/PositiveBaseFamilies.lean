import HGM.Core.Reversible.Positivity
import HGM.Core.Model.Companion
import HGM.Extras.MinusArcs.Flag
import HGM.Extras.MinusArcs.Arcs
import HGM.Extras.MinusArcs.PartialFractions
import HGM.Extras.MinusArcs.MinusCertificate
import HGM.Core.Model.Minimal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Ring.GeomSum

/-! # The two universal starting-base families

The two polynomial families displayed at Part I, lines 1223–1227.
The geometric sum is used for `(X^N-1)/(X-1)`, so its value at `1` and its
polynomial meaning are explicit.  The cited companion source is
the minus-arc flag construction, Theorem `thm:minus`; it is not used as an axiom.
-/

noncomputable section

namespace HGM.PositiveBaseFamilies

open Polynomial Finset

/-- The polynomial quotient `(X^N-1)/(X-1)`. -/
def geometricPolynomial (N : ℕ) : ℝ[X] := ∑ i ∈ range N, X ^ i

@[simp] theorem geometricPolynomial_coeff (N i : ℕ) :
    (geometricPolynomial N).coeff i = if i < N then 1 else 0 := by
  classical
  simp [geometricPolynomial, finset_sum_coeff, coeff_X_pow]

theorem geometricPolynomial_monic {N : ℕ} (hN : 0 < N) :
    (geometricPolynomial N).Monic := monic_geom_sum_X hN.ne'

@[simp] theorem geometricPolynomial_natDegree {N : ℕ} (hN : 0 < N) :
    (geometricPolynomial N).natDegree = N - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [geometricPolynomial_coeff, if_neg (by omega)]
  · rw [geometricPolynomial_coeff, if_pos (by omega)]
    exact one_ne_zero

theorem geometricPolynomial_mul (N : ℕ) :
    geometricPolynomial N * (X - 1) = (X : ℝ[X]) ^ N - 1 := geom_sum_mul X N

theorem geometricPolynomial_reverse {N : ℕ} (hN : 0 < N) :
    (geometricPolynomial N).reverse = geometricPolynomial N := by
  ext i
  rw [coeff_reverse, geometricPolynomial_natDegree hN]
  by_cases hi : i ≤ N - 1
  · rw [revAt_le hi, geometricPolynomial_coeff, geometricPolynomial_coeff,
      if_pos (by omega), if_pos (by omega)]
  · rw [revAt_eq_self_of_lt (by omega)]

@[simp] theorem geometricPolynomial_eval_one (N : ℕ) :
    (geometricPolynomial N).eval 1 = N := by simp [geometricPolynomial]

@[simp] theorem geometricPolynomial_eval_neg_one {N : ℕ} (hodd : Odd N) :
    (geometricPolynomial N).eval (-1) = 1 := by
  have h := congrArg (fun P : ℝ[X] => P.eval (-1)) (geometricPolynomial_mul N)
  simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow, hodd.neg_one_pow] at h
  linarith

/-- The denominator core polynomial of the odd-`N` family. -/
def geometricDefect (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) : CorePoly where
  poly := geometricPolynomial N
  monic := geometricPolynomial_monic (by omega)
  reciprocal := geometricPolynomial_reverse (by omega)
  even_degree := by
    rw [geometricPolynomial_natDegree (by omega)]
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  at_one_ne_zero := by rw [geometricPolynomial_eval_one]; exact_mod_cast (by omega : N ≠ 0)
  at_neg_one_ne_zero := by rw [geometricPolynomial_eval_neg_one hodd]; exact one_ne_zero

/-- The denominator core polynomial of the even-`N` family. -/
def powerDefect (N : ℕ) (hN : 4 ≤ N) (heven : Even N) : CorePoly where
  poly := X ^ N + 1
  monic := by simpa using monic_X_pow_add_C (1 : ℝ) (by omega : N ≠ 0)
  reciprocal := by
    change (X ^ N + C (1 : ℝ)).reverse = X ^ N + C 1
    rw [reverse_add_C]
    have hr : (X ^ N : ℝ[X]).reverse = 1 := by
      rw [← mul_one (X ^ N), reverse_X_pow_mul, ← C_1, reverse_C]
    rw [hr, natDegree_X_pow, C_1, one_mul]
    ring
  even_degree := by simpa only [← C_1, natDegree_X_pow_add_C] using heven
  at_one_ne_zero := by norm_num
  at_neg_one_ne_zero := by simp only [eval_add, eval_pow, eval_X, eval_one, heven.neg_one_pow]; norm_num

/-- `(1,(X^N-1)/(X-1),N-1)` for odd `N≥3`. -/
def geometricBase (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) : Triple where
  p := CorePoly.one
  q := geometricDefect N hN hodd
  d := N - 1
  coprime := by change IsCoprime (1 : ℝ[X]) _; exact isCoprime_one_left
  p_degree_lt := by simp only [CorePoly.one_poly, natDegree_one]; omega
  q_degree_le := by change (geometricPolynomial N).natDegree ≤ N - 1; rw [geometricPolynomial_natDegree (by omega)]

/-- `(1,X^N+1,N)` for even `N≥4`. -/
def powerBase (N : ℕ) (hN : 4 ≤ N) (heven : Even N) : Triple where
  p := CorePoly.one
  q := powerDefect N hN heven
  d := N
  coprime := by change IsCoprime (1 : ℝ[X]) _; exact isCoprime_one_left
  p_degree_lt := by simp only [CorePoly.one_poly, natDegree_one]; omega
  q_degree_le := by change (X ^ N + 1 : ℝ[X]).natDegree ≤ N; simp only [← C_1, natDegree_X_pow_add_C, le_refl]

theorem geometricBase_isBase (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) :
    (geometricBase N hN hodd).Base := by
  rw [Triple.base_iff]
  exact (geometricPolynomial_natDegree (by omega)).symm

theorem powerBase_isBase (N : ℕ) (hN : 4 ≤ N) (heven : Even N) :
    (powerBase N hN heven).Base := by
  rw [Triple.base_iff]
  exact (show (X ^ N + 1 : ℝ[X]).natDegree = N by simp only [← C_1, natDegree_X_pow_add_C]).symm

@[simp] theorem geometricBase_g (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) :
    (geometricBase N hN hodd).g = geometricPolynomial N := by
  simp [Triple.g, Triple.kappa2, geometricBase, geometricDefect, geometricPolynomial_natDegree (by omega : 0 < N)]

@[simp] theorem powerBase_g (N : ℕ) (hN : 4 ≤ N) (heven : Even N) :
    (powerBase N hN heven).g = X ^ N + 1 := by
  have hk : (powerBase N hN heven).kappa2 = 0 := powerBase_isBase N hN heven
  rw [Triple.g, hk, pow_zero, one_mul]
  rfl

private theorem shift_eq_neg_B (T : Triple) :
    T.system.X.toLinearMap = -T.system.B.toLinearMap := by
  apply LinearMap.ext
  intro v
  change T.system.X v = -T.system.B v
  rw [RankOneSystem.B_apply, neg_neg]

/-- The antiperiod of the actual odd-`N` base is `N`. -/
theorem geometricBase_antiperiod (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) :
    (geometricBase N hN hodd).system.X.toLinearMap ^ N = -LinearMap.id := by
  let T := geometricBase N hN hodd
  have hg : aeval T.system.B.toLinearMap (geometricPolynomial N) = 0 := by
    simpa [T] using T.model_B_aeval_g
  have hp := congrArg (aeval T.system.B.toLinearMap) (geometricPolynomial_mul N)
  simp only [map_mul, map_sub, map_pow, map_one, aeval_X, hg, zero_mul] at hp
  have hB : T.system.B.toLinearMap ^ N = 1 := (sub_eq_zero.mp hp.symm)
  rw [shift_eq_neg_B, hodd.neg_pow T.system.B.toLinearMap, hB]
  rfl

/-- The antiperiod of the actual even-`N` base is `N`. -/
theorem powerBase_antiperiod (N : ℕ) (hN : 4 ≤ N) (heven : Even N) :
    (powerBase N hN heven).system.X.toLinearMap ^ N = -LinearMap.id := by
  let T := powerBase N hN heven
  have hg : aeval T.system.B.toLinearMap (X ^ N + 1 : ℝ[X]) = 0 := by
    simpa [T] using T.model_B_aeval_g
  simp only [map_add, map_pow, map_one, aeval_X] at hg
  have hB : T.system.B.toLinearMap ^ N = -1 := (eq_neg_iff_add_eq_zero.mpr hg)
  rw [shift_eq_neg_B, heven.neg_pow T.system.B.toLinearMap, hB]
  rfl

/-- A canonical antiperiod is at least the dimension, since the first
`d` values of a recurrence sequence are arbitrary. -/
theorem dimension_le_antiperiod (T : Triple) {k : ℕ} (hk : 0 < k)
    (hanti : T.system.X.toLinearMap ^ k = -LinearMap.id) : T.d ≤ k := by
  by_contra hdim
  have hkd : k < T.d := by omega
  let v : Fin T.d → ℝ := Pi.single ⟨0, T.dimension_pos⟩ 1
  let a := T.modelInitialEquiv.symm v
  have hc (i : Fin T.d) : a i = v i := by
    have h := congrFun (T.modelInitialEquiv.apply_symm_apply v) i
    simpa only [Triple.modelInitialEquiv, Sequence.initialEquiv_apply] using h
  have ha0 : a 0 = 1 := by simpa [v] using hc ⟨0, T.dimension_pos⟩
  have hak : a k = 0 := by
    have hne : (⟨k, hkd⟩ : Fin T.d) ≠ ⟨0, T.dimension_pos⟩ := by
      intro h
      have hh := congrArg Fin.val h
      change k = 0 at hh
      omega
    simpa [v, Pi.single_apply, hne] using hc ⟨k, hkd⟩
  have hh := congrArg (fun L : T.ModelSpace →ₗ[ℝ] T.ModelSpace => T.system.c (L a)) hanti
  have hpow : (T.system.X.toLinearMap ^ k) a = (T.system.X ^ k) a := by
    simp only [Module.End.pow_apply, LinearEquiv.pow_apply, LinearEquiv.coe_coe]
  change T.system.c ((T.system.X.toLinearMap ^ k) a) = T.system.c (-a) at hh
  rw [hpow, T.system_c_pow] at hh
  change a k = -(a 0) at hh
  rw [ha0, hak] at hh
  norm_num at hh

theorem powerBase_least_antiperiod (N : ℕ) (hN : 4 ≤ N) (heven : Even N)
    (k : ℕ) (hk : 0 < k)
    (hanti : (powerBase N hN heven).system.X.toLinearMap ^ k = -LinearMap.id) : N ≤ k :=
  dimension_le_antiperiod (powerBase N hN heven) hk hanti

theorem geometricBase_least_antiperiod (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N)
    (k : ℕ) (hk : 0 < k)
    (hanti : (geometricBase N hN hodd).system.X.toLinearMap ^ k = -LinearMap.id) : N ≤ k := by
  let T := geometricBase N hN hodd
  have hdim : N - 1 ≤ k := dimension_le_antiperiod T hk hanti
  by_contra hNk
  have hkN : k = N - 1 := by omega
  have hkeven : Even k := by
    rw [hkN]
    obtain ⟨r, hr⟩ := hodd
    exact ⟨r, by omega⟩
  have hk2 : 2 ≤ k := by omega
  have hB : T.system.B.toLinearMap ^ k = -LinearMap.id := by
    rwa [shift_eq_neg_B, hkeven.neg_pow T.system.B.toLinearMap] at hanti
  have hann : aeval T.system.B.toLinearMap (X ^ k + 1 : ℝ[X]) = 0 := by
    simp only [map_add, map_pow, aeval_X, map_one, hB]
    exact neg_add_cancel _
  have hchar : T.system.B.toLinearMap.charpoly = (X ^ k + 1 : ℝ[X]) :=
    HGM.Companion.charpoly_eq_of_observations T.dimension_pos T.model_finrank
      T.system.B.toLinearMap Sequence.c T.model_B_observations_surjective (X ^ k + 1)
      (by simpa using monic_X_pow_add_C (1 : ℝ) hk.ne')
      (by simp only [← C_1, natDegree_X_pow_add_C]; exact hkN) hann
  have heq : (X ^ k + 1 : ℝ[X]) = T.g := hchar.symm.trans T.model_B_charpoly
  have hcoeff := congrArg (fun P : ℝ[X] => P.coeff 1) heq
  change (X ^ k + 1 : ℝ[X]).coeff 1 = T.g.coeff 1 at hcoeff
  rw [show T.g = geometricPolynomial N from geometricBase_g N hN hodd] at hcoeff
  rw [geometricPolynomial_coeff, if_pos (by omega)] at hcoeff
  simp only [coeff_add, coeff_X_pow, if_neg (by omega : 1 ≠ k), coeff_one,
    if_neg (by decide : ¬ (1 : ℕ) = 0), add_zero] at hcoeff
  exact zero_ne_one hcoeff

@[simp] theorem powerBase_delta (N : ℕ) (hN : 4 ≤ N) (heven : Even N) :
    (powerBase N hN heven).delta = X ^ N + 1 := by
  rw [Triple.delta, powerBase_g]
  simp only [add_comp, pow_comp, X_comp, one_comp, heven.neg_pow]

theorem geometricBase_delta_mul (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) :
    (geometricBase N hN hodd).delta * (X + 1) = X ^ N + 1 := by
  have hc := congrArg (fun P : ℝ[X] => P.comp (-X)) (geometricPolynomial_mul N)
  simp only [mul_comp, sub_comp, pow_comp, X_comp, one_comp, hodd.neg_pow] at hc
  rw [Triple.delta, geometricBase_g]
  calc
    _ = -((geometricPolynomial N).comp (-X) * (-X - 1)) := by ring
    _ = _ := by rw [hc]; ring

@[simp] theorem powerBase_responseNumerator (N : ℕ) (hN : 4 ≤ N) (heven : Even N) :
    (powerBase N hN heven).responseNumerator = (X + 1) ^ (N - 1) := by
  simp [Triple.responseNumerator, Triple.kappa1, powerBase, CorePoly.one]

@[simp] theorem geometricBase_responseNumerator (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) :
    (geometricBase N hN hodd).responseNumerator = (X + 1) ^ (N - 2) := by
  simp [Triple.responseNumerator, Triple.kappa1, geometricBase, CorePoly.one, Nat.sub_sub]

/-- Both starting-base families have the same formal response. -/
def minusResponse (N : ℕ) : PowerSeries ℝ :=
  (((X + 1) ^ (N - 1) : ℝ[X]) : PowerSeries ℝ) *
    ((X ^ N + 1 : ℝ[X]) : PowerSeries ℝ)⁻¹

theorem powerBase_responseSeries (N : ℕ) (hN : 4 ≤ N) (heven : Even N) :
    (powerBase N hN heven).responseSeries = minusResponse N := by
  rw [Triple.responseSeries, powerBase_responseNumerator, powerBase_delta]
  rfl

theorem geometricBase_responseSeries (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) :
    (geometricBase N hN hodd).responseSeries = minusResponse N := by
  let T := geometricBase N hN hodd
  change T.responseSeries =
    (((X + 1) ^ (N - 1) : ℝ[X]) : PowerSeries ℝ) *
      ((X ^ N + 1 : ℝ[X]) : PowerSeries ℝ)⁻¹
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp; positivity)).mpr
  have hd : ((T.delta * (X + 1) : ℝ[X]) : PowerSeries ℝ) =
      ((X ^ N + 1 : ℝ[X]) : PowerSeries ℝ) :=
    congrArg (fun P : ℝ[X] => (P : PowerSeries ℝ)) (geometricBase_delta_mul N hN hodd)
  have hn := T.delta_mul_responseSeries
  rw [← hd]
  simp only [Polynomial.coe_mul]
  calc
    T.responseSeries * ((T.delta : PowerSeries ℝ) * ((X + 1 : ℝ[X]) : PowerSeries ℝ)) =
        ((T.delta : PowerSeries ℝ) * T.responseSeries) * ((X + 1 : ℝ[X]) : PowerSeries ℝ) := by ring
    _ = (T.responseNumerator : PowerSeries ℝ) * ((X + 1 : ℝ[X]) : PowerSeries ℝ) := by rw [hn]
    _ = _ := by
      rw [geometricBase_responseNumerator]
      rw [← Polynomial.coe_mul, ← pow_succ, show N - 2 + 1 = N - 1 by omega]

theorem minusResponse_mul_den (N : ℕ) :
    minusResponse N * ((X ^ N + 1 : ℝ[X]) : PowerSeries ℝ) =
      (((X + 1) ^ (N - 1) : ℝ[X]) : PowerSeries ℝ) := by
  exact (PowerSeries.eq_mul_inv_iff_mul_eq (by simp; positivity)).mp rfl

theorem minusResponse_coeff {N k : ℕ} (hk : k < N) :
    PowerSeries.coeff k (minusResponse N) = ((N - 1).choose k : ℝ) := by
  have hh := congrArg (PowerSeries.coeff k) (minusResponse_mul_den N)
  have he : ((X ^ N + 1 : ℝ[X]) : PowerSeries ℝ) = PowerSeries.X ^ N + 1 := by simp
  rw [he, mul_add, mul_one, mul_comm (minusResponse N) (PowerSeries.X ^ N)] at hh
  simp only [map_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega : ¬ N ≤ k),
    zero_add, Polynomial.coeff_coe, coeff_X_add_one_pow] at hh
  exact hh

theorem geometricBase_e_before_antiperiod (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N)
    (k : ℕ) (hk : k < N) : (geometricBase N hN hodd).e k = ((N - 1).choose k : ℝ) := by
  let T := geometricBase N hN hodd
  have hh := congrArg (PowerSeries.coeff k) (geometricBase_responseSeries N hN hodd)
  rw [← T.system_response, RankOneSystem.coeff_response, T.system_c_pow, minusResponse_coeff hk] at hh
  exact hh

theorem powerBase_e_before_antiperiod (N : ℕ) (hN : 4 ≤ N) (heven : Even N)
    (k : ℕ) (hk : k < N) : (powerBase N hN heven).e k = ((N - 1).choose k : ℝ) := by
  let T := powerBase N hN heven
  have hh := congrArg (PowerSeries.coeff k) (powerBase_responseSeries N hN heven)
  rw [← T.system_response, RankOneSystem.coeff_response, T.system_c_pow, minusResponse_coeff hk] at hh
  exact hh

/-- The actual full-minus nodes used by both starting-base families. -/
def minusNodes (N : ℕ) : Fin (N / 2) → ℝ := fun i => Dwork.minusAngle N i.val

/-- The real spectral floor at the complete minus arc. -/
def minusSpectral (N : ℕ) (hN : 3 ≤ N) :
    RankOneSystem (Dwork.Coordinates (N / 2)) :=
  Dwork.spectralSystem (Dwork.weights (minusNodes N))
    (Dwork.prefixEpsilon (minusNodes N) (N / 2))
    (Dwork.prefixEpsilon_total _
      (by intro i j h; apply Fin.ext; exact (Dwork.minusAngle_strictMono N (by omega)).injective h)
      (fun i => Dwork.minusAngle_bounds (by omega) (by omega) i.isLt)
      _ (by omega) le_rfl)

private theorem prefixSet_minusNodes (N r : ℕ) (hr : r ≤ N / 2) :
    Dwork.prefixSet (minusNodes N) r = Dwork.minusArc N r := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr (Finset.mem_filter.mp hi).2,rfl⟩
  · intro ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have hir : i < r := Finset.mem_range.mp hi
    exact Finset.mem_image.mpr ⟨⟨i,lt_of_lt_of_le hir hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hir⟩,rfl⟩

private theorem minusG_zero_row (N : ℕ) (hN : 0 < N) : Dwork.sinePolynomial N 0 = 1 := by
  ext j
  rw [Dwork.sinePolynomial_coeff]
  cases j with
  | zero => simpa using Dwork.sineBinomialNat_zero hN
  | succ j => simp [Dwork.sineBinomialNat,Polynomial.coeff_one]

private theorem minusG_one_row (N : ℕ) (hN : 1 < N) :
    Dwork.sinePolynomial N 1 = 1 + X := by
  ext j
  rw [Dwork.sinePolynomial_coeff]
  rcases j with _ | j
  · simpa using Dwork.sineBinomialNat_zero hN
  rcases j with _ | j
  · have he := Dwork.sineBinomialNat_symm N 1 1 le_rfl
    norm_num only [Nat.sub_self] at he
    rw [he,Dwork.sineBinomialNat_zero hN]
    simp [Polynomial.coeff_one]
  · simp [Dwork.sineBinomialNat,Polynomial.coeff_one,Polynomial.coeff_X]

theorem minusSpectral_response_mul_den (N : ℕ) (hN : 3 ≤ N) :
    (minusSpectral N hN).response * ((X ^ N + 1 : ℝ[X]) : PowerSeries ℝ) =
      (((1 + X) ^ (2 * (N / 2) - 1) * Dwork.minusG N (N / 2) : ℝ[X]) : PowerSeries ℝ) := by
  let θ := minusNodes N
  have hNp : 0 < N := by omega
  have hinj : Function.Injective θ := by
    intro i j h
    apply Fin.ext
    exact (Dwork.minusAngle_strictMono N hNp).injective h
  have hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi :=
    fun i => Dwork.minusAngle_bounds hNp (by omega) i.isLt
  have hresponse : (minusSpectral N hN).response =
      PowerSeries.mk (fun n : ℕ => Dwork.average (Dwork.minusArc N (N / 2)) (Dwork.D (n : ℤ))) := by
    ext n
    rw [PowerSeries.coeff_mk]
    change PowerSeries.coeff n (Dwork.spectralSystem (Dwork.weights θ)
      (Dwork.prefixEpsilon θ (N / 2)) _).response = _
    rw [Dwork.spectral_response_coeff θ hinj hθ (N / 2) (by omega) le_rfl n,
      prefixSet_minusNodes N (N / 2) le_rfl]
  have hne : (Dwork.minusArc N (N / 2)).Nonempty :=
    Finset.card_pos.mp (by rw [Dwork.minusArc_card N (N / 2) hNp]; omega)
  have hseries := Dwork.average_D_series_mul_deltaSet hne
    (Dwork.minusArc_bounds hNp (by omega : 2 * (N / 2) ≤ N))
  rw [Dwork.minusArc_card N (N / 2) hNp] at hseries
  have hfactor : ((Dwork.deltaSet (Dwork.minusArc N (N/2))*Dwork.minusG N (N/2) : ℝ[X]) :
      PowerSeries ℝ) = ((X ^ N + 1 : ℝ[X]) : PowerSeries ℝ) := by
    simpa only [add_comm (1 : ℝ[X]) (X ^ N)] using
      congrArg (fun P : ℝ[X] => (P : PowerSeries ℝ))
        (Dwork.minusArc_mul_minusG hNp (by omega : 1 ≤ N / 2) (by omega : 2 * (N / 2) ≤ N))
  rw [Polynomial.coe_mul] at hfactor
  rw [← hfactor,← mul_assoc,hresponse,hseries]
  simp only [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_add,
    Polynomial.coe_one,Polynomial.coe_X]

/-- The complete-minus spectral floor has exactly the canonical rational
response of the two displayed families. -/
theorem minusSpectral_response (N : ℕ) (hN : 3 ≤ N) :
    (minusSpectral N hN).response = minusResponse N := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp; positivity)).mpr
  rw [minusSpectral_response_mul_den]
  congr 1
  have hrem : N - 2 * (N / 2) = 0 ∨ N - 2 * (N / 2) = 1 := by omega
  rcases hrem with hrem | hrem
  · rw [Dwork.minusG,hrem,minusG_zero_row N (by omega),mul_one,add_comm (1 : ℝ[X]) X]
    congr 1
    omega
  · rw [Dwork.minusG,hrem,minusG_one_row N (by omega),← pow_succ,add_comm (1 : ℝ[X]) X]
    congr 1
    omega

/-- The explicit closed flag cone, transported through the proved response
dictionary to a canonical minimal sequence model. -/
def minusResponsePhased (N : ℕ) (hN : 3 ≤ N) (T : Triple)
    (hν : T.nu = 1) (hresponse : T.responseSeries = minusResponse N)
    (hdim : T.d = 2*(N/2))
    (hanti : T.system.X.toLinearMap ^ N = -LinearMap.id)
    (hleast : ∀ k, 0 < k → T.system.X.toLinearMap ^ k = -LinearMap.id → N ≤ k) :
    T.EvenPhasedSystem N := by
  let θ := minusNodes N
  have hinj : Function.Injective θ := by
    intro i j h
    apply Fin.ext
    exact (Dwork.minusAngle_strictMono N (by omega)).injective h
  have hθ : ∀ i, 0 < θ i ∧ θ i < Real.pi :=
    fun i => Dwork.minusAngle_bounds (by omega) (by omega) i.isLt
  have heps := Dwork.prefixEpsilon_total θ hinj hθ (N/2) (by omega) le_rfl
  let K := (Dwork.minus_flag_decoupled N (N/2) (N/2) hN (by omega) le_rfl).closure
  have hsresponse : (Dwork.spectralSystem (Dwork.weights θ)
      (Dwork.prefixEpsilon θ (N/2)) heps).response = T.system.response := by
    change (minusSpectral N hN).response = T.system.response
    rw [minusSpectral_response,T.system_response,hresponse]
  have hUN : ∀ i : Fin (N/2), Dwork.U (N : ℤ) (θ i) = 0 := by
    intro i
    have hh := Dwork.minusAngle_U_sub N i.val (by omega : 0 < N) 0
    simpa only [sub_zero,Dwork.U_zero] using hh
  exact K.toTargetEvenPhased hθ heps (by omega) hUN isClosed_closure isClosed_closure
    T.system T.system_reachable T.system_observable (by rw [T.system_sign,hν]) hsresponse
    (by rw [T.model_finrank,hdim]) hanti hleast

/-- The universal odd-`N` geometric base has a literal finite-order cone certificate
with least antiperiod `N`. -/
def geometricBase_phased (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) :
    (geometricBase N hN hodd).EvenPhasedSystem N := by
  have he : Even (N-1) := by obtain ⟨l,hl⟩ := hodd; exact ⟨l,by omega⟩
  apply minusResponsePhased N hN (geometricBase N hN hodd)
    (by change (-1 : ℝ)^(N-1) = 1; exact he.neg_one_pow)
    (geometricBase_responseSeries N hN hodd)
    (by change N-1 = 2*(N/2); obtain ⟨l,hl⟩ := hodd; omega)
    (geometricBase_antiperiod N hN hodd) (geometricBase_least_antiperiod N hN hodd)

/-- The universal even-`N` power base has a literal finite-order cone certificate
with least antiperiod `N`. -/
def powerBase_phased (N : ℕ) (hN : 4 ≤ N) (heven : Even N) :
    (powerBase N hN heven).EvenPhasedSystem N :=
  minusResponsePhased N (by omega) (powerBase N hN heven)
    (by change (-1 : ℝ)^N = 1; exact heven.neg_one_pow)
    (powerBase_responseSeries N hN heven)
    (by change N = 2*(N/2); obtain ⟨l,hl⟩ := heven; omega)
    (powerBase_antiperiod N hN heven) (powerBase_least_antiperiod N hN heven)

theorem geometricBase_positive (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) :
    (geometricBase N hN hodd).PositiveBase :=
  ⟨geometricBase_isBase N hN hodd,N,⟨geometricBase_phased N hN hodd⟩⟩

theorem powerBase_positive (N : ℕ) (hN : 4 ≤ N) (heven : Even N) :
    (powerBase N hN heven).PositiveBase :=
  ⟨powerBase_isBase N hN heven,N,⟨powerBase_phased N hN heven⟩⟩

end HGM.PositiveBaseFamilies
