import HGM.Lorentzian.RationalCore.SignedCycle
import HGM.Core.FreeGroups.PingPongCanonical
import HGM.Core.Reversible.FiniteOrder
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Part II, Section 9: Separating Hyperplanes and Theorem E

This module formalizes Section 9 of Part II:
- **Proposition 4.1 (`prop:hyperplane-pingpong`)**:
  Projective free-product presentations `ℤ/2ℤ * ℤ` (infinite order `X`) and `ℤ/2ℤ * ℤ/Mℤ`
  (finite order `M ≥ 3`) from a separating hyperplane `v^⊥` through `e`.
- **Remark 4.2 (`rem:linear-presentations`)**:
  Linear lifts (`ℤ/2ℤ * ℤ`, `ℤ/2ℤ * ℤ/Mℤ` for even `M`, and central involution `-I = B^M` for odd `M`).
- **Lemma 4.3 (`lem:finite-A-obstruction`)**:
  Finite order of `A` obstructs `IsFreePair (projectiveAction U) (projectiveAction B)`.
- **Theorem 4.4 (`thm:separator`)**:
  Canonical separator `v = X (I + X)^{-2} e`, uniqueness up to positive scalar, exact generating
  series in `PowerSeries ℝ`, exact equivalence with Taylor nonnegativity of
  `H(t) = W(t)/(1 + t)^4 - 2λ/(1 - t^2)`, and projective free-product presentations (which imply
  Zariski density and thinness via `thin_of_projective_free_product` when integral with `n ≥ 5`).
- **Illustrative rank-3 and rank-5 separator examples**:
  `(x - 1)^3, (x + 1)^3` (`ℤ/2ℤ * ℤ` in rank 3) and `(x - 1)^3 Φ_3, (x + 1)^3 Φ_6`
  (`ℤ/2ℤ * ℤ`, Zariski dense, and thin in rank 5).
- **Theorem B (`thm:eight-families`)**:
  All 8 infinite free-product subfamilies of Table 2 for all odd `n ≥ 5`.
- **Low-rank separating-series certificates (`low_rank_separator_families`)** (supporting
  Proposition 4.5 / Corollary 4.7 for the seven named families):
  Low-rank separating-series certificates for (i) `M3(j, n)` (`n ∈ {5, 7, 9}`, proper odd `j`)
  and `M3(3, 5)`, (ii) `N4(j, k, n)` with `L = ℓ(k + 1) ≤ 8`, and (iii) `N3(3, 6, 7)`, `N3(1, 2, 7)`.
-/

noncomputable section

open Polynomial HGM.PingPong

namespace HGM.Lorentzian

/-! ### 1. Spectral, order, and light-cone helpers -/

/-- For any odd-dimensional triple, `-T.delta` is monic of degree `T.d`. -/
theorem neg_delta_monic (T : HGM.Triple) (hodd : Odd T.d) : (-T.delta).Monic := by
  have h1 : T.delta.coeff T.d = -1 := by
    have hrev := T.delta_coeff_reciprocity (show T.d ≤ T.d from le_rfl)
    rw [Nat.sub_self] at hrev
    have h0 : T.delta.coeff 0 = 1 := T.delta_coeff_zero
    have hnu : T.nu = -1 := hodd.neg_one_pow
    rw [h0, hnu] at hrev; linarith
  have hdeg : (-T.delta).natDegree = T.d := by
    rw [Polynomial.natDegree_neg, T.delta_natDegree]
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_neg, h1, neg_neg]

/-- `T.delta` annihilates `T.system.X` on `T.ModelSpace`. -/
theorem aeval_X_delta_eq_zero (T : HGM.Triple) :
    Polynomial.aeval T.system.X.toLinearMap T.delta = 0 := by
  have hB : Polynomial.aeval T.system.B.toLinearMap T.g = 0 := by
    rw [← T.model_B_charpoly]
    exact LinearMap.aeval_self_charpoly T.system.B.toLinearMap
  have hBX : T.system.B.toLinearMap = -T.system.X.toLinearMap :=
    LinearMap.ext fun v => HGM.RankOneSystem.B_apply T.system v
  have hcomp : Polynomial.aeval T.system.X.toLinearMap (T.g.comp (-X)) =
      Polynomial.aeval (-T.system.X.toLinearMap) T.g := by
    rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X]
  change Polynomial.aeval T.system.X.toLinearMap (T.g.comp (-X)) = 0
  rw [hcomp, ← hBX, hB]

/-- Because `T.system.X` is cyclic of dimension `T.d = T.delta.natDegree`, a polynomial
`P : ℝ[X]` annihilates `T.system.X` iff `T.delta ∣ P`. -/
theorem aeval_X_eq_zero_iff_delta_dvd (T : HGM.Triple) (hodd : Odd T.d) (P : ℝ[X]) :
    Polynomial.aeval T.system.X.toLinearMap P = 0 ↔ T.delta ∣ P := by
  constructor
  · intro hP
    have hmon : (-T.delta).Monic := neg_delta_monic T hodd
    have hdiv := Polynomial.modByMonic_add_div P hmon
    let Rem := P %ₘ (-T.delta)
    have hRem_ann : Polynomial.aeval T.system.X.toLinearMap Rem = 0 := by
      have h1 := congrArg (Polynomial.aeval T.system.X.toLinearMap) hdiv
      simp only [map_add, map_mul, map_neg, aeval_X_delta_eq_zero, neg_zero, zero_mul, add_zero,
        hP] at h1
      exact h1
    have hRem_zero : Rem = 0 := by
      by_contra hne
      have hdeg_lt : Rem.natDegree < T.d := by
        have hlt := Polynomial.degree_modByMonic_lt P hmon
        rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hmon.ne_zero,
          Polynomial.natDegree_neg, T.delta_natDegree] at hlt
        exact WithBot.coe_lt_coe.mp hlt
      have hle := (finrank_orbit_le_and_ann T.system.X.toLinearMap T.e Rem hne
        (by rw [hRem_ann]; rfl)).2
      have hspan : Submodule.span ℝ (Set.range fun h : ℕ => (T.system.X.toLinearMap ^ h) T.e) = ⊤ :=
        T.modelX_cyclic
      rw [hspan, finrank_top, T.model_finrank] at hle
      omega
    change Rem + (-T.delta) * (P /ₘ (-T.delta)) = P at hdiv
    rw [hRem_zero, zero_add] at hdiv
    refine ⟨-(P /ₘ (-T.delta)), ?_⟩
    linear_combination -hdiv
  · rintro ⟨Q, rfl⟩
    rw [map_mul, aeval_X_delta_eq_zero, zero_mul]

/-- Every admissible triple has a nonzero vector fixed by `T.system.X` (eigenvalue `1`). -/
theorem exists_fixed_vec_X (T : HGM.Triple) (ha : T.Admissible) (hodd : Odd T.d) :
    ∃ w : T.ModelSpace, w ≠ 0 ∧ T.system.X w = w := by
  have hdiv : (X - 1 : ℝ[X]) ∣ T.delta := Polynomial.dvd_iff_isRoot.mpr (T.delta_eval_one ha)
  obtain ⟨Q, hQ⟩ := hdiv
  have hQ_ne : Polynomial.aeval T.system.X.toLinearMap Q ≠ 0 := by
    intro h0
    have hdvd := (aeval_X_eq_zero_iff_delta_dvd T hodd Q).mp h0
    obtain ⟨R, hR⟩ := hdvd
    have hQ_zero : Q = 0 := by
      by_contra hQ0
      have hdel_ne : T.delta ≠ 0 := by
        have h1 := (neg_delta_monic T hodd).ne_zero
        exact fun h => h1 (by simp [h])
      have hdeg1 : T.delta.natDegree = 1 + Q.natDegree := by
        rw [hQ, Polynomial.natDegree_mul (by intro h; have := congrArg (fun p => p.eval 0) h; norm_num at this) hQ0,
          show (1 : ℝ[X]) = C 1 from rfl, Polynomial.natDegree_X_sub_C]
      have hR_ne : R ≠ 0 := fun h => hQ0 (by rw [hR, h, mul_zero])
      have hdeg2 : Q.natDegree = T.delta.natDegree + R.natDegree := by
        rw [hR, Polynomial.natDegree_mul hdel_ne hR_ne]
      omega
    have hdel_ne : T.delta ≠ 0 := fun h => (neg_delta_monic T hodd).ne_zero (by simp [h])
    exact hdel_ne (by rw [hQ, hQ_zero, mul_zero])
  have hex : ∃ v : T.ModelSpace, Polynomial.aeval T.system.X.toLinearMap Q v ≠ 0 := by
    by_contra! hall; exact hQ_ne (LinearMap.ext hall)
  obtain ⟨v, hv⟩ := hex
  refine ⟨Polynomial.aeval T.system.X.toLinearMap Q v, hv, ?_⟩
  have hkill : Polynomial.aeval T.system.X.toLinearMap (X - 1 : ℝ[X])
      (Polynomial.aeval T.system.X.toLinearMap Q v) = 0 := by
    rw [← Module.End.mul_apply, ← map_mul, ← hQ, aeval_X_delta_eq_zero, LinearMap.zero_apply]
  simp only [map_sub, Polynomial.aeval_X, map_one, LinearMap.sub_apply, Module.End.one_apply,
    LinearEquiv.coe_coe, sub_eq_zero] at hkill
  exact hkill

/-- Projective equality `projectiveAction (-g) = projectiveAction g`. -/
theorem projectiveAction_neg_trans {V : Type*} [AddCommGroup V] [Module ℝ V] (g : V ≃ₗ[ℝ] V) :
    projectiveAction (g.trans (LinearEquiv.neg ℝ)) = projectiveAction g := by
  have heq : g.trans (LinearEquiv.neg ℝ) = (LinearEquiv.neg ℝ) * g := by
    ext v; rfl
  rw [heq, map_mul]
  have hneg : projectiveAction (LinearEquiv.neg (R := ℝ) (M := V)) = 1 :=
    projectiveAction_eq_one_of_scalar _ (-1) (by ext v; simp)
  rw [hneg, one_mul]

theorem projectiveAction_B_eq_X (T : HGM.Triple) :
    projectiveAction T.system.B = projectiveAction T.system.X :=
  projectiveAction_neg_trans T.system.X

theorem projectiveAction_U_eq_signedReflection (T : HGM.Triple) :
    projectiveAction T.system.U = projectiveAction T.system.signedReflection :=
  (projectiveAction_neg_trans T.system.U).symm

/-- Because `X` has eigenvalue `1`, a power `X^k` is scalar iff `X^k = 1`. -/
theorem projectiveAction_B_zpow_eq_one_iff (T : HGM.Triple) (ha : T.Admissible) (hodd : Odd T.d)
    (k : ℤ) :
    (projectiveAction T.system.B) ^ k = 1 ↔ T.system.X ^ k = 1 := by
  rw [projectiveAction_B_eq_X, ← map_zpow, projectiveAction_eq_one_iff_scalar]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨w, hw0, hw⟩ := exists_fixed_vec_X T ha hodd
    have hwk : (T.system.X ^ k) w = w := by
      have hnat : ∀ n : ℕ, (T.system.X ^ n) w = w := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', LinearEquiv.mul_apply, ih, hw]
      cases k with
      | ofNat n => simpa using hnat n
      | negSucc n =>
        have h1 := hnat (n + 1)
        have h2 := congrArg (fun x => (T.system.X ^ (n + 1))⁻¹ x) h1
        simpa only [zpow_negSucc, ← LinearEquiv.mul_apply, inv_mul_cancel,
          LinearEquiv.coe_one, id_eq] using h2.symm
    have hrw : (T.system.X ^ k) w = r • w := congrArg (fun f => f w) hr
    have hr1 : r = 1 := by
      have hdiff : (r - 1) • w = 0 := by rw [sub_smul, one_smul, ← hrw, hwk, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hw0)
    rw [hr1, one_smul] at hr
    exact LinearEquiv.toLinearMap_injective hr
  · intro h1; refine ⟨1, ?_⟩; rw [h1]; ext v; simp

theorem orderOf_projectiveAction_B_eq_X (T : HGM.Triple) (ha : T.Admissible) (hodd : Odd T.d) :
    orderOf (projectiveAction T.system.B) = orderOf T.system.X := by
  have hiff : ∀ n : ℕ, (projectiveAction T.system.B) ^ n = 1 ↔ T.system.X ^ n = 1 := fun n => by
    simpa only [zpow_natCast] using projectiveAction_B_zpow_eq_one_iff T ha hodd (n : ℤ)
  exact orderOf_eq_orderOf_iff.mpr hiff

theorem isOfFinOrder_projectiveAction_B_iff (T : HGM.Triple) (ha : T.Admissible) (hodd : Odd T.d) :
    IsOfFinOrder (projectiveAction T.system.B) ↔ IsOfFinOrder T.system.X := by
  simp only [isOfFinOrder_iff_pow_eq_one]
  refine ⟨fun ⟨n, hn, h⟩ => ⟨n, hn, ?_⟩, fun ⟨n, hn, h⟩ => ⟨n, hn, ?_⟩⟩
  · exact (projectiveAction_B_zpow_eq_one_iff T ha hodd n).mp (by simpa using h)
  · exact (projectiveAction_B_zpow_eq_one_iff T ha hodd n).mpr (by simpa using h) |> (by simpa using ·)

/-- Whenever `2 ≤ T.kappa2` (in particular `κ₂ = 3`), `X` has infinite order because `(X - 1)^2 ∣ T.delta`
cannot divide `X^M - 1` for any `M ≥ 1`. -/
theorem not_isOfFinOrder_X_of_two_le_kappa2 (T : HGM.Triple) (hodd : Odd T.d)
    (hk2 : 2 ≤ T.kappa2) : ¬ IsOfFinOrder T.system.X := by
  intro hfin
  obtain ⟨M, hM, hXM⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hann : Polynomial.aeval T.system.X.toLinearMap (X ^ M - 1 : ℝ[X]) = 0 := by
    ext v
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, LinearMap.sub_apply,
      Module.End.one_apply, LinearMap.zero_apply, linearEquiv_toLinearMap_pow_apply, hXM,
      LinearEquiv.coe_one, id_eq, sub_self]
  have hdvd : T.delta ∣ (X ^ M - 1 : ℝ[X]) := (aeval_X_eq_zero_iff_delta_dvd T hodd _).mp hann
  have h2dvd : (X - 1 : ℝ[X]) ^ 2 ∣ T.delta := by
    have hfac : T.delta = (-1 : ℝ[X]) ^ T.kappa2 * (X - 1) ^ T.kappa2 * T.q.poly.comp (-X) := by
      change ((X + 1) ^ T.kappa2 * T.q.poly).comp (-X) = _
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.one_comp, show (-X + 1 : ℝ[X]) = -(X - 1) by ring, neg_pow]
    rw [hfac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ hk2) _) _
  obtain ⟨Q, hQ⟩ := h2dvd.trans hdvd
  have hderiv := congrArg Polynomial.derivative hQ
  have h1 := congrArg (fun P => P.eval 1) hderiv
  simp only [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
    Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, one_pow, mul_one,
    sub_self] at h1
  norm_num at h1
  exact (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)) h1

/-- Universal finite-order calculator: if `T.delta ∣ (X ^ M - 1)` and `ζ = exp(2π i / M)` is a
complex root of `T.delta`, then `orderOf T.system.X = M`. -/
theorem orderOf_X_eq_of_root (T : HGM.Triple) (hodd : Odd T.d) (M : ℕ) (hM : 0 < M)
    (hdvd : T.delta ∣ (X ^ M - 1 : ℝ[X]))
    (hroot : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) T.delta = 0) :
    orderOf T.system.X = M := by
  have hXM : T.system.X ^ M = 1 := by
    have hann := (aeval_X_eq_zero_iff_delta_dvd T hodd (X ^ M - 1)).mpr hdvd
    refine LinearEquiv.ext fun v => ?_
    have h1 := congrArg (fun f : T.ModelSpace →ₗ[ℝ] T.ModelSpace => f v) hann
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, LinearMap.sub_apply,
      Module.End.one_apply, LinearMap.zero_apply, linearEquiv_toLinearMap_pow_apply,
      sub_eq_zero] at h1
    exact h1
  refine orderOf_eq_of_pow_and_pow_div_prime hM hXM fun p hp hpM => ?_
  intro hpow
  have hk_pos : 0 < M / p := Nat.div_pos (Nat.le_of_dvd hM hpM) hp.pos
  have hk_lt : M / p < M := Nat.div_lt_self hM hp.one_lt
  have hann_k : Polynomial.aeval T.system.X.toLinearMap (X ^ (M / p) - 1 : ℝ[X]) = 0 := by
    ext v
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, LinearMap.sub_apply,
      Module.End.one_apply, LinearMap.zero_apply, linearEquiv_toLinearMap_pow_apply, hpow,
      LinearEquiv.coe_one, id_eq, sub_self]
  obtain ⟨Q, hQ⟩ := (aeval_X_eq_zero_iff_delta_dvd T hodd _).mp hann_k
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  have hζk : ζ ^ (M / p) = 1 := by
    have h1 := congrArg (Polynomial.aeval ζ) hQ
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, map_mul] at h1
    have hzr : Polynomial.aeval ζ T.delta = 0 := hroot
    rw [hzr, zero_mul, sub_eq_zero] at h1
    exact h1
  have hexp : ζ ^ (M / p) = Complex.exp (2 * Real.pi * ((M / p : ℕ) : ℝ) / (M : ℝ) * Complex.I) := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [hexp, Complex.exp_eq_one_iff] at hζk
  obtain ⟨n, hn⟩ := hζk
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrat : (((M / p : ℕ) : ℝ) / (M : ℝ) : ℂ) = (n : ℂ) := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hpi) hI)
    push_cast at hn ⊢; linear_combination hn
  have hratR : ((M / p : ℕ) : ℝ) / (M : ℝ) = (n : ℝ) := Complex.ofReal_injective (by simpa using hrat)
  have hpos : (0 : ℝ) < ((M / p : ℕ) : ℝ) / (M : ℝ) := div_pos (Nat.cast_pos.mpr hk_pos) (Nat.cast_pos.mpr hM)
  have hlt1 : ((M / p : ℕ) : ℝ) / (M : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hM)).mpr (Nat.cast_lt.mpr hk_lt)
  have hn_pos : (0 : ℝ) < (n : ℝ) := hratR ▸ hpos
  have hn_lt1 : (n : ℝ) < 1 := hratR ▸ hlt1
  have hn1 : 0 < n := Int.cast_pos.mp hn_pos
  have hn2 : n < 1 := by exact_mod_cast hn_lt1
  omega

/-- Any monic real polynomial with all complex roots on the unit circle and nonzero at `±1`
satisfies `0 < P.eval 1` (by connectedness / IVT, since it has no real roots and tends to `+∞`). -/
theorem monic_unitCircle_eval_one_pos (P : ℝ[X]) (hmon : P.Monic) (_heven : Even P.natDegree)
    (h1 : P.eval 1 ≠ 0) (hm1 : P.eval (-1) ≠ 0)
    (huc : ∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ = 1) :
    0 < P.eval 1 := by
  have hno_real : ∀ x : ℝ, P.eval x ≠ 0 := by
    intro x hx
    have hcx : Polynomial.aeval (x : ℂ) P = 0 := by
      rw [Polynomial.aeval_def, show (x : ℂ) = algebraMap ℝ ℂ x from rfl,
        Polynomial.eval₂_at_apply, hx, map_zero]
    have hnorm : ‖(x : ℂ)‖ = 1 := huc (x : ℂ) hcx
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    rcases eq_or_eq_neg_of_abs_eq hnorm with rfl | rfl
    · exact h1 hx
    · exact hm1 hx
  by_contra hle
  push_neg at hle
  have hlt : P.eval 1 < 0 := lt_of_le_of_ne hle h1
  rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hdpos
  · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hd0
    rw [hP1, Polynomial.eval_one] at hlt; linarith
  · -- Elementary Cauchy bound: `P.eval M > 0` for `M = 1 + ∑_{i < deg P} |P.coeff i| ≥ 1`!
    let d := P.natDegree
    let S : ℝ := ∑ i ∈ Finset.range d, |P.coeff i|
    let M : ℝ := 1 + S
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hM1 : 1 ≤ M := by dsimp [M]; linarith
    have hMpos : 0 < P.eval M := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ,
        show P.coeff d = 1 from hmon.leadingCoeff, one_mul]
      have hbound : |∑ i ∈ Finset.range d, P.coeff i * M ^ i| ≤ S * M ^ (d - 1) := by
        calc |∑ i ∈ Finset.range d, P.coeff i * M ^ i|
            ≤ ∑ i ∈ Finset.range d, |P.coeff i * M ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range d, |P.coeff i| * M ^ (d - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hid : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
              rw [abs_mul, abs_pow, abs_of_pos (by linarith : 0 < M)]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hid) (abs_nonneg _)
          _ = S * M ^ (d - 1) := (Finset.sum_mul _ _ _).symm
      have hlt_pow : S * M ^ (d - 1) < M ^ d := by
        have hpow : M ^ d = M * M ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega]
          rw [pow_succ']
        rw [hpow]
        have hpos_p : 0 < M ^ (d - 1) := pow_pos (by linarith) _
        have : S < M := by dsimp [M]; linarith
        exact mul_lt_mul_of_pos_right this hpos_p
      have hneg := neg_le_of_abs_le hbound
      linarith
    have hmem : (0 : ℝ) ∈ Set.Icc (P.eval 1) (P.eval M) := ⟨hlt.le, hMpos.le⟩
    obtain ⟨c, _, hc⟩ := intermediate_value_Icc hM1 P.continuous.continuousOn hmem
    exact hno_real c hc

theorem triple_p_eval_one_pos (T : HGM.Triple) (huc : T.UnitCircle) : 0 < T.p.poly.eval 1 :=
  monic_unitCircle_eval_one_pos T.p.poly T.p.monic T.p.even_degree
    T.p.at_one_ne_zero T.p.at_neg_one_ne_zero huc.1

theorem triple_q_eval_one_pos (T : HGM.Triple) (huc : T.UnitCircle) : 0 < T.q.poly.eval 1 :=
  monic_unitCircle_eval_one_pos T.q.poly T.q.monic T.q.even_degree
    T.q.at_one_ne_zero T.q.at_neg_one_ne_zero huc.2

theorem triple_g_eval_one_pos (T : HGM.Triple) (huc : T.UnitCircle) : 0 < T.g.eval 1 := by
  change 0 < ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  exact mul_pos (by positivity) (triple_q_eval_one_pos T huc)

/-- Any nonzero vector orthogonal to `e` in a Lorentzian triple is strictly spacelike (`Q(v, v) < 0`). -/
theorem spacelike_of_orth_e (T : HGM.Triple) (F : T.LorentzCoordinates)
    {v : T.ModelSpace} (hv : v ≠ 0) (hve : T.orthogonalForm v T.e = 0) :
    T.orthogonalForm v v < 0 := by
  let a := F.coords T.e
  let b := F.coords v
  have ha : ‖a.2‖ < a.1 := F.seed_future
  have ha_pos : 0 < a.1 := lt_of_le_of_lt (norm_nonneg a.2) ha
  have horth : b.1 * a.1 = inner ℝ b.2 a.2 := by
    have h1 : HGM.Lorentz.pairing b a = 0 := by rw [← F.form]; exact hve
    dsimp [HGM.Lorentz.pairing] at h1; linarith
  have hb2_ne : b.2 ≠ 0 := by
    intro hb2
    have hb1 : b.1 = 0 := by
      rw [hb2, inner_zero_left] at horth
      exact (mul_eq_zero.mp horth).resolve_right ha_pos.ne'
    have hb0 : b = 0 := Prod.ext hb1 hb2
    exact hv (F.coords.injective (by simpa [b] using hb0))
  have hb2_pos : 0 < ‖b.2‖ := norm_pos_iff.mpr hb2_ne
  have hcs : |b.1| * a.1 < ‖b.2‖ * a.1 := by
    have h1 : |b.1| * a.1 = |b.1 * a.1| := by rw [abs_mul, abs_of_pos ha_pos]
    have h2 : |inner ℝ b.2 a.2| ≤ ‖b.2‖ * ‖a.2‖ := abs_real_inner_le_norm b.2 a.2
    have h3 : ‖b.2‖ * ‖a.2‖ < ‖b.2‖ * a.1 := mul_lt_mul_of_pos_left ha hb2_pos
    linarith [h1, horth ▸ h2, h3]
  have hlt : |b.1| < ‖b.2‖ := lt_of_mul_lt_mul_right hcs ha_pos.le
  rw [F.form, show HGM.Lorentz.pairing (F.coords v) (F.coords v) = HGM.Lorentz.quadratic b from rfl,
    HGM.Lorentz.quadratic_eq]
  have hsq : b.1 ^ 2 < ‖b.2‖ ^ 2 := by
    rw [← sq_abs b.1]; exact pow_lt_pow_left₀ hlt (abs_nonneg _) (by norm_num)
  linarith

/-! ### 2. Proposition 4.1, Remark 4.2, and Lemma 4.3 (Separating-hyperplane ping-pong) -/

/-- Helper: `T.system.X ^ k` preserves `T.lightCone` and its interior for all `k : ℤ`. -/
private theorem X_zpow_maps_lightCone (T : HGM.Triple) (F : T.LorentzCoordinates)
    (hnorm : T.NormalizedCone F.cone) :
    (∀ (k : ℤ) (y : T.ModelSpace), y ∈ T.lightCone → (T.system.X ^ k) y ∈ T.lightCone) ∧
    (∀ (k : ℤ) (y : T.ModelSpace), y ∈ interior (F.cone : Set T.ModelSpace) →
      (T.system.X ^ k) y ∈ interior (F.cone : Set T.ModelSpace)) := by
  have hX_mem : ∀ y ∈ (F.cone : Set T.ModelSpace), T.system.X y ∈ (F.cone : Set T.ModelSpace) := by
    intro y hy; rw [← hnorm.X_image]; exact ⟨y, hy, rfl⟩
  have hXi_mem : ∀ y ∈ (F.cone : Set T.ModelSpace), T.system.X.symm y ∈ (F.cone : Set T.ModelSpace) := by
    intro y hy
    have hy' : y ∈ T.system.X '' (F.cone : Set T.ModelSpace) := by rwa [hnorm.X_image]
    rcases hy' with ⟨z, hz, rfl⟩
    simpa using hz
  have hX_int : ∀ y ∈ interior (F.cone : Set T.ModelSpace),
      T.system.X y ∈ interior (F.cone : Set T.ModelSpace) := by
    intro y hy
    let hhe := T.system.X.toContinuousLinearEquiv.toHomeomorph
    have h1 : hhe '' interior (F.cone : Set T.ModelSpace) = interior (hhe '' (F.cone : Set T.ModelSpace)) :=
      Homeomorph.image_interior hhe _
    have h2 : hhe '' (F.cone : Set T.ModelSpace) = (F.cone : Set T.ModelSpace) := hnorm.X_image
    rw [h2] at h1; rw [← h1]; exact ⟨y, hy, rfl⟩
  have hXi_int : ∀ y ∈ interior (F.cone : Set T.ModelSpace),
      T.system.X.symm y ∈ interior (F.cone : Set T.ModelSpace) := by
    intro y hy
    let hhe := T.system.X.symm.toContinuousLinearEquiv.toHomeomorph
    have h1 : hhe '' interior (F.cone : Set T.ModelSpace) = interior (hhe '' (F.cone : Set T.ModelSpace)) :=
      Homeomorph.image_interior hhe _
    have h2 : hhe '' (F.cone : Set T.ModelSpace) = (F.cone : Set T.ModelSpace) := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; exact hXi_mem w hw
      · intro hz; exact ⟨T.system.X z, hX_mem z hz, T.system.X.symm_apply_apply z⟩
    rw [h2] at h1; rw [← h1]; exact ⟨y, hy, rfl⟩
  have hnat : ∀ (S : Set T.ModelSpace),
      (∀ y ∈ S, T.system.X y ∈ S) → (∀ y ∈ S, T.system.X.symm y ∈ S) →
      ∀ (k : ℤ) (y : T.ModelSpace), y ∈ S → (T.system.X ^ k) y ∈ S := by
    intro S h1 h2 k
    have hpos : ∀ (n : ℕ) (y : T.ModelSpace), y ∈ S → (T.system.X ^ n) y ∈ S := by
      intro n; induction n with
      | zero => intro y hy; simpa using hy
      | succ n ih => intro y hy; rw [pow_succ', LinearEquiv.mul_apply]; exact h1 _ (ih y hy)
    have hneg : ∀ (n : ℕ) (y : T.ModelSpace), y ∈ S → (T.system.X.symm ^ n) y ∈ S := by
      intro n; induction n with
      | zero => intro y hy; simpa using hy
      | succ n ih => intro y hy; rw [pow_succ', LinearEquiv.mul_apply]; exact h2 _ (ih y hy)
    cases k with
    | ofNat n => intro y hy; simpa using hpos n y hy
    | negSucc n => intro y hy; simpa only [zpow_negSucc, ← inv_pow] using hneg (n + 1) y hy
  refine ⟨?_, hnat _ hX_int hXi_int⟩
  rw [← F.cone_eq_lightCone]
  exact hnat _ hX_mem hXi_mem

/-- Helper: `T.system.signedReflection = -U` preserves `interior F.cone`. -/
private theorem signedReflection_maps_intCone (T : HGM.Triple) (F : T.LorentzCoordinates)
    (hnorm : T.NormalizedCone F.cone) {y : T.ModelSpace}
    (hy : y ∈ interior (F.cone : Set T.ModelSpace)) :
    T.system.signedReflection y ∈ interior (F.cone : Set T.ModelSpace) := by
  let hhe := T.system.signedReflection.toContinuousLinearEquiv.toHomeomorph
  have h1 : hhe '' interior (F.cone : Set T.ModelSpace) = interior (hhe '' (F.cone : Set T.ModelSpace)) :=
    Homeomorph.image_interior hhe _
  have h2 : hhe '' (F.cone : Set T.ModelSpace) = (F.cone : Set T.ModelSpace) := hnorm.negU_image
  rw [h2] at h1; rw [← h1]; exact ⟨y, hy, rfl⟩

/-- Core separating-hyperplane ping-pong lemma (unified for finite and infinite order `X`). -/
theorem hyperplane_pingpong_core (T : HGM.Triple) (hLor : T.Lorentzian) (huc : T.UnitCircle)
    (hd3 : 3 ≤ T.d) (v : T.ModelSpace) (hv : v ≠ 0) (hve : T.orthogonalForm v T.e = 0)
    (hsep : ∀ k : ℤ, T.system.X ^ k ≠ 1 → v + (T.system.X ^ k) v ∈ T.lightCone) :
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
      orderOf (projectiveAction T.system.U) = 2 := by
  have ha : T.Admissible := hLor.1
  have hodd : Odd T.d := hLor.2.1
  obtain ⟨F, hnorm⟩ := T.lorentz_normalized_data hodd huc (Or.inl hLor.2.2.1)
  have hvv_neg : T.orthogonalForm v v < 0 := spacelike_of_orth_e T F hv hve
  let intC : Set T.ModelSpace := interior (F.cone : Set T.ModelSpace)
  let Dm : Set T.ModelSpace := {y | y ∈ intC ∧ T.orthogonalForm y v < 0}
  let Dp : Set T.ModelSpace := {y | y ∈ intC ∧ 0 < T.orthogonalForm y v}
  -- Linear functional `Q(e, ·)` is strictly positive on `intC`:
  have hQe_pos : ∀ y ∈ intC, 0 < T.orthogonalForm T.e y := by
    intro y hy
    have hy_int : ‖(F.coords y).2‖ < (F.coords y).1 :=
      (HGM.Lorentz.mem_interior_transportedCone_iff F.coords.toContinuousLinearEquiv).mp hy
    have he_cone : F.coords T.e ∈ HGM.Lorentz.futureCone := F.seed_future.le
    have he_ne : F.coords T.e ≠ 0 := by
      intro h0
      have := F.seed_future; rw [h0] at this; simp at this
    rw [F.form]; exact HGM.Lorentz.pairing_pos he_cone he_ne hy_int
  -- Nonemptiness of `Dm` and `Dp` by perturbing `T.e` by `± ε • v`:
  have hcont : Continuous (fun t : ℝ => T.e + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen ((fun t : ℝ => T.e + t • v) ⁻¹' intC) := isOpen_interior.preimage hcont
  have h0_mem : (0 : ℝ) ∈ (fun t : ℝ => T.e + t • v) ⁻¹' intC := by
    change T.e + (0 : ℝ) • v ∈ intC; simpa using hnorm.seed_interior
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hDm_ne : (projectivize Dm).Nonempty := by
    have hy_int : T.e + ε • v ∈ intC := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp only [ε]; linarith)
    have hy_neg : T.orthogonalForm (T.e + ε • v) v < 0 := by
      rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        orthogonalForm_symm T hodd, hve, zero_add]
      exact mul_neg_of_pos_of_neg hε_pos hvv_neg
    exact projectivize_nonempty ⟨T.e + ε • v, ⟨hy_int, hy_neg⟩,
      ne_zero_of_positive_form (T.orthogonalForm T.e) (hQe_pos _ hy_int)⟩
  have hDp_ne : (projectivize Dp).Nonempty := by
    have hy_int : T.e + (-ε) • v ∈ intC := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε_pos]; dsimp only [ε]; linarith)
    have hy_pos : 0 < T.orthogonalForm (T.e + (-ε) • v) v := by
      rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        orthogonalForm_symm T hodd, hve, zero_add]
      nlinarith
    exact projectivize_nonempty ⟨T.e + (-ε) • v, ⟨hy_int, hy_pos⟩,
      ne_zero_of_positive_form (T.orthogonalForm T.e) (hQe_pos _ hy_int)⟩
  -- Disjointness of `projectivize Dm` and `projectivize Dp`:
  have hdisj : Disjoint (projectivize Dm) (projectivize Dp) := by
    apply projectivize_disjoint_of_positive_form (T.orthogonalForm T.e)
    · intro y hy; exact hQe_pos y hy.1
    · intro y hy; exact hQe_pos y hy.1
    · intro r hr y hy
      refine ⟨smul_mem_interior_cone F.cone.toPointedCone hr hy.1, ?_⟩
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_pos hr hy.2
    · rw [Set.disjoint_left]; intro y hm hp; linarith [hm.2, hp.2]
  -- Action of `projectiveAction U = projectiveAction signedReflection`:
  have hJv : T.system.signedReflection v = -v := by
    change -T.system.U v = -v
    rw [T.system.U_apply, show T.system.φ v = -T.system.μ v from rfl, ← T.orthogonalForm_e_left v,
      orthogonalForm_symm T hodd, hve, neg_zero, zero_smul, add_zero]
  have hJ_isom : ∀ x y, T.orthogonalForm (T.system.signedReflection x) (T.system.signedReflection y) =
      T.orthogonalForm x y := fun x y => by
    change T.orthogonalForm (-T.system.U x) (-T.system.U y) = _
    rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg, orthogonalForm_U]
  have hU_maps : ∀ p ∈ projectivize Dp, projectiveAction T.system.U • p ∈ projectivize Dm := by
    intro p hp
    rw [projectiveAction_U_eq_signedReflection]
    have hsub := projectivize_smul_subset T.system.signedReflection (C := Dp) (D := Dm) fun y hy => by
      refine ⟨signedReflection_maps_intCone T F hnorm hy.1, ?_⟩
      have h1 : T.orthogonalForm (T.system.signedReflection y) v = -T.orthogonalForm y v := by
        have h2 := hJ_isom y v
        rw [hJv, map_neg] at h2
        linarith
      linarith [hy.2]
    exact hsub ⟨p, hp, rfl⟩
  have hU_sq : (projectiveAction T.system.U) ^ 2 = 1 := by
    rw [← map_pow]
    have h1 : T.system.U ^ 2 = 1 := by
      refine LinearEquiv.ext fun y => ?_
      rw [pow_two, LinearEquiv.mul_apply]
      exact T.system.U_involutive_of_odd (T.system_sign_odd hodd) y
    rw [h1, map_one]
  have hU_ne : projectiveAction T.system.U ≠ 1 := by
    intro h1
    obtain ⟨p, hp⟩ := hDp_ne
    have h2 := hU_maps p hp
    rw [h1, one_smul] at h2
    exact Set.disjoint_left.mp hdisj h2 hp
  have hU_ord : orderOf (projectiveAction T.system.U) = 2 := by
    have hdvd : orderOf (projectiveAction T.system.U) ∣ 2 := orderOf_dvd_of_pow_eq_one hU_sq
    have hne1 : orderOf (projectiveAction T.system.U) ≠ 1 := fun h => hU_ne (orderOf_eq_one_iff.mp h)
    have hpos : 0 < orderOf (projectiveAction T.system.U) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, hU_sq⟩)
    have hle : orderOf (projectiveAction T.system.U) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  -- Action of `projectiveAction B ^ k` for `k : ℤ`:
  have hX_zpow_isom : ∀ (k : ℤ) (x y : T.ModelSpace),
      T.orthogonalForm ((T.system.X ^ k) x) ((T.system.X ^ k) y) = T.orthogonalForm x y := by
    intro k x y
    have hpos : ∀ (n : ℕ) (a b : T.ModelSpace),
        T.orthogonalForm ((T.system.X ^ n) a) ((T.system.X ^ n) b) = T.orthogonalForm a b :=
      fun n a b => orthogonalForm_X_pow T n a b
    cases k with
    | ofNat n => simpa using hpos n x y
    | negSucc n =>
      have h1 := hpos (n + 1) ((T.system.X ^ (n + 1))⁻¹ x) ((T.system.X ^ (n + 1))⁻¹ y)
      have hinv : ∀ z, (T.system.X ^ (n + 1)) ((T.system.X ^ (n + 1))⁻¹ z) = z := fun z => by
        rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]
      rw [hinv, hinv] at h1
      simpa only [zpow_negSucc] using h1.symm
  have hB_maps : ∀ k : ℤ, (projectiveAction T.system.B) ^ k ≠ 1 →
      ∀ p ∈ projectivize Dm, (projectiveAction T.system.B) ^ k • p ∈ projectivize Dp := by
    intro k hk p hp
    have hXk_ne : T.system.X ^ k ≠ 1 := fun h => hk ((projectiveAction_B_zpow_eq_one_iff T ha hodd k).mpr h)
    have hXnk_ne : T.system.X ^ (-k) ≠ 1 := fun h => hXk_ne (by
      rw [zpow_neg, inv_eq_one] at h; exact h)
    have hcone_k : v + (T.system.X ^ (-k)) v ∈ F.cone := by
      rw [← SetLike.mem_coe, F.cone_eq_lightCone]; exact hsep (-k) hXnk_ne
    rw [projectiveAction_B_eq_X, ← map_zpow]
    have hsub := projectivize_smul_subset (T.system.X ^ k) (C := Dm) (D := Dp) fun y hy => by
      refine ⟨(X_zpow_maps_lightCone T F hnorm).2 k y hy.1, ?_⟩
      have hnonneg : 0 ≤ T.orthogonalForm y (v + (T.system.X ^ (-k)) v) :=
        F.pairing_nonneg (interior_subset hy.1) hcone_k
      have hpair : T.orthogonalForm ((T.system.X ^ k) y) v =
          T.orthogonalForm y ((T.system.X ^ (-k)) v) := by
        have h1 := hX_zpow_isom (-k) ((T.system.X ^ k) y) v
        rw [← LinearEquiv.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
          LinearEquiv.coe_one, id_eq] at h1
        exact h1.symm
      rw [map_add] at hnonneg
      linarith [hy.2, hpair, hnonneg]
    exact hsub ⟨p, hp, rfl⟩
  -- Cardinality `3 ≤ Cardinal.mk (Subgroup.zpowers (projectiveAction B))`:
  have hcard : 3 ≤ Cardinal.mk (Subgroup.zpowers (projectiveAction T.system.B)) := by
    by_cases hfin : IsOfFinOrder (projectiveAction T.system.B)
    · have hfinX : IsOfFinOrder T.system.X := (isOfFinOrder_projectiveAction_B_iff T ha hodd).mp hfin
      let M := orderOf T.system.X
      have hM_pos : 0 < M := orderOf_pos_iff.mpr hfinX
      have hM_pow : T.system.X.toLinearMap ^ M = LinearMap.id := by
        ext w; rw [linearEquiv_toLinearMap_pow_apply, pow_orderOf_eq_one]; rfl
      have hM3 : 3 ≤ M := T.model_period_ge_three hd3 M hM_pos hM_pow
      have hordB : orderOf (projectiveAction T.system.B) = M := orderOf_projectiveAction_B_eq_X T ha hodd
      have hcard_eq : Nat.card (Subgroup.zpowers (projectiveAction T.system.B)) = M := by
        rw [Nat.card_zpowers, hordB]
      haveI : Finite (Subgroup.zpowers (projectiveAction T.system.B)) :=
        Nat.finite_of_card_ne_zero (by rw [hcard_eq]; omega)
      haveI : Fintype (Subgroup.zpowers (projectiveAction T.system.B)) := Fintype.ofFinite _
      rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card, hcard_eq]
      exact_mod_cast hM3
    · exact three_le_card_zpowers_of_infinite_order _ hfin
  refine ⟨?_, hU_ord⟩
  apply isFreePair_of_zpow_domains (projectiveAction T.system.U) (projectiveAction T.system.B)
    (projectivize Dm) (projectivize Dp) hDm_ne hDp_ne hdisj (Or.inr hcard)
  · intro k hk p hp
    rcases zpow_eq_one_or_self_of_square_one _ hU_sq k with h | h
    · exact (hk h).elim
    · rw [h]; exact hU_maps p hp
  · exact hB_maps

/-- **Proposition 4.1 (`prop:hyperplane-pingpong`), infinite-order case**:
If `v ∈ e^⊥ \ {0}` satisfies `v + X^k v ∈ T.lightCone` for all `k ≥ 1` and `X` has infinite order,
then `⟨bar U, bar B⟩ ≅ ℤ/2ℤ * ℤ`. -/
def hyperplane_pingpong_infinite (T : HGM.Triple) (hLor : T.Lorentzian) (huc : T.UnitCircle)
    (hd3 : 3 ≤ T.d) (hinf : ¬ IsOfFinOrder T.system.X)
    (v : T.ModelSpace) (hv : v ≠ 0) (hve : T.orthogonalForm v T.e = 0)
    (hpos : ∀ k : ℕ, 1 ≤ k → v + (T.system.X ^ k) v ∈ T.lightCone) :
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
    Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B))) := by
  obtain ⟨F, hnorm⟩ := T.lorentz_normalized_data hLor.2.1 huc (Or.inl hLor.2.2.1)
  have hsep : ∀ k : ℤ, T.system.X ^ k ≠ 1 → v + (T.system.X ^ k) v ∈ T.lightCone := by
    intro k hk
    cases k with
    | ofNat n =>
      cases n with
      | zero => exact (hk (zpow_zero _)).elim
      | succ n => simpa using hpos (n + 1) (Nat.succ_pos n)
    | negSucc n =>
      have h1 : v + (T.system.X ^ (-(n + 1 : ℤ))) v =
          (T.system.X ^ (-(n + 1 : ℤ))) (v + (T.system.X ^ (n + 1)) v) := by
        rw [map_add, ← LinearEquiv.mul_apply,
          show (T.system.X ^ (n + 1)) = T.system.X ^ ((n + 1 : ℕ) : ℤ) from (zpow_natCast _ _).symm,
          ← zpow_add, show -(n + 1 : ℤ) + ((n + 1 : ℕ) : ℤ) = 0 by omega, zpow_zero,
          LinearEquiv.coe_one, id_eq, add_comm]
      change v + (T.system.X ^ (-(n + 1 : ℤ))) v ∈ T.lightCone
      rw [h1]
      exact (X_zpow_maps_lightCone T F hnorm).1 (-(n + 1 : ℤ)) _ (hpos (n + 1) (Nat.succ_pos n))
  obtain ⟨hfree, hU_ord⟩ := hyperplane_pingpong_core T hLor huc hd3 v hv hve hsep
  have hB_inf : ¬ IsOfFinOrder (projectiveAction T.system.B) :=
    fun h => hinf ((isOfFinOrder_projectiveAction_B_iff T hLor.1 hLor.2.1).mp h)
  let eU : Multiplicative (ZMod 2) ≃* Subgroup.zpowers (projectiveAction T.system.U) :=
    hU_ord ▸ cyclicFactorZModEquiv (projectiveAction T.system.U)
  let eB : Multiplicative ℤ ≃* Subgroup.zpowers (projectiveAction T.system.B) := by
    change Multiplicative (ZMod 0) ≃* Subgroup.zpowers (projectiveAction T.system.B)
    exact (orderOf_eq_zero hB_inf) ▸ cyclicFactorZModEquiv (projectiveAction T.system.B)
  exact ⟨hfree, ⟨(factorsFreeProductEquiv eU eB).trans (freeProductEquiv _ _ hfree)⟩⟩

/-- **Proposition 4.1 (`prop:hyperplane-pingpong`), finite-order case**:
If `X` has exact finite order `M` and `v + X^k v ∈ T.lightCone` for all `1 ≤ k < M`,
then `⟨bar U, bar B⟩ ≅ ℤ/2ℤ * ℤ/Mℤ`. -/
def hyperplane_pingpong_finite (T : HGM.Triple) (hLor : T.Lorentzian) (huc : T.UnitCircle)
    (hd3 : 3 ≤ T.d) (M : ℕ) (hM : 0 < M) (hord : orderOf T.system.X = M)
    (v : T.ModelSpace) (hv : v ≠ 0) (hve : T.orthogonalForm v T.e = 0)
    (hpos : ∀ k : ℕ, 1 ≤ k → k < M → v + (T.system.X ^ k) v ∈ T.lightCone) :
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
    Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod M))) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B))) := by
  have hXM : T.system.X ^ M = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hsep : ∀ k : ℤ, T.system.X ^ k ≠ 1 → v + (T.system.X ^ k) v ∈ T.lightCone := by
    intro k hk
    let r : ℕ := (k % (M : ℤ)).toNat
    have hr_nonneg : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM))
    have hr_lt : r < M := by
      have h1 := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hM)
      omega
    have hXk_eq : T.system.X ^ k = T.system.X ^ r := by
      have hmod : k = (M : ℤ) * (k / (M : ℤ)) + (r : ℤ) := by
        have h1 := Int.mul_ediv_add_emod k (M : ℤ)
        have h2 : (r : ℤ) = k % (M : ℤ) := Int.toNat_of_nonneg hr_nonneg
        linarith
      rw [hmod, zpow_add, zpow_mul, zpow_natCast, hXM, one_zpow, one_mul, zpow_natCast]
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hXk_eq, hr0, pow_zero] at hk
      exact hk rfl
    rw [hXk_eq]
    exact hpos r hr_pos hr_lt
  obtain ⟨hfree, hU_ord⟩ := hyperplane_pingpong_core T hLor huc hd3 v hv hve hsep
  have hB_ord : orderOf (projectiveAction T.system.B) = M :=
    (orderOf_projectiveAction_B_eq_X T hLor.1 hLor.2.1).trans hord
  let eU : Multiplicative (ZMod 2) ≃* Subgroup.zpowers (projectiveAction T.system.U) :=
    hU_ord ▸ cyclicFactorZModEquiv (projectiveAction T.system.U)
  let eB : Multiplicative (ZMod M) ≃* Subgroup.zpowers (projectiveAction T.system.B) :=
    hB_ord ▸ cyclicFactorZModEquiv (projectiveAction T.system.B)
  exact ⟨hfree, ⟨(factorsFreeProductEquiv eU eB).trans (freeProductEquiv _ _ hfree)⟩⟩

/-- **Remark 4.2 (`rem:linear-presentations`)**:
- (a) Infinite order or finite EVEN order `M` (`n ≥ 3`): `⟨U, B⟩` itself is the free product
  `⟨U⟩ * ⟨B⟩`.
- (b) Finite ODD order `M`: `B ^ M = -I` is the central involution generating the kernel of
  `projectiveAction` on `⟨U, B⟩`. -/
theorem hyperplane_pingpong_linear_lift (T : HGM.Triple) (hLor : T.Lorentzian) (hd3 : 3 ≤ T.d)
    (hfree : IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B)) :
    ((¬ IsOfFinOrder T.system.X ∨ Even (orderOf T.system.X)) →
        IsFreePair T.system.U T.system.B) ∧
    ((IsOfFinOrder T.system.X ∧ Odd (orderOf T.system.X)) →
        T.system.B ^ (orderOf T.system.X) = LinearEquiv.neg ℝ) := by
  have ha := hLor.1
  have hodd := hLor.2.1
  have hB_eq : T.system.B = (LinearEquiv.neg ℝ) * T.system.X := by ext v; rfl
  have hB_pow : ∀ k : ℕ, T.system.B ^ k = (LinearEquiv.neg ℝ) ^ k * T.system.X ^ k := by
    intro k
    have hcomm : Commute (LinearEquiv.neg (R := ℝ) (M := T.ModelSpace)) T.system.X := by
      ext v; simp [LinearEquiv.mul_apply]
    rw [hB_eq, hcomm.mul_pow]
  have hneg_sq : (LinearEquiv.neg (R := ℝ) (M := T.ModelSpace)) ^ 2 = 1 := by
    ext v; simp [pow_two, LinearEquiv.mul_apply]
  have hneg_even : ∀ {k : ℕ}, Even k → (LinearEquiv.neg (R := ℝ) (M := T.ModelSpace)) ^ k = 1 := by
    rintro k ⟨r, rfl⟩; rw [← two_mul, pow_mul, hneg_sq, one_pow]
  have hneg_odd : ∀ {k : ℕ}, Odd k → (LinearEquiv.neg (R := ℝ) (M := T.ModelSpace)) ^ k = LinearEquiv.neg ℝ := by
    rintro k ⟨r, rfl⟩; rw [pow_succ, pow_mul, hneg_sq, one_pow, one_mul]
  constructor
  · intro hcase
    -- `projectiveAction` is injective on both `zpowers U` and `zpowers B`, hence `projectiveAction ∘ cyclicLift U B` is injective!
    have hU2 : T.system.U ^ 2 = 1 := by
      refine LinearEquiv.ext fun v => ?_
      rw [pow_two, LinearEquiv.mul_apply]
      exact T.system.U_involutive_of_odd (T.system_sign_odd hodd) v
    have hU_ne_proj : projectiveAction T.system.U ≠ 1 := by
      intro h1
      obtain ⟨r, hr⟩ := scalar_of_projectiveAction_eq_one T.system.U h1
      have hUe : T.system.U T.e = -T.e := by
        simpa only [T.system_e, T.system_sign_odd hodd, neg_one_smul] using T.system.U_e
      have he_ne : T.e ≠ 0 := by
        intro h0; have := T.orthogonalForm_e_e hodd; rw [h0, map_zero] at this; norm_num at this
      have hr_neg : r = -1 := by
        have h2 : T.system.U T.e = r • T.e := congrArg (fun f => f T.e) hr
        have h3 : (r + 1) • T.e = 0 := by rw [add_smul, one_smul, ← h2, hUe, neg_add_cancel]
        linarith [(smul_eq_zero.mp h3).resolve_right he_ne]
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (T.orthogonalForm T.e)) := by
        have hrank := LinearMap.finrank_range_add_finrank_ker (T.orthogonalForm T.e)
        have hrange : Module.finrank ℝ (LinearMap.range (T.orthogonalForm T.e)) ≤ 1 :=
          (Submodule.finrank_le _).trans (by simp)
        rw [T.model_finrank] at hrank; omega
      have hnt : Nontrivial (LinearMap.ker (T.orthogonalForm T.e)) :=
        Module.nontrivial_of_finrank_pos hker_pos
      obtain ⟨⟨w, hwker⟩, hwne⟩ := exists_ne (0 : LinearMap.ker (T.orthogonalForm T.e))
      have hw0 : w ≠ 0 := fun h => hwne (Subtype.ext h)
      have hUw : T.system.U w = w := by
        rw [T.system.U_apply, show T.system.φ w = -T.system.μ w from rfl, ← T.orthogonalForm_e_left w]
        change w + -(T.orthogonalForm T.e w) • T.system.e = w
        rw [LinearMap.mem_ker.mp hwker]; simp
      have h2 : T.system.U w = (-1 : ℝ) • w := by rw [← hr_neg]; exact congrArg (fun f => f w) hr
      have h3 : (2 : ℝ) • w = 0 := by
        have hw_neg : w = -w := hUw.symm.trans (h2.trans (neg_one_smul ℝ w))
        rw [two_smul]
        calc w + w = -w + w := by nth_rw 1 [hw_neg]
          _ = 0 := neg_add_cancel w
      exact hw0 ((smul_eq_zero.mp h3).resolve_left (by norm_num))
    have hU_bij : Function.Bijective (fun x : Subgroup.zpowers T.system.U =>
        (⟨projectiveAction x.val, by
          rcases x.property with ⟨k, hk⟩; exact ⟨k, by dsimp only at hk ⊢; rw [← map_zpow, hk]⟩⟩ :
          Subgroup.zpowers (projectiveAction T.system.U))) := by
      refine ⟨fun x y hxy => ?_, fun y => ?_⟩
      · have hker : ∀ z : Subgroup.zpowers T.system.U, projectiveAction z.val = 1 → z = 1 := by
          rintro ⟨_, k, rfl⟩ hk
          dsimp only at hk ⊢
          rcases zpow_eq_one_or_self_of_square_one T.system.U hU2 k with h | h
          · exact Subtype.ext h
          · rw [h] at hk; exact (hU_ne_proj hk).elim
        have hmul : projectiveAction (x * y⁻¹).val = 1 := by
          have hxy' : projectiveAction x.val = projectiveAction y.val := congrArg Subtype.val hxy
          change projectiveAction (x.val * y.val⁻¹) = 1
          rw [map_mul, map_inv, hxy', mul_inv_cancel]
        exact mul_inv_eq_one.mp (hker (x * y⁻¹) hmul)
      · rcases y with ⟨_, k, rfl⟩
        exact ⟨⟨T.system.U ^ k, k, rfl⟩, Subtype.ext (map_zpow _ _ _)⟩
    have hB_bij : Function.Bijective (fun x : Subgroup.zpowers T.system.B =>
        (⟨projectiveAction x.val, by
          rcases x.property with ⟨k, hk⟩; exact ⟨k, by dsimp only at hk ⊢; rw [← map_zpow, hk]⟩⟩ :
          Subgroup.zpowers (projectiveAction T.system.B))) := by
      refine ⟨fun x y hxy => ?_, fun y => ?_⟩
      · have hker : ∀ z : Subgroup.zpowers T.system.B, projectiveAction z.val = 1 → z = 1 := by
          rintro ⟨_, k, rfl⟩ hk
          dsimp only at hk ⊢
          rw [map_zpow] at hk
          have hXk : T.system.X ^ k = 1 := (projectiveAction_B_zpow_eq_one_iff T ha hodd k).mp hk
          apply Subtype.ext
          dsimp only
          rcases hcase with hinf | hev
          · have hk0 : k = 0 := by
              by_contra hne
              cases k with
              | ofNat n =>
                have hn : 0 < n := Nat.pos_of_ne_zero (fun h => hne (by simp [h]))
                exact hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by simpa using hXk⟩)
              | negSucc n =>
                have h1 : T.system.X ^ (n + 1) = 1 := by
                  simpa only [zpow_negSucc, inv_eq_one] using hXk
                exact hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨n + 1, Nat.succ_pos n, h1⟩)
            simp [hk0]
          · have hdvd : (orderOf T.system.X : ℤ) ∣ k := orderOf_dvd_iff_zpow_eq_one.mpr hXk
            have h2k : Even k := by
              obtain ⟨r, hr⟩ := hev
              obtain ⟨q, hq⟩ := hdvd
              refine ⟨(r : ℤ) * q, ?_⟩; rw [hq, hr]; push_cast; ring
            have hneg_k : (LinearEquiv.neg (R := ℝ) (M := T.ModelSpace)) ^ k = 1 := by
              obtain ⟨m, rfl⟩ := h2k
              rw [show m + m = 2 * m by ring, zpow_mul, zpow_two, show (LinearEquiv.neg ℝ : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace) * LinearEquiv.neg ℝ = 1 by ext v; simp [LinearEquiv.mul_apply], one_zpow]
            have hcomm : Commute (LinearEquiv.neg (R := ℝ) (M := T.ModelSpace)) T.system.X := by
              ext v; simp [LinearEquiv.mul_apply]
            have hBz : T.system.B ^ k = (LinearEquiv.neg ℝ) ^ k * T.system.X ^ k := by
              rw [hB_eq, hcomm.mul_zpow]
            rw [hBz, hneg_k, hXk, mul_one]; rfl
        have hmul : projectiveAction (x * y⁻¹).val = 1 := by
          have hxy' : projectiveAction x.val = projectiveAction y.val := congrArg Subtype.val hxy
          change projectiveAction (x.val * y.val⁻¹) = 1
          rw [map_mul, map_inv, hxy', mul_inv_cancel]
        exact mul_inv_eq_one.mp (hker (x * y⁻¹) hmul)
      · rcases y with ⟨_, k, rfl⟩
        exact ⟨⟨T.system.B ^ k, k, rfl⟩, Subtype.ext (map_zpow _ _ _)⟩
    let eU : Subgroup.zpowers T.system.U ≃* Subgroup.zpowers (projectiveAction T.system.U) :=
      MulEquiv.ofBijective
        ({ toFun := fun x => ⟨projectiveAction x.val, by
             rcases x.property with ⟨k, hk⟩; exact ⟨k, by dsimp only at hk ⊢; rw [← map_zpow, hk]⟩⟩
           map_one' := Subtype.ext (map_one _)
           map_mul' := fun x y => Subtype.ext (map_mul _ _ _) } :
          Subgroup.zpowers T.system.U →* Subgroup.zpowers (projectiveAction T.system.U)) hU_bij
    let eB : Subgroup.zpowers T.system.B ≃* Subgroup.zpowers (projectiveAction T.system.B) :=
      MulEquiv.ofBijective
        ({ toFun := fun x => ⟨projectiveAction x.val, by
             rcases x.property with ⟨k, hk⟩; exact ⟨k, by dsimp only at hk ⊢; rw [← map_zpow, hk]⟩⟩
           map_one' := Subtype.ext (map_one _)
           map_mul' := fun x y => Subtype.ext (map_mul _ _ _) } :
          Subgroup.zpowers T.system.B →* Subgroup.zpowers (projectiveAction T.system.B)) hB_bij
    have hcomp : (projectiveAction (V := T.ModelSpace)).comp (cyclicLift T.system.U T.system.B) =
        (cyclicLift (projectiveAction T.system.U) (projectiveAction T.system.B)).comp
          (factorsFreeProductEquiv eU eB).toMonoidHom := by
      apply Monoid.CoprodI.ext_hom; intro i; ext x
      cases i <;> rfl
    exact injective_of_projective_injective (cyclicLift T.system.U T.system.B) projectiveAction
      (by rw [hcomp]; exact hfree.comp (factorsFreeProductEquiv eU eB).injective)
  · rintro ⟨_, hord_odd⟩
    rw [hB_pow, hneg_odd hord_odd, pow_orderOf_eq_one, mul_one]

/-- **Lemma 4.3 (`lem:finite-A-obstruction`)**:
If `A` has finite order in odd dimension `n ≥ 3`, then `bar Γ` is not the free product
`⟨bar U⟩ * ⟨bar B⟩`. -/
theorem finite_A_obstruction (T : HGM.Triple) (hd3 : 3 ≤ T.d) (hodd : Odd T.d)
    (hA : IsOfFinOrder T.system.A) :
    ¬ IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) :=
  T.finite_order_A_not_free_pair hd3 hodd hA

/-! ### 3. Theorem 4.4 (`thm:separator`): Canonical separator and exact generating series -/

/-- `I + X` is an invertible linear endomorphism of `T.ModelSpace` because `T.g.eval 1 ≠ 0`. -/
def oneAddXEquiv (T : HGM.Triple) (_hodd : Odd T.d) : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace :=
  LinearEquiv.ofInjectiveEndo (LinearMap.id + T.system.X.toLinearMap) (by
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hw0
    have hXw : T.system.X w = -w := eq_neg_of_add_eq_zero_right hw
    have hBw : T.system.B w = w := by rw [HGM.RankOneSystem.B_apply, hXw, neg_neg]
    -- Therefore `(X - 1)` kills `w` under `B`, hence `T.g.eval 1 = 0`!
    have hpow : ∀ k : ℕ, (T.system.B.toLinearMap ^ k) w = w := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, LinearEquiv.coe_toLinearMap, hBw]
    have haeval : ∀ P : ℝ[X], Polynomial.aeval T.system.B.toLinearMap P w = P.eval 1 • w := fun P => by
      induction P using Polynomial.induction_on' with
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
          LinearMap.smul_apply, Module.End.one_apply, hpow, Polynomial.eval_monomial, one_pow, mul_one]
    have hg0 : T.g.eval 1 • w = 0 := by
      rw [← haeval T.g, ← T.model_B_charpoly, LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
    have hge : T.g.eval 1 = 0 := (smul_eq_zero.mp hg0).resolve_right hw0
    have hne : T.g.eval 1 ≠ 0 := by
      change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 ≠ 0
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      exact mul_ne_zero (by positivity) T.q.at_one_ne_zero
    exact hne hge)

@[simp] theorem oneAddXEquiv_apply (T : HGM.Triple) (hodd : Odd T.d) (v : T.ModelSpace) :
    oneAddXEquiv T hodd v = v + T.system.X v := rfl

theorem oneAddXEquiv_comm_X (T : HGM.Triple) (hodd : Odd T.d) (v : T.ModelSpace) :
    oneAddXEquiv T hodd (T.system.X v) = T.system.X (oneAddXEquiv T hodd v) := by
  simp [oneAddXEquiv_apply, map_add]

theorem oneAddXEquiv_symm_comm_X (T : HGM.Triple) (hodd : Odd T.d) (v : T.ModelSpace) :
    (oneAddXEquiv T hodd).symm (T.system.X v) = T.system.X ((oneAddXEquiv T hodd).symm v) := by
  apply (oneAddXEquiv T hodd).injective
  rw [LinearEquiv.apply_symm_apply, oneAddXEquiv_comm_X, LinearEquiv.apply_symm_apply]

/-- The canonical operator `K = X (I + X)^{-2}` of Equation (4.2). -/
def canonicalK (T : HGM.Triple) (hodd : Odd T.d) : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace :=
  (oneAddXEquiv T hodd).symm.trans ((oneAddXEquiv T hodd).symm.trans T.system.X)

/-- The canonical separating vector `v = K e = X (I + X)^{-2} e` of Equation (4.2). -/
def canonicalSeparator (T : HGM.Triple) (hodd : Odd T.d) : T.ModelSpace :=
  canonicalK T hodd T.e

/-- The canonical future null tangency vector `u = (I + X) v = X (I + X)^{-1} e`. -/
def canonicalNull (T : HGM.Triple) (hodd : Odd T.d) : T.ModelSpace :=
  oneAddXEquiv T hodd (canonicalSeparator T hodd)

/-- The positive scalar `λ = p(1) / g(1)` of Equation (4.2). -/
def canonicalLambda (T : HGM.Triple) : ℝ :=
  T.p.poly.eval 1 / T.g.eval 1

theorem canonicalLambda_pos (T : HGM.Triple) (huc : T.UnitCircle) : 0 < canonicalLambda T :=
  div_pos (triple_p_eval_one_pos T huc) (triple_g_eval_one_pos T huc)

/-- The separating power series `H(t) = W(t) / (1 + t)^4 - 2λ / (1 - t^2)` of Equation (4.3). -/
def separatingSeries (T : HGM.Triple) : PowerSeries ℝ :=
  T.functionSeries * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 4 -
    PowerSeries.C (2 * canonicalLambda T) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹

theorem canonicalK_comm_X (T : HGM.Triple) (hodd : Odd T.d) (v : T.ModelSpace) :
    canonicalK T hodd (T.system.X v) = T.system.X (canonicalK T hodd v) := by
  simp only [canonicalK, LinearEquiv.trans_apply, oneAddXEquiv_symm_comm_X]

theorem canonicalK_comm_X_pow (T : HGM.Triple) (hodd : Odd T.d) (k : ℕ) (v : T.ModelSpace) :
    canonicalK T hodd ((T.system.X ^ k) v) = (T.system.X ^ k) (canonicalK T hodd v) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, canonicalK_comm_X, ih]

/-- `K = X (I + X)^{-2}` is self-adjoint for `Q = T.orthogonalForm`. -/
theorem canonicalK_self_adjoint (T : HGM.Triple) (hodd : Odd T.d) (a b : T.ModelSpace) :
    T.orthogonalForm (canonicalK T hodd a) b = T.orthogonalForm a (canonicalK T hodd b) := by
  let a' := (oneAddXEquiv T hodd).symm ((oneAddXEquiv T hodd).symm a)
  let b' := (oneAddXEquiv T hodd).symm ((oneAddXEquiv T hodd).symm b)
  have ha : a = a' + (2 : ℝ) • T.system.X a' + T.system.X (T.system.X a') := by
    have h1 : oneAddXEquiv T hodd (oneAddXEquiv T hodd a') = a := by
      simp [a']
    rw [← h1, oneAddXEquiv_apply, oneAddXEquiv_apply, map_add, two_smul]; abel
  have hb : b = b' + (2 : ℝ) • T.system.X b' + T.system.X (T.system.X b') := by
    have h1 : oneAddXEquiv T hodd (oneAddXEquiv T hodd b') = b := by
      simp [b']
    rw [← h1, oneAddXEquiv_apply, oneAddXEquiv_apply, map_add, two_smul]; abel
  change T.orthogonalForm (T.system.X a') b = T.orthogonalForm a (T.system.X b')
  conv_lhs => rw [hb]
  conv_rhs => rw [ha]
  have h1 : T.orthogonalForm (T.system.X a') (T.system.X b') = T.orthogonalForm a' b' :=
    T.orthogonalForm_X a' b'
  have h2 : T.orthogonalForm (T.system.X a') (T.system.X (T.system.X b')) =
      T.orthogonalForm a' (T.system.X b') := T.orthogonalForm_X a' (T.system.X b')
  have h3 : T.orthogonalForm (T.system.X (T.system.X a')) (T.system.X b') =
      T.orthogonalForm (T.system.X a') b' := T.orthogonalForm_X (T.system.X a') b'
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1, h2, h3]
  ring

/-- Orbit moment power series `F_a(t) = ∑_{k ≥ 0} Q(e, X^k a) t^k`. -/
def orbitSeries (T : HGM.Triple) (a : T.ModelSpace) : PowerSeries ℝ :=
  PowerSeries.mk fun k => T.orthogonalForm T.e ((T.system.X ^ k) a)

theorem orbitSeries_e (T : HGM.Triple) (hodd : Odd T.d) :
    orbitSeries T T.e = 1 + T.functionSeries := by
  ext k; simp only [orbitSeries, PowerSeries.coeff_mk]
  exact orthogonalForm_e_X_pow T hodd k

/-- Purely algebraic resolvent division in `PowerSeries ℝ`:
`(1 + t) * F_{(I+X)^{-1} a}(t) = Q(e, (I+X)^{-1} a) + t * F_a(t)`. -/
theorem orbitSeries_oneAddX_symm (T : HGM.Triple) (hodd : Odd T.d) (a : T.ModelSpace) :
    (1 + PowerSeries.X) * orbitSeries T ((oneAddXEquiv T hodd).symm a) =
      PowerSeries.C (T.orthogonalForm T.e ((oneAddXEquiv T hodd).symm a)) +
        PowerSeries.X * orbitSeries T a := by
  ext k
  rw [add_mul, one_mul, map_add, map_add]
  cases k with
  | zero =>
    simp [orbitSeries]
  | succ k =>
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte,
      zero_add, orbitSeries, PowerSeries.coeff_mk]
    have hcomm : (T.system.X ^ (k + 1)) ((oneAddXEquiv T hodd).symm a) +
        (T.system.X ^ k) ((oneAddXEquiv T hodd).symm a) = (T.system.X ^ k) a := by
      rw [pow_succ, LinearEquiv.mul_apply, ← map_add, add_comm]
      change (T.system.X ^ k) (oneAddXEquiv T hodd ((oneAddXEquiv T hodd).symm a)) = _
      rw [LinearEquiv.apply_symm_apply]
    rw [← map_add, hcomm]

/-- Shift formula: `t * F_{X a}(t) + Q(e, a) = F_a(t)`. -/
theorem orbitSeries_X_mul (T : HGM.Triple) (a : T.ModelSpace) :
    PowerSeries.C (T.orthogonalForm T.e a) + PowerSeries.X * orbitSeries T (T.system.X a) =
      orbitSeries T a := by
  ext k
  cases k with
  | zero => simp [orbitSeries]
  | succ k =>
    simp only [map_add, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, zero_add,
      PowerSeries.coeff_succ_X_mul, orbitSeries, PowerSeries.coeff_mk, pow_succ,
      LinearEquiv.mul_apply]

/-- For EVERY `a : T.ModelSpace`, `(T.delta : PowerSeries ℝ) * orbitSeries T a` is a polynomial
(because `T.delta.reverse = -T.delta` annihilates `X`, so coefficients of degree `≥ T.d` vanish). -/
theorem delta_mul_orbitSeries_eq_poly (T : HGM.Triple) (hodd : Odd T.d) (a : T.ModelSpace) :
    ∃ P : ℝ[X], (T.delta : PowerSeries ℝ) * orbitSeries T a = (P : PowerSeries ℝ) := by
  have hvanish : ∀ m : ℕ, T.d ≤ m →
      PowerSeries.coeff m ((T.delta : PowerSeries ℝ) * orbitSeries T a) = 0 := by
    intro m hm
    rw [PowerSeries.coeff_mul]
    have hsum : ∑ p ∈ Finset.antidiagonal m,
        PowerSeries.coeff p.1 (T.delta : PowerSeries ℝ) * PowerSeries.coeff p.2 (orbitSeries T a) =
        ∑ j ∈ Finset.range (T.d + 1),
          T.delta.coeff j * T.orthogonalForm T.e ((T.system.X ^ (m - j)) a) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k =>
        PowerSeries.coeff i (T.delta : PowerSeries ℝ) * PowerSeries.coeff k (orbitSeries T a))]
      simp only [Polynomial.coeff_coe, orbitSeries, PowerSeries.coeff_mk]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro j hj hnot
      have hgt : T.d < j := by
        rw [Finset.mem_range] at hj hnot; omega
      have hcz : T.delta.coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [T.delta_natDegree]; exact hgt)
      simp [hcz]
    rw [hsum]
    have hnu : T.nu = -1 := hodd.neg_one_pow
    have hreindex : ∑ j ∈ Finset.range (T.d + 1),
        T.delta.coeff j * T.orthogonalForm T.e ((T.system.X ^ (m - j)) a) =
        -(∑ k ∈ Finset.range (T.d + 1),
          T.delta.coeff k * T.orthogonalForm T.e ((T.system.X ^ ((m - T.d) + k)) a)) := by
      rw [← Finset.sum_range_reflect (fun k =>
        T.delta.coeff k * T.orthogonalForm T.e ((T.system.X ^ ((m - T.d) + k)) a)) (T.d + 1)]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j hj
      have hjle : j ≤ T.d := by rw [Finset.mem_range] at hj; omega
      have hrec := T.delta_coeff_reciprocity hjle
      rw [hnu] at hrec
      have hexp : m - T.d + (T.d - j) = m - j := by omega
      rw [show T.d + 1 - 1 - j = T.d - j by omega, hrec, hexp]; ring
    rw [hreindex]
    have hann_sum : ∑ k ∈ Finset.range (T.d + 1),
        T.delta.coeff k * T.orthogonalForm T.e ((T.system.X ^ ((m - T.d) + k)) a) =
        T.orthogonalForm T.e (Polynomial.aeval T.system.X.toLinearMap T.delta ((T.system.X ^ (m - T.d)) a)) := by
      rw [Polynomial.aeval_eq_sum_range' (n := T.d + 1) (by rw [T.delta_natDegree]; omega),
        LinearMap.sum_apply, map_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [LinearMap.smul_apply, map_smul, smul_eq_mul, linearEquiv_toLinearMap_pow_apply,
        ← LinearEquiv.mul_apply, ← pow_add, add_comm k (m - T.d)]
    rw [hann_sum, aeval_X_delta_eq_zero, LinearMap.zero_apply, map_zero, neg_zero]
  refine ⟨∑ k ∈ Finset.range T.d,
    C (PowerSeries.coeff k ((T.delta : PowerSeries ℝ) * orbitSeries T a)) * X ^ k, ?_⟩
  ext m
  rw [Polynomial.coeff_coe, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < T.d
  · rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hm)]
  · rw [Finset.sum_ite_eq, if_neg (by rw [Finset.mem_range]; exact hm),
      hvanish m (Nat.le_of_not_lt hm)]

/-- Polynomial evaluation step for resolvent division: if `T.delta * F_a = P_a` (polynomial),
then `Q(e, (I+X)^{-1} a) = P_a.eval (-1) / T.g.eval 1`! -/
theorem resolvent_const_eq (T : HGM.Triple) (hodd : Odd T.d) (a : T.ModelSpace) (Pa : ℝ[X])
    (hPa : (T.delta : PowerSeries ℝ) * orbitSeries T a = (Pa : PowerSeries ℝ)) :
    T.orthogonalForm T.e ((oneAddXEquiv T hodd).symm a) = Pa.eval (-1) / T.g.eval 1 := by
  obtain ⟨Pb, hPb⟩ := delta_mul_orbitSeries_eq_poly T hodd ((oneAddXEquiv T hodd).symm a)
  have hrel : (T.delta : PowerSeries ℝ) * ((1 + PowerSeries.X) * orbitSeries T ((oneAddXEquiv T hodd).symm a)) =
      (T.delta : PowerSeries ℝ) *
        (PowerSeries.C (T.orthogonalForm T.e ((oneAddXEquiv T hodd).symm a)) + PowerSeries.X * orbitSeries T a) :=
    congrArg ((T.delta : PowerSeries ℝ) * ·) (orbitSeries_oneAddX_symm T hodd a)
  have hpoly_ser : (((1 + X) * Pb : ℝ[X]) : PowerSeries ℝ) =
      ((C (T.orthogonalForm T.e ((oneAddXEquiv T hodd).symm a)) * T.delta + X * Pa : ℝ[X]) : PowerSeries ℝ) := by
    rw [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, ← hPb,
      Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_mul, Polynomial.coe_X,
      ← hPa]
    rw [mul_left_comm (1 + PowerSeries.X) (T.delta : PowerSeries ℝ), hrel, mul_add,
      mul_comm (T.delta : PowerSeries ℝ) (PowerSeries.C _),
      mul_left_comm (T.delta : PowerSeries ℝ) PowerSeries.X]
  have hpoly : (1 + X) * Pb = C (T.orthogonalForm T.e ((oneAddXEquiv T hodd).symm a)) * T.delta + X * Pa := by
    ext k; have := congrArg (PowerSeries.coeff k) hpoly_ser
    simpa only [Polynomial.coeff_coe] using this
  have hev := congrArg (fun P => P.eval (-1)) hpoly
  have hdel_m1 : T.delta.eval (-1) = T.g.eval 1 := by
    change (T.g.comp (-X)).eval (-1) = T.g.eval 1; simp
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_C, hdel_m1] at hev
  have hg_ne : T.g.eval 1 ≠ 0 := by
    change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 ≠ 0
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    exact mul_ne_zero (by positivity) T.q.at_one_ne_zero
  have heq : T.orthogonalForm T.e ((oneAddXEquiv T hodd).symm a) * T.g.eval 1 = Pa.eval (-1) := by
    linarith
  exact eq_div_of_mul_eq hg_ne heq

/-- Helper: `PowerSeries.X` is a non-zero-divisor in `PowerSeries ℝ`. -/
private theorem powerSeries_X_mul_cancel {f g : PowerSeries ℝ}
    (h : PowerSeries.X * f = PowerSeries.X * g) : f = g := by
  ext k
  have hk := congrArg (PowerSeries.coeff (k + 1)) h
  simpa only [PowerSeries.coeff_succ_X_mul] using hk

/-- Exact generating-series formulas of Theorem 4.4 (`thm:separator`, Eq. (4.3)) in `PowerSeries ℝ`! -/
theorem canonical_generating_series (T : HGM.Triple) (hodd : Odd T.d) (hk1 : T.kappa1 = 3) :
    let v := canonicalSeparator T hodd
    let u := canonicalNull T hodd
    let lam := canonicalLambda T
    T.orthogonalForm T.e v = 0 ∧
    T.orthogonalForm T.e u = 1 ∧
    T.orthogonalForm u u = 0 ∧
    orbitSeries T v = PowerSeries.X * T.functionSeries * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 2 ∧
    orbitSeries T (canonicalK T hodd v) =
      PowerSeries.X ^ 2 * T.functionSeries * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 4 -
        PowerSeries.C lam * (1 + PowerSeries.X : PowerSeries ℝ)⁻¹ := by
  intro v u lam
  let inv1 : PowerSeries ℝ := (1 + PowerSeries.X : PowerSeries ℝ)⁻¹
  have h1inv : (1 + PowerSeries.X : PowerSeries ℝ) * inv1 = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have h1unit : IsUnit (1 + PowerSeries.X : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  -- `T.delta * T.functionSeries = (1 + X)^3 * T.p(-X)` (since `T.d` odd and `κ₁ = 3`):
  have hdelW : (T.delta : PowerSeries ℝ) * T.functionSeries =
      (((1 + X) ^ 3 * T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
    have hnu : T.nu = -1 := hodd.neg_one_pow
    have h1 : (T.delta : PowerSeries ℝ) * T.functionSeries =
        ((-(T.f.comp (-X)) : ℝ[X]) : PowerSeries ℝ) := by
      rw [HGM.Triple.functionSeries, mul_left_comm,
        PowerSeries.mul_inv_cancel _ (by rw [T.delta_series_constantCoeff]; exact one_ne_zero),
        mul_one]
      congr 1; simp [hnu]
    rw [h1]; congr 1
    change -(((X - 1) ^ T.kappa1 * T.p.poly).comp (-X)) = _
    rw [hk1, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.one_comp]
    ring
  -- Step 1: `a0 = e`, `P0 = T.delta + (1 + X)^3 p(-X)`:
  let a1 := (oneAddXEquiv T hodd).symm T.e
  let a2 := (oneAddXEquiv T hodd).symm a1
  have hP0 : (T.delta : PowerSeries ℝ) * orbitSeries T T.e =
      ((T.delta + (1 + X) ^ 3 * T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
    rw [orbitSeries_e T hodd, mul_add, mul_one, hdelW, Polynomial.coe_add]
  have hc1 : T.orthogonalForm T.e a1 = 1 := by
    rw [resolvent_const_eq T hodd T.e _ hP0]
    have hdel_m1 : T.delta.eval (-1) = T.g.eval 1 := by
      change (T.g.comp (-X)).eval (-1) = T.g.eval 1; simp
    have hg_ne : T.g.eval 1 ≠ 0 := by
      change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 ≠ 0
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      exact mul_ne_zero (by positivity) T.q.at_one_ne_zero
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_X, hdel_m1]
    rw [show (1 + (-1 : ℝ)) = 0 by norm_num, zero_pow (by norm_num), zero_mul, add_zero, div_self hg_ne]
  have hFa1 : orbitSeries T a1 = 1 + PowerSeries.X * T.functionSeries * inv1 := by
    apply h1unit.mul_left_cancel
    rw [orbitSeries_oneAddX_symm T hodd T.e, hc1, map_one, orbitSeries_e T hodd, mul_add, mul_one,
      mul_add, mul_one]
    have : (1 + PowerSeries.X) * (PowerSeries.X * T.functionSeries * inv1) =
        PowerSeries.X * T.functionSeries := by
      calc (1 + PowerSeries.X) * (PowerSeries.X * T.functionSeries * inv1)
          = ((1 + PowerSeries.X) * inv1) * (PowerSeries.X * T.functionSeries) := by ring
        _ = PowerSeries.X * T.functionSeries := by rw [h1inv, one_mul]
    rw [this]; ring
  -- Step 2: `a1`, `P1 = T.delta + X (1 + X)^2 p(-X)`:
  have hP1 : (T.delta : PowerSeries ℝ) * orbitSeries T a1 =
      ((T.delta + X * (1 + X) ^ 2 * T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
    apply h1unit.mul_left_cancel
    rw [mul_left_comm, hFa1, mul_add, mul_one]
    have h2 : (T.delta : PowerSeries ℝ) * ((1 + PowerSeries.X) * (PowerSeries.X * T.functionSeries * inv1)) =
        PowerSeries.X * ((T.delta : PowerSeries ℝ) * T.functionSeries) := by
      calc (T.delta : PowerSeries ℝ) * ((1 + PowerSeries.X) * (PowerSeries.X * T.functionSeries * inv1))
          = ((1 + PowerSeries.X) * inv1) * (PowerSeries.X * ((T.delta : PowerSeries ℝ) * T.functionSeries)) := by ring
        _ = PowerSeries.X * ((T.delta : PowerSeries ℝ) * T.functionSeries) := by rw [h1inv, one_mul]
    rw [mul_add, h2, hdelW, Polynomial.coe_add, mul_add]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_one,
      Polynomial.coe_X]
    ring
  have hc2 : T.orthogonalForm T.e a2 = 1 := by
    rw [resolvent_const_eq T hodd a1 _ hP1]
    have hdel_m1 : T.delta.eval (-1) = T.g.eval 1 := by
      change (T.g.comp (-X)).eval (-1) = T.g.eval 1; simp
    have hg_ne : T.g.eval 1 ≠ 0 := by
      change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 ≠ 0
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      exact mul_ne_zero (by positivity) T.q.at_one_ne_zero
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_X, hdel_m1]
    rw [show (1 + (-1 : ℝ)) = 0 by norm_num, zero_pow (by norm_num), mul_zero, zero_mul, add_zero, div_self hg_ne]
  have hFa2 : orbitSeries T a2 = 1 + PowerSeries.X ^ 2 * T.functionSeries * inv1 ^ 2 := by
    apply h1unit.mul_left_cancel
    rw [orbitSeries_oneAddX_symm T hodd a1, hc2, map_one, hFa1, mul_add, mul_one, mul_add, mul_one]
    have : (1 + PowerSeries.X) * (PowerSeries.X ^ 2 * T.functionSeries * inv1 ^ 2) =
        PowerSeries.X ^ 2 * T.functionSeries * inv1 := by
      calc (1 + PowerSeries.X) * (PowerSeries.X ^ 2 * T.functionSeries * inv1 ^ 2)
          = ((1 + PowerSeries.X) * inv1) * (PowerSeries.X ^ 2 * T.functionSeries * inv1) := by ring
        _ = PowerSeries.X ^ 2 * T.functionSeries * inv1 := by rw [h1inv, one_mul]
    rw [this]; ring
  -- Step 3: `v = X a2` and `u = (I + X) v = X a1`:
  have hv_eq : v = T.system.X a2 := rfl
  have hu_eq : u = T.system.X a1 := by
    dsimp only [u, canonicalNull, v, canonicalSeparator, canonicalK, a1]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, oneAddXEquiv_comm_X,
      LinearEquiv.apply_symm_apply]
  have hFv : orbitSeries T v = PowerSeries.X * T.functionSeries * inv1 ^ 2 := by
    apply powerSeries_X_mul_cancel
    have hshift := orbitSeries_X_mul T a2
    rw [hc2, map_one, hFa2] at hshift
    have h1 : PowerSeries.X * orbitSeries T v = PowerSeries.X ^ 2 * T.functionSeries * inv1 ^ 2 := by
      have := congrArg (· - 1) hshift
      simpa only [add_sub_cancel_left] using this
    rw [h1]; ring
  have hQev : T.orthogonalForm T.e v = 0 := by
    have h0 := congrArg (PowerSeries.coeff 0) hFv
    simp only [orbitSeries, PowerSeries.coeff_mk, pow_zero, LinearEquiv.coe_one, id_eq,
      mul_assoc, PowerSeries.coeff_zero_X_mul] at h0
    exact h0
  have hFu : orbitSeries T u = T.functionSeries * inv1 := by
    apply powerSeries_X_mul_cancel
    have hshift := orbitSeries_X_mul T a1
    rw [hc1, map_one, hFa1, ← hu_eq] at hshift
    have := congrArg (· - 1) hshift
    simpa only [add_sub_cancel_left, mul_assoc] using this
  have hQeu : T.orthogonalForm T.e u = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) hFu
    have hW0 : PowerSeries.coeff 0 T.functionSeries = 1 := by
      have h1 := orthogonalForm_e_X_pow T hodd 0
      rw [pow_zero, LinearEquiv.coe_one, id_eq, T.orthogonalForm_e_e hodd, map_add,
        PowerSeries.coeff_one, if_pos rfl] at h1
      linarith
    have hinv0 : PowerSeries.coeff 0 inv1 = 1 := by
      have h1 := congrArg (PowerSeries.coeff 0) h1inv
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_add, map_one,
        PowerSeries.constantCoeff_X, add_zero, one_mul] at h1
      rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact h1
    simp only [orbitSeries, PowerSeries.coeff_mk, pow_zero, LinearEquiv.coe_one, id_eq,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul] at h0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hW0, hinv0, mul_one] at h0
    exact h0
  have hQuu : T.orthogonalForm u u = 0 := by
    -- Since `v = X a2`, `u = (I+X) v`, and `(I+X)^2 a2 = e`, expanding `Q((I+X)v, (I+X)v)` gives
    -- `Q(a2, a2) + 2 Q(X a2, a2) + Q(a2, a2) = Q(X a2, (I+X)^2 a2) = Q(v, e) = 0`.
    have he_eq : T.e = a2 + (2 : ℝ) • T.system.X a2 + T.system.X (T.system.X a2) := by
      have h1 : oneAddXEquiv T hodd (oneAddXEquiv T hodd a2) = T.e := by simp [a2, a1]
      rw [← h1, oneAddXEquiv_apply, oneAddXEquiv_apply, map_add, two_smul]; abel
    have hcalc : T.orthogonalForm u u = T.orthogonalForm v T.e := by
      rw [hu_eq, hv_eq]
      have h1 : T.orthogonalForm (T.system.X a1) (T.system.X a1) = T.orthogonalForm a1 a1 :=
        T.orthogonalForm_X a1 a1
      have ha1_eq : a1 = a2 + T.system.X a2 := by
        have : oneAddXEquiv T hodd a2 = a1 := by simp [a2]
        simpa [oneAddXEquiv_apply] using this.symm
      rw [h1, ha1_eq, he_eq]
      have h2 : T.orthogonalForm (T.system.X a2) (T.system.X a2) = T.orthogonalForm a2 a2 :=
        T.orthogonalForm_X a2 a2
      have h3 : T.orthogonalForm (T.system.X a2) (T.system.X (T.system.X a2)) =
          T.orthogonalForm a2 (T.system.X a2) := T.orthogonalForm_X a2 (T.system.X a2)
      have h4 : T.orthogonalForm (T.system.X a2) a2 = T.orthogonalForm a2 (T.system.X a2) :=
        orthogonalForm_symm T hodd _ _
      simp only [map_add, map_smul, LinearMap.add_apply, smul_eq_mul,
        h2, h3, h4]
      ring
    rw [hcalc, orthogonalForm_symm T hodd, hQev]
  -- Step 4: `b1 = (I+X)^{-1} v`, `b2 = (I+X)^{-2} v`, `K v = X b2`:
  let b1 := (oneAddXEquiv T hodd).symm v
  let b2 := (oneAddXEquiv T hodd).symm b1
  have hPv : (T.delta : PowerSeries ℝ) * orbitSeries T v =
      ((X * (1 + X) * T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
    apply (h1unit.pow 2).mul_left_cancel
    rw [hFv]
    have h1 : (1 + PowerSeries.X) ^ 2 * ((T.delta : PowerSeries ℝ) * (PowerSeries.X * T.functionSeries * inv1 ^ 2)) =
        PowerSeries.X * ((T.delta : PowerSeries ℝ) * T.functionSeries) := by
      have hsq : (1 + PowerSeries.X) ^ 2 * inv1 ^ 2 = 1 := by rw [← mul_pow, h1inv, one_pow]
      calc (1 + PowerSeries.X) ^ 2 * ((T.delta : PowerSeries ℝ) * (PowerSeries.X * T.functionSeries * inv1 ^ 2))
          = ((1 + PowerSeries.X) ^ 2 * inv1 ^ 2) * (PowerSeries.X * ((T.delta : PowerSeries ℝ) * T.functionSeries)) := by ring
        _ = PowerSeries.X * ((T.delta : PowerSeries ℝ) * T.functionSeries) := by rw [hsq, one_mul]
    rw [h1, hdelW]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_one,
      Polynomial.coe_X]
    ring
  have hcb1 : T.orthogonalForm T.e b1 = 0 := by
    rw [resolvent_const_eq T hodd v _ hPv]; simp
  have hFb1 : orbitSeries T b1 = PowerSeries.X ^ 2 * T.functionSeries * inv1 ^ 3 := by
    apply h1unit.mul_left_cancel
    rw [orbitSeries_oneAddX_symm T hodd v, hcb1, map_zero, zero_add, hFv]
    symm
    calc (1 + PowerSeries.X) * (PowerSeries.X ^ 2 * T.functionSeries * inv1 ^ 3)
        = ((1 + PowerSeries.X) * inv1) * (PowerSeries.X ^ 2 * T.functionSeries * inv1 ^ 2) := by ring
      _ = PowerSeries.X * (PowerSeries.X * T.functionSeries * inv1 ^ 2) := by rw [h1inv, one_mul]; ring
  have hPb1 : (T.delta : PowerSeries ℝ) * orbitSeries T b1 =
      ((X ^ 2 * T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
    apply (h1unit.pow 3).mul_left_cancel
    rw [hFb1]
    have h1 : (1 + PowerSeries.X) ^ 3 * ((T.delta : PowerSeries ℝ) * (PowerSeries.X ^ 2 * T.functionSeries * inv1 ^ 3)) =
        PowerSeries.X ^ 2 * ((T.delta : PowerSeries ℝ) * T.functionSeries) := by
      have hcb : (1 + PowerSeries.X) ^ 3 * inv1 ^ 3 = 1 := by rw [← mul_pow, h1inv, one_pow]
      calc (1 + PowerSeries.X) ^ 3 * ((T.delta : PowerSeries ℝ) * (PowerSeries.X ^ 2 * T.functionSeries * inv1 ^ 3))
          = ((1 + PowerSeries.X) ^ 3 * inv1 ^ 3) * (PowerSeries.X ^ 2 * ((T.delta : PowerSeries ℝ) * T.functionSeries)) := by ring
        _ = PowerSeries.X ^ 2 * ((T.delta : PowerSeries ℝ) * T.functionSeries) := by rw [hcb, one_mul]
    rw [h1, hdelW]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_one,
      Polynomial.coe_X]
    ring
  have hcb2 : T.orthogonalForm T.e b2 = lam := by
    rw [resolvent_const_eq T hodd b1 _ hPb1]
    simp [lam, canonicalLambda, Polynomial.eval_comp]
  have hFb2 : orbitSeries T b2 = PowerSeries.C lam * inv1 + PowerSeries.X ^ 3 * T.functionSeries * inv1 ^ 4 := by
    apply h1unit.mul_left_cancel
    rw [orbitSeries_oneAddX_symm T hodd b1, hcb2, hFb1, mul_add]
    have h1 : (1 + PowerSeries.X) * (PowerSeries.C lam * inv1) = PowerSeries.C lam := by
      calc (1 + PowerSeries.X) * (PowerSeries.C lam * inv1)
          = ((1 + PowerSeries.X) * inv1) * PowerSeries.C lam := by ring
        _ = PowerSeries.C lam := by rw [h1inv, one_mul]
    have h2 : (1 + PowerSeries.X) * (PowerSeries.X ^ 3 * T.functionSeries * inv1 ^ 4) =
        PowerSeries.X * (PowerSeries.X ^ 2 * T.functionSeries * inv1 ^ 3) := by
      calc (1 + PowerSeries.X) * (PowerSeries.X ^ 3 * T.functionSeries * inv1 ^ 4)
          = ((1 + PowerSeries.X) * inv1) * (PowerSeries.X ^ 3 * T.functionSeries * inv1 ^ 3) := by ring
        _ = PowerSeries.X * (PowerSeries.X ^ 2 * T.functionSeries * inv1 ^ 3) := by rw [h1inv, one_mul]; ring
    rw [h1, h2]
  have hFKv : orbitSeries T (canonicalK T hodd v) =
      PowerSeries.X ^ 2 * T.functionSeries * inv1 ^ 4 - PowerSeries.C lam * inv1 := by
    apply powerSeries_X_mul_cancel
    have hshift := orbitSeries_X_mul T b2
    change PowerSeries.C (T.orthogonalForm T.e b2) + PowerSeries.X * orbitSeries T (canonicalK T hodd v) =
      orbitSeries T b2 at hshift
    rw [hcb2, hFb2] at hshift
    have hsub : PowerSeries.X * orbitSeries T (canonicalK T hodd v) =
        PowerSeries.C lam * inv1 + PowerSeries.X ^ 3 * T.functionSeries * inv1 ^ 4 - PowerSeries.C lam := by
      have := congrArg (· - PowerSeries.C lam) hshift
      simpa only [add_sub_cancel_left] using this
    rw [hsub]
    have h1 : PowerSeries.C lam * inv1 - PowerSeries.C lam = -(PowerSeries.X * (PowerSeries.C lam * inv1)) := by
      apply h1unit.mul_left_cancel
      calc (1 + PowerSeries.X) * (PowerSeries.C lam * inv1 - PowerSeries.C lam)
          = ((1 + PowerSeries.X) * inv1) * PowerSeries.C lam - (1 + PowerSeries.X) * PowerSeries.C lam := by ring
        _ = PowerSeries.C lam - (1 + PowerSeries.X) * PowerSeries.C lam := by rw [h1inv, one_mul]
        _ = -(PowerSeries.X * PowerSeries.C lam) := by ring
        _ = -(((1 + PowerSeries.X) * inv1) * (PowerSeries.X * PowerSeries.C lam)) := by rw [h1inv, one_mul]
        _ = (1 + PowerSeries.X) * (-(PowerSeries.X * (PowerSeries.C lam * inv1))) := by ring
    calc PowerSeries.C lam * inv1 + PowerSeries.X ^ 3 * T.functionSeries * inv1 ^ 4 - PowerSeries.C lam
        = (PowerSeries.C lam * inv1 - PowerSeries.C lam) + PowerSeries.X ^ 3 * T.functionSeries * inv1 ^ 4 := by ring
      _ = -(PowerSeries.X * (PowerSeries.C lam * inv1)) + PowerSeries.X ^ 3 * T.functionSeries * inv1 ^ 4 := by rw [h1]
      _ = PowerSeries.X * (PowerSeries.X ^ 2 * T.functionSeries * inv1 ^ 4 - PowerSeries.C lam * inv1) := by ring
  exact ⟨hQev, hQeu, hQuu, hFv, hFKv⟩

/-- **Uniqueness part of Theorem 4.4**: Every nonzero vector `z ∈ e^⊥` with `(I + X) z ∈ T.lightCone`
is a positive scalar multiple of the canonical separator `v = X (I + X)^{-2} e`. -/
theorem canonicalSeparator_unique (T : HGM.Triple) (hLor : T.Lorentzian) (huc : T.UnitCircle)
    (hk1 : T.kappa1 = 3) (z : T.ModelSpace) (hz : z ≠ 0) (hze : T.orthogonalForm z T.e = 0)
    (hz1 : z + T.system.X z ∈ T.lightCone) :
    ∃ c : ℝ, 0 < c ∧ z = c • canonicalSeparator T hLor.2.1 := by
  have hodd := hLor.2.1
  obtain ⟨F, _⟩ := T.lorentz_normalized_data hodd huc (Or.inl hLor.2.2.1)
  obtain ⟨_, hQeu, hQuu, _, _⟩ := canonical_generating_series T hodd hk1
  let v := canonicalSeparator T hodd
  let u := canonicalNull T hodd
  let vz := oneAddXEquiv T hodd z
  have hvz_cone : vz ∈ T.lightCone := hz1
  -- Show `Q(vz, u) = Q(z, e) = 0`:
  have hQ_vzu : T.orthogonalForm vz u = 0 := by
    have hcalc : T.orthogonalForm vz u = T.orthogonalForm z T.e := by
      let a2 := (oneAddXEquiv T hodd).symm ((oneAddXEquiv T hodd).symm T.e)
      let a1 := (oneAddXEquiv T hodd).symm T.e
      have hu_eq : u = T.system.X a1 := by
        dsimp only [u, canonicalNull, canonicalSeparator, canonicalK, a1]
        rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, oneAddXEquiv_comm_X,
          LinearEquiv.apply_symm_apply]
      have ha1_eq : a1 = a2 + T.system.X a2 := by
        have : oneAddXEquiv T hodd a2 = a1 := LinearEquiv.apply_symm_apply _ _
        simpa [oneAddXEquiv_apply] using this.symm
      have he_eq : T.e = a2 + (2 : ℝ) • T.system.X a2 + T.system.X (T.system.X a2) := by
        have : oneAddXEquiv T hodd (oneAddXEquiv T hodd a2) = T.e := by simp [a2]
        rw [← this, oneAddXEquiv_apply, oneAddXEquiv_apply, map_add, two_smul]; abel
      rw [hu_eq]
      change T.orthogonalForm (z + T.system.X z) (T.system.X a1) = T.orthogonalForm z T.e
      rw [ha1_eq, map_add, map_add, LinearMap.add_apply, map_add, map_add,
        T.orthogonalForm_X z a2, T.orthogonalForm_X z (T.system.X a2), he_eq]
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    rw [hcalc, hze]
  -- In Lorentz coordinates, `a = F.coords u` is nonzero future null and `b = F.coords vz` satisfies
  -- `b.1^2 ≥ ‖b.2‖^2` and `a.1 * b.1 = ⟨a.2, b.2⟩`, forcing `b = (b.1 / a.1) • a`!
  let a := F.coords u
  let b := F.coords vz
  have ha_null : a.1 ^ 2 = ‖a.2‖ ^ 2 := by
    have h1 : HGM.Lorentz.quadratic a = 0 := by rw [HGM.Lorentz.quadratic, ← F.form]; exact hQuu
    rw [HGM.Lorentz.quadratic_eq] at h1; linarith
  have ha_cone : u ∈ F.cone := by
    rw [← SetLike.mem_coe, F.cone_eq_lightCone]
    exact ⟨by rw [hQuu], by rw [orthogonalForm_symm T hodd, hQeu]; norm_num⟩
  have ha_pos : 0 < a.1 := by
    have ha_ge : ‖a.2‖ ≤ a.1 := ha_cone
    have ha_ne : a ≠ 0 := by
      intro h0
      have hu0 : u = 0 := F.coords.injective (by simpa [a] using h0)
      change T.orthogonalForm T.e u = 1 at hQeu
      rw [hu0, map_zero] at hQeu; norm_num at hQeu
    apply lt_of_le_of_ne ((norm_nonneg a.2).trans ha_ge)
    intro h0
    have ha2 : a.2 = 0 := norm_eq_zero.mp (by linarith [norm_nonneg a.2])
    exact ha_ne (Prod.ext h0.symm ha2)
  have hb_nonneg : ‖b.2‖ ^ 2 ≤ b.1 ^ 2 := by
    have h1 : 0 ≤ HGM.Lorentz.quadratic b := by
      rw [HGM.Lorentz.quadratic, ← F.form]; exact hvz_cone.1
    rw [HGM.Lorentz.quadratic_eq] at h1; linarith
  have horth : a.1 * b.1 = inner ℝ a.2 b.2 := by
    have h1 : HGM.Lorentz.pairing b a = 0 := by rw [← F.form]; exact hQ_vzu
    dsimp [HGM.Lorentz.pairing] at h1
    rw [real_inner_comm] at h1; linarith
  have hdiff_zero : a.1 • b.2 - b.1 • a.2 = 0 := by
    have hnorm : ‖a.1 • b.2 - b.1 • a.2‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm a.2 b.2]
      calc a.1 * (a.1 * ‖b.2‖ ^ 2) - a.1 * (b.1 * inner ℝ a.2 b.2) -
              (b.1 * (a.1 * inner ℝ a.2 b.2) - b.1 * (b.1 * ‖a.2‖ ^ 2))
          = a.1 ^ 2 * ‖b.2‖ ^ 2 - 2 * (a.1 * b.1) * inner ℝ a.2 b.2 + b.1 ^ 2 * ‖a.2‖ ^ 2 := by ring
        _ = a.1 ^ 2 * ‖b.2‖ ^ 2 - 2 * (a.1 * b.1) * (a.1 * b.1) + b.1 ^ 2 * a.1 ^ 2 := by
            rw [← horth, ← ha_null]
        _ = a.1 ^ 2 * (‖b.2‖ ^ 2 - b.1 ^ 2) := by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a.1) (by linarith)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _)))
  let c : ℝ := b.1 / a.1
  have hb_eq : b = c • a := by
    refine Prod.ext (by dsimp [c]; field_simp [ha_pos.ne']) ?_
    have h2 : a.1 • b.2 = b.1 • a.2 := sub_eq_zero.mp hdiff_zero
    have h3 := congrArg (fun x => a.1⁻¹ • x) h2
    simp only [smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul] at h3
    dsimp [c]; rw [div_eq_inv_mul, h3]
  have hvz_eq : vz = c • u := F.coords.injective (by simpa [a, b] using hb_eq)
  have hz_eq : z = c • v := (oneAddXEquiv T hodd).injective (by simpa [vz, u, canonicalNull] using hvz_eq)
  have hc_ne : c ≠ 0 := fun h0 => hz (by rw [hz_eq, h0, zero_smul])
  have hc_nonneg : 0 ≤ c := by
    have h1 := hvz_cone.2
    rw [hvz_eq, map_smul, LinearMap.smul_apply, smul_eq_mul, orthogonalForm_symm T hodd, hQeu, mul_one] at h1
    exact h1
  exact ⟨c, lt_of_le_of_ne hc_nonneg hc_ne.symm, hz_eq⟩

/-! ### 4. Power-series coefficient formulas and Theorem 4.4 equivalence -/

/-- Exact coefficients of `(1 - X ^ r)⁻¹` (`1 ≤ r`). -/
theorem coeff_inv_one_sub_X_pow {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.X ^ r : PowerSeries ℝ)⁻¹) =
      if r ∣ m then 1 else 0 := by
  let S : PowerSeries ℝ := PowerSeries.mk fun m => if r ∣ m then 1 else 0
  have hmul : (1 - PowerSeries.X ^ r : PowerSeries ℝ) * S = 1 := by
    ext m
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
    simp only [S, PowerSeries.coeff_mk]
    by_cases hm : r ≤ m
    · rw [if_pos hm, if_neg (by omega : m ≠ 0)]
      have hiff : r ∣ m ↔ r ∣ m - r := by
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k - 1, ?_⟩
          rw [Nat.mul_sub_left_distrib, mul_one, ← hk]
        · rintro ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          rw [mul_add, mul_one, ← hk, Nat.sub_add_cancel hm]
      by_cases hd : r ∣ m
      · rw [if_pos hd, if_pos (hiff.mp hd), sub_self]
      · rw [if_neg hd, if_neg (fun h => hd (hiff.mpr h)), sub_self]
    · rw [if_neg hm, sub_zero]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [if_neg hm0, if_neg (fun hd => hm (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd))]
  have hunit : IsUnit (1 - PowerSeries.X ^ r : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [zero_pow (by omega : r ≠ 0)]
  have hEq : (1 - PowerSeries.X ^ r : PowerSeries ℝ)⁻¹ = S := by
    apply hunit.mul_left_cancel
    rw [PowerSeries.mul_inv_cancel _ (by simp [zero_pow (by omega : r ≠ 0)]), hmul]
  rw [hEq]; simp [S]

/-- Exact coefficients of `(1 + X ^ r)⁻¹` (`1 ≤ r`). -/
theorem coeff_inv_one_add_X_pow {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    PowerSeries.coeff m ((1 + PowerSeries.X ^ r : PowerSeries ℝ)⁻¹) =
      if r ∣ m then (-1 : ℝ) ^ (m / r) else 0 := by
  let S : PowerSeries ℝ := PowerSeries.mk fun m => if r ∣ m then (-1 : ℝ) ^ (m / r) else 0
  have hmul : (1 + PowerSeries.X ^ r : PowerSeries ℝ) * S = 1 := by
    ext m
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
    simp only [S, PowerSeries.coeff_mk]
    by_cases hm : r ≤ m
    · rw [if_pos hm, if_neg (by omega : m ≠ 0)]
      have hiff : r ∣ m ↔ r ∣ m - r := by
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k - 1, ?_⟩
          rw [Nat.mul_sub_left_distrib, mul_one, ← hk]
        · rintro ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          rw [mul_add, mul_one, ← hk, Nat.sub_add_cancel hm]
      by_cases hd : r ∣ m
      · rw [if_pos hd, if_pos (hiff.mp hd)]
        have hdiv : m / r = (m - r) / r + 1 := by
          obtain ⟨k, hk⟩ := hd
          have hk1 : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with rfl | hp
            · rw [mul_zero] at hk; omega
            · exact hp
          rw [hk, show r * k - r = r * (k - 1) by rw [Nat.mul_sub_left_distrib, mul_one],
            Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
          omega
        rw [hdiv, pow_succ]; ring
      · rw [if_neg hd, if_neg (fun h => hd (hiff.mpr h)), add_zero]
    · rw [if_neg hm, add_zero]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [if_neg hm0, if_neg (fun hd => hm (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd))]
  have hunit : IsUnit (1 + PowerSeries.X ^ r : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [zero_pow (by omega : r ≠ 0)]
  have hEq : (1 + PowerSeries.X ^ r : PowerSeries ℝ)⁻¹ = S := by
    apply hunit.mul_left_cancel
    rw [PowerSeries.mul_inv_cancel _ (by simp [zero_pow (by omega : r ≠ 0)]), hmul]
  rw [hEq]; simp [S]

theorem coeff_inv_one_add_X (m : ℕ) :
    PowerSeries.coeff m ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) = (-1 : ℝ) ^ m := by
  have h := coeff_inv_one_add_X_pow (r := 1) le_rfl m
  simpa using h

theorem coeff_inv_one_sub_X (m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) = 1 := by
  have h := coeff_inv_one_sub_X_pow (r := 1) le_rfl m
  simpa using h

theorem coeff_inv_one_sub_X_sq (m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹) =
      if Even m then 1 else 0 := by
  rw [coeff_inv_one_sub_X_pow (r := 2) (by norm_num) m]
  simp [even_iff_two_dvd]

theorem coeff_inv_one_sub_X_sq_mul (m : ℕ) :
    PowerSeries.coeff m (((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 2) = (m : ℝ) + 1 := by
  rw [pow_two, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) *
        PowerSeries.coeff j ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹))]
  simp only [coeff_inv_one_sub_X, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; rfl

theorem coeff_nonneg_mul {f g : PowerSeries ℝ}
    (hf : ∀ m, 0 ≤ PowerSeries.coeff m f) (hg : ∀ m, 0 ≤ PowerSeries.coeff m g) (m : ℕ) :
    0 ≤ PowerSeries.coeff m (f * g) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

theorem coeff_nonneg_add {f g : PowerSeries ℝ}
    (hf : ∀ m, 0 ≤ PowerSeries.coeff m f) (hg : ∀ m, 0 ≤ PowerSeries.coeff m g) (m : ℕ) :
    0 ≤ PowerSeries.coeff m (f + g) := by
  rw [map_add]; exact add_nonneg (hf m) (hg m)

theorem coeff_nonneg_inv_one_sub_X_pow {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    0 ≤ PowerSeries.coeff m ((1 - PowerSeries.X ^ r : PowerSeries ℝ)⁻¹) := by
  rw [coeff_inv_one_sub_X_pow hr m]; split_ifs <;> norm_num

/-- Exact product formula `coeff m (A * (1 + X^r)⁻¹) = coeff m A - (if r ≤ m then coeff (m-r) A else 0)`
for every `m < 2 * r` (`1 ≤ r`). -/
theorem coeff_mul_inv_one_add_X_pow_lt {r : ℕ} (hr : 1 ≤ r) (A : PowerSeries ℝ) {m : ℕ}
    (hm : m < 2 * r) :
    PowerSeries.coeff m (A * (1 + PowerSeries.X ^ r : PowerSeries ℝ)⁻¹) =
      PowerSeries.coeff m A - if r ≤ m then PowerSeries.coeff (m - r) A else 0 := by
  rw [mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i ((1 + PowerSeries.X ^ r : PowerSeries ℝ)⁻¹) * PowerSeries.coeff j A)]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      PowerSeries.coeff k ((1 + PowerSeries.X ^ r : PowerSeries ℝ)⁻¹) *
        PowerSeries.coeff (m - k) A =
        (if k = 0 then PowerSeries.coeff m A else 0) +
        (if k = r then -PowerSeries.coeff (m - r) A else 0) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_inv_one_add_X_pow hr k]
    by_cases hk0 : k = 0
    · subst hk0; simp [show (0 : ℕ) ≠ r by omega]
    · by_cases hkr : k = r
      · subst hkr; simp [hk0, Nat.div_self (by omega : 0 < k)]
      · have hndvd : ¬ r ∣ k := by
          rintro ⟨q, rfl⟩
          have hq0 : q ≠ 0 := fun h => hk0 (by simp [h])
          have hq1 : q ≠ 1 := fun h => hkr (by simp [h])
          have : 2 ≤ q := by omega
          nlinarith
        simp [hk0, hkr, hndvd]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (Nat.zero_lt_succ m))]
  by_cases hrm : r ≤ m
  · rw [if_pos (Finset.mem_range.mpr (by omega)), if_pos hrm]; ring
  · rw [if_neg (by rw [Finset.mem_range]; omega), if_neg hrm]; ring

/-- Exact norm and future-pairing formulas of Theorem 4.4 (Eq. (4.5), `eq:separator-norms`). -/
theorem canonicalSeparator_pairings (T : HGM.Triple) (hodd : Odd T.d) (hk1 : T.kappa1 = 3) :
    let v := canonicalSeparator T hodd
    let H := separatingSeries T
    T.orthogonalForm (v + T.system.X v) (v + T.system.X v) = 0 ∧
    (∀ k : ℕ, 2 ≤ k →
      T.orthogonalForm (v + (T.system.X ^ k) v) (v + (T.system.X ^ k) v) =
        2 * PowerSeries.coeff (k - 2) H) ∧
    (∀ k : ℕ, 1 ≤ k →
      T.orthogonalForm (v + (T.system.X ^ k) v) T.e =
        PowerSeries.coeff (k - 1)
          ((1 + PowerSeries.X) ^ 2 * H +
            PowerSeries.C (2 * canonicalLambda T) * (1 + PowerSeries.X) *
              (1 - PowerSeries.X : PowerSeries ℝ)⁻¹)) := by
  intro v H
  obtain ⟨hQev, hQeu, hQuu, hFv, hFKv⟩ := canonical_generating_series T hodd hk1
  let lam := canonicalLambda T
  let inv1 : PowerSeries ℝ := (1 + PowerSeries.X : PowerSeries ℝ)⁻¹
  let invSq : PowerSeries ℝ := (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹
  have hQvv_k : ∀ k : ℕ, T.orthogonalForm v ((T.system.X ^ k) v) =
      PowerSeries.coeff k (orbitSeries T (canonicalK T hodd v)) := fun k => by
    simp only [orbitSeries, PowerSeries.coeff_mk]
    change T.orthogonalForm (canonicalK T hodd T.e) ((T.system.X ^ k) v) = _
    rw [canonicalK_self_adjoint T hodd, canonicalK_comm_X_pow T hodd]
  have hQvv : T.orthogonalForm v v = -lam := by
    have h0 := hQvv_k 0
    rw [pow_zero, LinearEquiv.coe_one, id_eq, hFKv, map_sub,
      show PowerSeries.X ^ 2 * T.functionSeries * inv1 ^ 4 =
        PowerSeries.X * (PowerSeries.X * T.functionSeries * inv1 ^ 4) by ring,
      PowerSeries.coeff_zero_X_mul, zero_sub, PowerSeries.coeff_C_mul, coeff_inv_one_add_X 0,
      pow_zero, mul_one] at h0
    exact h0
  refine ⟨hQuu, ?_, ?_⟩
  · intro k hk2
    have hX_isom : T.orthogonalForm ((T.system.X ^ k) v) ((T.system.X ^ k) v) = T.orthogonalForm v v :=
      orthogonalForm_X_pow T k v v
    have hsym : T.orthogonalForm ((T.system.X ^ k) v) v = T.orthogonalForm v ((T.system.X ^ k) v) :=
      orthogonalForm_symm T hodd _ _
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hX_isom, hsym, hQvv, hQvv_k k, hFKv]
    rw [map_sub, show PowerSeries.X ^ 2 * T.functionSeries * inv1 ^ 4 =
        PowerSeries.X ^ 2 * (T.functionSeries * inv1 ^ 4) by ring,
      PowerSeries.coeff_X_pow_mul', if_pos hk2, PowerSeries.coeff_C_mul, coeff_inv_one_add_X k]
    simp only [H, separatingSeries, map_sub, PowerSeries.coeff_C_mul, coeff_inv_one_sub_X_sq (k - 2)]
    have hpar : Even (k - 2) ↔ Even k := by
      obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
      simp [Nat.even_add]
    by_cases hev : Even k
    · rw [if_pos (hpar.mpr hev), hev.neg_one_pow]; ring
    · have hodd_k : Odd k := Nat.not_even_iff_odd.mp hev
      rw [if_neg (fun h => hev (hpar.mp h)), hodd_k.neg_one_pow]; ring
  · intro k hk1_pos
    rw [map_add, LinearMap.add_apply, orthogonalForm_symm T hodd v T.e, hQev, zero_add,
      orthogonalForm_symm T hodd]
    have h1 : T.orthogonalForm T.e ((T.system.X ^ k) v) = PowerSeries.coeff k (orbitSeries T v) := by
      simp [orbitSeries]
    rw [h1, hFv]
    -- Show `X * W * inv1^2 = X * ((1+X)^2 * H + C(2λ)(1+X)(1-X)⁻¹)`!
    have hser_eq : PowerSeries.X * T.functionSeries * inv1 ^ 2 =
        PowerSeries.X * ((1 + PowerSeries.X) ^ 2 * H +
          PowerSeries.C (2 * lam) * (1 + PowerSeries.X) * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹) := by
      have h1inv : (1 + PowerSeries.X : PowerSeries ℝ) * inv1 = 1 :=
        PowerSeries.mul_inv_cancel _ (by simp)
      have hsub1 : (1 - PowerSeries.X : PowerSeries ℝ) * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ (by simp)
      have hsqinv : (1 + PowerSeries.X : PowerSeries ℝ) ^ 2 * invSq =
          (1 + PowerSeries.X) * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ := by
        have hunit : IsUnit (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) := by
          rw [PowerSeries.isUnit_iff_constantCoeff]; simp
        apply hunit.mul_left_cancel
        have hfac : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) = (1 + PowerSeries.X) * (1 - PowerSeries.X) := by ring
        calc (1 - PowerSeries.X ^ 2) * ((1 + PowerSeries.X) ^ 2 * invSq)
            = ((1 - PowerSeries.X ^ 2) * invSq) * (1 + PowerSeries.X) ^ 2 := by ring
          _ = (1 + PowerSeries.X) ^ 2 := by
              rw [PowerSeries.mul_inv_cancel _ (by simp), one_mul]
          _ = (1 + PowerSeries.X) ^ 2 * ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) := by rw [hsub1, mul_one]
          _ = (1 - PowerSeries.X ^ 2) * ((1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹) := by rw [hfac]; ring
      have hinv2 : (1 + PowerSeries.X) ^ 2 * (T.functionSeries * inv1 ^ 4) = T.functionSeries * inv1 ^ 2 := by
        have hsq : (1 + PowerSeries.X) ^ 2 * inv1 ^ 2 = 1 := by rw [← mul_pow, h1inv, one_pow]
        calc (1 + PowerSeries.X) ^ 2 * (T.functionSeries * inv1 ^ 4)
            = ((1 + PowerSeries.X) ^ 2 * inv1 ^ 2) * (T.functionSeries * inv1 ^ 2) := by ring
          _ = T.functionSeries * inv1 ^ 2 := by rw [hsq, one_mul]
      dsimp only [H, separatingSeries]
      rw [mul_sub, hinv2, mul_left_comm ((1 + PowerSeries.X) ^ 2) (PowerSeries.C (2 * lam)), hsqinv]
      ring
    rw [hser_eq, show k = (k - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
      show (k - 1) + 1 - 1 = k - 1 by omega]

/-- Helper: `(1 + X)^2 * H + C(2λ)(1+X)(1-X)⁻¹` has nonnegative `m`-th coefficient whenever
`0 ≤ coeff j H` for all `j ≤ m` and `0 ≤ λ`. -/
private theorem future_coeff_nonneg_of_H_nonneg (H : PowerSeries ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (m : ℕ) (hH : ∀ j ≤ m, 0 ≤ PowerSeries.coeff j H) :
    0 ≤ PowerSeries.coeff m ((1 + PowerSeries.X) ^ 2 * H +
      PowerSeries.C (2 * lam) * (1 + PowerSeries.X) * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹) := by
  rw [map_add]
  have h1 : 0 ≤ PowerSeries.coeff m ((1 + PowerSeries.X) ^ 2 * H) := by
    have hsq : (1 + PowerSeries.X : PowerSeries ℝ) ^ 2 = 1 + PowerSeries.C 2 * PowerSeries.X + PowerSeries.X ^ 2 := by
      rw [map_ofNat]; ring
    rw [hsq, add_mul, add_mul, one_mul, map_add, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul']
    have ha : 0 ≤ PowerSeries.coeff m H := hH m le_rfl
    have hb : 0 ≤ 2 * PowerSeries.coeff m (PowerSeries.X * H) := by
      cases m with
      | zero => simp
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul]
        exact mul_nonneg (by norm_num) (hH m (by omega))
    have hc : 0 ≤ if 2 ≤ m then PowerSeries.coeff (m - 2) H else 0 := by
      split_ifs with h2
      · exact hH (m - 2) (by omega)
      · exact le_rfl
    linarith
  have h2 : 0 ≤ PowerSeries.coeff m (PowerSeries.C (2 * lam) * (1 + PowerSeries.X) *
      (1 - PowerSeries.X : PowerSeries ℝ)⁻¹) := by
    rw [mul_assoc, PowerSeries.coeff_C_mul]
    apply mul_nonneg (by linarith)
    apply coeff_nonneg_mul
    · intro k; rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]; split_ifs <;> norm_num
    · intro k; rw [coeff_inv_one_sub_X]; norm_num
  linarith

/-- **Theorem 4.4(a) (`thm:separator`, infinite-order case `κ₁ = κ₂ = 3`)**:
- Exact equivalence between existence of a separating vector `v ∈ e^⊥ \ {0}` and
  `∀ m, 0 ≤ coeff m (separatingSeries T)`.
- Uniqueness of certifying vectors up to positive scalar (`canonicalSeparator_unique`).
- Projective free product `ℤ/2ℤ * ℤ` (combining with `thin_of_projective_free_product` gives
  Zariski density and thinness for integral triples with `n ≥ 5`). -/
theorem separating_series_criterion_infinite (T : HGM.Triple) (hLor : T.Lorentzian) (huc : T.UnitCircle)
    (hd3 : 3 ≤ T.d) (hk1 : T.kappa1 = 3) (hk2 : T.kappa2 = 3) :
    ((∃ v : T.ModelSpace, v ≠ 0 ∧ T.orthogonalForm v T.e = 0 ∧
        ∀ k : ℕ, 1 ≤ k → v + (T.system.X ^ k) v ∈ T.lightCone) ↔
      (∀ m : ℕ, 0 ≤ PowerSeries.coeff m (separatingSeries T))) ∧
    ((∀ m : ℕ, 0 ≤ PowerSeries.coeff m (separatingSeries T)) →
      IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
      Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
        ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
          Subgroup.zpowers (projectiveAction T.system.B)))) := by
  have hodd := hLor.2.1
  have hinf : ¬ IsOfFinOrder T.system.X := not_isOfFinOrder_X_of_two_le_kappa2 T hodd (by omega)
  obtain ⟨hQev, hQeu, _, _, _⟩ := canonical_generating_series T hodd hk1
  obtain ⟨hnorm1, hnorms, hfut⟩ := canonicalSeparator_pairings T hodd hk1
  have hv_ne : canonicalSeparator T hodd ≠ 0 := by
    intro h0
    have hu0 : canonicalNull T hodd = 0 := by simp [canonicalNull, h0]
    rw [hu0, map_zero] at hQeu; norm_num at hQeu
  have hlam : 0 ≤ canonicalLambda T := (canonicalLambda_pos T huc).le
  have hcanon : (∀ m : ℕ, 0 ≤ PowerSeries.coeff m (separatingSeries T)) →
      ∀ k : ℕ, 1 ≤ k → canonicalSeparator T hodd + (T.system.X ^ k) (canonicalSeparator T hodd) ∈ T.lightCone := by
    intro hH k hk1_pos
    refine ⟨?_, ?_⟩
    · by_cases hk1_eq : k = 1
      · subst hk1_eq; rw [pow_one, hnorm1]
      · rw [hnorms k (by omega)]; linarith [hH (k - 2)]
    · rw [hfut k hk1_pos]; exact future_coeff_nonneg_of_H_nonneg _ _ hlam (k - 1) fun j _ => hH j
  constructor
  · constructor
    · rintro ⟨z, hz0, hze, hzk⟩ m
      obtain ⟨c, hc_pos, rfl⟩ := canonicalSeparator_unique T hLor huc hk1 z hz0 hze (by simpa using hzk 1 le_rfl)
      have h2 := (hzk (m + 2) (by omega)).1
      rw [map_smul, ← smul_add, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        hnorms (m + 2) (by omega), show m + 2 - 2 = m by omega] at h2
      have hcsq : 0 < c * c := mul_pos hc_pos hc_pos
      nlinarith
    · intro hH
      exact ⟨canonicalSeparator T hodd, hv_ne, by rw [orthogonalForm_symm T hodd, hQev], hcanon hH⟩
  · intro hH
    exact hyperplane_pingpong_infinite T hLor huc hd3 hinf (canonicalSeparator T hodd) hv_ne
      (by rw [orthogonalForm_symm T hodd, hQev]) (hcanon hH)

/-- **Theorem 4.4(b) (`thm:separator`, finite-order case `κ₁ = 3, κ₂ = 1, orderOf X = M`)**:
- Exact equivalence between existence of a separating vector `v ∈ e^⊥ \ {0}` (for `1 ≤ k < M`)
  and `∀ m ≤ M - 3, 0 ≤ coeff m (separatingSeries T)`.
- Projective free product `ℤ/2ℤ * ℤ/Mℤ`! -/
theorem separating_series_criterion_finite (T : HGM.Triple) (hLor : T.Lorentzian) (huc : T.UnitCircle)
    (hd3 : 3 ≤ T.d) (hk1 : T.kappa1 = 3) (M : ℕ) (hM : 0 < M) (hord : orderOf T.system.X = M) :
    ((∃ v : T.ModelSpace, v ≠ 0 ∧ T.orthogonalForm v T.e = 0 ∧
        ∀ k : ℕ, 1 ≤ k → k < M → v + (T.system.X ^ k) v ∈ T.lightCone) ↔
      (∀ m : ℕ, m ≤ M - 3 → 0 ≤ PowerSeries.coeff m (separatingSeries T))) ∧
    ((∀ m : ℕ, m ≤ M - 3 → 0 ≤ PowerSeries.coeff m (separatingSeries T)) →
      IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
      Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod M))) ≃*
        ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
          Subgroup.zpowers (projectiveAction T.system.B)))) := by
  have hodd := hLor.2.1
  have hXM : T.system.X ^ M = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hM3 : 3 ≤ M := T.model_period_ge_three hd3 M hM (by
    ext w; rw [linearEquiv_toLinearMap_pow_apply, hXM]; rfl)
  obtain ⟨hQev, hQeu, _, _, _⟩ := canonical_generating_series T hodd hk1
  obtain ⟨hnorm1, hnorms, hfut⟩ := canonicalSeparator_pairings T hodd hk1
  have hv_ne : canonicalSeparator T hodd ≠ 0 := by
    intro h0
    have hu0 : canonicalNull T hodd = 0 := by simp [canonicalNull, h0]
    rw [hu0, map_zero] at hQeu; norm_num at hQeu
  have hlam : 0 ≤ canonicalLambda T := (canonicalLambda_pos T huc).le
  have hcanon : (∀ m : ℕ, m ≤ M - 3 → 0 ≤ PowerSeries.coeff m (separatingSeries T)) →
      ∀ k : ℕ, 1 ≤ k → k < M →
        canonicalSeparator T hodd + (T.system.X ^ k) (canonicalSeparator T hodd) ∈ T.lightCone := by
    intro hH k hk1_pos hkM
    refine ⟨?_, ?_⟩
    · by_cases hk1_eq : k = 1
      · subst hk1_eq; rw [pow_one, hnorm1]
      · rw [hnorms k (by omega)]; linarith [hH (k - 2) (by omega)]
    · by_cases hlast : k = M - 1
      · -- `G_{M-1} = Q(v + X^{M-1} v, e) = Q(X^{-1} v, e) = Q(v, X e) = Q(e, X v) = G_1 = 1 ≥ 0`!
        subst hlast
        have hXm1 : T.system.X ^ (M - 1) = T.system.X.symm := by
          apply mul_left_cancel (a := T.system.X)
          rw [← pow_succ', show M - 1 + 1 = M by omega, hXM]
          ext w; simp
        rw [map_add, LinearMap.add_apply, orthogonalForm_symm T hodd _ T.e, hQev, zero_add, hXm1]
        have h1 : T.orthogonalForm (T.system.X.symm (canonicalSeparator T hodd)) T.e =
            T.orthogonalForm (canonicalSeparator T hodd) (T.system.X T.e) := by
          have := T.orthogonalForm_X (T.system.X.symm (canonicalSeparator T hodd)) T.e
          simpa using this.symm
        have h2 : T.orthogonalForm (canonicalSeparator T hodd) (T.system.X T.e) =
            T.orthogonalForm T.e (T.system.X (canonicalSeparator T hodd)) := by
          change T.orthogonalForm (canonicalK T hodd T.e) (T.system.X T.e) = _
          rw [canonicalK_self_adjoint T hodd, canonicalK_comm_X T hodd]; rfl
        have h3 : T.orthogonalForm T.e (T.system.X (canonicalSeparator T hodd)) = 1 := by
          have hu : canonicalNull T hodd = canonicalSeparator T hodd + T.system.X (canonicalSeparator T hodd) := rfl
          rw [hu, map_add, hQev, zero_add] at hQeu
          exact hQeu
        rw [h1, h2, h3]; norm_num
      · rw [hfut k hk1_pos]
        exact future_coeff_nonneg_of_H_nonneg _ _ hlam (k - 1) fun j hj => hH j (by omega)
  constructor
  · constructor
    · rintro ⟨z, hz0, hze, hzk⟩ m hm
      obtain ⟨c, hc_pos, rfl⟩ := canonicalSeparator_unique T hLor huc hk1 z hz0 hze (by simpa using hzk 1 le_rfl (by omega))
      have h2 := (hzk (m + 2) (by omega) (by omega)).1
      rw [map_smul, ← smul_add, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        hnorms (m + 2) (by omega), show m + 2 - 2 = m by omega] at h2
      have hcsq : 0 < c * c := mul_pos hc_pos hc_pos
      nlinarith
    · intro hH
      exact ⟨canonicalSeparator T hodd, hv_ne, by rw [orthogonalForm_symm T hodd, hQev], hcanon hH⟩
  · intro hH
    exact hyperplane_pingpong_finite T hLor huc hd3 M hM hord (canonicalSeparator T hodd) hv_ne
      (by rw [orthogonalForm_symm T hodd, hQev]) (hcanon hH)

/-! ### 5. Algebraic separating-series & finite-order helpers -/

/-- Spectral duality preserves `UnitCircle`. -/
theorem dual_unitCircle (T : HGM.Triple) (ha : T.Admissible) (huc : T.UnitCircle) :
    (T.dual ha).UnitCircle := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : Polynomial.aeval (-z) T.q.poly = 0 := by
      have hcomp : (T.dual ha).p.poly = T.q.poly.comp (-X) := rfl
      rw [hcomp, Polynomial.aeval_comp, map_neg, Polynomial.aeval_X] at hz
      exact hz
    have hnorm := huc.2 (-z) h1
    simpa [norm_neg] using hnorm
  · have h1 : Polynomial.aeval (-z) T.p.poly = 0 := by
      have hcomp : (T.dual ha).q.poly = T.p.poly.comp (-X) := rfl
      rw [hcomp, Polynomial.aeval_comp, map_neg, Polynomial.aeval_X] at hz
      exact hz
    have hnorm := huc.1 (-z) h1
    simpa [norm_neg] using hnorm

/-- `T.delta = (1 - X)^κ₂ * T.q.poly.comp (-X)` for every triple. -/
theorem delta_eq_one_sub_X_pow_mul_q_comp_neg (T : HGM.Triple) :
    T.delta = (1 - X) ^ T.kappa2 * T.q.poly.comp (-X) := by
  change T.g.comp (-X) = _
  change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).comp (-X) = _
  rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.one_comp]
  congr 1; ring

/-- Master formula for `separatingSeries T` with `(1 - t^2)^{-1}` factored out:
if `D * T.p.poly(-X) = A * (1 - X)^{κ₂ - 1} * T.q.poly(-X)` with `D.coeff 0 = 1` (`κ₁ = 3, κ₂ ≥ 1`),
then `separatingSeries T = (1 - t^2)^{-1} * (A * D^{-1} - C (2 * canonicalLambda T))`. -/
theorem separatingSeries_eq_inv_one_sub_sq_mul (T : HGM.Triple) (hodd : Odd T.d) (hk1 : T.kappa1 = 3)
    (hk2 : 1 ≤ T.kappa2) (A D : ℝ[X]) (hD0 : D.coeff 0 = 1)
    (hpoly : D * T.p.poly.comp (-X) = A * ((1 - X) ^ (T.kappa2 - 1) * T.q.poly.comp (-X))) :
    separatingSeries T =
      (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ *
        ((A : PowerSeries ℝ) * (D : PowerSeries ℝ)⁻¹ - PowerSeries.C (2 * canonicalLambda T)) := by
  have h1inv : (1 + PowerSeries.X : PowerSeries ℝ) * (1 + PowerSeries.X : PowerSeries ℝ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hdel_unit : IsUnit (T.delta : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, T.delta_series_constantCoeff]; exact isUnit_one
  have h1unit : IsUnit (1 + PowerSeries.X : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  have hD_unit : IsUnit (D : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, hD0]; exact isUnit_one
  have hsq_unit : IsUnit (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  -- First show `T.functionSeries * (1 + t)^{-4} = (1 - t^2)^{-1} * A * D^{-1}`!
  have hdelW : (T.delta : PowerSeries ℝ) * T.functionSeries =
      (((1 + X) ^ 3 * T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
    rw [HGM.Triple.functionSeries, mul_left_comm,
      PowerSeries.mul_inv_cancel _ (by rw [T.delta_series_constantCoeff]; exact one_ne_zero), mul_one]
    have hnu : T.nu = -1 := hodd.neg_one_pow
    have hf : -(T.f.comp (-X)) = (1 + X) ^ 3 * T.p.poly.comp (-X) := by
      change -(((X - 1 : ℝ[X]) ^ T.kappa1 * T.p.poly).comp (-X)) = _
      rw [hk1, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.one_comp]
      ring
    congr 1; simp [hnu, hf]
  have h1del : ((1 + X) * T.delta : ℝ[X]) =
      (1 - X ^ 2) * ((1 - X) ^ (T.kappa2 - 1) * T.q.poly.comp (-X)) := by
    rw [delta_eq_one_sub_X_pow_mul_q_comp_neg]
    have hpow : (1 - X : ℝ[X]) ^ T.kappa2 = (1 - X) * (1 - X) ^ (T.kappa2 - 1) := by
      conv_lhs => rw [show T.kappa2 = (T.kappa2 - 1) + 1 by omega]
      rw [pow_succ']
    rw [hpow]; ring
  have hfirst : T.functionSeries * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 4 =
      (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ * ((A : PowerSeries ℝ) * (D : PowerSeries ℝ)⁻¹) := by
    apply (h1unit.mul hdel_unit).mul_left_cancel
    apply hD_unit.mul_left_cancel
    have hlhs : (D : PowerSeries ℝ) * (((1 + PowerSeries.X : PowerSeries ℝ) * (T.delta : PowerSeries ℝ)) *
        (T.functionSeries * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 4)) =
        ((D * T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
      have h4 : (1 + PowerSeries.X : PowerSeries ℝ) * (1 + PowerSeries.X : PowerSeries ℝ) ^ 3 *
          ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 4 = 1 := by
        rw [← pow_succ', ← mul_pow, h1inv, one_pow]
      calc (D : PowerSeries ℝ) * (((1 + PowerSeries.X) * (T.delta : PowerSeries ℝ)) *
            (T.functionSeries * ((1 + PowerSeries.X)⁻¹) ^ 4))
          = (D : PowerSeries ℝ) * ((1 + PowerSeries.X) * ((T.delta : PowerSeries ℝ) * T.functionSeries) *
              ((1 + PowerSeries.X)⁻¹) ^ 4) := by ring
        _ = (D : PowerSeries ℝ) * ((1 + PowerSeries.X) *
              ((1 + PowerSeries.X) ^ 3 * (T.p.poly.comp (-X) : PowerSeries ℝ)) *
              ((1 + PowerSeries.X)⁻¹) ^ 4) := by
            rw [hdelW, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add,
              Polynomial.coe_one, Polynomial.coe_X]
        _ = (D : PowerSeries ℝ) * (T.p.poly.comp (-X) : PowerSeries ℝ) *
              ((1 + PowerSeries.X) * (1 + PowerSeries.X) ^ 3 * ((1 + PowerSeries.X)⁻¹) ^ 4) := by ring
        _ = ((D * T.p.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
            rw [h4, mul_one, Polynomial.coe_mul]
    have hrhs : (D : PowerSeries ℝ) * (((1 + PowerSeries.X : PowerSeries ℝ) * (T.delta : PowerSeries ℝ)) *
        ((1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ * ((A : PowerSeries ℝ) * (D : PowerSeries ℝ)⁻¹))) =
        ((A * ((1 - X) ^ (T.kappa2 - 1) * T.q.poly.comp (-X)) : ℝ[X]) : PowerSeries ℝ) := by
      have hDinv : (D : PowerSeries ℝ) * (D : PowerSeries ℝ)⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ (by rw [Polynomial.constantCoeff_coe, hD0]; exact one_ne_zero)
      have hsqinv : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ (by simp)
      have h1del' : (1 + PowerSeries.X : PowerSeries ℝ) * (T.delta : PowerSeries ℝ) =
          (1 - PowerSeries.X ^ 2) * (((1 - X) ^ (T.kappa2 - 1) * T.q.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
        have := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) h1del
        simpa [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_pow,
          Polynomial.coe_one, Polynomial.coe_X] using this
      calc (D : PowerSeries ℝ) * (((1 + PowerSeries.X) * (T.delta : PowerSeries ℝ)) *
            ((1 - PowerSeries.X ^ 2)⁻¹ * ((A : PowerSeries ℝ) * (D : PowerSeries ℝ)⁻¹)))
          = ((D : PowerSeries ℝ) * (D : PowerSeries ℝ)⁻¹) *
              ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
              ((A : PowerSeries ℝ) * (((1 - X) ^ (T.kappa2 - 1) * T.q.poly.comp (-X) : ℝ[X]) : PowerSeries ℝ)) := by
            rw [h1del']; ring
        _ = ((A * ((1 - X) ^ (T.kappa2 - 1) * T.q.poly.comp (-X)) : ℝ[X]) : PowerSeries ℝ) := by
            rw [hDinv, hsqinv, one_mul, one_mul, ← Polynomial.coe_mul]
    rw [hlhs, hrhs, hpoly]
  unfold separatingSeries
  rw [hfirst, mul_sub, mul_comm (PowerSeries.C (2 * canonicalLambda T))]

/-- Helper: if `S` has constant term `1` and all coefficients `≥ 0`, and `c ≤ 1`, then
`(1 - X^2)⁻¹ * (S - C c)` has all coefficients `≥ 0`. -/
theorem coeff_nonneg_inv_one_sub_sq_mul_sub_const {S : PowerSeries ℝ} {c : ℝ}
    (hS0 : PowerSeries.coeff 0 S = 1) (hS : ∀ m, 0 ≤ PowerSeries.coeff m S) (hc : c ≤ 1) :
    ∀ m : ℕ, 0 ≤ PowerSeries.coeff m ((1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ * (S - PowerSeries.C c)) := by
  intro m
  apply coeff_nonneg_mul (coeff_nonneg_inv_one_sub_X_pow (r := 2) (by norm_num))
  intro k
  rw [map_sub, PowerSeries.coeff_C]
  split_ifs with h0
  · subst h0; linarith [hS0]
  · linarith [hS k]

/-- Helper: `(A * D⁻¹)` has nonnegative coefficients when `A` is a nonnegative polynomial and `D` is a
product of `(1 - X^r)` factors (`r ≥ 1`). -/
theorem coeff_nonneg_one_add_X_pow (r : ℕ) (m : ℕ) :
    0 ≤ PowerSeries.coeff m (1 + PowerSeries.X ^ r : PowerSeries ℝ) := by
  rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]; split_ifs <;> norm_num

theorem coeff_nonneg_evenGeomSum (s : ℕ) (m : ℕ) :
    0 ≤ PowerSeries.coeff m ((((evenGeomSum s).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ)) := by
  rw [Polynomial.coeff_coe, Polynomial.coeff_map, evenGeomSum_eq_blockGeomSum,
    coeff_blockGeomSum 2 s (by decide)]
  split_ifs <;> norm_num

/-- Helper: `coeff 0` of a product `A * B`. -/
theorem coeff_zero_inv_one_sub_X_pow {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.coeff 0 ((1 - PowerSeries.X ^ r : PowerSeries ℝ)⁻¹) = 1 := by
  rw [coeff_inv_one_sub_X_pow hr 0]; simp

/-- Helper: `(P.map (Int.castRingHom ℝ)).comp (-X) = (P.comp (-X)).map (Int.castRingHom ℝ)`. -/
theorem map_int_comp_neg_X (P : ℤ[X]) :
    (P.map (Int.castRingHom ℝ)).comp (-X) = (P.comp (-X)).map (Int.castRingHom ℝ) := by
  rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]

/-- Helper: `((1 - X^a) * (1 - X^b))⁻¹ = (1 - X^a)⁻¹ * (1 - X^b)⁻¹` in `PowerSeries ℝ`. -/
theorem inv_mul_powerSeries {f g : PowerSeries ℝ}
    (hf : PowerSeries.constantCoeff f ≠ 0) (hg : PowerSeries.constantCoeff g ≠ 0) :
    (f * g)⁻¹ = f⁻¹ * g⁻¹ := by
  have huf : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hf)
  have hug : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hg)
  apply (huf.mul hug).mul_left_cancel
  rw [PowerSeries.mul_inv_cancel _ (by rw [map_mul]; exact mul_ne_zero hf hg)]
  symm
  calc f * g * (f⁻¹ * g⁻¹) = (f * f⁻¹) * (g * g⁻¹) := by ring
    _ = 1 := by rw [PowerSeries.mul_inv_cancel _ hf, PowerSeries.mul_inv_cancel _ hg, mul_one]

/-- Helper: `exp(2πi / M) ≠ -1` whenever `3 ≤ M`. -/
theorem exp_two_pi_I_div_ne_neg_one {M : ℕ} (hM : 3 ≤ M) :
    Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ≠ -1 := by
  intro h
  have h1 : Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) - Real.pi * Complex.I) = 1 := by
    rw [Complex.exp_sub, h, Complex.exp_pi_mul_I]; norm_num
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrat : ((2 / (M : ℝ) - 1 : ℝ) : ℂ) = (2 * (k : ℝ) : ℂ) := by
    apply mul_right_cancel₀ (mul_ne_zero hpi hI)
    push_cast at hk ⊢; linear_combination hk
  have hratR : 2 / (M : ℝ) - 1 = 2 * (k : ℝ) := Complex.ofReal_injective (by simpa using hrat)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlt1 : 2 / (M : ℝ) < 1 := (div_lt_one hMpos).mpr (by exact_mod_cast (by omega : 2 < M))
  have hpos : (0 : ℝ) < 2 / (M : ℝ) := div_pos (by norm_num) hMpos
  have hk_neg : (2 * (k : ℝ)) < 0 := by linarith
  have hk_gt : -1 < 2 * (k : ℝ) := by linarith
  have hk1 : k < 0 := by
    have : (k : ℝ) < 0 := by linarith
    exact_mod_cast this
  have hk2 : -1 < k := by
    have : (-1 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this
  omega

/-- Helper: `(exp(2πi / (2 * r))) ^ r = -1` for `1 ≤ r`. -/
theorem exp_two_pi_I_div_two_mul_pow {r : ℕ} (hr : 1 ≤ r) :
    Complex.exp (2 * Real.pi * Complex.I / ((2 * r : ℕ) : ℂ)) ^ r = -1 := by
  rw [← Complex.exp_nat_mul]
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (r : ℂ) * (2 * Real.pi * Complex.I / ((2 * r : ℕ) : ℂ)) = Real.pi * Complex.I := by
    push_cast; field_simp [hrC]
  rw [heq, Complex.exp_pi_mul_I]

/-- Helper: `(exp(2πi / M)) ^ M = 1` for `1 ≤ M`. -/
theorem exp_two_pi_I_div_pow_self {M : ℕ} (hM : 1 ≤ M) :
    Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^ M = 1 := by
  rw [← Complex.exp_nat_mul]
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (M : ℂ) * (2 * Real.pi * Complex.I / (M : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hMC]
  rw [heq, Complex.exp_two_pi_mul_I]

/-! ### 6. Illustrative rank-3 and rank-5 separator examples -/

private theorem smul_eq_C_mul_ps (c : ℝ) (f : PowerSeries ℝ) :
    c • f = PowerSeries.C c * f := by
  ext n; simp [PowerSeries.coeff_C_mul]

private theorem eval_map_int_one (P : ℤ[X]) :
    (P.map (Int.castRingHom ℝ)).eval 1 = ((P.eval 1 : ℤ) : ℝ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private theorem eval_map_int_neg_one (P : ℤ[X]) :
    (P.map (Int.castRingHom ℝ)).eval (-1) = ((P.eval (-1) : ℤ) : ℝ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private theorem constantCoeff_inv_one_sub_X :
    PowerSeries.constantCoeff ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_inv_one_sub_X]

private theorem constantCoeff_inv_one_sub_X_pow {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.constantCoeff ((1 - PowerSeries.X ^ r : PowerSeries ℝ)⁻¹) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_inv_one_sub_X_pow hr]

/-- The rank-3 triple `f = (x - 1)^3`, `g = (x + 1)^3` (`p = 1`, `q = 1`, `d = 3`). -/
def triple_ex_4_5_rank3 : HGM.Triple where
  p := defectOfInt 1 Polynomial.monic_one (by simp [Polynomial.reverse]) (by simp) (by simp) (by simp)
  q := defectOfInt 1 Polynomial.monic_one (by simp [Polynomial.reverse]) (by simp) (by simp) (by simp)
  d := 3
  coprime := by simp [defectOfInt, isCoprime_one_left]
  p_degree_lt := by simp [defectOfInt]
  q_degree_le := by simp [defectOfInt]

/-- **Illustrative rank-3 separator example**:
For `f = (x - 1)^3`, `g = (x + 1)^3`, the triple is Lorentzian,
`H(t) = (3 - t) / (4 (1 - t)^3)` has nonnegative Taylor coefficients `(m + 1)(m + 3) / 4`,
and the projective monodromy group is the free product `ℤ/2ℤ * ℤ`. -/
theorem example_4_5_rank3 :
    let T := triple_ex_4_5_rank3
    T.Lorentzian ∧
    ((4 : ℝ) • ((1 - PowerSeries.X : PowerSeries ℝ) ^ 3 * separatingSeries T) =
      (3 - PowerSeries.X : PowerSeries ℝ)) ∧
    (∀ m : ℕ, PowerSeries.coeff m (separatingSeries T) = ((m : ℝ) + 1) * ((m : ℝ) + 3) / 4) ∧
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
    Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B))) := by
  intro T
  have hodd : Odd T.d := ⟨1, rfl⟩
  have hp_one : T.p.poly = 1 := by simp [T, triple_ex_4_5_rank3, defectOfInt]
  have hq_one : T.q.poly = 1 := by simp [T, triple_ex_4_5_rank3, defectOfInt]
  have hk1 : T.kappa1 = 3 := by change T.d - T.p.poly.natDegree = 3; rw [hp_one]; simp [T, triple_ex_4_5_rank3]
  have hk2 : T.kappa2 = 3 := by change T.d - T.q.poly.natDegree = 3; rw [hq_one]; simp [T, triple_ex_4_5_rank3]
  have hadm : T.Admissible := by show 0 < T.kappa2; omega
  have huc : T.UnitCircle := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [hp_one] at hz; simp at hz
    · rw [hq_one] at hz; simp at hz
  -- Realize `T` in `HatR 1` with `R = 1`, `β = (2 √2) • e_0`, `V = ⊤` to get `T.Lorentzian`!
  have hLor : T.Lorentzian := by
    let R : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := LinearEquiv.refl ℝ _
    have hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v := fun _ _ => rfl
    let β : EuclideanSpace ℝ (Fin 1) := (2 * Real.sqrt 2) • eucBasis (0 : Fin 1)
    have hβ_ne : β ≠ 0 := by
      intro h0
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => inner ℝ (eucBasis (0 : Fin 1)) v) h0
      dsimp only at hc
      rw [inner_zero_right, real_inner_smul_right, inner_eucBasis_eucBasis, if_pos rfl, mul_one] at hc
      have : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
      linarith
    have hβ_sq : inner ℝ β β = 8 := by
      dsimp only [β]
      rw [real_inner_smul_left, real_inner_smul_right, inner_eucBasis_eucBasis, if_pos rfl, mul_one]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc 2 * Real.sqrt 2 * (2 * Real.sqrt 2) = 4 * (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = 8 := by rw [hsq]; norm_num
    have hbp : ∀ k : ℕ, betaPowR R β k = (k : ℝ) • β := by
      intro k; unfold betaPowR
      have : ∀ j ∈ Finset.range k, (R ^ j) β = β := fun j _ => by
        have : R ^ j = 1 := one_pow j; rw [this]; rfl
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul ℝ]
    have hq : ∀ k : ℕ, Q2R 1 (eHatR 1) (((XHatR R hR β) ^ k) (eHatR 1)) = 2 + 4 * (k : ℝ) ^ 2 := by
      intro k
      rw [Q2R_eHatR_XHatR_pow, hbp k, real_inner_smul_left, real_inner_smul_right, hβ_sq]
      ring
    have hdel_eq : T.delta = (1 - X) ^ 3 := by
      rw [delta_eq_one_sub_X_pow_mul_q_comp_neg, hk2, hq_one]; simp
    have hW : PowerSeries.mk (fun k => Q2R 1 (eHatR 1) (((XHatR R hR β) ^ k) (eHatR 1))) - 1 =
        T.functionSeries := by
      apply functionSeries_eq_of_poly_mul T hodd _ ((1 - X) ^ 3) ((1 + X) ^ 3)
      · rw [show ((1 - X : ℝ[X]) ^ 3) = 1 - C 3 * X + C 3 * X ^ 2 - X ^ 3 by rw [map_ofNat]; ring]
        simp
      · have hcube : ((1 - X : ℝ[X]) ^ 3) = 1 - C 3 * X + C 3 * X ^ 2 - X ^ 3 := by
          rw [map_ofNat]; ring
        have hcubeP : ((1 + X : ℝ[X]) ^ 3) = 1 + C 3 * X + C 3 * X ^ 2 + X ^ 3 := by
          rw [map_ofNat]; ring
        let W : PowerSeries ℝ :=
          PowerSeries.mk (fun j => Q2R 1 (eHatR 1) (((XHatR R hR β) ^ j) (eHatR 1))) - 1
        have hw : ∀ k, PowerSeries.coeff k W =
            if k = 0 then 1 else 2 + 4 * (k : ℝ) ^ 2 := fun k => by
          dsimp only [W]
          rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one, hq k]
          split_ifs with h0
          · subst h0; norm_num
          · ring
        change (((1 - X : ℝ[X]) ^ 3 : ℝ[X]) : PowerSeries ℝ) * W =
          (((1 + X : ℝ[X]) ^ 3 : ℝ[X]) : PowerSeries ℝ)
        ext m
        rw [hcube, hcubeP]
        simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
          Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, sub_mul, add_mul, one_mul,
          mul_assoc, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
          PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
        match m with
        | 0 => simp [hw]
        | 1 => simp [hw, PowerSeries.coeff_succ_X_mul]; norm_num
        | 2 => simp [hw, PowerSeries.coeff_succ_X_mul]; norm_num
        | 3 => simp [hw, PowerSeries.coeff_succ_X_mul]; norm_num
        | k + 4 =>
          simp only [PowerSeries.coeff_succ_X_mul, show 2 ≤ k + 4 by omega, show 3 ≤ k + 4 by omega,
            show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega,
            show k + 4 ≠ 0 by omega, show k + 4 ≠ 1 by omega, show k + 4 ≠ 2 by omega,
            show k + 4 ≠ 3 by omega, ↓reduceIte, hw, show k + 3 ≠ 0 by omega,
            show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega]
          push_cast; ring
      · have hf : -(T.f.comp (-X)) = (1 + X) ^ 3 := by
          change -(((X - 1 : ℝ[X]) ^ T.kappa1 * T.p.poly).comp (-X)) = _
          rw [hk1, hp_one, mul_one, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
            Polynomial.one_comp]
          ring
        rw [hf, hdel_eq]; ring
    have hann : ∀ v ∈ (⊤ : Submodule ℝ (HatR 1)),
        Polynomial.aeval (XHatR R hR β).toLinearMap T.delta v = 0 := by
      intro v _
      rw [hdel_eq, map_pow, map_sub, map_one, Polynomial.aeval_X]
      let D : HatR 1 →ₗ[ℝ] HatR 1 := 1 - (XHatR R hR β).toLinearMap
      have hD : ∀ (a : ℝ) (u : EuclideanSpace ℝ (Fin 1)) (b : ℝ),
          D (a, u, b) = (-(2 * inner ℝ u β + ‖β‖ ^ 2 * b), -(b • β), 0) := fun a u b => by
        change (a, u, b) - XHatR R hR β (a, u, b) = _
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [XHatR, R, real_inner_comm]; ring
        · ext i; simp [XHatR, R]
        · simp [XHatR, R]
      rcases v with ⟨a, u, b⟩
      change D (D (D (a, u, b))) = 0
      rw [hD, hD, hD]
      ext <;> simp
    have hmom : ∀ k : ℕ, Q2R 1 (eHatR 1) (((XHatR R hR β) ^ k) (eHatR 1)) =
        PowerSeries.coeff k (1 + T.functionSeries) := fun k => by
      have h1 := congrArg (PowerSeries.coeff k) (show (1 : PowerSeries ℝ) +
        (PowerSeries.mk (fun j => Q2R 1 (eHatR 1) (((XHatR R hR β) ^ j) (eHatR 1))) - 1) =
        1 + T.functionSeries by rw [hW])
      simpa only [add_sub_cancel, PowerSeries.coeff_mk] using h1
    have hfinV : Module.finrank ℝ (⊤ : Submodule ℝ (HatR 1)) ≤ T.d := by
      rw [finrank_top, show T.d = 3 by rfl]
      change Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) ≤ 3
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    exact (realization_lorentzian_zariski_dense T hadm hodd R hR β hβ_ne ⊤ trivial
      (fun _ _ => trivial) (fun _ _ => trivial) hann hmom hfinV).1
  have h2lam : 2 * canonicalLambda T = 1 / 4 := by
    unfold canonicalLambda
    have hp1 : T.p.poly.eval 1 = 1 := by rw [hp_one]; simp
    have hg1 : T.g.eval 1 = 8 := by
      change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 = 8
      rw [hk2, hq_one]; norm_num
    rw [hp1, hg1]; norm_num
  have hH_eq : separatingSeries T =
      (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ *
        (((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 2 - PowerSeries.C (1 / 4 : ℝ)) := by
    have h := separatingSeries_eq_inv_one_sub_sq_mul T hodd hk1 (by omega) 1 ((1 - X) ^ 2)
      (by rw [show (1 - X : ℝ[X]) ^ 2 = 1 - C 2 * X + X ^ 2 by rw [map_ofNat]; ring]; simp)
      (by rw [hp_one, hq_one, hk2]; simp)
    have hsq : ((1 - PowerSeries.X : PowerSeries ℝ) ^ 2)⁻¹ =
        ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 2 := by
      rw [pow_two, pow_two, inv_mul_powerSeries (by simp) (by simp)]
    rw [h, h2lam, Polynomial.coe_one, one_mul, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X, hsq]
  have h4H : (4 : ℝ) • ((1 - PowerSeries.X : PowerSeries ℝ) ^ 3 * separatingSeries T) =
      (3 - PowerSeries.X : PowerSeries ℝ) := by
    have hunit1 : IsUnit (1 + PowerSeries.X : PowerSeries ℝ) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp
    have hsub1 : (1 - PowerSeries.X : PowerSeries ℝ) * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hsq1 : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    apply hunit1.mul_left_cancel
    rw [hH_eq]
    have h1 : (1 + PowerSeries.X : PowerSeries ℝ) *
        ((4 : ℝ) • ((1 - PowerSeries.X) ^ 3 * ((1 - PowerSeries.X ^ 2)⁻¹ *
          (((1 - PowerSeries.X)⁻¹) ^ 2 - PowerSeries.C (1 / 4 : ℝ))))) =
        (4 : ℝ) • (((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
          (((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) ^ 2 -
            PowerSeries.C (1 / 4 : ℝ) * (1 - PowerSeries.X) ^ 2)) := by
      rw [mul_smul_comm]; congr 1
      rw [mul_pow]; ring
    rw [h1, hsq1, hsub1, one_pow, one_mul, smul_eq_C_mul_ps, mul_sub, ← mul_assoc, ← map_mul]
    norm_num; simp only [map_ofNat]; ring
  have hcoeff : ∀ m : ℕ, PowerSeries.coeff m (separatingSeries T) = ((m : ℝ) + 1) * ((m : ℝ) + 3) / 4 := by
    have hH2 : separatingSeries T =
        PowerSeries.C (1 / 4 : ℝ) * (3 - PowerSeries.X) * ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 3 := by
      have hunit : IsUnit ((1 - PowerSeries.X : PowerSeries ℝ) ^ 3) := by
        rw [PowerSeries.isUnit_iff_constantCoeff]; simp
      apply hunit.mul_left_cancel
      have h3inv : (1 - PowerSeries.X : PowerSeries ℝ) ^ 3 * ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 3 = 1 := by
        rw [← mul_pow, PowerSeries.mul_inv_cancel _ (by simp), one_pow]
      have h4' : (1 - PowerSeries.X : PowerSeries ℝ) ^ 3 * separatingSeries T =
          PowerSeries.C (1 / 4 : ℝ) * (3 - PowerSeries.X) := by
        have := congrArg (fun f => PowerSeries.C (1 / 4 : ℝ) * f) h4H
        dsimp only at this
        rw [smul_eq_C_mul_ps, ← mul_assoc, ← map_mul] at this
        norm_num at this; exact this
      rw [h4']
      calc PowerSeries.C (1 / 4 : ℝ) * (3 - PowerSeries.X)
          = PowerSeries.C (1 / 4 : ℝ) * (3 - PowerSeries.X) * 1 := (mul_one _).symm
        _ = PowerSeries.C (1 / 4 : ℝ) * (3 - PowerSeries.X) *
              ((1 - PowerSeries.X) ^ 3 * ((1 - PowerSeries.X)⁻¹) ^ 3) := by rw [h3inv]
        _ = (1 - PowerSeries.X) ^ 3 *
              (PowerSeries.C (1 / 4 : ℝ) * (3 - PowerSeries.X) * ((1 - PowerSeries.X)⁻¹) ^ 3) := by ring
    have hcube_coeff : ∀ k : ℕ,
        PowerSeries.coeff k (((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 3) =
          ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 := by
      intro k
      rw [pow_succ, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i (((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 2) *
            PowerSeries.coeff j ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹))]
      simp only [coeff_inv_one_sub_X_sq_mul, coeff_inv_one_sub_X, mul_one]
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]; push_cast; ring
    intro m
    rw [hH2, mul_assoc, PowerSeries.coeff_C_mul, sub_mul, map_sub,
      show (3 : PowerSeries ℝ) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul, hcube_coeff m]
    cases m with
    | zero => simp [PowerSeries.coeff_zero_X_mul]; norm_num
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, hcube_coeff m]
      push_cast; ring
  have hnonneg : ∀ m : ℕ, 0 ≤ PowerSeries.coeff m (separatingSeries T) := fun m => by
    rw [hcoeff m]; positivity
  obtain ⟨hfree, hcop⟩ := (separating_series_criterion_infinite T hLor huc (show 3 ≤ T.d by change 3 ≤ 3; decide) hk1 hk2).2 hnonneg
  exact ⟨hLor, h4H, hcoeff, hfree, hcop⟩

/-- **Illustrative rank-5 separator example**:
For `f = (x - 1)^3 Φ_3`, `g = (x + 1)^3 Φ_6` (which is `M3(3, 5)`),
`H(t) = 1/(4(1-t^3)) + t^2/(2(1-t)^2(1-t^3)) + 3t^2/(4(1-t)(1-t^3))` has nonnegative coefficients,
and the monodromy group is projectively `ℤ/2ℤ * ℤ`, Zariski dense in `O(Q)`, and **thin**. -/
theorem example_4_5_rank5 :
    let h := (by refine ⟨⟨2, rfl⟩, by decide, by decide, by decide, ⟨1, rfl⟩⟩ : (FMSParam.M3 3 5).Admissible)
    let T := FMSParam.toTriple h
    (separatingSeries T =
      PowerSeries.C (1 / 4 : ℝ) * (1 - PowerSeries.X ^ 3 : PowerSeries ℝ)⁻¹ +
      PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X ^ 2 * ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 2 *
        (1 - PowerSeries.X ^ 3 : PowerSeries ℝ)⁻¹ +
      PowerSeries.C (3 / 4 : ℝ) * PowerSeries.X ^ 2 * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ *
        (1 - PowerSeries.X ^ 3 : PowerSeries ℝ)⁻¹) ∧
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
    Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B))) ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (FMSParam.M3 3 5).pInt (FMSParam.M3 3 5).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  intro h T
  obtain ⟨hLor, hδ, hdense⟩ := FMSParam.lorentzian_and_zariski_dense h
  have hodd : Odd T.d := hLor.2.1
  have huc : T.UnitCircle := FMSParam.toTriple_unitCircle h
  have hk1 : T.kappa1 = 3 := FMSParam.toTriple_kappa1 h
  have hk2 : T.kappa2 = 3 := FMSParam.toTriple_kappa2 h
  have hp_eq : T.p.poly = 1 + X + X ^ 2 := by
    rw [← FMSParam.toTriple_p_map h]
    change (geomSum 3).map (Int.castRingHom ℝ) = _
    simp [geomSum, Finset.sum_range_succ]
  have hq_eq : T.q.poly = 1 - X + X ^ 2 := by
    rw [← FMSParam.toTriple_q_map h]
    change (altSum 3).map (Int.castRingHom ℝ) = _
    simp [altSum, Finset.sum_range_succ]; ring
  have hp_neg : T.p.poly.comp (-X) = 1 - X + X ^ 2 := by
    rw [hp_eq, Polynomial.add_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
      Polynomial.pow_comp, Polynomial.X_comp]; ring
  have hq_neg : T.q.poly.comp (-X) = 1 + X + X ^ 2 := by
    rw [hq_eq, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp,
      Polynomial.pow_comp, Polynomial.X_comp]; ring
  have h2lam : 2 * canonicalLambda T = 3 / 4 := by
    unfold canonicalLambda
    have hp1 : T.p.poly.eval 1 = 3 := by rw [hp_eq]; norm_num
    have hg1 : T.g.eval 1 = 8 := by
      change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 = 8
      rw [hk2, hq_eq]; simp; norm_num
    rw [hp1, hg1]; norm_num
  have hH_base : separatingSeries T =
      (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ *
        (((1 + PowerSeries.X ^ 3 : PowerSeries ℝ)) *
          (((1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 3 : PowerSeries ℝ))⁻¹) -
          PowerSeries.C (3 / 4 : ℝ)) := by
    have h0 := separatingSeries_eq_inv_one_sub_sq_mul T hodd hk1 (by omega)
      (1 + X ^ 3) ((1 - X ^ 2) * (1 - X ^ 3))
      (by
        rw [show ((1 - X ^ 2) * (1 - X ^ 3) : ℝ[X]) = 1 - X ^ 2 - X ^ 3 + X ^ 5 by ring]
        simp)
      (by rw [hk2, hp_neg, hq_neg]; ring)
    rw [h0, h2lam]
    simp [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_pow,
      Polynomial.coe_one, Polynomial.coe_X]
  -- Algebraic identity for the rank-5 separator example's explicit decomposition:
  have hH_decomp : separatingSeries T =
      PowerSeries.C (1 / 4 : ℝ) * (1 - PowerSeries.X ^ 3 : PowerSeries ℝ)⁻¹ +
      PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X ^ 2 * ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 2 *
        (1 - PowerSeries.X ^ 3 : PowerSeries ℝ)⁻¹ +
      PowerSeries.C (3 / 4 : ℝ) * PowerSeries.X ^ 2 * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ *
        (1 - PowerSeries.X ^ 3 : PowerSeries ℝ)⁻¹ := by
    have hU : IsUnit ((1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X : PowerSeries ℝ) ^ 2 *
        (1 - PowerSeries.X ^ 3 : PowerSeries ℝ)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp
    apply hU.mul_left_cancel
    have hinv1 : (1 - PowerSeries.X : PowerSeries ℝ) * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hinv2 : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hinv3 : (1 - PowerSeries.X ^ 3 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 3 : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hinv23 : ((1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 3 : PowerSeries ℝ))⁻¹ =
        (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ * (1 - PowerSeries.X ^ 3 : PowerSeries ℝ)⁻¹ :=
      inv_mul_powerSeries (by simp) (by simp)
    have hsq_fac : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) = (1 + PowerSeries.X) * (1 - PowerSeries.X) := by ring
    have h1_sq : (1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, hinv1, one_pow]
    have h2_sq : (1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ =
        (1 - PowerSeries.X) := by
      rw [pow_two, mul_assoc, hinv1, mul_one]
    have hcancel_lhs : (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3) *
        separatingSeries T =
        (1 - PowerSeries.X) * (1 - PowerSeries.X + PowerSeries.X ^ 2) -
          PowerSeries.C (3 / 4 : ℝ) * (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3) := by
      rw [hH_base, hinv23]
      have h1_p : (1 + PowerSeries.X ^ 3 : PowerSeries ℝ) =
          (1 + PowerSeries.X) * (1 - PowerSeries.X + PowerSeries.X ^ 2) := by ring
      have hsub : (1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * (1 + PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 2)⁻¹ =
          (1 - PowerSeries.X) * (1 - PowerSeries.X + PowerSeries.X ^ 2) := by
        calc (1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * (1 + PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 2)⁻¹
            = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
                ((1 - PowerSeries.X) * (1 - PowerSeries.X + PowerSeries.X ^ 2)) := by
              rw [h1_p, hsq_fac]; ring
          _ = (1 - PowerSeries.X) * (1 - PowerSeries.X + PowerSeries.X ^ 2) := by rw [hinv2, one_mul]
      calc (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3) *
            ((1 - PowerSeries.X ^ 2)⁻¹ *
              ((1 + PowerSeries.X ^ 3) * ((1 - PowerSeries.X ^ 2)⁻¹ * (1 - PowerSeries.X ^ 3)⁻¹) -
                PowerSeries.C (3 / 4 : ℝ)))
          = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
              ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 3)⁻¹) *
              ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 2)⁻¹) -
            ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
              (PowerSeries.C (3 / 4 : ℝ) * (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3)) := by ring
        _ = (1 - PowerSeries.X) * (1 - PowerSeries.X + PowerSeries.X ^ 2) -
              PowerSeries.C (3 / 4 : ℝ) * (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3) := by
            rw [hinv2, hinv3, one_mul, one_mul, one_mul, hsub]
    rw [hcancel_lhs]
    have hcancel_rhs : (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3) *
        (PowerSeries.C (1 / 4 : ℝ) * (1 - PowerSeries.X ^ 3)⁻¹ +
          PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X ^ 2 * ((1 - PowerSeries.X)⁻¹) ^ 2 *
            (1 - PowerSeries.X ^ 3)⁻¹ +
          PowerSeries.C (3 / 4 : ℝ) * PowerSeries.X ^ 2 * (1 - PowerSeries.X)⁻¹ *
            (1 - PowerSeries.X ^ 3)⁻¹) =
        PowerSeries.C (1 / 4 : ℝ) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) ^ 2 +
          PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2) +
          PowerSeries.C (3 / 4 : ℝ) * PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) := by
      have hterm1 : (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3) *
          (PowerSeries.C (1 / 4 : ℝ) * (1 - PowerSeries.X ^ 3)⁻¹) =
          PowerSeries.C (1 / 4 : ℝ) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) ^ 2 := by
        calc _ = ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 3)⁻¹) *
              (PowerSeries.C (1 / 4 : ℝ) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) ^ 2) := by ring
          _ = _ := by rw [hinv3, one_mul]
      have hterm2 : (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3) *
          (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X ^ 2 * ((1 - PowerSeries.X)⁻¹) ^ 2 *
            (1 - PowerSeries.X ^ 3)⁻¹) =
          PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2) := by
        calc _ = ((1 - PowerSeries.X) ^ 2 * ((1 - PowerSeries.X)⁻¹) ^ 2) *
              ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 3)⁻¹) *
              (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2)) := by ring
          _ = _ := by rw [h1_sq, hinv3, one_mul, one_mul]
      have hterm3 : (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3) *
          (PowerSeries.C (3 / 4 : ℝ) * PowerSeries.X ^ 2 * (1 - PowerSeries.X)⁻¹ *
            (1 - PowerSeries.X ^ 3)⁻¹) =
          PowerSeries.C (3 / 4 : ℝ) * PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) := by
        calc _ = ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X)⁻¹) *
              ((1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 3)⁻¹) *
              (PowerSeries.C (3 / 4 : ℝ) * PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2)) := by ring
          _ = _ := by rw [h2_sq, hinv3, mul_one]; ring
      rw [mul_add, mul_add, hterm1, hterm2, hterm3]
    rw [hcancel_rhs]
    have hC14 : PowerSeries.C (1 / 4 : ℝ) * PowerSeries.C (4 : ℝ) = 1 := by rw [← map_mul]; norm_num
    have hC12 : PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C (4 : ℝ) = PowerSeries.C 2 := by rw [← map_mul]; norm_num
    have hC34 : PowerSeries.C (3 / 4 : ℝ) * PowerSeries.C (4 : ℝ) = PowerSeries.C 3 := by rw [← map_mul]; norm_num
    have h4u : IsUnit (PowerSeries.C (4 : ℝ)) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    apply h4u.mul_right_cancel
    rw [sub_mul, add_mul, add_mul]
    calc (1 - PowerSeries.X) * (1 - PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.C (4 : ℝ) -
          PowerSeries.C (3 / 4 : ℝ) * (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3) *
            PowerSeries.C (4 : ℝ)
        = (1 - PowerSeries.X) * (1 - PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.C 4 -
            (PowerSeries.C (3 / 4 : ℝ) * PowerSeries.C 4) *
              ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3)) := by ring
      _ = (1 - PowerSeries.X) * (1 - PowerSeries.X + PowerSeries.X ^ 2) * PowerSeries.C 4 -
            PowerSeries.C 3 * ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3)) := by rw [hC34]
      _ = 1 * ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) ^ 2) +
            PowerSeries.C 2 * (PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2)) +
            PowerSeries.C 3 * (PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X)) := by
          simp only [map_ofNat]; ring
      _ = (PowerSeries.C (1 / 4 : ℝ) * PowerSeries.C 4) * ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) ^ 2) +
            (PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C 4) * (PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2)) +
            (PowerSeries.C (3 / 4 : ℝ) * PowerSeries.C 4) *
              (PowerSeries.X ^ 2 * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X)) := by
          rw [hC14, hC12, hC34]
      _ = _ := by ring
  have hnonneg : ∀ m : ℕ, 0 ≤ PowerSeries.coeff m (separatingSeries T) := by
    intro m; rw [hH_decomp]
    have hinv3 := coeff_nonneg_inv_one_sub_X_pow (r := 3) (by norm_num)
    have hinv1 := coeff_nonneg_inv_one_sub_X_pow (r := 1) (by norm_num)
    have hX2 : ∀ k, 0 ≤ PowerSeries.coeff k (PowerSeries.X ^ 2 : PowerSeries ℝ) := fun k => by
      rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num
    have hCpos : ∀ c : ℝ, 0 ≤ c → ∀ k, 0 ≤ PowerSeries.coeff k (PowerSeries.C c : PowerSeries ℝ) :=
      fun c hc k => by rw [PowerSeries.coeff_C]; split_ifs <;> linarith
    refine coeff_nonneg_add (coeff_nonneg_add ?_ ?_) ?_ m
    · exact coeff_nonneg_mul (hCpos _ (by norm_num)) hinv3
    · refine coeff_nonneg_mul (coeff_nonneg_mul (coeff_nonneg_mul (hCpos _ (by norm_num)) hX2) ?_) hinv3
      intro k; rw [coeff_inv_one_sub_X_sq_mul]; positivity
    · exact coeff_nonneg_mul (coeff_nonneg_mul (coeff_nonneg_mul (hCpos _ (by norm_num)) hX2)
        (fun k => by simpa using hinv1 k)) hinv3
  obtain ⟨hfree, hcop⟩ := (separating_series_criterion_infinite T hLor huc (by change 3 ≤ 5; decide) hk1 hk2).2 hnonneg
  have hthin := (thin_of_projective_free_product T hodd (by change 5 ≤ 5; decide)
    (FMSParam.M3 3 5).pInt (FMSParam.M3 3 5).qInt
    (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) hδ hfree).2
  exact ⟨hH_decomp, hfree, hcop, hdense, hthin⟩

/-! ### 7. Proof of Theorem B (`thm:eight-families`): all 8 infinite free-product subfamilies -/

/-- Row 1 of Table 2: `M3(1, n)` (`n ≥ 5` odd), projective free product `ℤ/2ℤ * ℤ`, and thin. -/
theorem theorem_B_M3_1 {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    let h : (FMSParam.M3 1 n).Admissible := ⟨hn_odd, hn5, le_rfl, by omega, ⟨0, rfl⟩⟩
    let T := FMSParam.toTriple h
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
    Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B))) ∧
    HGM.CompanionCoordinates.Thin T (FMSParam.M3 1 n).pInt (FMSParam.M3 1 n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  intro h T
  obtain ⟨hLor, hδ, _⟩ := FMSParam.lorentzian_and_zariski_dense h
  have huc := FMSParam.toTriple_unitCircle h
  have hk1 : T.kappa1 = 3 := FMSParam.toTriple_kappa1 h
  have hk2 : T.kappa2 = 3 := FMSParam.toTriple_kappa2 h
  have hn3_ev : Even (n - 3) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
  have hn2_odd : Odd (n - 2) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
  have hp_eq : T.p.poly = X ^ (n - 3) + 1 := by
    rw [← FMSParam.toTriple_p_map h]
    simp [FMSParam.pInt, show (1 : ℕ) < n - 2 by omega, geomSum, show n - 2 - 1 = n - 3 by omega]
  have hp_neg : T.p.poly.comp (-X) = 1 + X ^ (n - 3) := by
    rw [hp_eq, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
      neg_pow, hn3_ev.neg_one_pow, one_mul, add_comm]
  have hq_mul : (1 - X : ℝ[X]) * T.q.poly.comp (-X) = 1 - X ^ (n - 2) := by
    have hZ := X_add_one_mul_altSum hn2_odd
    have hR := congrArg (fun P => (P.map (Int.castRingHom ℝ)).comp (-X)) hZ
    dsimp only at hR
    rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.mul_comp, Polynomial.add_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_pow,
      hn2_odd.neg_one_pow, neg_one_mul] at hR
    have hq_m : T.q.poly = (altSum (n - 2)).map (Int.castRingHom ℝ) :=
      (FMSParam.toTriple_q_map h).symm
    rw [← hq_m] at hR
    linear_combination hR
  have h2lam : 2 * canonicalLambda T = 1 / 2 := by
    unfold canonicalLambda
    have hp1 : T.p.poly.eval 1 = 2 := by rw [hp_eq]; simp; norm_num
    have hq1 : T.q.poly.eval 1 = 1 := by
      rw [← FMSParam.toTriple_q_map h]
      change ((altSum (n - 2)).map (Int.castRingHom ℝ)).eval 1 = 1
      rw [eval_map_int_one]
      have h1 : (altSum (n - 2)).eval 1 = 1 := by
        rw [altSum_eq_blockAltSum, eval_one_blockAltSum hn2_odd]
      exact_mod_cast h1
    have hg1 : T.g.eval 1 = 8 := by
      change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 = 8
      rw [hk2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, hq1]; norm_num
    rw [hp1, hg1]; norm_num
  have hH_eq : separatingSeries T =
      (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ *
        ((1 + PowerSeries.X ^ (n - 3) : PowerSeries ℝ) *
          ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹ * (1 - PowerSeries.X ^ (n - 2) : PowerSeries ℝ)⁻¹) -
          PowerSeries.C (1 / 2 : ℝ)) := by
    have h0 := separatingSeries_eq_inv_one_sub_sq_mul T hn_odd hk1 (by omega)
      (1 + X ^ (n - 3)) ((1 - X) * (1 - X ^ (n - 2)))
      (by
        rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_sub,
          Polynomial.coeff_one_zero, Polynomial.coeff_X_zero, Polynomial.coeff_X_pow,
          if_neg (by omega : (0 : ℕ) ≠ n - 2)]
        norm_num)
      (by
        rw [hk2, hp_neg]
        calc (1 - X) * (1 - X ^ (n - 2)) * (1 + X ^ (n - 3))
            = (1 + X ^ (n - 3)) * ((1 - X) * ((1 - X) * T.q.poly.comp (-X))) := by rw [hq_mul]; ring
          _ = (1 + X ^ (n - 3)) * ((1 - X) ^ (3 - 1) * T.q.poly.comp (-X)) := by ring)
    rw [h0, h2lam]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X]
    rw [inv_mul_powerSeries (by simp) (by
      rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]; norm_num)]
  have hnonneg : ∀ m : ℕ, 0 ≤ PowerSeries.coeff m (separatingSeries T) := by
    rw [hH_eq]
    apply coeff_nonneg_inv_one_sub_sq_mul_sub_const
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_add, map_one, map_pow,
        PowerSeries.constantCoeff_X, zero_pow (by omega : n - 3 ≠ 0), add_zero,
        constantCoeff_inv_one_sub_X, constantCoeff_inv_one_sub_X_pow (by omega : 1 ≤ n - 2), mul_one]
    · exact coeff_nonneg_mul (coeff_nonneg_one_add_X_pow (n - 3))
        (coeff_nonneg_mul (fun m => by rw [coeff_inv_one_sub_X]; norm_num)
          (coeff_nonneg_inv_one_sub_X_pow (by omega : 1 ≤ n - 2)))
    · norm_num
  obtain ⟨hfree, hcop⟩ := (separating_series_criterion_infinite T hLor huc (show 3 ≤ T.d by change 3 ≤ n; omega) hk1 hk2).2 hnonneg
  exact ⟨hfree, hcop, (thin_of_projective_free_product T hn_odd hn5 _ _ _ _ hδ hfree).2⟩

/-- Row 2 of Table 2: `N4(1, n - 2, n)` (`n ≥ 5` odd), projective free product `ℤ/2ℤ * ℤ`, and thin. -/
theorem theorem_B_N4_1 {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    let h : (FMSParam.N4 1 (n - 2) n).Admissible :=
      ⟨hn_odd, hn5, by omega, dvd_refl _, le_rfl, by omega, Nat.coprime_one_left _⟩
    let T := FMSParam.toTriple h
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
    Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B))) ∧
    HGM.CompanionCoordinates.Thin T (FMSParam.N4 1 (n - 2) n).pInt (FMSParam.N4 1 (n - 2) n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  intro h T
  obtain ⟨hLor, hδ, _⟩ := FMSParam.lorentzian_and_zariski_dense h
  have huc := FMSParam.toTriple_unitCircle h
  have hk1 : T.kappa1 = 3 := FMSParam.toTriple_kappa1 h
  have hk2 : T.kappa2 = 3 := FMSParam.toTriple_kappa2 h
  have hℓ : (n - 2) / (n - 2) = 1 := Nat.div_self (by omega)
  have hn2_odd : Odd (n - 2) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
  have hn1_ev : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
  have hp_mul : (1 + X : ℝ[X]) * T.p.poly.comp (-X) = 1 + X ^ (n - 2) := by
    have hp_eq : (FMSParam.N4 1 (n - 2) n).pInt = geomSum (n - 2) := by
      simp [FMSParam.pInt, hℓ, blockGeomSum, show n - 2 + 1 - 1 = n - 2 by omega]
    have hZ := X_sub_one_mul_geomSum (n - 2)
    have hR := congrArg (fun P => (P.map (Int.castRingHom ℝ)).comp (-X)) hZ
    dsimp only at hR
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_pow,
      hn2_odd.neg_one_pow, neg_one_mul] at hR
    have hpm : T.p.poly = (geomSum (n - 2)).map (Int.castRingHom ℝ) := by
      rw [← FMSParam.toTriple_p_map h, hp_eq]
    rw [← hpm] at hR
    linear_combination -hR
  have hq_mul : (1 - X ^ 2 : ℝ[X]) * T.q.poly.comp (-X) = 1 - X ^ (n - 1) := by
    have hq_eq : (FMSParam.N4 1 (n - 2) n).qInt = evenGeomSum ((n - 1) / 2) := by
      simp [FMSParam.qInt, hℓ, altSum, evenGeomSum_eq_blockGeomSum, show n - 2 + 1 = n - 1 by omega]
    have h2m : 2 * ((n - 1) / 2) = n - 1 := by obtain ⟨a, ha⟩ := hn1_ev; omega
    have hZ := X_sq_sub_one_mul_evenGeomSum ((n - 1) / 2)
    rw [h2m] at hZ
    have hR := congrArg (fun P => (P.map (Int.castRingHom ℝ)).comp (-X)) hZ
    dsimp only at hR
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.mul_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
      neg_pow, even_two.neg_one_pow, hn1_ev.neg_one_pow, one_mul] at hR
    have hqm : T.q.poly = (evenGeomSum ((n - 1) / 2)).map (Int.castRingHom ℝ) := by
      rw [← FMSParam.toTriple_q_map h, hq_eq]
    rw [← hqm] at hR
    linear_combination -hR
  have h2lam : 2 * canonicalLambda T = ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) := by
    unfold canonicalLambda
    have hp1 : T.p.poly.eval 1 = (n : ℝ) - 2 := by
      rw [← FMSParam.toTriple_p_map h]
      have hp_eq : (FMSParam.N4 1 (n - 2) n).pInt = geomSum (n - 2) := by
        simp [FMSParam.pInt, hℓ, blockGeomSum, show n - 2 + 1 - 1 = n - 2 by omega]
      rw [hp_eq, eval_map_int_one, geomSum_eq_blockGeomSum, eval_one_blockGeomSum]
      simp [Nat.cast_sub (by omega : 2 ≤ n)]
    have hq1 : T.q.poly.eval 1 = ((n : ℝ) - 1) / 2 := by
      rw [← FMSParam.toTriple_q_map h]
      have hq_eq : (FMSParam.N4 1 (n - 2) n).qInt = evenGeomSum ((n - 1) / 2) := by
        simp [FMSParam.qInt, hℓ, altSum, evenGeomSum_eq_blockGeomSum, show n - 2 + 1 = n - 1 by omega]
      rw [hq_eq, eval_map_int_one, evenGeomSum_eq_blockGeomSum, eval_one_blockGeomSum]
      have h2m : 2 * ((n - 1) / 2) = n - 1 := by obtain ⟨a, ha⟩ := hn1_ev; omega
      have hcast : (2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        have : ((2 * ((n - 1) / 2) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2m
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at this
        simpa using this
      rw [Int.cast_natCast]; linarith
    have hg1 : T.g.eval 1 = 4 * ((n : ℝ) - 1) := by
      change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 = _
      rw [hk2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, hq1]; ring
    rw [hp1, hg1]
    have hne : (n : ℝ) - 1 ≠ 0 := by
      have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
      linarith
    field_simp [hne]; ring
  have hH_eq : separatingSeries T =
      (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ *
        ((1 + PowerSeries.X ^ (n - 2) : PowerSeries ℝ) *
          ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹ * (1 - PowerSeries.X ^ (n - 1) : PowerSeries ℝ)⁻¹) -
          PowerSeries.C (((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)))) := by
    have h0 := separatingSeries_eq_inv_one_sub_sq_mul T hn_odd hk1 (by omega)
      (1 + X ^ (n - 2)) ((1 - X) * (1 - X ^ (n - 1)))
      (by
        rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_sub,
          Polynomial.coeff_one_zero, Polynomial.coeff_X_zero, Polynomial.coeff_X_pow,
          if_neg (by omega : (0 : ℕ) ≠ n - 1)]
        norm_num)
      (by
        rw [hk2]
        calc (1 - X) * (1 - X ^ (n - 1)) * T.p.poly.comp (-X)
            = (1 - X) * ((1 - X ^ 2) * T.q.poly.comp (-X)) * T.p.poly.comp (-X) := by rw [hq_mul]
          _ = ((1 + X) * T.p.poly.comp (-X)) * ((1 - X) ^ (3 - 1) * T.q.poly.comp (-X)) := by ring
          _ = (1 + X ^ (n - 2)) * ((1 - X) ^ (3 - 1) * T.q.poly.comp (-X)) := by rw [hp_mul])
    rw [h0, h2lam]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X]
    rw [inv_mul_powerSeries (by simp) (by
      rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]; norm_num)]
  have hnonneg : ∀ m : ℕ, 0 ≤ PowerSeries.coeff m (separatingSeries T) := by
    rw [hH_eq]
    apply coeff_nonneg_inv_one_sub_sq_mul_sub_const
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_add, map_one, map_pow,
        PowerSeries.constantCoeff_X, zero_pow (by omega : n - 2 ≠ 0), add_zero,
        constantCoeff_inv_one_sub_X, constantCoeff_inv_one_sub_X_pow (by omega : 1 ≤ n - 1), mul_one]
    · exact coeff_nonneg_mul (coeff_nonneg_one_add_X_pow (n - 2))
        (coeff_nonneg_mul (fun m => by rw [coeff_inv_one_sub_X]; norm_num)
          (coeff_nonneg_inv_one_sub_X_pow (by omega : 1 ≤ n - 1)))
    · have hpos : (0 : ℝ) < 2 * ((n : ℝ) - 1) := by
        have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
        linarith
      rw [div_le_one hpos]
      have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
      linarith
  obtain ⟨hfree, hcop⟩ := (separating_series_criterion_infinite T hLor huc (show 3 ≤ T.d by change 3 ≤ n; omega) hk1 hk2).2 hnonneg
  exact ⟨hfree, hcop, (thin_of_projective_free_product T hn_odd hn5 _ _ _ _ hδ hfree).2⟩

/-- Helper: exact order `orderOf T.system.X = 2 * (n - 1)` for `M2(j, n)`. -/
theorem orderOf_X_M2 {j n : ℕ} (h : (FMSParam.M2 j n).Admissible) :
    orderOf (FMSParam.toTriple h).system.X = 2 * (n - 1) := by
  have hn_odd := h.1
  have hn5 := h.2.1
  have hn1_ev : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
  have hdel : (FMSParam.toTriple h).delta = (1 - X) * (X ^ (n - 1) + 1) := by
    rw [delta_eq_one_sub_X_pow_mul_q_comp_neg, FMSParam.toTriple_kappa2, FMSParam.kappa2, pow_one,
      ← FMSParam.toTriple_q_map h]
    simp [FMSParam.qInt, neg_pow, hn1_ev.neg_one_pow]
  apply orderOf_X_eq_of_root _ hn_odd (2 * (n - 1)) (by omega)
  · rw [hdel]
    refine ⟨-(geomSum (n - 1)).map (Int.castRingHom ℝ), ?_⟩
    have hZ := X_sub_one_mul_geomSum (n - 1)
    have hR := congrArg (Polynomial.map (Int.castRingHom ℝ)) hZ
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_pow] at hR
    calc X ^ (2 * (n - 1)) - 1 = (X ^ (n - 1) - 1) * (X ^ (n - 1) + 1) := by
          rw [mul_comm 2 (n - 1), pow_mul]; ring
      _ = ((X - 1) * (geomSum (n - 1)).map (Int.castRingHom ℝ)) * (X ^ (n - 1) + 1) := by rw [hR]
      _ = (1 - X) * (X ^ (n - 1) + 1) * -(geomSum (n - 1)).map (Int.castRingHom ℝ) := by ring
  · rw [hdel, map_mul, map_add, map_pow, Polynomial.aeval_X, map_one,
      exp_two_pi_I_div_two_mul_pow (by omega : 1 ≤ n - 1)]
    norm_num

/-- Row 3 of Table 2: `M2(1, n)` (`n ≥ 5` odd), projective free product `ℤ/2ℤ * ℤ/(2n-2)ℤ`, and thin. -/
theorem theorem_B_M2_1 {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    let h : (FMSParam.M2 1 n).Admissible := ⟨hn_odd, hn5, le_rfl, by omega, by simp⟩
    let T := FMSParam.toTriple h
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
    Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n - 2)))) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B))) ∧
    HGM.CompanionCoordinates.Thin T (FMSParam.M2 1 n).pInt (FMSParam.M2 1 n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  intro h T
  obtain ⟨hLor, hδ, _⟩ := FMSParam.lorentzian_and_zariski_dense h
  have huc := FMSParam.toTriple_unitCircle h
  have hk1 : T.kappa1 = 3 := FMSParam.toTriple_kappa1 h
  have hk2 : T.kappa2 = 1 := FMSParam.toTriple_kappa2 h
  have hord : orderOf T.system.X = 2 * n - 2 := by
    rw [orderOf_X_M2 h]; omega
  have hn1_ev : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
  have hn2_odd : Odd (n - 2) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
  have hp_mul : (1 - X : ℝ[X]) * T.p.poly.comp (-X) = 1 - X ^ (n - 2) := by
    have hp_eq : (FMSParam.M2 1 n).pInt = altSum (n - 2) := by
      simp [FMSParam.pInt, show Odd (1 : ℕ) from ⟨0, rfl⟩, geomSum, show n - 1 - 1 = n - 2 by omega]
    have hZ := X_add_one_mul_altSum hn2_odd
    have hR := congrArg (fun P => (P.map (Int.castRingHom ℝ)).comp (-X)) hZ
    dsimp only at hR
    rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.mul_comp, Polynomial.add_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_pow,
      hn2_odd.neg_one_pow, neg_one_mul] at hR
    have hpm : T.p.poly = (altSum (n - 2)).map (Int.castRingHom ℝ) := by
      rw [← FMSParam.toTriple_p_map h, hp_eq]
    rw [← hpm] at hR
    linear_combination hR
  have hq_neg : T.q.poly.comp (-X) = 1 + X ^ (n - 1) := by
    rw [← FMSParam.toTriple_q_map h]
    simp [FMSParam.qInt, neg_pow, hn1_ev.neg_one_pow, add_comm]
  have h2lam : 2 * canonicalLambda T = 1 / 2 := by
    unfold canonicalLambda
    have hp1 : T.p.poly.eval 1 = 1 := by
      rw [← FMSParam.toTriple_p_map h]
      have hp_eq : (FMSParam.M2 1 n).pInt = altSum (n - 2) := by
        simp [FMSParam.pInt, show Odd (1 : ℕ) from ⟨0, rfl⟩, geomSum, show n - 1 - 1 = n - 2 by omega]
      rw [hp_eq, eval_map_int_one, altSum_eq_blockAltSum, eval_one_blockAltSum hn2_odd]; simp
    have hq1 : T.q.poly.eval 1 = 2 := by
      rw [← FMSParam.toTriple_q_map h]; simp [FMSParam.qInt]; norm_num
    have hg1 : T.g.eval 1 = 4 := by
      change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 = 4
      rw [hk2, pow_one, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, hq1]; norm_num
    rw [hp1, hg1]; norm_num
  set N := n - 1 with hN_def
  have hN4 : 4 ≤ N := by omega
  have hH_eq : separatingSeries T =
      PowerSeries.C (1 / 2 : ℝ) *
        (((1 - PowerSeries.C 2 * PowerSeries.X ^ (N - 1) + PowerSeries.X ^ N : PowerSeries ℝ) *
          ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 2) *
          (1 + PowerSeries.X ^ N : PowerSeries ℝ)⁻¹) := by
    have h0 := separatingSeries_eq_inv_one_sub_sq_mul T hn_odd hk1 (by omega)
      (1 - X ^ (N - 1)) ((1 - X) * (1 + X ^ N))
      (by
        rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_add,
          Polynomial.coeff_one_zero, Polynomial.coeff_X_zero, Polynomial.coeff_X_pow,
          if_neg (by omega : (0 : ℕ) ≠ N)]
        norm_num)
      (by
        rw [hk2, show 1 - 1 = 0 by rfl, pow_zero, one_mul, hq_neg]
        calc (1 - X) * (1 + X ^ N) * T.p.poly.comp (-X)
            = ((1 - X) * T.p.poly.comp (-X)) * (1 + X ^ N) := by ring
          _ = (1 - X ^ (N - 1)) * (1 + X ^ N) := by rw [hp_mul, show n - 2 = N - 1 by omega])
    rw [h0, h2lam]
    have hU : IsUnit ((1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X : PowerSeries ℝ) *
        (1 + PowerSeries.X ^ N : PowerSeries ℝ)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, map_mul, map_sub, map_sub, map_add,
        map_one, map_pow, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : N ≠ 0)]
      norm_num
    apply hU.mul_left_cancel
    have hinv2 : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hinv1 : (1 - PowerSeries.X : PowerSeries ℝ) * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hinvN : (1 + PowerSeries.X ^ N : PowerSeries ℝ) * (1 + PowerSeries.X ^ N : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by
        rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]; norm_num)
    have hinv1N : (((1 - X) * (1 + X ^ N) : ℝ[X]) : PowerSeries ℝ)⁻¹ =
        (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ * (1 + PowerSeries.X ^ N : PowerSeries ℝ)⁻¹ := by
      simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one,
        Polynomial.coe_pow, Polynomial.coe_X]
      exact inv_mul_powerSeries (by simp) (by
        rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]; norm_num)
    rw [hinv1N]
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
    have hlhs : (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) * (1 + PowerSeries.X ^ N) *
        ((1 - PowerSeries.X ^ 2)⁻¹ *
          ((1 - PowerSeries.X ^ (N - 1)) * ((1 - PowerSeries.X)⁻¹ * (1 + PowerSeries.X ^ N)⁻¹) -
            PowerSeries.C (1 / 2 : ℝ))) =
        (1 - PowerSeries.X ^ (N - 1)) -
          PowerSeries.C (1 / 2 : ℝ) * (1 - PowerSeries.X) * (1 + PowerSeries.X ^ N) := by
      calc _ = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
            ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) *
            ((1 + PowerSeries.X ^ N) * (1 + PowerSeries.X ^ N)⁻¹) * (1 - PowerSeries.X ^ (N - 1)) -
            ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
              (PowerSeries.C (1 / 2 : ℝ) * (1 - PowerSeries.X) * (1 + PowerSeries.X ^ N)) := by ring
        _ = _ := by rw [hinv2, hinv1, hinvN, one_mul, one_mul, one_mul, one_mul]
    have hrhs : (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) * (1 + PowerSeries.X ^ N) *
        (PowerSeries.C (1 / 2 : ℝ) *
          (((1 - PowerSeries.C 2 * PowerSeries.X ^ (N - 1) + PowerSeries.X ^ N) *
            ((1 - PowerSeries.X)⁻¹) ^ 2) * (1 + PowerSeries.X ^ N)⁻¹)) =
        PowerSeries.C (1 / 2 : ℝ) * (1 + PowerSeries.X) *
          (1 - PowerSeries.C 2 * PowerSeries.X ^ (N - 1) + PowerSeries.X ^ N) := by
      have hsq : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X) *
          ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 2 = (1 + PowerSeries.X) := by
        calc (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X) * ((1 - PowerSeries.X)⁻¹) ^ 2
            = (1 + PowerSeries.X) * ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) ^ 2 := by
              rw [mul_pow]; ring
          _ = 1 + PowerSeries.X := by rw [hinv1, one_pow, mul_one]
      calc _ = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X) * ((1 - PowerSeries.X)⁻¹) ^ 2) *
            ((1 + PowerSeries.X ^ N) * (1 + PowerSeries.X ^ N)⁻¹) *
            (PowerSeries.C (1 / 2 : ℝ) *
              (1 - PowerSeries.C 2 * PowerSeries.X ^ (N - 1) + PowerSeries.X ^ N)) := by ring
        _ = _ := by rw [hsq, hinvN, mul_one]; ring
    rw [hlhs, hrhs]
    have hXN : (PowerSeries.X : PowerSeries ℝ) ^ N = PowerSeries.X * PowerSeries.X ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [pow_succ']
    have h2 : PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C (2 : ℝ) = 1 := by rw [← map_mul]; norm_num
    calc (1 - PowerSeries.X ^ (N - 1)) - PowerSeries.C (1 / 2 : ℝ) * (1 - PowerSeries.X) * (1 + PowerSeries.X ^ N)
        = PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C 2 * (1 - PowerSeries.X ^ (N - 1)) -
            PowerSeries.C (1 / 2 : ℝ) * (1 - PowerSeries.X) * (1 + PowerSeries.X ^ N) := by rw [h2, one_mul]
      _ = PowerSeries.C (1 / 2 : ℝ) * (1 + PowerSeries.X) *
            (1 - PowerSeries.C 2 * PowerSeries.X ^ (N - 1) + PowerSeries.X ^ N) := by
          rw [hXN]; simp only [map_ofNat]; ring
  have hnonneg : ∀ m : ℕ, m ≤ 2 * n - 2 - 3 → 0 ≤ PowerSeries.coeff m (separatingSeries T) := by
    intro m hm
    rw [hH_eq, PowerSeries.coeff_C_mul]
    apply mul_nonneg (by norm_num)
    set A : PowerSeries ℝ := (1 - PowerSeries.C 2 * PowerSeries.X ^ (N - 1) + PowerSeries.X ^ N) *
      ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) ^ 2
    have hA_coeff : ∀ k : ℕ, PowerSeries.coeff k A =
        if k ≤ N - 2 then (k : ℝ) + 1 else (N : ℝ) - 2 := by
      intro k
      dsimp only [A]
      rw [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
        coeff_inv_one_sub_X_sq_mul k]
      by_cases hk1 : k ≤ N - 2
      · rw [if_pos hk1, if_neg (by omega), if_neg (by omega)]; ring
      · rw [if_neg hk1, if_pos (by omega)]
        by_cases hkN : N ≤ k
        · rw [if_pos hkN, coeff_inv_one_sub_X_sq_mul, coeff_inv_one_sub_X_sq_mul,
            Nat.cast_sub (by omega), Nat.cast_sub hkN, Nat.cast_sub (by omega)]
          push_cast; ring
        · have hk_eq : k = N - 1 := by omega
          subst hk_eq
          rw [if_neg (by omega), Nat.sub_self, coeff_inv_one_sub_X_sq_mul,
            Nat.cast_sub (by omega)]
          push_cast; ring
    rw [coeff_mul_inv_one_add_X_pow_lt (r := N) (by omega) A (by omega : m < 2 * N),
      hA_coeff m]
    by_cases hmN : N ≤ m
    · rw [if_neg (by omega), if_pos hmN, hA_coeff (m - N), if_pos (by omega)]
      have hcast : ((m - N : ℕ) : ℝ) = (m : ℝ) - (N : ℝ) := Nat.cast_sub hmN
      have hm_le : (m : ℝ) ≤ 2 * (N : ℝ) - 3 := by
        have : m + 3 ≤ 2 * N := by omega
        have : (m : ℝ) + 3 ≤ 2 * (N : ℝ) := by exact_mod_cast this
        linarith
      linarith
    · rw [if_neg hmN, sub_zero]
      split_ifs
      · positivity
      · have : (4 : ℝ) ≤ N := by exact_mod_cast hN4
        linarith
  obtain ⟨hfree, hcop⟩ := (separating_series_criterion_finite T hLor huc (show 3 ≤ T.d by change 3 ≤ n; omega) hk1 (2 * n - 2) (by omega) hord).2 hnonneg
  exact ⟨hfree, hcop, (thin_of_projective_free_product T hn_odd hn5 _ _ _ _ hδ hfree).2⟩

/-- Row 4 of Table 2: `M2(2, n)` (`n ≥ 5` odd), projective free product `ℤ/2ℤ * ℤ/(2n-2)ℤ`, and thin. -/
theorem theorem_B_M2_2 {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    let h : (FMSParam.M2 2 n).Admissible := by
      refine ⟨hn_odd, hn5, by decide, by omega, ?_⟩
      have hn1_ev : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
      have h2 : Nat.gcd 2 (n - 1) = 2 := Nat.gcd_eq_left (even_iff_two_dvd.mp hn1_ev)
      rw [h2]; exact ⟨0, rfl⟩
    let T := FMSParam.toTriple h
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
    Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n - 2)))) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B))) ∧
    HGM.CompanionCoordinates.Thin T (FMSParam.M2 2 n).pInt (FMSParam.M2 2 n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  intro h T
  obtain ⟨hLor, hδ, _⟩ := FMSParam.lorentzian_and_zariski_dense h
  have huc := FMSParam.toTriple_unitCircle h
  have hk1 : T.kappa1 = 3 := FMSParam.toTriple_kappa1 h
  have hk2 : T.kappa2 = 1 := FMSParam.toTriple_kappa2 h
  have hord : orderOf T.system.X = 2 * n - 2 := by rw [orderOf_X_M2 h]; omega
  have hn1_ev : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
  have hn3_ev : Even (n - 3) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
  have hp_eq : T.p.poly = X ^ (n - 3) + 1 := by
    rw [← FMSParam.toTriple_p_map h]
    simp [FMSParam.pInt, show ¬ Odd (2 : ℕ) by decide, evenGeomSum, show n - 1 - 2 = n - 3 by omega]
  have hp_neg : T.p.poly.comp (-X) = 1 + X ^ (n - 3) := by
    rw [hp_eq, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
      neg_pow, hn3_ev.neg_one_pow, one_mul, add_comm]
  have hq_neg : T.q.poly.comp (-X) = 1 + X ^ (n - 1) := by
    rw [← FMSParam.toTriple_q_map h]
    simp [FMSParam.qInt, neg_pow, hn1_ev.neg_one_pow, add_comm]
  have h2lam : 2 * canonicalLambda T = 1 := by
    unfold canonicalLambda
    have hp1 : T.p.poly.eval 1 = 2 := by rw [hp_eq]; simp; norm_num
    have hq1 : T.q.poly.eval 1 = 2 := by
      rw [← FMSParam.toTriple_q_map h]; simp [FMSParam.qInt]; norm_num
    have hg1 : T.g.eval 1 = 4 := by
      change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 = 4
      rw [hk2, pow_one, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, hq1]; norm_num
    rw [hp1, hg1]; norm_num
  have hH_eq : separatingSeries T =
      PowerSeries.X ^ (n - 3) * (1 + PowerSeries.X ^ (n - 1) : PowerSeries ℝ)⁻¹ := by
    have h0 := separatingSeries_eq_inv_one_sub_sq_mul T hn_odd hk1 (by omega)
      (1 + X ^ (n - 3)) (1 + X ^ (n - 1))
      (by
        rw [Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow,
          if_neg (by omega : (0 : ℕ) ≠ n - 1)]
        norm_num)
      (by rw [hk2, show 1 - 1 = 0 by rfl, pow_zero, one_mul, hp_neg, hq_neg]; ring)
    rw [h0, h2lam]
    simp only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
    have hU : IsUnit ((1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 + PowerSeries.X ^ (n - 1) : PowerSeries ℝ)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, map_sub, map_add, map_one, map_pow,
        map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : n - 1 ≠ 0)]
      norm_num
    apply hU.mul_left_cancel
    have hinv2 : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hinvN : (1 + PowerSeries.X ^ (n - 1) : PowerSeries ℝ) *
        (1 + PowerSeries.X ^ (n - 1) : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by
        rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]; norm_num)
    have hexp : (PowerSeries.X : PowerSeries ℝ) ^ (n - 1) = PowerSeries.X ^ (n - 3) * PowerSeries.X ^ 2 := by
      rw [← pow_add, show n - 3 + 2 = n - 1 by omega]
    calc (1 - PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ (n - 1)) *
          ((1 - PowerSeries.X ^ 2)⁻¹ *
            ((1 + PowerSeries.X ^ (n - 3)) * (1 + PowerSeries.X ^ (n - 1))⁻¹ - PowerSeries.C (1 : ℝ)))
        = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
            ((1 + PowerSeries.X ^ (n - 1)) * (1 + PowerSeries.X ^ (n - 1))⁻¹) *
            (1 + PowerSeries.X ^ (n - 3)) -
          ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) * (1 + PowerSeries.X ^ (n - 1)) := by
          rw [map_one]; ring
      _ = (1 + PowerSeries.X ^ (n - 3)) - (1 + PowerSeries.X ^ (n - 1)) := by
          rw [hinv2, hinvN, one_mul, one_mul, one_mul]
      _ = (1 - PowerSeries.X ^ 2) * PowerSeries.X ^ (n - 3) := by rw [hexp]; ring
      _ = (1 - PowerSeries.X ^ 2) * ((1 + PowerSeries.X ^ (n - 1)) * (1 + PowerSeries.X ^ (n - 1))⁻¹) *
            PowerSeries.X ^ (n - 3) := by rw [hinvN, mul_one]
      _ = (1 - PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ (n - 1)) *
            (PowerSeries.X ^ (n - 3) * (1 + PowerSeries.X ^ (n - 1))⁻¹) := by ring
  have hnonneg : ∀ m : ℕ, m ≤ 2 * n - 2 - 3 → 0 ≤ PowerSeries.coeff m (separatingSeries T) := by
    intro m hm
    rw [hH_eq, PowerSeries.coeff_X_pow_mul']
    split_ifs with hge
    · rw [coeff_inv_one_add_X_pow (by omega : 1 ≤ n - 1)]
      split_ifs with hdvd
      · have h0 : m - (n - 3) = 0 := by
          obtain ⟨q, hq⟩ := hdvd
          rcases Nat.eq_zero_or_pos q with rfl | hqp
          · simp [hq]
          · have : n - 1 ≤ (n - 1) * q := Nat.le_mul_of_pos_right _ hqp
            omega
        rw [h0]; norm_num
      · exact le_rfl
    · exact le_rfl
  obtain ⟨hfree, hcop⟩ := (separating_series_criterion_finite T hLor huc (show 3 ≤ T.d by change 3 ≤ n; omega) hk1 (2 * n - 2) (by omega) hord).2 hnonneg
  exact ⟨hfree, hcop, (thin_of_projective_free_product T hn_odd hn5 _ _ _ _ hδ hfree).2⟩

/-- Helper: exact order `orderOf T.system.X = 2 * n` for `N3(j, n - 1, n)`. -/
theorem orderOf_X_N3_max {j n : ℕ} (h : (FMSParam.N3 j (n - 1) n).Admissible) :
    orderOf (FMSParam.toTriple h).system.X = 2 * n := by
  have hn_odd := h.1
  have hn5 := h.2.1
  have hℓ : (n - 1) / (n - 1) = 1 := Nat.div_self (by omega)
  have hq_eq : (FMSParam.N3 j (n - 1) n).qInt = geomSum n := by
    simp [FMSParam.qInt, hℓ, geomSum_eq_blockGeomSum, show n - 1 + 1 = n by omega]
  have hq_neg : (1 + X : ℝ[X]) * (FMSParam.toTriple h).q.poly.comp (-X) = 1 + X ^ n := by
    have hZ := X_sub_one_mul_geomSum n
    have hR := congrArg (fun P => (P.map (Int.castRingHom ℝ)).comp (-X)) hZ
    dsimp only at hR
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_pow,
      hn_odd.neg_one_pow, neg_one_mul] at hR
    have hqm : (FMSParam.toTriple h).q.poly = (geomSum n).map (Int.castRingHom ℝ) := by
      rw [← FMSParam.toTriple_q_map h, hq_eq]
    rw [← hqm] at hR
    linear_combination -hR
  have hdel_mul : (1 + X : ℝ[X]) * (FMSParam.toTriple h).delta = (1 - X) * (1 + X ^ n) := by
    rw [delta_eq_one_sub_X_pow_mul_q_comp_neg, FMSParam.toTriple_kappa2, FMSParam.kappa2, pow_one]
    calc (1 + X) * ((1 - X) * (FMSParam.toTriple h).q.poly.comp (-X))
        = (1 - X) * ((1 + X) * (FMSParam.toTriple h).q.poly.comp (-X)) := by ring
      _ = (1 - X) * (1 + X ^ n) := by rw [hq_neg]
  apply orderOf_X_eq_of_root _ hn_odd (2 * n) (by omega)
  · refine ⟨-(1 + X) * (geomSum n).map (Int.castRingHom ℝ), ?_⟩
    have hZ := X_sub_one_mul_geomSum n
    have hR := congrArg (Polynomial.map (Int.castRingHom ℝ)) hZ
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_pow] at hR
    calc X ^ (2 * n) - 1 = (X ^ n - 1) * (X ^ n + 1) := by rw [mul_comm 2 n, pow_mul]; ring
      _ = ((X - 1) * (geomSum n).map (Int.castRingHom ℝ)) * (X ^ n + 1) := by rw [hR]
      _ = -((1 - X) * (1 + X ^ n)) * (geomSum n).map (Int.castRingHom ℝ) := by ring
      _ = -((1 + X) * (FMSParam.toTriple h).delta) * (geomSum n).map (Int.castRingHom ℝ) := by rw [hdel_mul]
      _ = (FMSParam.toTriple h).delta * (-(1 + X) * (geomSum n).map (Int.castRingHom ℝ)) := by ring
  · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 * n : ℕ) : ℂ))
    have h1 := congrArg (Polynomial.aeval ζ) hdel_mul
    simp only [map_mul, map_add, map_sub, map_one, map_pow, Polynomial.aeval_X] at h1
    have hζn : ζ ^ n = -1 := exp_two_pi_I_div_two_mul_pow (by omega : 1 ≤ n)
    rw [hζn] at h1
    have hne : (1 : ℂ) + ζ ≠ 0 := by
      intro h0
      have : ζ = -1 := by linear_combination h0
      exact exp_two_pi_I_div_ne_neg_one (M := 2 * n) (by omega) this
    have h1' : (1 + ζ) * Polynomial.aeval ζ (FMSParam.toTriple h).delta = 0 := by
      rw [h1]; ring
    exact (mul_eq_zero.mp h1').resolve_left hne

/-- Row 5 of Table 2: `N3(1, n - 1, n)` (`n ≥ 5` odd), projective free product `ℤ/2ℤ * ℤ/(2n)ℤ`, and thin. -/
theorem theorem_B_N3_1 {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    let h : (FMSParam.N3 1 (n - 1) n).Admissible :=
      ⟨hn_odd, hn5, by omega, dvd_refl _, le_rfl, by omega, Nat.coprime_one_left _⟩
    let T := FMSParam.toTriple h
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
    Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n)))) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B))) ∧
    HGM.CompanionCoordinates.Thin T (FMSParam.N3 1 (n - 1) n).pInt (FMSParam.N3 1 (n - 1) n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  intro h T
  obtain ⟨hLor, hδ, _⟩ := FMSParam.lorentzian_and_zariski_dense h
  have huc := FMSParam.toTriple_unitCircle h
  have hk1 : T.kappa1 = 3 := FMSParam.toTriple_kappa1 h
  have hk2 : T.kappa2 = 1 := FMSParam.toTriple_kappa2 h
  have hord : orderOf T.system.X = 2 * n := orderOf_X_N3_max h
  have hℓ : (n - 1) / (n - 1) = 1 := Nat.div_self (by omega)
  have hn1_ev : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
  set r := (n - 1) / 2 with hr_def
  have h2r : 2 * r = n - 1 := by obtain ⟨a, ha⟩ := hn1_ev; omega
  have hp_eq : (FMSParam.N3 1 (n - 1) n).pInt = evenGeomSum r := by
    simp [FMSParam.pInt, hℓ, show ¬ Even (1 : ℕ) by decide, blockGeomSum,
      show n - 1 + 1 - 1 = n - 1 by omega, hr_def]
  have hq_eq : (FMSParam.N3 1 (n - 1) n).qInt = geomSum n := by
    simp [FMSParam.qInt, hℓ, geomSum_eq_blockGeomSum, show n - 1 + 1 = n by omega]
  have hp_neg_eq : T.p.poly.comp (-X) = (evenGeomSum r).map (Int.castRingHom ℝ) := by
    rw [← FMSParam.toTriple_p_map h, hp_eq, map_int_comp_neg_X]
    congr 1; unfold evenGeomSum
    rw [Polynomial.sum_comp]
    apply Finset.sum_congr rfl; intro i _
    rw [Polynomial.pow_comp, Polynomial.X_comp, neg_pow, (even_two_mul i).neg_one_pow, one_mul]
  have hq_mul : (1 + X : ℝ[X]) * T.q.poly.comp (-X) = 1 + X ^ n := by
    have hZ := X_sub_one_mul_geomSum n
    have hR := congrArg (fun P => (P.map (Int.castRingHom ℝ)).comp (-X)) hZ
    dsimp only at hR
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_pow,
      hn_odd.neg_one_pow, neg_one_mul] at hR
    have hqm : T.q.poly = (geomSum n).map (Int.castRingHom ℝ) := by
      rw [← FMSParam.toTriple_q_map h, hq_eq]
    rw [← hqm] at hR
    linear_combination -hR
  have h2lam : 2 * canonicalLambda T = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    unfold canonicalLambda
    have hp1 : T.p.poly.eval 1 = ((n : ℝ) - 1) / 2 := by
      rw [← FMSParam.toTriple_p_map h, hp_eq, eval_map_int_one,
        evenGeomSum_eq_blockGeomSum, eval_one_blockGeomSum]
      have hcast : (2 : ℝ) * (r : ℝ) = (n : ℝ) - 1 := by
        have : ((2 * r : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2r
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at this; simpa using this
      simp; linarith
    have hq1 : T.q.poly.eval 1 = (n : ℝ) := by
      rw [← FMSParam.toTriple_q_map h, hq_eq, eval_map_int_one,
        geomSum_eq_blockGeomSum, eval_one_blockGeomSum]; simp
    have hg1 : T.g.eval 1 = 2 * (n : ℝ) := by
      change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 = _
      rw [hk2, pow_one, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, hq1]; ring
    rw [hp1, hg1]
    have hne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have hH_eq : separatingSeries T =
      ((((evenGeomSum r).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) *
        (1 - PowerSeries.X : PowerSeries ℝ)⁻¹) * (1 + PowerSeries.X ^ n : PowerSeries ℝ)⁻¹ -
      PowerSeries.C (((n : ℝ) - 1) / (2 * (n : ℝ))) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ := by
    have h0 := separatingSeries_eq_inv_one_sub_sq_mul T hn_odd hk1 (by omega)
      ((1 + X) * (evenGeomSum r).map (Int.castRingHom ℝ)) (1 + X ^ n)
      (by
        rw [Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow,
          if_neg (by omega : (0 : ℕ) ≠ n)]
        norm_num)
      (by
        rw [hk2, show 1 - 1 = 0 by rfl, pow_zero, one_mul, hp_neg_eq]
        calc (1 + X ^ n) * (evenGeomSum r).map (Int.castRingHom ℝ)
            = ((1 + X) * T.q.poly.comp (-X)) * (evenGeomSum r).map (Int.castRingHom ℝ) := by rw [hq_mul]
          _ = (1 + X) * (evenGeomSum r).map (Int.castRingHom ℝ) * T.q.poly.comp (-X) := by ring)
    rw [h0, h2lam, mul_sub, mul_comm (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ (PowerSeries.C _)]
    congr 1
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X]
    have h12 : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ * (1 + PowerSeries.X : PowerSeries ℝ) =
        (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ := by
      have hu : IsUnit (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) := by
        rw [PowerSeries.isUnit_iff_constantCoeff]; simp
      apply hu.mul_left_cancel
      have hinv2 : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ (by simp)
      have hinv1 : (1 - PowerSeries.X : PowerSeries ℝ) * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ (by simp)
      calc (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * ((1 - PowerSeries.X ^ 2)⁻¹ * (1 + PowerSeries.X))
          = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) * (1 + PowerSeries.X) := by ring
        _ = 1 + PowerSeries.X := by rw [hinv2, one_mul]
        _ = (1 + PowerSeries.X) * ((1 - PowerSeries.X) * (1 - PowerSeries.X)⁻¹) := by rw [hinv1, mul_one]
        _ = (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X)⁻¹ := by ring
    calc (1 - PowerSeries.X ^ 2)⁻¹ *
          ((1 + PowerSeries.X) * ((evenGeomSum r).map (Int.castRingHom ℝ) : PowerSeries ℝ) *
            (1 + PowerSeries.X ^ n)⁻¹)
        = ((1 - PowerSeries.X ^ 2)⁻¹ * (1 + PowerSeries.X)) *
            ((evenGeomSum r).map (Int.castRingHom ℝ) : PowerSeries ℝ) * (1 + PowerSeries.X ^ n)⁻¹ := by ring
      _ = _ := by rw [h12]; ring
  have hnonneg : ∀ m : ℕ, m ≤ 2 * n - 3 → 0 ≤ PowerSeries.coeff m (separatingSeries T) := by
    intro m hm
    rw [hH_eq, map_sub, PowerSeries.coeff_C_mul, coeff_inv_one_sub_X_sq m]
    set A : PowerSeries ℝ := (((evenGeomSum r).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) *
      (1 - PowerSeries.X : PowerSeries ℝ)⁻¹
    have hA_coeff : ∀ k : ℕ, PowerSeries.coeff k A = ((min (k / 2 + 1) r : ℕ) : ℝ) := by
      intro k
      dsimp only [A]
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i ((((evenGeomSum r).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ)) *
            PowerSeries.coeff j ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹))]
      have hterm : ∀ j ∈ Finset.range (k + 1),
          PowerSeries.coeff j ((((evenGeomSum r).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ)) *
            PowerSeries.coeff (k - j) ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) =
          if 2 ∣ j ∧ j / 2 < r then (1 : ℝ) else 0 := fun j _ => by
        rw [coeff_inv_one_sub_X, mul_one, Polynomial.coeff_coe, Polynomial.coeff_map,
          evenGeomSum_eq_blockGeomSum, coeff_blockGeomSum 2 r (by decide)]
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
      congr 1
      have hcard : ((Finset.range (k + 1)).filter (fun j => 2 ∣ j ∧ j / 2 < r)).card =
          (Finset.range (min (k / 2 + 1) r)).card := by
        refine Finset.card_bij (fun j _ => j / 2) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          omega
        · intro j1 hj1 j2 hj2 heq
          dsimp only at heq
          simp only [Finset.mem_filter] at hj1 hj2
          rcases hj1.2.1 with ⟨m1, rfl⟩
          rcases hj2.2.1 with ⟨m2, rfl⟩
          omega
        · intro i hi
          simp only [Finset.mem_range] at hi
          have ⟨h1, h2⟩ := lt_min_iff.mp hi
          refine ⟨2 * i, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, ⟨i, rfl⟩, by omega⟩
      rw [hcard, Finset.card_range]
    rw [coeff_mul_inv_one_add_X_pow_lt (r := n) (by omega) A (by omega : m < 2 * n), hA_coeff m]
    have hfrac : ((n : ℝ) - 1) / (2 * (n : ℝ)) < 1 := by
      have hpos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      rw [div_lt_one hpos]
      have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
      linarith
    have hr2 : 2 ≤ r := by omega
    by_cases hmn : n ≤ m
    · rw [if_pos hmn, hA_coeff (m - n)]
      have hFm : min (m / 2 + 1) r = r := min_eq_right (by omega)
      rw [hFm]
      by_cases hev : Even m
      · rw [if_pos hev, mul_one]
        have hlt : min ((m - n) / 2 + 1) r + 1 ≤ r := by
          obtain ⟨a, rfl⟩ := hev; omega
        have hleR : ((min ((m - n) / 2 + 1) r : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hlt
        linarith
      · rw [if_neg hev, mul_zero, sub_zero]
        have hle : min ((m - n) / 2 + 1) r ≤ r := min_le_right _ _
        have hleR : ((min ((m - n) / 2 + 1) r : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hle
        linarith
    · rw [if_neg hmn, sub_zero]
      have h1 : 1 ≤ min (m / 2 + 1) r := le_min (by omega) (by omega)
      have h1R : (1 : ℝ) ≤ ((min (m / 2 + 1) r : ℕ) : ℝ) := by exact_mod_cast h1
      split_ifs <;> linarith
  obtain ⟨hfree, hcop⟩ := (separating_series_criterion_finite T hLor huc (show 3 ≤ T.d by change 3 ≤ n; omega) hk1 (2 * n) (by omega) hord).2 hnonneg
  exact ⟨hfree, hcop, (thin_of_projective_free_product T hn_odd hn5 _ _ _ _ hδ hfree).2⟩

/-- Row 6 of Table 2: `N3(2, n - 1, n)` (`n ≥ 5` odd), projective free product `ℤ/2ℤ * ℤ/(2n)ℤ`, and thin. -/
theorem theorem_B_N3_2 {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    let h : (FMSParam.N3 2 (n - 1) n).Admissible := by
      refine ⟨hn_odd, hn5, by omega, dvd_refl _, by decide, by omega, ?_⟩
      rw [show n - 1 + 1 = n by omega, Nat.coprime_two_left]
      exact hn_odd
    let T := FMSParam.toTriple h
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
    Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n)))) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B))) ∧
    HGM.CompanionCoordinates.Thin T (FMSParam.N3 2 (n - 1) n).pInt (FMSParam.N3 2 (n - 1) n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  intro h T
  obtain ⟨hLor, hδ, _⟩ := FMSParam.lorentzian_and_zariski_dense h
  have huc := FMSParam.toTriple_unitCircle h
  have hk1 : T.kappa1 = 3 := FMSParam.toTriple_kappa1 h
  have hk2 : T.kappa2 = 1 := FMSParam.toTriple_kappa2 h
  have hord : orderOf T.system.X = 2 * n := orderOf_X_N3_max h
  have hℓ : (n - 1) / (n - 1) = 1 := Nat.div_self (by omega)
  have hn2_odd : Odd (n - 2) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
  have hp_eq : (FMSParam.N3 2 (n - 1) n).pInt = geomSum (n - 2) := by
    simp [FMSParam.pInt, hℓ, show ¬ Even (1 : ℕ) by decide, show Even (2 : ℕ) from ⟨1, rfl⟩,
      altSum, blockGeomSum, show n - 1 + 1 - 2 = n - 2 by omega]
  have hq_eq : (FMSParam.N3 2 (n - 1) n).qInt = geomSum n := by
    simp [FMSParam.qInt, hℓ, geomSum_eq_blockGeomSum, show n - 1 + 1 = n by omega]
  have hp_mul : (1 + X : ℝ[X]) * T.p.poly.comp (-X) = 1 + X ^ (n - 2) := by
    have hZ := X_sub_one_mul_geomSum (n - 2)
    have hR := congrArg (fun P => (P.map (Int.castRingHom ℝ)).comp (-X)) hZ
    dsimp only at hR
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_pow,
      hn2_odd.neg_one_pow, neg_one_mul] at hR
    have hpm : T.p.poly = (geomSum (n - 2)).map (Int.castRingHom ℝ) := by
      rw [← FMSParam.toTriple_p_map h, hp_eq]
    rw [← hpm] at hR
    linear_combination -hR
  have hq_mul : (1 + X : ℝ[X]) * T.q.poly.comp (-X) = 1 + X ^ n := by
    have hZ := X_sub_one_mul_geomSum n
    have hR := congrArg (fun P => (P.map (Int.castRingHom ℝ)).comp (-X)) hZ
    dsimp only at hR
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_pow,
      hn_odd.neg_one_pow, neg_one_mul] at hR
    have hqm : T.q.poly = (geomSum n).map (Int.castRingHom ℝ) := by
      rw [← FMSParam.toTriple_q_map h, hq_eq]
    rw [← hqm] at hR
    linear_combination -hR
  have h2lam : 2 * canonicalLambda T = 1 - 2 / (n : ℝ) := by
    unfold canonicalLambda
    have hp1 : T.p.poly.eval 1 = (n : ℝ) - 2 := by
      rw [← FMSParam.toTriple_p_map h, hp_eq, eval_map_int_one,
        geomSum_eq_blockGeomSum, eval_one_blockGeomSum]
      simp [Nat.cast_sub (by omega : 2 ≤ n)]
    have hq1 : T.q.poly.eval 1 = (n : ℝ) := by
      rw [← FMSParam.toTriple_q_map h, hq_eq, eval_map_int_one,
        geomSum_eq_blockGeomSum, eval_one_blockGeomSum]; simp
    have hg1 : T.g.eval 1 = 2 * (n : ℝ) := by
      change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 = _
      rw [hk2, pow_one, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, hq1]; ring
    rw [hp1, hg1]
    have hne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have hH_eq : separatingSeries T =
      PowerSeries.C (2 / (n : ℝ)) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ +
      PowerSeries.X ^ (n - 2) * (1 + PowerSeries.X ^ n : PowerSeries ℝ)⁻¹ := by
    have h0 := separatingSeries_eq_inv_one_sub_sq_mul T hn_odd hk1 (by omega)
      (1 + X ^ (n - 2)) (1 + X ^ n)
      (by
        rw [Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow,
          if_neg (by omega : (0 : ℕ) ≠ n)]
        norm_num)
      (by
        rw [hk2, show 1 - 1 = 0 by rfl, pow_zero, one_mul]
        calc (1 + X ^ n) * T.p.poly.comp (-X)
            = ((1 + X) * T.q.poly.comp (-X)) * T.p.poly.comp (-X) := by rw [hq_mul]
          _ = ((1 + X) * T.p.poly.comp (-X)) * T.q.poly.comp (-X) := by ring
          _ = (1 + X ^ (n - 2)) * T.q.poly.comp (-X) := by rw [hp_mul])
    rw [h0, h2lam]
    simp only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
    have hU : IsUnit ((1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 + PowerSeries.X ^ n : PowerSeries ℝ)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, map_sub, map_add, map_one, map_pow,
        map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : n ≠ 0)]
      norm_num
    apply hU.mul_left_cancel
    have hinv2 : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hinvN : (1 + PowerSeries.X ^ n : PowerSeries ℝ) * (1 + PowerSeries.X ^ n : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by
        rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]; norm_num)
    have hexp : (PowerSeries.X : PowerSeries ℝ) ^ n = PowerSeries.X ^ (n - 2) * PowerSeries.X ^ 2 := by
      rw [← pow_add, show n - 2 + 2 = n by omega]
    calc (1 - PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ n) *
          ((1 - PowerSeries.X ^ 2)⁻¹ *
            ((1 + PowerSeries.X ^ (n - 2)) * (1 + PowerSeries.X ^ n)⁻¹ -
              PowerSeries.C (1 - 2 / (n : ℝ))))
        = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
            ((1 + PowerSeries.X ^ n) * (1 + PowerSeries.X ^ n)⁻¹) * (1 + PowerSeries.X ^ (n - 2)) -
          ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
            ((1 - PowerSeries.C (2 / (n : ℝ))) * (1 + PowerSeries.X ^ n)) := by
          rw [map_sub, map_one]; ring
      _ = (1 + PowerSeries.X ^ (n - 2)) - (1 - PowerSeries.C (2 / (n : ℝ))) * (1 + PowerSeries.X ^ n) := by
          rw [hinv2, hinvN, one_mul, one_mul, one_mul]
      _ = PowerSeries.C (2 / (n : ℝ)) * (1 + PowerSeries.X ^ n) +
            (1 - PowerSeries.X ^ 2) * PowerSeries.X ^ (n - 2) := by rw [hexp]; ring
      _ = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
            (PowerSeries.C (2 / (n : ℝ)) * (1 + PowerSeries.X ^ n)) +
          ((1 + PowerSeries.X ^ n) * (1 + PowerSeries.X ^ n)⁻¹) *
            ((1 - PowerSeries.X ^ 2) * PowerSeries.X ^ (n - 2)) := by rw [hinv2, hinvN, one_mul, one_mul]
      _ = (1 - PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ n) *
            (PowerSeries.C (2 / (n : ℝ)) * (1 - PowerSeries.X ^ 2)⁻¹ +
              PowerSeries.X ^ (n - 2) * (1 + PowerSeries.X ^ n)⁻¹) := by ring
  have hnonneg : ∀ m : ℕ, m ≤ 2 * n - 3 → 0 ≤ PowerSeries.coeff m (separatingSeries T) := by
    intro m hm
    rw [hH_eq, map_add, PowerSeries.coeff_C_mul, coeff_inv_one_sub_X_sq m,
      PowerSeries.coeff_X_pow_mul']
    have h1 : 0 ≤ 2 / (n : ℝ) * (if Even m then 1 else 0) := by
      split_ifs <;> positivity
    have h2 : 0 ≤ if n - 2 ≤ m then
        PowerSeries.coeff (m - (n - 2)) ((1 + PowerSeries.X ^ n : PowerSeries ℝ)⁻¹) else 0 := by
      split_ifs with hge
      · rw [coeff_inv_one_add_X_pow (by omega : 1 ≤ n)]
        split_ifs with hdvd
        · have h0 : m - (n - 2) = 0 := by
            obtain ⟨q, hq⟩ := hdvd
            rcases Nat.eq_zero_or_pos q with rfl | hqp
            · simp [hq]
            · have : n ≤ n * q := Nat.le_mul_of_pos_right _ hqp
              omega
          rw [h0]; norm_num
        · exact le_rfl
      · exact le_rfl
    linarith
  obtain ⟨hfree, hcop⟩ := (separating_series_criterion_finite T hLor huc (show 3 ≤ T.d by change 3 ≤ n; omega) hk1 (2 * n) (by omega) hord).2 hnonneg
  exact ⟨hfree, hcop, (thin_of_projective_free_product T hn_odd hn5 _ _ _ _ hδ hfree).2⟩

/-- Row 7 of Table 2: `N3(1, (n - 1)/2, n)` (`n ≥ 5` odd), projective free product
`ℤ/2ℤ * ℤ/(n+1)ℤ`, and thin. -/
theorem theorem_B_N3_half {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    let h : (FMSParam.N3 1 ((n - 1) / 2) n).Admissible := by
      refine ⟨hn_odd, hn5, by omega, ?_, le_rfl, by omega, Nat.coprime_one_left _⟩
      obtain ⟨a, rfl⟩ := hn_odd; exact ⟨2, by omega⟩
    let T := FMSParam.toTriple h
    IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
    Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (n + 1)))) ≃*
      ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
        Subgroup.zpowers (projectiveAction T.system.B))) ∧
    HGM.CompanionCoordinates.Thin T (FMSParam.N3 1 ((n - 1) / 2) n).pInt
      (FMSParam.N3 1 ((n - 1) / 2) n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  intro h T
  obtain ⟨hLor, hδ, _⟩ := FMSParam.lorentzian_and_zariski_dense h
  have huc := FMSParam.toTriple_unitCircle h
  have hk1 : T.kappa1 = 3 := FMSParam.toTriple_kappa1 h
  have hk2 : T.kappa2 = 1 := FMSParam.toTriple_kappa2 h
  have hn1_ev : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
  have hnp1_ev : Even (n + 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a + 1, by omega⟩
  set r := (n - 1) / 2 with hr_def
  have h2r : 2 * r = n - 1 := by obtain ⟨a, ha⟩ := hn1_ev; omega
  have hℓ : (n - 1) / r = 2 := by
    rw [← h2r, Nat.mul_div_cancel _ (by omega : 0 < r)]
  have hp_eq : (FMSParam.N3 1 r n).pInt = evenGeomSum r := by
    simp [FMSParam.pInt, hℓ, show Even (2 : ℕ) from ⟨1, rfl⟩, blockGeomSum]
  have hq_eq : (FMSParam.N3 1 r n).qInt = evenGeomSum (r + 1) := by
    simp [FMSParam.qInt, hℓ, evenGeomSum_eq_blockGeomSum]
  have hp_mul : (1 - X ^ 2 : ℝ[X]) * T.p.poly.comp (-X) = 1 - X ^ (n - 1) := by
    have hZ := X_sq_sub_one_mul_evenGeomSum r
    rw [h2r] at hZ
    have hR := congrArg (fun P => (P.map (Int.castRingHom ℝ)).comp (-X)) hZ
    dsimp only at hR
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.mul_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
      neg_pow, even_two.neg_one_pow, hn1_ev.neg_one_pow, one_mul] at hR
    have hpm : T.p.poly = (evenGeomSum r).map (Int.castRingHom ℝ) := by
      rw [← FMSParam.toTriple_p_map h, hp_eq]
    rw [← hpm] at hR
    linear_combination -hR
  have hq_mul : (1 - X ^ 2 : ℝ[X]) * T.q.poly.comp (-X) = 1 - X ^ (n + 1) := by
    have hZ := X_sq_sub_one_mul_evenGeomSum (r + 1)
    rw [show 2 * (r + 1) = n + 1 by omega] at hZ
    have hR := congrArg (fun P => (P.map (Int.castRingHom ℝ)).comp (-X)) hZ
    dsimp only at hR
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.mul_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
      neg_pow, even_two.neg_one_pow, hnp1_ev.neg_one_pow, one_mul] at hR
    have hqm : T.q.poly = (evenGeomSum (r + 1)).map (Int.castRingHom ℝ) := by
      rw [← FMSParam.toTriple_q_map h, hq_eq]
    rw [← hqm] at hR
    linear_combination -hR
  have hord : orderOf T.system.X = n + 1 := by
    have hdel_mul : (1 + X : ℝ[X]) * T.delta = 1 - X ^ (n + 1) := by
      rw [delta_eq_one_sub_X_pow_mul_q_comp_neg, hk2, pow_one]
      calc (1 + X) * ((1 - X) * T.q.poly.comp (-X))
          = (1 - X ^ 2) * T.q.poly.comp (-X) := by ring
        _ = 1 - X ^ (n + 1) := hq_mul
    apply orderOf_X_eq_of_root T hn_odd (n + 1) (by omega)
    · refine ⟨-(1 + X), ?_⟩
      linear_combination hdel_mul
    · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ))
      have h1 := congrArg (Polynomial.aeval ζ) hdel_mul
      simp only [map_mul, map_add, map_sub, map_one, map_pow, Polynomial.aeval_X] at h1
      rw [exp_two_pi_I_div_pow_self (by omega : 1 ≤ n + 1), sub_self] at h1
      have hne : (1 : ℂ) + ζ ≠ 0 := by
        intro h0
        have : ζ = -1 := by linear_combination h0
        exact exp_two_pi_I_div_ne_neg_one (M := n + 1) (by omega) this
      exact (mul_eq_zero.mp h1).resolve_left hne
  have h2lam : 2 * canonicalLambda T = 1 - 2 / ((n : ℝ) + 1) := by
    unfold canonicalLambda
    have hp1 : T.p.poly.eval 1 = ((n : ℝ) - 1) / 2 := by
      rw [← FMSParam.toTriple_p_map h, hp_eq, eval_map_int_one,
        evenGeomSum_eq_blockGeomSum, eval_one_blockGeomSum]
      have hcast : (2 : ℝ) * (r : ℝ) = (n : ℝ) - 1 := by
        have : ((2 * r : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2r
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at this; simpa using this
      simp; linarith
    have hq1 : T.q.poly.eval 1 = ((n : ℝ) + 1) / 2 := by
      rw [← FMSParam.toTriple_q_map h, hq_eq, eval_map_int_one,
        evenGeomSum_eq_blockGeomSum, eval_one_blockGeomSum]
      have hcast : (2 : ℝ) * ((r + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
        have : ((2 * (r + 1) : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 * (r + 1) = n + 1 by omega)
        rw [Nat.cast_mul, Nat.cast_add] at this; simpa using this
      rw [Int.cast_natCast]; linarith
    have hg1 : T.g.eval 1 = (n : ℝ) + 1 := by
      change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 = _
      rw [hk2, pow_one, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, hq1]; ring
    rw [hp1, hg1]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; ring
  have hH_eq : separatingSeries T =
      PowerSeries.C (2 / ((n : ℝ) + 1)) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ -
      PowerSeries.X ^ (n - 1) * (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℝ)⁻¹ := by
    have h0 := separatingSeries_eq_inv_one_sub_sq_mul T hn_odd hk1 (by omega)
      (1 - X ^ (n - 1)) (1 - X ^ (n + 1))
      (by
        rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow,
          if_neg (by omega : (0 : ℕ) ≠ n + 1)]
        norm_num)
      (by
        rw [hk2, show 1 - 1 = 0 by rfl, pow_zero, one_mul]
        calc (1 - X ^ (n + 1)) * T.p.poly.comp (-X)
            = ((1 - X ^ 2) * T.q.poly.comp (-X)) * T.p.poly.comp (-X) := by rw [hq_mul]
          _ = ((1 - X ^ 2) * T.p.poly.comp (-X)) * T.q.poly.comp (-X) := by ring
          _ = (1 - X ^ (n - 1)) * T.q.poly.comp (-X) := by rw [hp_mul])
    rw [h0, h2lam]
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
    have hU : IsUnit ((1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℝ)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, map_sub, map_sub, map_one, map_pow,
        map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : n + 1 ≠ 0)]
      norm_num
    apply hU.mul_left_cancel
    have hinv2 : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hinvN : (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℝ) *
        (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by
        rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]; norm_num)
    have hexp : (PowerSeries.X : PowerSeries ℝ) ^ (n + 1) = PowerSeries.X ^ (n - 1) * PowerSeries.X ^ 2 := by
      rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
    calc (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ (n + 1)) *
          ((1 - PowerSeries.X ^ 2)⁻¹ *
            ((1 - PowerSeries.X ^ (n - 1)) * (1 - PowerSeries.X ^ (n + 1))⁻¹ -
              PowerSeries.C (1 - 2 / ((n : ℝ) + 1))))
        = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
            ((1 - PowerSeries.X ^ (n + 1)) * (1 - PowerSeries.X ^ (n + 1))⁻¹) * (1 - PowerSeries.X ^ (n - 1)) -
          ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
            ((1 - PowerSeries.C (2 / ((n : ℝ) + 1))) * (1 - PowerSeries.X ^ (n + 1))) := by
          rw [map_sub, map_one]; ring
      _ = (1 - PowerSeries.X ^ (n - 1)) -
            (1 - PowerSeries.C (2 / ((n : ℝ) + 1))) * (1 - PowerSeries.X ^ (n + 1)) := by
          rw [hinv2, hinvN, one_mul, one_mul, one_mul]
      _ = PowerSeries.C (2 / ((n : ℝ) + 1)) * (1 - PowerSeries.X ^ (n + 1)) -
            (1 - PowerSeries.X ^ 2) * PowerSeries.X ^ (n - 1) := by rw [hexp]; ring
      _ = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
            (PowerSeries.C (2 / ((n : ℝ) + 1)) * (1 - PowerSeries.X ^ (n + 1))) -
          ((1 - PowerSeries.X ^ (n + 1)) * (1 - PowerSeries.X ^ (n + 1))⁻¹) *
            ((1 - PowerSeries.X ^ 2) * PowerSeries.X ^ (n - 1)) := by rw [hinv2, hinvN, one_mul, one_mul]
      _ = (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ (n + 1)) *
            (PowerSeries.C (2 / ((n : ℝ) + 1)) * (1 - PowerSeries.X ^ 2)⁻¹ -
              PowerSeries.X ^ (n - 1) * (1 - PowerSeries.X ^ (n + 1))⁻¹) := by ring
  have hnonneg : ∀ m : ℕ, m ≤ n + 1 - 3 → 0 ≤ PowerSeries.coeff m (separatingSeries T) := by
    intro m hm
    rw [hH_eq, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega),
      sub_zero, coeff_inv_one_sub_X_sq m]
    split_ifs <;> positivity
  obtain ⟨hfree, hcop⟩ := (separating_series_criterion_finite T hLor huc (show 3 ≤ T.d by change 3 ≤ n; omega) hk1 (n + 1) (by omega) hord).2 hnonneg
  exact ⟨hfree, hcop, (thin_of_projective_free_product T hn_odd hn5 _ _ _ _ hδ hfree).2⟩

/-- Row 8 of Table 2: `N2(2, n - 1, n)` (`n ≥ 5` odd) in its spectral dual orientation,
projective free product `ℤ/2ℤ * ℤ/nℤ`, and thin. -/
theorem theorem_B_N2_2 {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    let h : (FMSParam.N2 2 (n - 1) n).Admissible := by
      refine ⟨hn_odd, hn5, by omega, dvd_refl _, by decide, by omega, ?_⟩
      rw [show n - 1 + 1 = n by omega, Nat.coprime_two_left]
      exact hn_odd
    let T := FMSParam.toTriple h
    let Td := T.dual (FMSParam.toTriple_admissible h)
    IsFreePair (projectiveAction Td.system.U) (projectiveAction Td.system.B) ∧
    Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod n))) ≃*
      ↥(Subgroup.zpowers (projectiveAction Td.system.U) ⊔
        Subgroup.zpowers (projectiveAction Td.system.B))) ∧
    HGM.CompanionCoordinates.Thin T (FMSParam.N2 2 (n - 1) n).pInt (FMSParam.N2 2 (n - 1) n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  intro h T Td
  obtain ⟨hLor, hδ, _⟩ := FMSParam.lorentzian_and_zariski_dense h
  have hLor_d : Td.Lorentzian := (dual_lorentzian_iff T (FMSParam.toTriple_admissible h) hn_odd).mpr hLor
  have hδ_d : 2 < |Td.traceDifference| := by
    rw [dual_traceDifference T (FMSParam.toTriple_admissible h) hn_odd]; exact hδ
  have huc_d : Td.UnitCircle := dual_unitCircle T (FMSParam.toTriple_admissible h) (FMSParam.toTriple_unitCircle h)
  have hk1_d : Td.kappa1 = 3 := by
    rw [HGM.Triple.dual_kappa1, FMSParam.toTriple_kappa2]; rfl
  have hk2_d : Td.kappa2 = 1 := by
    rw [HGM.Triple.dual_kappa2, FMSParam.toTriple_kappa1]; rfl
  have hℓ : (n - 1) / (n - 1) = 1 := Nat.div_self (by omega)
  have hp_orig : (FMSParam.N2 2 (n - 1) n).pInt = geomSum n := by
    simp [FMSParam.pInt, hℓ, geomSum_eq_blockGeomSum, show n - 1 + 1 = n by omega]
  have hq_orig : (FMSParam.N2 2 (n - 1) n).qInt = geomSum (n - 2) := by
    simp [FMSParam.qInt, hℓ, show ¬ Even (1 : ℕ) by decide, show Even (2 : ℕ) from ⟨1, rfl⟩,
      altSum, blockGeomSum, show n - 1 + 1 - 2 = n - 2 by omega]
  have hpd_neg : Td.p.poly.comp (-X) = (geomSum (n - 2)).map (Int.castRingHom ℝ) := by
    have : Td.p.poly.comp (-X) = T.q.poly := HGM.CorePoly.vee_vee_poly T.q
    rw [this, ← FMSParam.toTriple_q_map h, hq_orig]
  have hqd_neg : Td.q.poly.comp (-X) = (geomSum n).map (Int.castRingHom ℝ) := by
    have : Td.q.poly.comp (-X) = T.p.poly := HGM.CorePoly.vee_vee_poly T.p
    rw [this, ← FMSParam.toTriple_p_map h, hp_orig]
  have hpd_mul : (1 - X : ℝ[X]) * Td.p.poly.comp (-X) = 1 - X ^ (n - 2) := by
    rw [hpd_neg]
    have hZ := X_sub_one_mul_geomSum (n - 2)
    have hR := congrArg (Polynomial.map (Int.castRingHom ℝ)) hZ
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_pow] at hR
    linear_combination -hR
  have hqd_mul : (1 - X : ℝ[X]) * Td.q.poly.comp (-X) = 1 - X ^ n := by
    rw [hqd_neg]
    have hZ := X_sub_one_mul_geomSum n
    have hR := congrArg (Polynomial.map (Int.castRingHom ℝ)) hZ
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_pow] at hR
    linear_combination -hR
  have hord : orderOf Td.system.X = n := by
    have hdel : Td.delta = 1 - X ^ n := by
      rw [delta_eq_one_sub_X_pow_mul_q_comp_neg, hk2_d, pow_one, hqd_mul]
    apply orderOf_X_eq_of_root Td hn_odd n (by omega)
    · refine ⟨-1, ?_⟩; rw [hdel]; ring
    · rw [hdel, map_sub, map_one, map_pow, Polynomial.aeval_X,
        exp_two_pi_I_div_pow_self (by omega : 1 ≤ n), sub_self]
  have h2lam : 2 * canonicalLambda Td = 1 := by
    unfold canonicalLambda
    have hn2_odd : Odd (n - 2) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
    have hpd1 : Td.p.poly.eval 1 = 1 := by
      change (T.q.poly.comp (-X)).eval 1 = 1
      rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, ← FMSParam.toTriple_q_map h,
        hq_orig, eval_map_int_neg_one, geomSum_eq_blockGeomSum,
        eval_neg_one_blockGeomSum, if_neg (by decide), if_neg (Nat.not_even_iff_odd.mpr hn2_odd)]
      simp
    have hqd1 : Td.q.poly.eval 1 = 1 := by
      change (T.p.poly.comp (-X)).eval 1 = 1
      rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, ← FMSParam.toTriple_p_map h,
        hp_orig, eval_map_int_neg_one, geomSum_eq_blockGeomSum,
        eval_neg_one_blockGeomSum, if_neg (by decide), if_neg (Nat.not_even_iff_odd.mpr hn_odd)]
      simp
    have hgd1 : Td.g.eval 1 = 2 := by
      change ((X + 1 : ℝ[X]) ^ Td.kappa2 * Td.q.poly).eval 1 = 2
      rw [hk2_d, pow_one, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, hqd1]; norm_num
    rw [hpd1, hgd1]; norm_num
  have hH_eq : separatingSeries Td =
      -(PowerSeries.X ^ (n - 2) * (1 - PowerSeries.X ^ n : PowerSeries ℝ)⁻¹) := by
    have h0 := separatingSeries_eq_inv_one_sub_sq_mul Td hn_odd hk1_d (by omega)
      (1 - X ^ (n - 2)) (1 - X ^ n)
      (by
        rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow,
          if_neg (by omega : (0 : ℕ) ≠ n)]
        norm_num)
      (by
        rw [hk2_d, show 1 - 1 = 0 by rfl, pow_zero, one_mul]
        calc (1 - X ^ n) * Td.p.poly.comp (-X)
            = ((1 - X) * Td.q.poly.comp (-X)) * Td.p.poly.comp (-X) := by rw [hqd_mul]
          _ = ((1 - X) * Td.p.poly.comp (-X)) * Td.q.poly.comp (-X) := by ring
          _ = (1 - X ^ (n - 2)) * Td.q.poly.comp (-X) := by rw [hpd_mul])
    rw [h0, h2lam]
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
    have hU : IsUnit ((1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ n : PowerSeries ℝ)) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, map_sub, map_sub, map_one, map_pow,
        map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : n ≠ 0)]
      norm_num
    apply hU.mul_left_cancel
    have hinv2 : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hinvN : (1 - PowerSeries.X ^ n : PowerSeries ℝ) * (1 - PowerSeries.X ^ n : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by
        rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]; norm_num)
    have hexp : (PowerSeries.X : PowerSeries ℝ) ^ n = PowerSeries.X ^ (n - 2) * PowerSeries.X ^ 2 := by
      rw [← pow_add, show n - 2 + 2 = n by omega]
    calc (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ n) *
          ((1 - PowerSeries.X ^ 2)⁻¹ *
            ((1 - PowerSeries.X ^ (n - 2)) * (1 - PowerSeries.X ^ n)⁻¹ - PowerSeries.C (1 : ℝ)))
        = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
            ((1 - PowerSeries.X ^ n) * (1 - PowerSeries.X ^ n)⁻¹) * (1 - PowerSeries.X ^ (n - 2)) -
          ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) * (1 - PowerSeries.X ^ n) := by
          rw [map_one]; ring
      _ = (1 - PowerSeries.X ^ (n - 2)) - (1 - PowerSeries.X ^ n) := by
          rw [hinv2, hinvN, one_mul, one_mul, one_mul]
      _ = -((1 - PowerSeries.X ^ 2) * PowerSeries.X ^ (n - 2)) := by rw [hexp]; ring
      _ = -(((1 - PowerSeries.X ^ n) * (1 - PowerSeries.X ^ n)⁻¹) *
            ((1 - PowerSeries.X ^ 2) * PowerSeries.X ^ (n - 2))) := by rw [hinvN, one_mul]
      _ = (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ n) *
            -(PowerSeries.X ^ (n - 2) * (1 - PowerSeries.X ^ n)⁻¹) := by ring
  have hnonneg : ∀ m : ℕ, m ≤ n - 3 → 0 ≤ PowerSeries.coeff m (separatingSeries Td) := by
    intro m hm
    rw [hH_eq, map_neg, PowerSeries.coeff_X_pow_mul', if_neg (by omega), neg_zero]
  obtain ⟨hfree, hcop⟩ := (separating_series_criterion_finite Td hLor_d huc_d (show 3 ≤ Td.d by change 3 ≤ n; omega) hk1_d n (by omega) hord).2 hnonneg
  have hthin_d := (thin_of_projective_free_product Td hn_odd hn5 _ _
    (T.dual_p_map_int (FMSParam.toTriple_admissible h) _ (FMSParam.toTriple_q_map h))
    (T.dual_q_map_int (FMSParam.toTriple_admissible h) _ (FMSParam.toTriple_p_map h))
    hδ_d hfree).2
  have hthin : HGM.CompanionCoordinates.Thin T (FMSParam.N2 2 (n - 1) n).pInt
      (FMSParam.N2 2 (n - 1) n).qInt (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) :=
    (T.dual_thin_iff (FMSParam.toTriple_admissible h) _ _
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)).mpr hthin_d
  exact ⟨hfree, hcop, hthin⟩

/-- **Theorem B (`thm:eight-families`)**:
For every odd `n ≥ 5`, all eight infinite subfamilies of Table 2 satisfy the exact projective
free-product presentations `ℤ/2ℤ * ℤ` (first two rows) and `ℤ/2ℤ * ℤ/Mℤ` (remaining six rows),
and every one of them is thin. -/
theorem theorem_E_eight_families {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    (let h : (FMSParam.M3 1 n).Admissible := ⟨hn_odd, hn5, le_rfl, by omega, ⟨0, rfl⟩⟩;
      let T := FMSParam.toTriple h;
      IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
      Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
        ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
          Subgroup.zpowers (projectiveAction T.system.B))) ∧
      HGM.CompanionCoordinates.Thin T _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (let h : (FMSParam.N4 1 (n - 2) n).Admissible :=
        ⟨hn_odd, hn5, by omega, dvd_refl _, le_rfl, by omega, Nat.coprime_one_left _⟩;
      let T := FMSParam.toTriple h;
      IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
      Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
        ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
          Subgroup.zpowers (projectiveAction T.system.B))) ∧
      HGM.CompanionCoordinates.Thin T _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (let h : (FMSParam.M2 1 n).Admissible := ⟨hn_odd, hn5, le_rfl, by omega, by simp⟩;
      let T := FMSParam.toTriple h;
      IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
      Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n - 2)))) ≃*
        ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
          Subgroup.zpowers (projectiveAction T.system.B))) ∧
      HGM.CompanionCoordinates.Thin T _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (let h : (FMSParam.M2 2 n).Admissible := (by
        refine ⟨hn_odd, hn5, by decide, by omega, ?_⟩
        have hn1_ev : Even (n - 1) := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
        rw [Nat.gcd_eq_left (even_iff_two_dvd.mp hn1_ev)]; exact ⟨0, rfl⟩);
      let T := FMSParam.toTriple h;
      IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
      Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n - 2)))) ≃*
        ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
          Subgroup.zpowers (projectiveAction T.system.B))) ∧
      HGM.CompanionCoordinates.Thin T _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (let h : (FMSParam.N3 1 (n - 1) n).Admissible :=
        ⟨hn_odd, hn5, by omega, dvd_refl _, le_rfl, by omega, Nat.coprime_one_left _⟩;
      let T := FMSParam.toTriple h;
      IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
      Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n)))) ≃*
        ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
          Subgroup.zpowers (projectiveAction T.system.B))) ∧
      HGM.CompanionCoordinates.Thin T _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (let h : (FMSParam.N3 2 (n - 1) n).Admissible := (by
        refine ⟨hn_odd, hn5, by omega, dvd_refl _, by decide, by omega, ?_⟩
        rw [show n - 1 + 1 = n by omega, Nat.coprime_two_left]; exact hn_odd);
      let T := FMSParam.toTriple h;
      IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
      Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n)))) ≃*
        ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
          Subgroup.zpowers (projectiveAction T.system.B))) ∧
      HGM.CompanionCoordinates.Thin T _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (let h : (FMSParam.N3 1 ((n - 1) / 2) n).Admissible := (by
        refine ⟨hn_odd, hn5, by omega, ?_, le_rfl, by omega, Nat.coprime_one_left _⟩
        obtain ⟨a, rfl⟩ := hn_odd; exact ⟨2, by omega⟩);
      let T := FMSParam.toTriple h;
      IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
      Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (n + 1)))) ≃*
        ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
          Subgroup.zpowers (projectiveAction T.system.B))) ∧
      HGM.CompanionCoordinates.Thin T _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (let h : (FMSParam.N2 2 (n - 1) n).Admissible := (by
        refine ⟨hn_odd, hn5, by omega, dvd_refl _, by decide, by omega, ?_⟩
        rw [show n - 1 + 1 = n by omega, Nat.coprime_two_left]; exact hn_odd);
      let T := FMSParam.toTriple h;
      let Td := T.dual (FMSParam.toTriple_admissible h);
      IsFreePair (projectiveAction Td.system.U) (projectiveAction Td.system.B) ∧
      Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod n))) ≃*
        ↥(Subgroup.zpowers (projectiveAction Td.system.U) ⊔
          Subgroup.zpowers (projectiveAction Td.system.B))) ∧
      HGM.CompanionCoordinates.Thin T _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) :=
  ⟨theorem_B_M3_1 hn_odd hn5, theorem_B_N4_1 hn_odd hn5, theorem_B_M2_1 hn_odd hn5,
   theorem_B_M2_2 hn_odd hn5, theorem_B_N3_1 hn_odd hn5, theorem_B_N3_2 hn_odd hn5,
   theorem_B_N3_half hn_odd hn5, theorem_B_N2_2 hn_odd hn5⟩

/-! ### 8. Proposition 4.5 (`prop:low-rank-separators`): Low-rank separating-series certificates -/

/-- **Proposition 4.5(i), proper part**: `M3(j, n)` for odd `n ∈ {5, 7, 9}` (`n ≤ 9`) and proper
odd `j < n - 2` satisfies Theorem 4.4 in its dual orientation and is thin. -/
theorem prop_4_6_M3_proper {j n : ℕ} (h : (FMSParam.M3 j n).Admissible)
    (hn9 : n ≤ 9) (hj_lt : j < n - 2) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M3 j n).pInt (FMSParam.M3 j n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  have ⟨hn_odd, hn5, hj1, _, hj_odd⟩ := h
  let T := FMSParam.toTriple h
  let Td := T.dual (FMSParam.toTriple_admissible h)
  obtain ⟨hLor, hδ, _⟩ := FMSParam.lorentzian_and_zariski_dense h
  have hLor_d : Td.Lorentzian := (dual_lorentzian_iff T (FMSParam.toTriple_admissible h) hn_odd).mpr hLor
  have hδ_d : 2 < |Td.traceDifference| := by
    rw [dual_traceDifference T (FMSParam.toTriple_admissible h) hn_odd]; exact hδ
  have huc_d := dual_unitCircle T (FMSParam.toTriple_admissible h) (FMSParam.toTriple_unitCircle h)
  have hk1_d : Td.kappa1 = 3 := by rw [HGM.Triple.dual_kappa1, FMSParam.toTriple_kappa2]; rfl
  have hk2_d : Td.kappa2 = 3 := by rw [HGM.Triple.dual_kappa2, FMSParam.toTriple_kappa1]; rfl
  set m := n - 2 with hm_def
  have hm_odd : Odd m := by obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a - 1, by omega⟩
  have hmj_ev : Even (m - j) := by
    obtain ⟨a, ha⟩ := hm_odd; obtain ⟨b, hb⟩ := hj_odd; exact ⟨a - b, by omega⟩
  set s := (m - j) / 2 with hs_def
  have h2s : 2 * s = m - j := by obtain ⟨a, ha⟩ := hmj_ev; omega
  have hpd_neg : Td.p.poly.comp (-X) = (altSum m).map (Int.castRingHom ℝ) := by
    have : Td.p.poly.comp (-X) = T.q.poly := HGM.CorePoly.vee_vee_poly T.q
    rw [this, ← FMSParam.toTriple_q_map h]; rfl
  have hqd_neg : Td.q.poly.comp (-X) =
      (geomSum j).map (Int.castRingHom ℝ) * (X ^ (m - j) + 1) := by
    have : Td.q.poly.comp (-X) = T.p.poly := HGM.CorePoly.vee_vee_poly T.p
    rw [this, ← FMSParam.toTriple_p_map h]
    simp [FMSParam.pInt, if_pos hj_lt, ← hm_def]
  have hpd_mul : (1 + X : ℝ[X]) * Td.p.poly.comp (-X) = 1 + X ^ m := by
    rw [hpd_neg]
    have hZ := X_add_one_mul_altSum hm_odd
    have hR := congrArg (Polynomial.map (Int.castRingHom ℝ)) hZ
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_pow] at hR
    linear_combination hR
  have hgj_mul : (1 - X : ℝ[X]) * (geomSum j).map (Int.castRingHom ℝ) = 1 - X ^ j := by
    have hZ := X_sub_one_mul_geomSum j
    have hR := congrArg (Polynomial.map (Int.castRingHom ℝ)) hZ
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_pow] at hR
    linear_combination -hR
  have hev_mul : (1 - X ^ 2 : ℝ[X]) * (evenGeomSum s).map (Int.castRingHom ℝ) = 1 - X ^ (m - j) := by
    have hZ := X_sq_sub_one_mul_evenGeomSum s
    rw [h2s] at hZ
    have hR := congrArg (Polynomial.map (Int.castRingHom ℝ)) hZ
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] at hR
    linear_combination -hR
  have h2lam : 2 * canonicalLambda Td = (m : ℝ) / 8 := by
    unfold canonicalLambda
    have hpd1 : Td.p.poly.eval 1 = (m : ℝ) := by
      change (T.q.poly.comp (-X)).eval 1 = _
      rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, ← FMSParam.toTriple_q_map h]
      change ((altSum m).map (Int.castRingHom ℝ)).eval (-1) = _
      rw [eval_map_int_neg_one, altSum_eq_blockAltSum,
        eval_neg_one_blockAltSum (show Odd 1 from ⟨0, rfl⟩) hm_odd]; simp
    have hqd1 : Td.q.poly.eval 1 = 2 := by
      change (T.p.poly.comp (-X)).eval 1 = 2
      rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, ← FMSParam.toTriple_p_map h]
      simp only [FMSParam.pInt, if_pos hj_lt, ← hm_def, Polynomial.map_mul, Polynomial.map_add,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        hmj_ev.neg_one_pow]
      rw [eval_map_int_neg_one, geomSum_eq_blockGeomSum,
        eval_neg_one_blockGeomSum, if_neg (by decide), if_neg (Nat.not_even_iff_odd.mpr hj_odd)]
      norm_num
    have hgd1 : Td.g.eval 1 = 16 := by
      change ((X + 1 : ℝ[X]) ^ Td.kappa2 * Td.q.poly).eval 1 = 16
      rw [hk2_d, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, hqd1]; norm_num
    rw [hpd1, hgd1]; ring
  have hH_eq : separatingSeries Td =
      (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ *
        (((1 + PowerSeries.X ^ m : PowerSeries ℝ) *
          (((evenGeomSum s).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ)) *
          ((1 - PowerSeries.X ^ j : PowerSeries ℝ)⁻¹ *
            (1 - PowerSeries.X ^ (2 * (m - j)) : PowerSeries ℝ)⁻¹) -
          PowerSeries.C ((m : ℝ) / 8)) := by
    have h0 := separatingSeries_eq_inv_one_sub_sq_mul Td hn_odd hk1_d (by omega)
      ((1 + X ^ m) * (evenGeomSum s).map (Int.castRingHom ℝ))
      ((1 - X ^ j) * (1 - X ^ (2 * (m - j))))
      (by
        rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_sub,
          Polynomial.coeff_one_zero, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
          if_neg (by omega : (0 : ℕ) ≠ j), if_neg (by omega : (0 : ℕ) ≠ 2 * (m - j))]
        norm_num)
      (by
        rw [hk2_d, hqd_neg]
        have hfac : (1 - X ^ (2 * (m - j)) : ℝ[X]) = (1 - X ^ (m - j)) * (1 + X ^ (m - j)) := by
          rw [mul_comm 2 (m - j), pow_mul]; ring
        calc (1 - X ^ j) * (1 - X ^ (2 * (m - j))) * Td.p.poly.comp (-X)
            = ((1 - X) * (geomSum j).map (Int.castRingHom ℝ)) *
                (((1 - X ^ 2) * (evenGeomSum s).map (Int.castRingHom ℝ)) * (1 + X ^ (m - j))) *
                Td.p.poly.comp (-X) := by rw [hfac, hgj_mul, hev_mul]
          _ = ((1 + X) * Td.p.poly.comp (-X)) * (evenGeomSum s).map (Int.castRingHom ℝ) *
                ((1 - X) ^ (3 - 1) * ((geomSum j).map (Int.castRingHom ℝ) * (X ^ (m - j) + 1))) := by ring
          _ = (1 + X ^ m) * (evenGeomSum s).map (Int.castRingHom ℝ) *
                ((1 - X) ^ (3 - 1) * ((geomSum j).map (Int.castRingHom ℝ) * (X ^ (m - j) + 1))) := by
              rw [hpd_mul])
    rw [h0, h2lam]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X]
    rw [inv_mul_powerSeries
        (by rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]; norm_num)
        (by rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]; norm_num)]
  have hnonneg : ∀ k : ℕ, 0 ≤ PowerSeries.coeff k (separatingSeries Td) := by
    rw [hH_eq]
    apply coeff_nonneg_inv_one_sub_sq_mul_sub_const
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_add, map_one, map_pow,
        PowerSeries.constantCoeff_X, zero_pow (by omega : m ≠ 0), add_zero,
        constantCoeff_inv_one_sub_X_pow (by omega : 1 ≤ j),
        constantCoeff_inv_one_sub_X_pow (by omega : 1 ≤ 2 * (m - j)), mul_one,
        Polynomial.constantCoeff_coe, Polynomial.coeff_map, evenGeomSum_eq_blockGeomSum,
        coeff_blockGeomSum 2 s (by decide),
        if_pos (show 2 ∣ (0 : ℕ) ∧ 0 / 2 < s from ⟨dvd_zero 2, by omega⟩)]
    · exact coeff_nonneg_mul
        (coeff_nonneg_mul (coeff_nonneg_one_add_X_pow m) (coeff_nonneg_evenGeomSum s))
        (coeff_nonneg_mul (coeff_nonneg_inv_one_sub_X_pow (by omega : 1 ≤ j))
          (coeff_nonneg_inv_one_sub_X_pow (by omega : 1 ≤ 2 * (m - j))))
    · have : (m : ℝ) ≤ 7 := by exact_mod_cast (show m ≤ 7 by omega)
      linarith
  obtain ⟨hfree, _⟩ := (separating_series_criterion_infinite Td hLor_d huc_d (show 3 ≤ Td.d by change 3 ≤ n; omega) hk1_d hk2_d).2 hnonneg
  have hthin_d := (thin_of_projective_free_product Td hn_odd hn5 _ _
    (T.dual_p_map_int (FMSParam.toTriple_admissible h) _ (FMSParam.toTriple_q_map h))
    (T.dual_q_map_int (FMSParam.toTriple_admissible h) _ (FMSParam.toTriple_p_map h))
    hδ_d hfree).2
  exact (T.dual_thin_iff (FMSParam.toTriple_admissible h) _ _
    (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)).mpr hthin_d

/-- **Proposition 4.5(ii)**: `N4(j, k, n)` with `n ≥ 5` whenever `L = ℓ * (k + 1) ≤ 8` satisfies
Theorem 4.4 and is thin. -/
theorem prop_4_6_N4_L_le_8 {j k n : ℕ} (h : (FMSParam.N4 j k n).Admissible)
    (hL8 : ((n - 2) / k) * (k + 1) ≤ 8) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N4 j k n).pInt (FMSParam.N4 j k n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  have ⟨hn_odd, hn5, hk1_pos, hk_dvd, hj1, hjk, hcop⟩ := h
  let T := FMSParam.toTriple h
  obtain ⟨hLor, hδ, _⟩ := FMSParam.lorentzian_and_zariski_dense h
  have huc := FMSParam.toTriple_unitCircle h
  have hk1 : T.kappa1 = 3 := FMSParam.toTriple_kappa1 h
  have hk2 : T.kappa2 = 3 := FMSParam.toTriple_kappa2 h
  set ℓ := (n - 2) / k with hℓ_def
  have hℓk : ℓ * k = n - 2 := Nat.div_mul_cancel hk_dvd
  have hn2_odd : Odd (n - 2) := by obtain ⟨r, rfl⟩ := hn_odd; exact ⟨r - 1, by omega⟩
  have hℓ_odd : Odd ℓ := by
    rcases Nat.even_or_odd ℓ with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hn2_odd) (hℓk ▸ hev.mul_right k)
    · exact hod
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hn2_odd) (hℓk ▸ hev.mul_left ℓ)
    · exact hod
  have hj_odd : Odd j := by
    rcases Nat.even_or_odd j with hev | hod
    · exfalso
      have h2d : 2 ∣ Nat.gcd j (k + 1) :=
        Nat.dvd_gcd (even_iff_two_dvd.mp hev)
          (even_iff_two_dvd.mp (by obtain ⟨r, rfl⟩ := hk_odd; exact ⟨r + 1, by omega⟩))
      rw [hcop.gcd_eq_one] at h2d; omega
    · exact hod
  set a := ℓ * j with ha_def
  set b := ℓ * (k + 1 - j) with hb_def
  have ha_odd : Odd a := hℓ_odd.mul hj_odd
  have hb_odd : Odd b := hℓ_odd.mul (by
    obtain ⟨r, rfl⟩ := hk_odd; obtain ⟨s, rfl⟩ := hj_odd; exact ⟨r - s, by omega⟩)
  have hab : a + b = ℓ * (k + 1) := by
    dsimp only [a, b]; rw [← mul_add, show j + (k + 1 - j) = k + 1 by omega]
  have hab_ev : Even (a + b) := ha_odd.add_odd hb_odd
  have ha_pos : 1 ≤ a := Nat.mul_pos (by obtain ⟨r, hr⟩ := hℓ_odd; omega) (by omega)
  have hb_pos : 1 ≤ b := Nat.mul_pos (by obtain ⟨r, hr⟩ := hℓ_odd; omega) (by omega)
  have hneg_odd : ∀ {m : ℕ}, Odd m → (-X : ℤ[X]) ^ m = -X ^ m := fun hm => by
    rw [neg_pow, hm.neg_one_pow, neg_one_mul]
  have hneg_ev : ∀ {m : ℕ}, Even m → (-X : ℤ[X]) ^ m = X ^ m := fun hm => by
    rw [neg_pow, hm.neg_one_pow, one_mul]
  -- Cleared-denominator identities for `p(-X)` and `q(-X)` from `N4_fInt_mul` / `N4_gInt_mul`:
  have hp_mul : (1 + X ^ ℓ) * (1 + X) * T.p.poly.comp (-X) = (1 + X ^ a) * (1 + X ^ b) := by
    have hZ := congrArg (fun P => P.comp (-X)) (FMSParam.N4_fInt_mul j k n)
    dsimp only at hZ
    rw [← hℓ_def, ← ha_def, ← hb_def] at hZ
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.one_comp, hneg_odd hℓ_odd, hneg_odd ha_odd,
      hneg_odd hb_odd] at hZ
    have hR := congrArg (Polynomial.map (Int.castRingHom ℝ)) hZ
    have hfm : ((FMSParam.N4 j k n).fInt.comp (-X)).map (Int.castRingHom ℝ) =
        (-X - 1) ^ 3 * T.p.poly.comp (-X) := by
      rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, ← FMSParam.toTriple_f_eq_map h]
      change (((X - 1) ^ T.kappa1 * T.p.poly).comp (-X)) = _
      rw [hk1, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.one_comp]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, hfm] at hR
    have hne : ((1 + X : ℝ[X]) ^ 2) ≠ 0 := by
      intro h0; have := congrArg (fun P => P.eval 0) h0; simp at this
    apply mul_left_cancel₀ hne
    have h1 : ((-X - 1 : ℝ[X]) ^ 3) = -(1 + X) ^ 2 * (1 + X) := by ring
    have h2 : ((-X - 1 : ℝ[X]) ^ 2) = (1 + X) ^ 2 := by ring
    rw [h1, h2] at hR
    linear_combination hR
  have hq_mul : (1 + X ^ ℓ) * (1 - X) * T.q.poly.comp (-X) = 1 - X ^ (a + b) := by
    have hZ := congrArg (fun P => P.comp (-X)) (FMSParam.N4_gInt_mul h)
    dsimp only at hZ
    rw [← hℓ_def, ← hab] at hZ
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.one_comp, hneg_odd hℓ_odd, hneg_ev hab_ev] at hZ
    have hR := congrArg (Polynomial.map (Int.castRingHom ℝ)) hZ
    have hgm : ((FMSParam.N4 j k n).gInt.comp (-X)).map (Int.castRingHom ℝ) =
        (-X + 1) ^ 3 * T.q.poly.comp (-X) := by
      rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, ← FMSParam.toTriple_g_eq_map h]
      change (((X + 1) ^ T.kappa2 * T.q.poly).comp (-X)) = _
      rw [hk2, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.one_comp]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_neg,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, hgm] at hR
    have hne : ((1 - X : ℝ[X]) ^ 2) ≠ 0 := by
      intro h0; have := congrArg (fun P => P.eval 0) h0; simp at this
    apply mul_left_cancel₀ hne
    have h1 : ((-X + 1 : ℝ[X]) ^ 3) = (1 - X) ^ 2 * (1 - X) := by ring
    have h2 : ((-X + 1 : ℝ[X]) ^ 2) = (1 - X) ^ 2 := by ring
    rw [h1, h2] at hR
    linear_combination -hR
  have h2lam : 2 * canonicalLambda T = ((a : ℝ) * (b : ℝ)) / (2 * ((a : ℝ) + (b : ℝ))) := by
    unfold canonicalLambda
    have hp1 : T.p.poly.eval 1 = (j : ℝ) * (b : ℝ) := by
      rw [← FMSParam.toTriple_p_map h]
      simp only [FMSParam.pInt, Polynomial.map_mul, Polynomial.eval_mul, eval_map_int_one,
        geomSum_eq_blockGeomSum, eval_one_blockGeomSum, ← hℓ_def, ← hb_def]
      simp
    have hq1 : T.q.poly.eval 1 = ((k : ℝ) + 1) / 2 := by
      rw [← FMSParam.toTriple_q_map h]
      simp only [FMSParam.qInt, Polynomial.map_mul, Polynomial.eval_mul, eval_map_int_one,
        altSum_eq_blockAltSum, eval_one_blockAltSum hℓ_odd,
        eval_one_blockGeomSum, ← hℓ_def]
      have h2k : 2 * ((k + 1) / 2) = k + 1 := by obtain ⟨r, rfl⟩ := hk_odd; omega
      have hcast : (2 : ℝ) * (((k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) + 1 := by
        have : ((2 * ((k + 1) / 2) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast h2k
        rw [Nat.cast_mul, Nat.cast_add] at this; simpa using this
      simp only [Int.cast_one, Int.cast_natCast, one_mul]; linarith
    have hg1 : T.g.eval 1 = 4 * ((k : ℝ) + 1) := by
      change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 = _
      rw [hk2, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, hq1]; ring
    rw [hp1, hg1]
    have haR : (a : ℝ) = (ℓ : ℝ) * (j : ℝ) := by exact_mod_cast ha_def
    have habR : (a : ℝ) + (b : ℝ) = (ℓ : ℝ) * ((k : ℝ) + 1) := by
      have : ((a + b : ℕ) : ℝ) = ((ℓ * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hab
      simpa [Nat.cast_add, Nat.cast_mul] using this
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by obtain ⟨r, hr⟩ := hℓ_odd; omega)
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [habR, haR]; field_simp [hℓ_ne, hk_ne]; ring
  have hH_eq : separatingSeries T =
      (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ *
        (((1 + PowerSeries.X ^ a : PowerSeries ℝ) * (1 + PowerSeries.X ^ b : PowerSeries ℝ)) *
          ((1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ * (1 - PowerSeries.X ^ (a + b) : PowerSeries ℝ)⁻¹) -
          PowerSeries.C (((a : ℝ) * (b : ℝ)) / (2 * ((a : ℝ) + (b : ℝ))))) := by
    have h0 := separatingSeries_eq_inv_one_sub_sq_mul T hn_odd hk1 (by omega)
      ((1 + X ^ a) * (1 + X ^ b)) ((1 - X ^ 2) * (1 - X ^ (a + b)))
      (by
        rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_sub,
          Polynomial.coeff_one_zero, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
          if_neg (by decide : (0 : ℕ) ≠ 2), if_neg (by omega : (0 : ℕ) ≠ a + b)]
        norm_num)
      (by
        rw [hk2]
        have hne : (1 + X ^ ℓ : ℝ[X]) ≠ 0 := by
          intro h0; have := congrArg (fun P => P.eval 0) h0
          simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_zero,
            zero_pow (by obtain ⟨r, hr⟩ := hℓ_odd; omega : ℓ ≠ 0)] at this
          norm_num at this
        apply mul_left_cancel₀ hne
        calc (1 + X ^ ℓ) * ((1 - X ^ 2) * (1 - X ^ (a + b)) * T.p.poly.comp (-X))
            = (1 - X) * (1 - X ^ (a + b)) * ((1 + X ^ ℓ) * (1 + X) * T.p.poly.comp (-X)) := by ring
          _ = (1 - X) * ((1 + X ^ ℓ) * (1 - X) * T.q.poly.comp (-X)) * ((1 + X ^ a) * (1 + X ^ b)) := by
              rw [hp_mul, hq_mul]
          _ = (1 + X ^ ℓ) * ((1 + X ^ a) * (1 + X ^ b) * ((1 - X) ^ (3 - 1) * T.q.poly.comp (-X))) := by ring)
    rw [h0, h2lam]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X]
    rw [inv_mul_powerSeries (by simp)
        (by rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)]; norm_num)]
  have hnonneg : ∀ m : ℕ, 0 ≤ PowerSeries.coeff m (separatingSeries T) := by
    rw [hH_eq]
    apply coeff_nonneg_inv_one_sub_sq_mul_sub_const
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_add, map_one, map_pow,
        PowerSeries.constantCoeff_X, zero_pow (by omega : a ≠ 0), zero_pow (by omega : b ≠ 0),
        add_zero,
        constantCoeff_inv_one_sub_X_pow (r := 2) (by norm_num),
        constantCoeff_inv_one_sub_X_pow (by omega : 1 ≤ a + b), mul_one]
    · exact coeff_nonneg_mul
        (coeff_nonneg_mul (coeff_nonneg_one_add_X_pow a) (coeff_nonneg_one_add_X_pow b))
        (coeff_nonneg_mul (coeff_nonneg_inv_one_sub_X_pow (r := 2) (by norm_num))
          (coeff_nonneg_inv_one_sub_X_pow (by omega : 1 ≤ a + b)))
    · have hab8 : (a : ℝ) + (b : ℝ) ≤ 8 := by
        have : a + b ≤ 8 := by rw [hab]; exact hL8
        exact_mod_cast this
      have hpos : (0 : ℝ) < 2 * ((a : ℝ) + (b : ℝ)) := by positivity
      rw [div_le_one hpos]
      nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]
  obtain ⟨hfree, _⟩ := (separating_series_criterion_infinite T hLor huc (show 3 ≤ T.d by change 3 ≤ n; omega) hk1 hk2).2 hnonneg
  exact (thin_of_projective_free_product T hn_odd hn5 _ _ _ _ hδ hfree).2

/-- Helper for finite Taylor certificate via polynomial truncation:
if `D * S = N` in `PowerSeries ℝ` (`D.coeff 0 = 1`) and `D * P - N = X^K * R` in `ℝ[X]`,
then `coeff m S = P.coeff m` for all `m < K`. -/
private theorem coeff_eq_poly_of_truncation {D N P R : ℝ[X]} {S : PowerSeries ℝ} {K : ℕ}
    (hD0 : D.coeff 0 = 1)
    (hDS : (D : PowerSeries ℝ) * S = (N : PowerSeries ℝ))
    (htrunc : D * P - N = X ^ K * R) (m : ℕ) (hm : m < K) :
    PowerSeries.coeff m S = P.coeff m := by
  have hD_unit : IsUnit (D : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, hD0]; exact isUnit_one
  have hS_eq : S = (P : PowerSeries ℝ) - PowerSeries.X ^ K * ((R : PowerSeries ℝ) * (D : PowerSeries ℝ)⁻¹) := by
    apply hD_unit.mul_left_cancel
    have hDinv : (D : PowerSeries ℝ) * (D : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by rw [Polynomial.constantCoeff_coe, hD0]; exact one_ne_zero)
    rw [hDS, mul_sub]
    have hterm : (D : PowerSeries ℝ) * (PowerSeries.X ^ K * ((R : PowerSeries ℝ) * (D : PowerSeries ℝ)⁻¹)) =
        ((X ^ K * R : ℝ[X]) : PowerSeries ℝ) := by
      calc _ = ((D : PowerSeries ℝ) * (D : PowerSeries ℝ)⁻¹) * (PowerSeries.X ^ K * (R : PowerSeries ℝ)) := by ring
        _ = ((X ^ K * R : ℝ[X]) : PowerSeries ℝ) := by
            rw [hDinv, one_mul, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    rw [hterm, ← htrunc, Polynomial.coe_sub, Polynomial.coe_mul]; ring
  rw [hS_eq, map_sub, Polynomial.coeff_coe, PowerSeries.coeff_X_pow_mul', if_neg (by omega), sub_zero]

/-- **Proposition 4.5(iii), first case**: `N3(3, 6, 7)` (`M = 14`) satisfies Theorem 4.4(b)
and is thin. -/
theorem prop_4_6_N3_3_6_7 :
    let h : (FMSParam.N3 3 6 7).Admissible :=
      ⟨⟨3, rfl⟩, by decide, by decide, dvd_refl _, by decide, by decide, by decide⟩
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N3 3 6 7).pInt (FMSParam.N3 3 6 7).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  intro h
  let T := FMSParam.toTriple h
  obtain ⟨hLor, hδ, _⟩ := FMSParam.lorentzian_and_zariski_dense h
  have huc := FMSParam.toTriple_unitCircle h
  have hk1 : T.kappa1 = 3 := FMSParam.toTriple_kappa1 h
  have hk2 : T.kappa2 = 1 := FMSParam.toTriple_kappa2 h
  have hord : orderOf T.system.X = 14 := orderOf_X_N3_max h
  have hp_eq : (FMSParam.N3 3 6 7).pInt = (1 + X + X ^ 2) * (1 + X ^ 2) := by
    simp [FMSParam.pInt, show ¬ Even (3 : ℕ) by decide, blockGeomSum, evenGeomSum, Finset.sum_range_succ]
  have hq_eq : (FMSParam.N3 3 6 7).qInt = geomSum 7 := by
    simp [FMSParam.qInt, geomSum_eq_blockGeomSum]
  have hp_neg : T.p.poly.comp (-X) = (1 - X + X ^ 2) * (1 + X ^ 2) := by
    rw [← FMSParam.toTriple_p_map h, hp_eq]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
      Polynomial.map_pow, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.one_comp,
      Polynomial.X_comp, Polynomial.pow_comp]
    ring
  have hq_mul : (1 + X : ℝ[X]) * T.q.poly.comp (-X) = 1 + X ^ 7 := by
    have hZ := X_sub_one_mul_geomSum 7
    have hR := congrArg (fun P => (P.map (Int.castRingHom ℝ)).comp (-X)) hZ
    dsimp only at hR
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp] at hR
    have hqm : T.q.poly = (geomSum 7).map (Int.castRingHom ℝ) := by
      rw [← FMSParam.toTriple_q_map h, hq_eq]
    rw [← hqm] at hR
    linear_combination -hR
  have h2lam : 2 * canonicalLambda T = 6 / 7 := by
    unfold canonicalLambda
    have hp1 : T.p.poly.eval 1 = 6 := by
      rw [← FMSParam.toTriple_p_map h, hp_eq]; simp; norm_num
    have hq1 : T.q.poly.eval 1 = 7 := by
      rw [← FMSParam.toTriple_q_map h, hq_eq, eval_map_int_one,
        geomSum_eq_blockGeomSum, eval_one_blockGeomSum]; norm_num
    have hg1 : T.g.eval 1 = 14 := by
      change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 = 14
      rw [hk2, pow_one, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, hq1]; norm_num
    rw [hp1, hg1]; norm_num
  -- `D * (7 * H) = N` with `D = (1 - X^2)(1 + X^7)`, `N = 1 + 7 X^2 + 7 X^3 + 7 X^5 - 6 X^7`:
  let D : ℝ[X] := (1 - X ^ 2) * (1 + X ^ 7)
  let N : ℝ[X] := 1 + C 7 * X ^ 2 + C 7 * X ^ 3 + C 7 * X ^ 5 - C 6 * X ^ 7
  let P : ℝ[X] := 1 + C 8 * X ^ 2 + C 7 * X ^ 3 + C 8 * X ^ 4 + C 14 * X ^ 5 +
    C 8 * X ^ 6 + C 7 * X ^ 7 + C 8 * X ^ 8 + X ^ 10
  let R : ℝ[X] := C 6 - C 7 * X ^ 2 - C 7 * X ^ 4 - C 7 * X ^ 5 - X ^ 7
  have hD0 : D.coeff 0 = 1 := by
    dsimp only [D]; rw [Polynomial.mul_coeff_zero]; simp
  have hDS : (D : PowerSeries ℝ) * (PowerSeries.C 7 * separatingSeries T) = (N : PowerSeries ℝ) := by
    have h0 := separatingSeries_eq_inv_one_sub_sq_mul T ⟨3, rfl⟩ hk1 (by omega)
      ((1 + X) * ((1 - X + X ^ 2) * (1 + X ^ 2))) (1 + X ^ 7)
      (by simp)
      (by
        rw [hk2, show 1 - 1 = 0 by rfl, pow_zero, one_mul, hp_neg]
        calc (1 + X ^ 7) * ((1 - X + X ^ 2) * (1 + X ^ 2))
            = ((1 + X) * T.q.poly.comp (-X)) * ((1 - X + X ^ 2) * (1 + X ^ 2)) := by rw [hq_mul]
          _ = _ := by ring)
    rw [h0, h2lam]
    have hinv2 : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hinv7 : (1 + PowerSeries.X ^ 7 : PowerSeries ℝ) * (1 + PowerSeries.X ^ 7 : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have h76 : PowerSeries.C (7 : ℝ) * PowerSeries.C (6 / 7 : ℝ) = PowerSeries.C 6 := by
      rw [← map_mul]; norm_num
    dsimp only [D, N]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C]
    calc (1 - PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 7) *
          (PowerSeries.C 7 * ((1 - PowerSeries.X ^ 2)⁻¹ *
            ((1 + PowerSeries.X) * ((1 - PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 2)) *
              (1 + PowerSeries.X ^ 7)⁻¹ - PowerSeries.C (6 / 7 : ℝ))))
        = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
            ((1 + PowerSeries.X ^ 7) * (1 + PowerSeries.X ^ 7)⁻¹) *
            (PowerSeries.C 7 * (1 + PowerSeries.X) *
              ((1 - PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 2))) -
          ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
            (PowerSeries.C 7 * PowerSeries.C (6 / 7 : ℝ) * (1 + PowerSeries.X ^ 7)) := by ring
      _ = PowerSeries.C 7 * (1 + PowerSeries.X) *
            ((1 - PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 2)) -
          PowerSeries.C 6 * (1 + PowerSeries.X ^ 7) := by rw [hinv2, hinv7, h76, one_mul, one_mul, one_mul]
      _ = _ := by simp only [map_ofNat]; ring
  have htrunc : D * P - N = X ^ 12 * R := by
    dsimp only [D, P, N, R]; simp only [map_ofNat]; ring
  have hnonneg : ∀ m : ℕ, m ≤ 14 - 3 → 0 ≤ PowerSeries.coeff m (separatingSeries T) := by
    intro m hm
    have hc := coeff_eq_poly_of_truncation hD0 hDS htrunc m (by omega)
    rw [PowerSeries.coeff_C_mul] at hc
    have hPm : 0 ≤ P.coeff m := by
      have hmon : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → 0 ≤ (C c * (X : ℝ[X]) ^ k).coeff m := fun c k hc => by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> linarith
      have hpow : ∀ k : ℕ, 0 ≤ ((X : ℝ[X]) ^ k).coeff m := fun k => by
        rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num
      have hone : 0 ≤ (1 : ℝ[X]).coeff m := by
        rw [Polynomial.coeff_one]; split_ifs <;> norm_num
      dsimp only [P]
      simp only [Polynomial.coeff_add]
      repeat' apply add_nonneg
      · exact hone
      · exact hmon 8 2 (by norm_num)
      · exact hmon 7 3 (by norm_num)
      · exact hmon 8 4 (by norm_num)
      · exact hmon 14 5 (by norm_num)
      · exact hmon 8 6 (by norm_num)
      · exact hmon 7 7 (by norm_num)
      · exact hmon 8 8 (by norm_num)
      · exact hpow 10
    linarith
  obtain ⟨hfree, _⟩ := (separating_series_criterion_finite T hLor huc (show 3 ≤ T.d by change 3 ≤ 7; decide) hk1 14 (by decide) hord).2 hnonneg
  exact (thin_of_projective_free_product T ⟨3, rfl⟩ (by decide) _ _ _ _ hδ hfree).2

/-- **Proposition 4.5(iii), second case**: `N3(1, 2, 7)` (`M = 18`) satisfies Theorem 4.4(b)
and is thin. -/
theorem prop_4_6_N3_1_2_7 :
    let h : (FMSParam.N3 1 2 7).Admissible :=
      ⟨⟨3, rfl⟩, by decide, by decide, ⟨3, rfl⟩, by decide, by decide, by decide⟩
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N3 1 2 7).pInt (FMSParam.N3 1 2 7).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  intro h
  let T := FMSParam.toTriple h
  obtain ⟨hLor, hδ, _⟩ := FMSParam.lorentzian_and_zariski_dense h
  have huc := FMSParam.toTriple_unitCircle h
  have hk1 : T.kappa1 = 3 := FMSParam.toTriple_kappa1 h
  have hk2 : T.kappa2 = 1 := FMSParam.toTriple_kappa2 h
  have hp_eq : (FMSParam.N3 1 2 7).pInt = 1 + X ^ 2 + X ^ 4 := by
    simp [FMSParam.pInt, blockGeomSum, evenGeomSum, Finset.sum_range_succ]
  have hq_eq : (FMSParam.N3 1 2 7).qInt = 1 + X ^ 3 + X ^ 6 := by
    simp [FMSParam.qInt, blockGeomSum, Finset.sum_range_succ]
  have hp_neg : T.p.poly.comp (-X) = 1 + X ^ 2 + X ^ 4 := by
    rw [← FMSParam.toTriple_p_map h, hp_eq]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.add_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp]
    ring
  have hq_neg : T.q.poly.comp (-X) = 1 - X ^ 3 + X ^ 6 := by
    rw [← FMSParam.toTriple_q_map h, hq_eq]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.add_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp]
    ring
  have hord : orderOf T.system.X = 18 := by
    have hdel : T.delta = (1 - X) * (1 - X ^ 3 + X ^ 6) := by
      rw [delta_eq_one_sub_X_pow_mul_q_comp_neg, hk2, pow_one, hq_neg]
    apply orderOf_X_eq_of_root T ⟨3, rfl⟩ 18 (by decide)
    · refine ⟨-(1 + X + X ^ 2) * (1 + X ^ 3 + X ^ 6) * (1 + X ^ 3), ?_⟩
      rw [hdel]; ring
    · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (18 : ℂ))
      rw [hdel, map_mul]
      have hfac : (1 + ζ ^ 3) * (1 - ζ ^ 3 + ζ ^ 6) = 1 + ζ ^ 9 := by ring
      have hζ9 : ζ ^ 9 = -1 := by
        simpa using exp_two_pi_I_div_two_mul_pow (r := 9) (by decide)
      have hζ3_ne : 1 + ζ ^ 3 ≠ 0 := by
        intro h0
        have h3 : ζ ^ 3 = -1 := by linear_combination h0
        have heq : ζ ^ 3 = Complex.exp (2 * Real.pi * Complex.I / (6 : ℂ)) := by
          dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
        rw [heq] at h3
        exact exp_two_pi_I_div_ne_neg_one (M := 6) (by decide) h3
      have hroot2 : 1 - ζ ^ 3 + ζ ^ 6 = 0 := by
        have hzero : (1 + ζ ^ 3) * (1 - ζ ^ 3 + ζ ^ 6) = 0 := by rw [hfac, hζ9]; norm_num
        exact (mul_eq_zero.mp hzero).resolve_left hζ3_ne
      simp only [map_add, map_sub, map_one, map_pow, Polynomial.aeval_X]
      change (1 - ζ) * (1 - ζ ^ 3 + ζ ^ 6) = 0
      rw [hroot2, mul_zero]
  have h2lam : 2 * canonicalLambda T = 1 := by
    unfold canonicalLambda
    have hp1 : T.p.poly.eval 1 = 3 := by
      rw [← FMSParam.toTriple_p_map h, hp_eq]; simp; norm_num
    have hq1 : T.q.poly.eval 1 = 3 := by
      rw [← FMSParam.toTriple_q_map h, hq_eq]; simp; norm_num
    have hg1 : T.g.eval 1 = 6 := by
      change ((X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly).eval 1 = 6
      rw [hk2, pow_one, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, hq1]; norm_num
    rw [hp1, hg1]; norm_num
  let D : ℝ[X] := (1 - X ^ 2) * (1 - X ^ 3 + X ^ 6)
  let N : ℝ[X] := X ^ 2 + X ^ 3 + X ^ 4 - X ^ 6
  let P : ℝ[X] := X ^ 2 + X ^ 3 + C 2 * X ^ 4 + C 2 * X ^ 5 + C 2 * X ^ 6 + C 3 * X ^ 7 +
    C 2 * X ^ 8 + C 2 * X ^ 9 + C 2 * X ^ 10 + X ^ 11 + X ^ 12
  let R : ℝ[X] := 1 - X ^ 2 - X ^ 3 - X ^ 4
  have hD0 : D.coeff 0 = 1 := by
    dsimp only [D]; rw [Polynomial.mul_coeff_zero]; simp
  have hDS : (D : PowerSeries ℝ) * separatingSeries T = (N : PowerSeries ℝ) := by
    have h0 := separatingSeries_eq_inv_one_sub_sq_mul T ⟨3, rfl⟩ hk1 (by omega)
      (1 + X ^ 2 + X ^ 4) (1 - X ^ 3 + X ^ 6)
      (by simp)
      (by rw [hk2, show 1 - 1 = 0 by rfl, pow_zero, one_mul, hp_neg, hq_neg]; ring)
    rw [h0, h2lam]
    have hinv2 : (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 2 : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hinv6 : (1 - PowerSeries.X ^ 3 + PowerSeries.X ^ 6 : PowerSeries ℝ) *
        (1 - PowerSeries.X ^ 3 + PowerSeries.X ^ 6 : PowerSeries ℝ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    dsimp only [D, N]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X]
    calc (1 - PowerSeries.X ^ 2 : PowerSeries ℝ) * (1 - PowerSeries.X ^ 3 + PowerSeries.X ^ 6) *
          ((1 - PowerSeries.X ^ 2)⁻¹ *
            ((1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
              (1 - PowerSeries.X ^ 3 + PowerSeries.X ^ 6)⁻¹ - PowerSeries.C (1 : ℝ)))
        = ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
            ((1 - PowerSeries.X ^ 3 + PowerSeries.X ^ 6) *
              (1 - PowerSeries.X ^ 3 + PowerSeries.X ^ 6)⁻¹) *
            (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) -
          ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 2)⁻¹) *
            (1 - PowerSeries.X ^ 3 + PowerSeries.X ^ 6) := by rw [map_one]; ring
      _ = (1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 4) - (1 - PowerSeries.X ^ 3 + PowerSeries.X ^ 6) := by
          rw [hinv2, hinv6, one_mul, one_mul, one_mul]
      _ = _ := by ring
  have htrunc : D * P - N = X ^ 16 * R := by
    dsimp only [D, P, N, R]; simp only [map_ofNat]; ring
  have hnonneg : ∀ m : ℕ, m ≤ 18 - 3 → 0 ≤ PowerSeries.coeff m (separatingSeries T) := by
    intro m hm
    rw [coeff_eq_poly_of_truncation hD0 hDS htrunc m (by omega)]
    have hmon : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → 0 ≤ (C c * (X : ℝ[X]) ^ k).coeff m := fun c k hc => by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> linarith
    have hpow : ∀ k : ℕ, 0 ≤ ((X : ℝ[X]) ^ k).coeff m := fun k => by
      rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num
    dsimp only [P]
    simp only [Polynomial.coeff_add]
    repeat' apply add_nonneg
    · exact hpow 2
    · exact hpow 3
    · exact hmon 2 4 (by norm_num)
    · exact hmon 2 5 (by norm_num)
    · exact hmon 2 6 (by norm_num)
    · exact hmon 3 7 (by norm_num)
    · exact hmon 2 8 (by norm_num)
    · exact hmon 2 9 (by norm_num)
    · exact hmon 2 10 (by norm_num)
    · exact hpow 11
    · exact hpow 12
  obtain ⟨hfree, _⟩ := (separating_series_criterion_finite T hLor huc (show 3 ≤ T.d by change 3 ≤ 7; decide) hk1 18 (by decide) hord).2 hnonneg
  exact (thin_of_projective_free_product T ⟨3, rfl⟩ (by decide) _ _ _ _ hδ hfree).2

/-- **Proposition 4.5 (`prop:low-rank-separators`)**: bundled statement of parts (i), (ii), (iii). -/
theorem low_rank_separator_families :
    (∀ {j n : ℕ} (h : (FMSParam.M3 j n).Admissible), n ≤ 9 → j < n - 2 →
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.M3 j n).pInt (FMSParam.M3 j n).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (let h : (FMSParam.M3 3 5).Admissible := ⟨⟨2, rfl⟩, by decide, by decide, by decide, ⟨1, rfl⟩⟩;
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.M3 3 5).pInt (FMSParam.M3 3 5).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (∀ {j k n : ℕ} (h : (FMSParam.N4 j k n).Admissible), ((n - 2) / k) * (k + 1) ≤ 8 →
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.N4 j k n).pInt (FMSParam.N4 j k n).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (let h : (FMSParam.N3 3 6 7).Admissible :=
        ⟨⟨3, rfl⟩, by decide, by decide, dvd_refl _, by decide, by decide, by decide⟩;
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.N3 3 6 7).pInt (FMSParam.N3 3 6 7).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (let h : (FMSParam.N3 1 2 7).Admissible :=
        ⟨⟨3, rfl⟩, by decide, by decide, ⟨3, rfl⟩, by decide, by decide, by decide⟩;
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.N3 1 2 7).pInt (FMSParam.N3 1 2 7).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) :=
  ⟨fun h hn9 hlt => prop_4_6_M3_proper h hn9 hlt,
   example_4_5_rank5.2.2.2.2,
   fun h hL8 => prop_4_6_N4_L_le_8 h hL8,
   prop_4_6_N3_3_6_7,
   prop_4_6_N3_1_2_7⟩

end HGM.Lorentzian

