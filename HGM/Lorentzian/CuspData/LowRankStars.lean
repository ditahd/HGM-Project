import HGM.Lorentzian.IntrinsicADE.ModelCoxeterStar
import HGM.Lorentzian.RationalCore.SignedCycle

/-!
# Part II, §8.4: Explicit Low-Rank Coxeter Star Witnesses (Proposition 8.7(iii))

This module proves **Proposition 3.7(iii) (`prop:star-witnesses`)** unconditionally (zero `[LM]`,
zero `[BHC]`): the five remaining low-rank named-family groups
- `M_3(5, 7)` and `M_3(7, 9)` (inside `K_{D_{2m}}` via `y = (1/2) • 1_{2m}`),
- `N_3(4, 8, 9)` (inside `K_{A_8}` on `ℝ^9`),
- `N_2(2, 4, 9)` (inside `K_{A_4^{\oplus 2}}` on `ℝ^{10}`),
- `N_2(1, 2, 9)` (inside `K_{A_2^{\oplus 4}}` on `ℝ^{12}`),

are all **thin** in `O(Q)(\mathbb{Z})`.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian

/-! ### 1. Local helpers (matching `CoxeterStar.lean` / `SignedCycle.lean` private utilities) -/

private theorem aeval_linearEquiv_pow_loc {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] V) (k : ℕ) (v : V) :
    Polynomial.aeval L.toLinearMap (X ^ k : ℝ[X]) v = (L ^ k) v := by
  rw [map_pow, Polynomial.aeval_X, linearEquiv_toLinearMap_pow_apply]

private theorem map_int_eq_real_loc {A B : ℤ[X]} (h : A = B) :
    A.map (Int.castRingHom ℝ) = B.map (Int.castRingHom ℝ) :=
  congrArg (Polynomial.map (Int.castRingHom ℝ)) h

private theorem neg_X_pow_odd_loc {k : ℕ} (hk : Odd k) : (-X : ℤ[X]) ^ k = -(X ^ k) := by
  rw [neg_pow, hk.neg_one_pow, neg_one_mul]

private theorem neg_X_pow_even_loc {k : ℕ} (hk : Even k) : (-X : ℤ[X]) ^ k = X ^ k := by
  rw [neg_pow, hk.neg_one_pow, one_mul]

private theorem geomSum_eval_one_loc (m : ℕ) : (geomSum m).eval 1 = (m : ℤ) := by
  simp [geomSum, Polynomial.eval_finset_sum]

private theorem triple_delta_factor_odd_kappa2_loc (T : HGM.Triple) (hk2_odd : Odd T.kappa2) :
    let qX : ℝ[X] := T.q.poly.comp (-X)
    qX ≠ 0 ∧ qX.natDegree + T.kappa2 = T.d ∧ T.delta = -((X - 1) ^ T.kappa2 * qX) := by
  intro qX
  have hqX_deg : qX.natDegree = T.q.poly.natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
  have hqX_ne : qX ≠ 0 := by
    intro h0
    have hinv : T.q.poly = qX.comp (-X) := by simp [qX, Polynomial.comp_assoc]
    rw [h0, Polynomial.zero_comp] at hinv
    exact T.q.monic.ne_zero hinv
  have hdeg_sum : qX.natDegree + T.kappa2 = T.d := by
    rw [hqX_deg]; exact Nat.add_sub_of_le T.q_degree_le
  have hdel : T.delta = -((X - 1) ^ T.kappa2 * qX) := by
    change ((X + 1) ^ T.kappa2 * T.q.poly).comp (-X) = _
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.one_comp]
    have hneg : (-X + 1 : ℝ[X]) = -(X - 1) := by ring
    rw [hneg, neg_pow, hk2_odd.neg_one_pow]; ring
  exact ⟨hqX_ne, hdeg_sum, hdel⟩

private theorem rootRefl_sub_eq_swap_loc {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    let r : HatR N := (0, -(eucBasis i - eucBasis j), 0)
    have hr : Q2R N r r = -2 := by
      simp only [Q2R_apply, r, inner_neg_left, inner_neg_right,
        inner_sub_left, inner_sub_right, inner_eucBasis_eucBasis, ↓reduceIte, hij, hij.symm]; ring
    HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) r hr =
      signedPermHat (Equiv.swap i j) (fun _ => false) := by
  intro r hr
  apply LinearEquiv.ext; intro x
  refine Prod.ext (by simp [r, HGM.Core.CoxeterTits.rootReflEquiv_apply, Q2R_apply, signedPermHat])
    (Prod.ext ?_ (by simp [r, HGM.Core.CoxeterTits.rootReflEquiv_apply, Q2R_apply, signedPermHat]))
  ext k
  simp only [HGM.Core.CoxeterTits.rootReflEquiv_apply, signedPermHat, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Q2R_apply, r, inner_neg_right, inner_sub_right,
    inner_eucBasis_right, Bool.false_eq_true, ↓reduceIte, one_mul, Prod.snd_add, Prod.smul_snd]
  by_cases hki : k = i
  · subst hki; simp [hij]; ring
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]; ring
    · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

private theorem rootRefl_aff_sub_mul_swap_eq_trans {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    let θ : EuclideanSpace ℝ (Fin N) := eucBasis i - eucBasis j
    let r : HatR N := (2, θ, 0)
    have hr : Q2R N r r = -2 := by
      simp only [Q2R_apply, r, θ, inner_sub_left, inner_sub_right,
        inner_eucBasis_eucBasis, ↓reduceIte, hij, hij.symm]; ring
    HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) r hr *
        signedPermHat (Equiv.swap i j) (fun _ => false) =
      transHatR θ := by
  intro θ r hr
  let sθ := signedPermHat (Equiv.swap i j) (fun _ => false)
  have hθ_norm : inner ℝ θ θ = 2 := by
    simp only [θ, inner_sub_left, inner_sub_right, inner_eucBasis_eucBasis, ↓reduceIte,
      hij, hij.symm]; ring
  have hsθ_inner : ∀ u : EuclideanSpace ℝ (Fin N),
      inner ℝ (sθ (0, u, 0)).2.1 θ = -inner ℝ u θ := by
    intro u
    simp only [θ, inner_sub_right, inner_eucBasis_right, sθ, signedPermHat,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp
  apply LinearEquiv.ext; intro x
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (sθ x).1 + Q2R N (sθ x) r * r.1 =
      x.1 + 2 * inner ℝ θ x.2.1 + inner ℝ θ θ * x.2.2
    rw [hθ_norm]
    have h1 : Q2R N (sθ x) r = x.2.2 + inner ℝ x.2.1 θ := by
      simp only [Q2R_apply, r]
      have hs1 : (sθ x).2.2 = x.2.2 := rfl
      have hs2 : inner ℝ (sθ x).2.1 θ = -inner ℝ x.2.1 θ := hsθ_inner x.2.1
      rw [hs1, hs2]; ring
    rw [h1, real_inner_comm θ x.2.1]
    have hsx1 : (sθ x).1 = x.1 := rfl
    have hr1 : r.1 = 2 := rfl
    rw [hsx1, hr1]; ring
  · ext k
    change (sθ x).2.1.ofLp k + Q2R N (sθ x) r * r.2.1.ofLp k =
      x.2.1.ofLp k + x.2.2 * θ.ofLp k
    have h1 : Q2R N (sθ x) r = x.2.2 + inner ℝ x.2.1 θ := by
      simp only [Q2R_apply, r]
      have hs1 : (sθ x).2.2 = x.2.2 := rfl
      have hs2 : inner ℝ (sθ x).2.1 θ = -inner ℝ x.2.1 θ := hsθ_inner x.2.1
      rw [hs1, hs2]; ring
    rw [h1]
    have hinner_val : inner ℝ x.2.1 θ = x.2.1.ofLp i - x.2.1.ofLp j := by
      simp only [θ, inner_sub_right, inner_eucBasis_right]
    rw [hinner_val]
    have hθ_ofLp : θ.ofLp k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
      simp only [θ, PiLp.sub_apply, eucBasis_ofLp]
    change (if false = true then (-1 : ℝ) else 1) * x.2.1.ofLp (Equiv.swap i j k) +
      (x.2.2 + (x.2.1.ofLp i - x.2.1.ofLp j)) * θ.ofLp k =
      x.2.1.ofLp k + x.2.2 * θ.ofLp k
    rw [hθ_ofLp]
    by_cases hki : k = i
    · subst hki; simp [hij]; ring
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]; ring
      · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
  · simp [r, transHatR, XHatR, HGM.Core.CoxeterTits.rootReflEquiv_apply, signedPermHat]

/-! ### 2. `M_3(5, 7)` and `M_3(7, 9)` inside `K_{D_{2m}}` (`y = (1/2) • 1_{2m}`) -/

/-- **Proposition 3.7(iii) (Part 1)**: for every odd `n ≥ 7`, the endpoint group
`M_3(n - 2, n) = N_4(1, 1, n)` is thin via `y = (1/2) • 1_{2(n-2)} ∈ S ∩ K_{D_{2(n-2)}}`
with `‖y‖^2 = (n - 2)/2 > 2`. Covers both `M_3(5, 7)` and `M_3(7, 9)`! -/
theorem thin_M3_end_of_seven_le {n : ℕ} (h : (FMSParam.M3 (n - 2) n).Admissible) (hn7 : 7 ≤ n) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M3 (n - 2) n).pInt (FMSParam.M3 (n - 2) n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  have ⟨hn_odd, hn5, _, _, _⟩ := h
  have hN4 : (FMSParam.N4 1 1 n).Admissible :=
    ⟨hn_odd, hn5, le_rfl, one_dvd _, le_rfl, le_rfl, Nat.coprime_one_left _⟩
  obtain ⟨hp_eq, hq_eq⟩ := FMSParam.N4_one_one_eq_M3_end hn_odd hn5
  rw [FMSParam.thin_iff_of_eq h hN4 rfl hp_eq.symm hq_eq.symm]
  -- Realize `T = N_4(1, 1, n)` in the vertical `D_{2m}` model (`m = n - 2`, `L = 2 m`, `a = m`):
  set m := n - 2
  have hm5 : 5 ≤ m := by omega
  have hm_odd : Odd m := by obtain ⟨r, rfl⟩ := hn_odd; exact ⟨r - 1, by omega⟩
  set L := 2 * m
  have hL3 : 3 ≤ L := by omega
  have hL_ev : Even L := ⟨m, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hmL : m < L := by omega
  let T := FMSParam.toTriple hN4
  have hκ2 : T.kappa2 = 3 := FMSParam.toTriple_kappa2 hN4
  obtain ⟨hqX_ne, hqX_deg, hdel⟩ := triple_delta_factor_odd_kappa2_loc T (by rw [hκ2]; exact ⟨1, rfl⟩)
  rw [hκ2] at hqX_deg hdel
  let qZ : ℤ[X] := (FMSParam.N4 1 1 n).qInt.comp (-X)
  have hqX_eq : T.q.poly.comp (-X) = qZ.map (Int.castRingHom ℝ) := by
    rw [← FMSParam.toTriple_q_map hN4, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
  have hℓ_eq : (n - 2) / 1 = m := Nat.div_one m
  have hL_eq : ((n - 2) / 1) * (1 + 1) = L := by rw [hℓ_eq]; ring
  have hqZ_mul : (X ^ m + 1 : ℤ[X]) * qZ = geomSum L := by
    have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.N4_gInt_mul hN4)
    rw [hℓ_eq, show m * (1 + 1) = L by ring] at h1
    change ((X ^ m - 1 : ℤ[X]) * ((X + 1) ^ 3 * (FMSParam.N4 1 1 n).qInt)).comp (-X) =
      ((X + 1 : ℤ[X]) ^ 2 * (X ^ L - 1)).comp (-X) at h1
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_odd_loc hm_odd, neg_X_pow_even_loc hL_ev] at h1
    have h2 : (1 - X : ℤ[X]) ^ 2 * ((X - 1) * ((X ^ m + 1) * qZ)) =
        (1 - X) ^ 2 * ((X - 1) * geomSum L) := by
      rw [X_sub_one_mul_geomSum]; linear_combination h1
    have hne1 : ((1 - X : ℤ[X]) ^ 2) ≠ 0 := by
      intro h0; have := congrArg (fun P => P.eval 0) h0; norm_num at this
    have hne2 : (X - 1 : ℤ[X]) ≠ 0 := by
      intro h0; have := congrArg (fun P => P.eval 0) h0; norm_num at this
    exact mul_left_cancel₀ hne2 (mul_left_cancel₀ hne1 h2)
  have hqZ_eval1 : 2 * qZ.eval 1 = (L : ℤ) := by
    have h1 := congrArg (fun P => P.eval 1) hqZ_mul
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, one_pow, geomSum_eval_one_loc] at h1
    linarith
  let R := signedCycleR (by omega : 1 ≤ L) 1 (Or.inl rfl)
  let hR := signedCycleR_isom (by omega : 1 ≤ L) 1 (Or.inl rfl)
  let β := betaCycle hL3 1 (Or.inl rfl) m 1
  have hqβ' : Polynomial.aeval R.toLinearMap (T.q.poly.comp (-X)) (verticalBetaPrime hL3 m) = 0 := by
    have haeval_ones : ∀ P : ℤ[X],
        Polynomial.aeval R.toLinearMap (P.map (Int.castRingHom ℝ)) (onesVec L) =
          ((P.eval 1 : ℤ) : ℝ) • onesVec L := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p1 p2 hp1 hp2 => simp [Polynomial.map_add, map_add, hp1, hp2, add_smul]
      | monomial k c =>
        simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.eval_monomial,
          Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, LinearMap.smul_apply,
          Module.End.one_apply, linearEquiv_toLinearMap_pow_apply, one_pow, mul_one,
          Int.coe_castRingHom, R, signedCycleR_pow_onesVec]
    have haeval_geom_e0 :
        Polynomial.aeval R.toLinearMap ((geomSum L).map (Int.castRingHom ℝ)) (eucBasis ⟨0, by omega⟩) =
          onesVec L := by
      have hg : (geomSum L).map (Int.castRingHom ℝ) = ∑ i ∈ Finset.range L, (X : ℝ[X]) ^ i := by
        simp [geomSum, Polynomial.map_sum]
      rw [hg, map_sum, LinearMap.sum_apply]
      have h1 : ∀ i ∈ Finset.range L,
          Polynomial.aeval R.toLinearMap (X ^ i : ℝ[X]) (eucBasis ⟨0, by omega⟩) =
          (R ^ i) (eucBasis ⟨0, by omega⟩) := fun i _ => aeval_linearEquiv_pow_loc R i _
      rw [Finset.sum_congr rfl h1]
      exact signedCycleR_sum_orbit_eq_onesVec (by omega : 1 ≤ L)
    rw [hqX_eq, verticalBetaPrime, map_sub, map_smul, haeval_ones]
    have hβ_aeval : β =
        Polynomial.aeval R.toLinearMap (((1 + X) * (1 + X ^ m) : ℤ[X]).map (Int.castRingHom ℝ))
          (eucBasis ⟨0, by omega⟩) := by
      simp only [β, betaCycle, one_smul, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, map_mul, map_add, map_one, Polynomial.aeval_X,
        Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, aeval_linearEquiv_pow_loc,
        LinearEquiv.coe_coe, map_add, pow_succ', LinearEquiv.mul_apply, R]
    change Polynomial.aeval R.toLinearMap (qZ.map (Int.castRingHom ℝ)) β - _ = 0
    rw [hβ_aeval, ← Module.End.mul_apply, ← map_mul, ← Polynomial.map_mul]
    have hZ : qZ * ((1 + X) * (1 + X ^ m)) = (1 + X) * geomSum L := by
      calc qZ * ((1 + X) * (1 + X ^ m))
          = (1 + X) * ((X ^ m + 1) * qZ) := by ring
        _ = (1 + X) * geomSum L := by rw [hqZ_mul]
    rw [hZ, Polynomial.map_mul, map_mul, Module.End.mul_apply, haeval_geom_e0,
      haeval_ones, smul_smul, ← sub_smul]
    have hev1 : ((1 + X : ℤ[X]).eval 1) = 2 := by simp
    rw [hev1]
    have hcoeff : ((2 : ℤ) : ℝ) - (4 / (L : ℝ)) * ((qZ.eval 1 : ℤ) : ℝ) = 0 := by
      have hq1R : 2 * ((qZ.eval 1 : ℤ) : ℝ) = (L : ℝ) := by exact_mod_cast hqZ_eval1
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hL_ne]; push_cast; linarith
    rw [hcoeff, zero_smul]
  have hpoly_W : ((1 - X) ^ 2 * (1 - X ^ L) : ℝ[X]) * (-(T.f.comp (-X))) =
      ((1 + X) ^ 2 * (1 + X ^ m) * (1 + X ^ (L - m))) * T.delta := by
    have hLm : L - m = m := by omega
    have hfZ : (1 + X ^ m : ℤ[X]) * (-(FMSParam.N4 1 1 n).fInt.comp (-X)) =
        (1 + X) ^ 2 * (1 + X ^ m) * (1 + X ^ (L - m)) := by
      have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.N4_fInt_mul 1 1 n)
      dsimp only at h1
      rw [hℓ_eq, mul_one, show 1 + 1 - 1 = 1 by rfl, mul_one] at h1
      change ((X ^ m - 1 : ℤ[X]) * (FMSParam.N4 1 1 n).fInt).comp (-X) =
        ((X - 1 : ℤ[X]) ^ 2 * (X ^ m - 1) * (X ^ m - 1)).comp (-X) at h1
      simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_odd_loc hm_odd] at h1
      rw [hLm]; linear_combination h1
    have hgZ : (1 + X ^ m : ℤ[X]) * (FMSParam.N4 1 1 n).gInt.comp (-X) = (1 - X) ^ 2 * (1 - X ^ L) := by
      have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.N4_gInt_mul hN4)
      rw [hℓ_eq, show m * (1 + 1) = L by ring] at h1
      change ((X ^ m - 1 : ℤ[X]) * (FMSParam.N4 1 1 n).gInt).comp (-X) =
        ((X + 1 : ℤ[X]) ^ 2 * (X ^ L - 1)).comp (-X) at h1
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_odd_loc hm_odd, neg_X_pow_even_loc hL_ev] at h1
      linear_combination -h1
    have h1m_ne : (1 + X ^ m : ℤ[X]) ≠ 0 := by
      intro h0; have := congrArg (fun P => P.coeff 0) h0; simp [show (0 : ℕ) ≠ m by omega] at this
    have hcombZ : (1 - X : ℤ[X]) ^ 2 * (1 - X ^ L) * (-(FMSParam.N4 1 1 n).fInt.comp (-X)) =
        (1 + X) ^ 2 * (1 + X ^ m) * (1 + X ^ (L - m)) * (FMSParam.N4 1 1 n).gInt.comp (-X) := by
      apply mul_left_cancel₀ h1m_ne
      calc (1 + X ^ m) * ((1 - X) ^ 2 * (1 - X ^ L) * (-(FMSParam.N4 1 1 n).fInt.comp (-X)))
          = ((1 - X) ^ 2 * (1 - X ^ L)) * ((1 + X ^ m) * (-(FMSParam.N4 1 1 n).fInt.comp (-X))) := by ring
        _ = ((1 + X ^ m) * (FMSParam.N4 1 1 n).gInt.comp (-X)) *
              ((1 + X) ^ 2 * (1 + X ^ m) * (1 + X ^ (L - m))) := by rw [← hgZ, hfZ]
        _ = _ := by ring
    have hR_poly := map_int_eq_real_loc hcombZ
    have hfR : T.f.comp (-X) = ((FMSParam.N4 1 1 n).fInt.comp (-X)).map (Int.castRingHom ℝ) := by
      rw [FMSParam.toTriple_f_eq_map hN4, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    have hgR : T.delta = ((FMSParam.N4 1 1 n).gInt.comp (-X)).map (Int.castRingHom ℝ) := by
      change T.g.comp (-X) = _
      rw [FMSParam.toTriple_g_eq_map hN4, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    rw [hfR, hgR]
    simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_neg, Polynomial.map_X, Polynomial.map_one] using hR_poly
  obtain ⟨hann0, hV_dim0⟩ := verticalV_ann_and_dim hL3 m (T.q.poly.comp (-X)) hqX_ne hqβ'
  have hann : ∀ v ∈ verticalV hL3 m, Polynomial.aeval (XHatR R hR β).toLinearMap T.delta v = 0 := by
    intro v hv; rw [hdel, map_neg, LinearMap.neg_apply, hann0 v hv, neg_zero]
  have hV_dim : Module.finrank ℝ (verticalV hL3 m) ≤ T.d := hV_dim0.trans (le_of_eq hqX_deg)
  have hmom : ∀ k : ℕ, Q2R L (eHatR L) (((XHatR R hR β) ^ k) (eHatR L)) =
      PowerSeries.coeff k (1 + T.functionSeries) := by
    have hser := signed_cycle_moment_series hL3 1 (Or.inl rfl) m hm1 hmL 1 (Or.inl rfl)
    have hD_eq : ((1 - X) ^ 2 * (1 - C (1 : ℝ) * X ^ L) : ℝ[X]) = (1 - X) ^ 2 * (1 - X ^ L) := by
      simp
    have hN_eq : ((1 + X) ^ 2 * (1 + C (1 : ℝ) * X ^ m) * (1 + C ((1 : ℝ) * 1) * X ^ (L - m))) =
        ((1 + X) ^ 2 * (1 + X ^ m) * (1 + X ^ (L - m)) : ℝ[X]) := by simp
    rw [hD_eq, hN_eq] at hser
    have hD0 : (((1 - X) ^ 2 * (1 - X ^ L) : ℝ[X])).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; simp [zero_pow (show L ≠ 0 by omega)]
    have hW_eq := functionSeries_eq_of_poly_mul T hn_odd _ _ _ hD0 hser hpoly_W
    intro k
    have hc := congrArg (PowerSeries.coeff k) (congrArg (1 + ·) hW_eq)
    simpa only [add_sub_cancel, PowerSeries.coeff_mk] using hc
  -- Explicit star witness `y = (1/2) • 1_{2m} ∈ verticalS hL3 m ∩ DN_K (2m)` with `‖y‖^2 = m/2 > 2`!
  let y : EuclideanSpace ℝ (Fin L) := (1 / 2 : ℝ) • onesVec L
  have hyS : y ∈ verticalS hL3 m := Submodule.smul_mem _ _ (onesVec_mem_verticalS hL3 m)
  have hyK : y ∈ DN_K L := by
    intro i j _
    change |(1 / 2 : ℝ) * 1| + |(1 / 2 : ℝ) * 1| ≤ 1
    norm_num
  have hy2 : 2 < inner ℝ y y := by
    change 2 < inner ℝ ((1 / 2 : ℝ) • onesVec L) ((1 / 2 : ℝ) • onesVec L)
    rw [real_inner_smul_left, real_inner_smul_right, inner_onesVec_self]
    have hL_real : (10 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 10 ≤ L by omega)
    linarith
  obtain ⟨y', hy'S, hy'_int, hy'_2⟩ := star_witness_vertical (DN_K_scale (N := L)) hyS hyK hy2
  exact (star_restriction_thin T (FMSParam.toTriple_admissible hN4) hn_odd hn5
    (FMSParam.toTriple_unitCircle hN4)
    _ _ (FMSParam.toTriple_p_map hN4) (FMSParam.toTriple_q_map hN4)
    R hR β (betaCycle_ne_zero hL3 1 (Or.inl rfl) m hm1 hmL 1) (verticalV hL3 m)
    (eHatR_mem_verticalV hL3 m) (XHatR_mem_verticalV hL3 m) (XHatR_symm_mem_verticalV hL3 m)
    hann hmom (DN_coxeterStarData hL3) (hyperoctGroup L) (hyperoctGroup_finite L)
    (fun h hh δ hδ => hyperoctGroup_normalizes_DN_Δ hL3 hh hδ)
    (fun h hh x hx => hyperoctGroup_preserves_DN_C_star hh hx)
    (fun h hh x hx => hyperoctGroup_preserves_futureTimelike hh x hx)
    (XHatR_betaCycle_mem_DN_ext hL3 1 (Or.inl rfl) m hm1 hmL 1 (Or.inl rfl))
    (JHatR_mem_DN_ext hL3)
    (bdryHat y') hy'S (bdryHat_mem_DN_C_star hy'_int hy'_2) (bdryHat_null y')
    (bdryHat_ne_zero y') (bdryHat_eHatR_nonneg y') hV_dim).2.2

theorem thin_M3_5_7 (h : (FMSParam.M3 5 7).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M3 5 7).pInt (FMSParam.M3 5 7).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) :=
  thin_M3_end_of_seven_le h le_rfl

theorem thin_M3_7_9 (h : (FMSParam.M3 7 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M3 7 9).pInt (FMSParam.M3 7 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) :=
  thin_M3_end_of_seven_le h (by omega)

/-! ### 3. General `A_{q-1}^{\oplus r}` Coxeter Alcove Star and Block Normalizer (`q ≥ 3, r ≥ 1`) -/

/-- Block-coordinate map `Fin r × Fin q → Fin (q * r)`: `(b, i) ↦ b + i * r`. -/
def blockIdx {q r : ℕ} (b : Fin r) (i : Fin q) : Fin (q * r) :=
  ⟨b.val + i.val * r, by
    have hb := b.isLt; have hi := i.isLt
    calc b.val + i.val * r < r + i.val * r := by omega
      _ = (i.val + 1) * r := by ring
      _ ≤ q * r := Nat.mul_le_mul_right r hi⟩

theorem blockIdx_mod {q r : ℕ} (b : Fin r) (i : Fin q) :
    (blockIdx b i).val % r = b.val := by
  change (b.val + i.val * r) % r = b.val
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]

theorem blockIdx_div {q r : ℕ} (hr : 1 ≤ r) (b : Fin r) (i : Fin q) :
    (blockIdx b i).val / r = i.val := by
  change (b.val + i.val * r) / r = i.val
  rw [Nat.add_mul_div_right _ _ (by omega : 0 < r), Nat.div_eq_of_lt b.isLt, zero_add]

theorem blockIdx_inj {q r : ℕ} (hr : 1 ≤ r) {b₁ b₂ : Fin r} {i₁ i₂ : Fin q}
    (h : blockIdx b₁ i₁ = blockIdx b₂ i₂) : b₁ = b₂ ∧ i₁ = i₂ := by
  have hm := congrArg (fun k : Fin (q * r) => k.val % r) h
  have hd := congrArg (fun k : Fin (q * r) => k.val / r) h
  dsimp only at hm hd
  rw [blockIdx_mod, blockIdx_mod] at hm
  rw [blockIdx_div hr, blockIdx_div hr] at hd
  exact ⟨Fin.ext hm, Fin.ext hd⟩

/-- Bijection `Fin r × Fin q ≃ Fin (q * r)` sending `(b, i) ↦ blockIdx b i`. -/
def blockEquiv (q r : ℕ) (hr : 1 ≤ r) : (Fin r × Fin q) ≃ Fin (q * r) where
  toFun p := blockIdx p.1 p.2
  invFun k :=
    (⟨k.val % r, Nat.mod_lt _ (by omega)⟩,
     ⟨k.val / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm q r))⟩)
  left_inv p := by
    rcases p with ⟨b, i⟩
    exact Prod.ext (Fin.ext (blockIdx_mod b i)) (Fin.ext (blockIdx_div hr b i))
  right_inv k := by
    apply Fin.ext
    change k.val % r + (k.val / r) * r = k.val
    have := Nat.mod_add_div k.val r
    rw [mul_comm r] at this
    exact this

/-- Index type of hyperbolic Coxeter wall roots for `A_{q-1}^{\oplus r}` (`q ≥ 3, r ≥ 1`):
- `Sum.inl (b, i)`: finite simple root `e_{b, i+1} - e_{b, i}` (`b : Fin r`, `i : Fin (q - 1)`),
- `Sum.inr (Sum.inl b)`: affine highest root wall `(2, e_{b, q-1} - e_{b, 0}, 0)` (`b : Fin r`),
- `Sum.inr (Sum.inr ())`: hemisphere wall `(-2, 0, 1)`. -/
abbrev AblockIdx (q r : ℕ) := (Fin r × Fin (q - 1)) ⊕ Fin r ⊕ Unit

/-- Hyperbolic wall roots of the Coxeter group `Δ(A_{q-1}^{\oplus r})` in `HatR (q * r)`. -/
def Ablock_wallRoot {q r : ℕ} (hq : 3 ≤ q) : AblockIdx q r → HatR (q * r)
  | Sum.inl (b, i) =>
      (0, -(eucBasis (blockIdx b ⟨i.val + 1, by omega⟩) - eucBasis (blockIdx b ⟨i.val, by omega⟩)), 0)
  | Sum.inr (Sum.inl b) =>
      (2, eucBasis (blockIdx b ⟨q - 1, by omega⟩) - eucBasis (blockIdx b ⟨0, by omega⟩), 0)
  | Sum.inr (Sum.inr ()) => (-2, 0, 1)

theorem Ablock_wallRoot_diag {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) (idx : AblockIdx q r) :
    Q2R (q * r) (Ablock_wallRoot hq idx) (Ablock_wallRoot hq idx) = -2 := by
  rcases idx with ⟨b, i⟩ | b | ⟨⟩
  · simp only [Ablock_wallRoot, Q2R_apply, inner_neg_left, inner_neg_right,
      inner_sub_left, inner_sub_right, inner_eucBasis_eucBasis, ↓reduceIte]
    have hne : blockIdx b (⟨i.val + 1, by omega⟩ : Fin q) ≠ blockIdx b ⟨i.val, by omega⟩ := by
      intro h; have := (blockIdx_inj hr h).2; simp [Fin.ext_iff] at this
    simp [hne, hne.symm]; ring
  · simp only [Ablock_wallRoot, Q2R_apply, inner_sub_left, inner_sub_right,
      inner_eucBasis_eucBasis, ↓reduceIte]
    have hne : blockIdx b (⟨q - 1, by omega⟩ : Fin q) ≠ blockIdx b ⟨0, by omega⟩ := by
      intro h; have := (blockIdx_inj hr h).2; simp [Fin.ext_iff] at this; omega
    simp [hne, hne.symm]; ring
  · simp [Ablock_wallRoot, Q2R_apply]

theorem Ablock_wallRoot_off {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) (x y : AblockIdx q r) (hxy : x ≠ y) :
    Q2R (q * r) (Ablock_wallRoot hq x) (Ablock_wallRoot hq y) = 0 ∨
    Q2R (q * r) (Ablock_wallRoot hq x) (Ablock_wallRoot hq y) = 1 ∨
    2 ≤ Q2R (q * r) (Ablock_wallRoot hq x) (Ablock_wallRoot hq y) := by
  have heq_iff : ∀ (b₁ b₂ : Fin r) (i₁ i₂ : Fin q),
      (blockIdx b₁ i₁ = blockIdx b₂ i₂) ↔ (b₁ = b₂ ∧ i₁ = i₂) := fun b₁ b₂ i₁ i₂ =>
    ⟨blockIdx_inj hr, fun ⟨hb, hi⟩ => by rw [hb, hi]⟩
  rcases x with ⟨b₁, i₁⟩ | b₁ | ⟨⟩ <;> rcases y with ⟨b₂, i₂⟩ | b₂ | ⟨⟩
  · simp only [Ablock_wallRoot, Q2R_apply, inner_neg_left, inner_neg_right,
      inner_sub_left, inner_sub_right, inner_eucBasis_eucBasis, heq_iff, Fin.ext_iff]
    by_cases hb : b₁ = b₂
    · subst hb
      have hi_ne : i₁.val ≠ i₂.val := fun h => hxy (by rw [Fin.ext h])
      simp only [true_and]
      split_ifs <;> first | omega | contradiction | (left; linarith) | (right; left; linarith)
    · have hb' : b₁.val ≠ b₂.val := fun h => hb (Fin.ext h)
      left; simp [hb']
  · simp only [Ablock_wallRoot, Q2R_apply, inner_neg_left, inner_sub_left, inner_sub_right,
      inner_eucBasis_eucBasis, heq_iff, Fin.ext_iff]
    by_cases hb : b₁ = b₂
    · subst hb; simp only [true_and]
      split_ifs <;> first | omega | contradiction | (left; linarith) | (right; left; linarith)
    · have hb' : b₁.val ≠ b₂.val := fun h => hb (Fin.ext h)
      left; simp [hb']
  · left; simp [Ablock_wallRoot, Q2R_apply]
  · simp only [Ablock_wallRoot, Q2R_apply, inner_neg_right, inner_sub_left, inner_sub_right,
      inner_eucBasis_eucBasis, heq_iff, Fin.ext_iff]
    by_cases hb : b₁ = b₂
    · subst hb; simp only [true_and]
      split_ifs <;> first | omega | contradiction | (left; linarith) | (right; left; linarith)
    · have hb' : b₁.val ≠ b₂.val := fun h => hb (Fin.ext h)
      left; simp [hb']
  · have hb : b₁ ≠ b₂ := fun h => hxy (by rw [h])
    left
    simp only [Ablock_wallRoot, Q2R_apply, inner_sub_left, inner_sub_right,
      inner_eucBasis_eucBasis, heq_iff, hb, false_and, ↓reduceIte]; ring
  · right; left; simp [Ablock_wallRoot, Q2R_apply]
  · left; simp [Ablock_wallRoot, Q2R_apply]
  · right; left; simp [Ablock_wallRoot, Q2R_apply]
  · exact (hxy rfl).elim

/-- Open cone `C_star(A_{q-1}^{\oplus r})` in `HatR (q * r)`:
`t > 0`, `s > 2 t`, and within every block `b : Fin r`, `|u_{b, i} - u_{b, j}| < t`. -/
def Ablock_C_star (q r : ℕ) : Set (HatR (q * r)) :=
  {x | 0 < x.2.2 ∧
    (∀ (b : Fin r) (i j : Fin q),
      |x.2.1.ofLp (blockIdx b i) - x.2.1.ofLp (blockIdx b j)| < x.2.2) ∧
    2 * x.2.2 < x.1}

/-- Closed alcove star `K_{A_{q-1}^{\oplus r}} = {y ∈ ℝ^{qr} | ∀ b i j, |y_{b,i} - y_{b,j}| ≤ 1}`. -/
def Ablock_K (q r : ℕ) : Set (EuclideanSpace ℝ (Fin (q * r))) :=
  {y | ∀ (b : Fin r) (i j : Fin q),
    |y.ofLp (blockIdx b i) - y.ofLp (blockIdx b j)| ≤ 1}

theorem Ablock_K_scale {q r : ℕ} (y : EuclideanSpace ℝ (Fin (q * r))) (hy : y ∈ Ablock_K q r)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : t • y ∈ interior (Ablock_K q r) := by
  let U : Set (EuclideanSpace ℝ (Fin (q * r))) :=
    {u | ∀ (b : Fin r) (i j : Fin q), |u.ofLp (blockIdx b i) - u.ofLp (blockIdx b j)| < 1}
  have hU_open : IsOpen U := by
    have : U = ⋂ (p : Fin r × Fin q × Fin q),
        {u : EuclideanSpace ℝ (Fin (q * r)) |
          |u.ofLp (blockIdx p.1 p.2.1) - u.ofLp (blockIdx p.1 p.2.2)| < 1} := by
      ext u; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun p => isOpen_lt ?_ continuous_const
    exact ((PiLp.continuous_apply 2 _ (blockIdx p.1 p.2.1)).sub
      (PiLp.continuous_apply 2 _ (blockIdx p.1 p.2.2))).abs
  have hU_sub : U ⊆ Ablock_K q r := fun u hu b i j => (hu b i j).le
  have ht_mem : t • y ∈ U := by
    intro b i j
    have h1 := hy b i j
    change |t * y.ofLp (blockIdx b i) - t * y.ofLp (blockIdx b j)| < 1
    rw [← mul_sub, abs_mul, abs_of_nonneg ht0]
    nlinarith
  exact interior_maximal hU_sub hU_open ht_mem

theorem Ablock_K_interior_eq {q r : ℕ} (hr : 1 ≤ r) :
    interior (Ablock_K q r) ⊆
      {u : EuclideanSpace ℝ (Fin (q * r)) |
        ∀ (b : Fin r) (i j : Fin q), |u.ofLp (blockIdx b i) - u.ofLp (blockIdx b j)| < 1} := by
  intro u hu b i j
  by_cases hij : i = j
  · subst hij; simp
  · have hbij : blockIdx b i ≠ blockIdx b j := fun h => hij (blockIdx_inj hr h).2
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
    let s : ℝ := if 0 ≤ u.ofLp (blockIdx b i) - u.ofLp (blockIdx b j) then 1 else -1
    let w : EuclideanSpace ℝ (Fin (q * r)) := eucBasis (blockIdx b i) - eucBasis (blockIdx b j)
    let v : EuclideanSpace ℝ (Fin (q * r)) := u + (ε / 4) • (s • w)
    have hv_dist : dist v u < ε := by
      rw [dist_eq_norm, show v - u = (ε / 4) • (s • w) by simp [v],
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
      have hw_sq : ‖w‖ ^ 2 = 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [w, inner_sub_left, inner_sub_right, inner_eucBasis_eucBasis, ↓reduceIte,
          hbij, hbij.symm]; ring
      have hw_le : ‖w‖ ≤ 2 := by nlinarith [norm_nonneg w]
      rw [hs_abs, one_mul]; nlinarith
    have hv_K : v ∈ Ablock_K q r := interior_subset (hball hv_dist)
    have hv_le := hv_K b i j
    have hv_diff : v.ofLp (blockIdx b i) - v.ofLp (blockIdx b j) =
        (u.ofLp (blockIdx b i) - u.ofLp (blockIdx b j)) + (ε / 2) * s := by
      simp [v, w, eucBasis_ofLp, hbij, hbij.symm]; ring
    rw [hv_diff] at hv_le
    dsimp [s] at hv_le
    split_ifs at hv_le with hnn
    · rw [abs_of_nonneg hnn]; rw [abs_of_nonneg (by linarith)] at hv_le; linarith
    · have hneg : u.ofLp (blockIdx b i) - u.ofLp (blockIdx b j) < 0 := lt_of_not_ge hnn
      rw [abs_of_neg hneg]; rw [abs_of_neg (by linarith)] at hv_le; linarith

theorem Ablock_K_convex (q r : ℕ) : Convex ℝ (Ablock_K q r) := by
  intro x hx y hy a b ha hb hab bl i j
  have h1 := hx bl i j
  have h2 := hy bl i j
  change |(a * x.ofLp (blockIdx bl i) + b * y.ofLp (blockIdx bl i)) -
      (a * x.ofLp (blockIdx bl j) + b * y.ofLp (blockIdx bl j))| ≤ 1
  have hrew : (a * x.ofLp (blockIdx bl i) + b * y.ofLp (blockIdx bl i)) -
      (a * x.ofLp (blockIdx bl j) + b * y.ofLp (blockIdx bl j)) =
      a * (x.ofLp (blockIdx bl i) - x.ofLp (blockIdx bl j)) +
      b * (y.ofLp (blockIdx bl i) - y.ofLp (blockIdx bl j)) := by ring
  rw [hrew]
  calc |a * (x.ofLp (blockIdx bl i) - x.ofLp (blockIdx bl j)) +
        b * (y.ofLp (blockIdx bl i) - y.ofLp (blockIdx bl j))|
      ≤ |a * (x.ofLp (blockIdx bl i) - x.ofLp (blockIdx bl j))| +
        |b * (y.ofLp (blockIdx bl i) - y.ofLp (blockIdx bl j))| := abs_add_le _ _
    _ = a * |x.ofLp (blockIdx bl i) - x.ofLp (blockIdx bl j)| +
        b * |y.ofLp (blockIdx bl i) - y.ofLp (blockIdx bl j)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by nlinarith
    _ = 1 := by linarith

theorem Ablock_zero_mem_interior (q r : ℕ) :
    (0 : EuclideanSpace ℝ (Fin (q * r))) ∈ interior (Ablock_K q r) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin (q * r))) ∈ Ablock_K q r := by intro b i j; simp
  simpa using Ablock_K_scale (0 : EuclideanSpace ℝ (Fin (q * r))) h0 0 le_rfl one_pos

theorem bdryHat_mem_Ablock_C_star {q r : ℕ} (hr : 1 ≤ r)
    {y : EuclideanSpace ℝ (Fin (q * r))}
    (hy_int : y ∈ interior (Ablock_K q r)) (hy2 : 2 < inner ℝ y y) :
    bdryHat y ∈ Ablock_C_star q r :=
  ⟨one_pos, Ablock_K_interior_eq hr hy_int, by change 2 * 1 < inner ℝ y y; linarith⟩

/-- Every block-preserving permutation `π` (`∀ k, (π k) % r = k % r`) acts via `signedPermHat π false`
inside the Coxeter group `Δ(A_{q-1}^{\oplus r})`! -/
theorem blockPerm_mem_Ablock_Δ {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r)
    (π : Equiv.Perm (Fin (q * r))) (hπ : ∀ k : Fin (q * r), (π k).val % r = k.val % r) :
    signedPermHat π (fun _ => false) ∈ Subgroup.closure
      (Set.range (fun idx : AblockIdx q r =>
        HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
          (Ablock_wallRoot hq idx) (Ablock_wallRoot_diag hq hr idx))) := by
  let Δ := Subgroup.closure
    (Set.range (fun idx : AblockIdx q r =>
      HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
        (Ablock_wallRoot hq idx) (Ablock_wallRoot_diag hq hr idx)))
  -- Step 1: Every within-block adjacent swap lies in `Δ`.
  have hadj : ∀ (b : Fin r) (i : Fin (q - 1)),
      signedPermHat (Equiv.swap (blockIdx b ⟨i.val + 1, by omega⟩) (blockIdx b ⟨i.val, by omega⟩))
        (fun _ => false) ∈ Δ := by
    intro b i
    have hgen : HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
        (Ablock_wallRoot hq (Sum.inl (b, i))) (Ablock_wallRoot_diag hq hr (Sum.inl (b, i))) ∈ Δ :=
      Subgroup.subset_closure ⟨Sum.inl (b, i), rfl⟩
    have hne : blockIdx b (⟨i.val + 1, by omega⟩ : Fin q) ≠ blockIdx b ⟨i.val, by omega⟩ := by
      intro h; have := (blockIdx_inj hr h).2; simp [Fin.ext_iff] at this
    have heq := rootRefl_sub_eq_swap_loc (blockIdx b ⟨i.val + 1, by omega⟩)
      (blockIdx b ⟨i.val, by omega⟩) hne
    have htrans : HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
        (Ablock_wallRoot hq (Sum.inl (b, i))) (Ablock_wallRoot_diag hq hr (Sum.inl (b, i))) =
        signedPermHat (Equiv.swap (blockIdx b ⟨i.val + 1, by omega⟩) (blockIdx b ⟨i.val, by omega⟩))
          (fun _ => false) := by
      rw [← heq]; rfl
    rwa [← htrans]
  -- Step 2: Every within-block transposition `swap (blockIdx b i) (blockIdx b j)` lies in `Δ`.
  have hswap_lt : ∀ (d : ℕ) (b : Fin r) (i j : Fin q), i.val < j.val → j.val - i.val = d →
      signedPermHat (Equiv.swap (blockIdx b i) (blockIdx b j)) (fun _ => false) ∈ Δ := by
    intro d
    induction d with
    | zero => intro b i j hlt hd; omega
    | succ d ih =>
      intro b i j hlt hd
      by_cases hd0 : d = 0
      · let k : Fin (q - 1) := ⟨j.val - 1, by omega⟩
        have hi_eq : i = ⟨k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        have hj_eq : j = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        have hsw : Equiv.swap (blockIdx b i) (blockIdx b j) =
            Equiv.swap (blockIdx b ⟨k.val + 1, by omega⟩) (blockIdx b ⟨k.val, by omega⟩) := by
          rw [Equiv.swap_comm]
          exact congrArg₂ Equiv.swap (congrArg (blockIdx b) hj_eq) (congrArg (blockIdx b) hi_eq)
        rw [hsw]; exact hadj b k
      · let m : Fin q := ⟨j.val - 1, by omega⟩
        have him : i.val < m.val := by change i.val < j.val - 1; omega
        have hdiff_m : m.val - i.val = d := by change j.val - 1 - i.val = d; omega
        have h1 := ih b i m him hdiff_m
        have h2 : signedPermHat (Equiv.swap (blockIdx b j) (blockIdx b m)) (fun _ => false) ∈ Δ := by
          let k : Fin (q - 1) := ⟨j.val - 1, by omega⟩
          have hj_eq : j = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          have hm_eq : m = ⟨k.val, by omega⟩ := Fin.ext rfl
          have hsw : Equiv.swap (blockIdx b j) (blockIdx b m) =
              Equiv.swap (blockIdx b ⟨k.val + 1, by omega⟩) (blockIdx b ⟨k.val, by omega⟩) :=
            congrArg₂ Equiv.swap (congrArg (blockIdx b) hj_eq) (congrArg (blockIdx b) hm_eq)
          rw [hsw]; exact hadj b k
        let bi := blockIdx b i; let bj := blockIdx b j; let bm := blockIdx b m
        have him_ne : bi ≠ bm := fun h => by have := (blockIdx_inj hr h).2; simp [m, Fin.ext_iff] at this; omega
        have hij_ne : bi ≠ bj := fun h => by have := (blockIdx_inj hr h).2; simp [Fin.ext_iff] at this; omega
        have hjm_ne : bj ≠ bm := fun h => by have := (blockIdx_inj hr h).2; simp [m, Fin.ext_iff] at this; omega
        have hconj : Equiv.swap bi bj = (Equiv.swap bj bm).trans ((Equiv.swap bi bm).trans (Equiv.swap bj bm)) := by
          ext k; simp only [Equiv.trans_apply]
          by_cases hki : k = bi
          · subst hki; simp [Equiv.swap_apply_of_ne_of_ne hij_ne him_ne]
          · by_cases hkj : k = bj
            · subst hkj; simp [Equiv.swap_apply_of_ne_of_ne hij_ne him_ne]
            · by_cases hkm : k = bm
              · subst hkm
                simp [Equiv.swap_apply_of_ne_of_ne hij_ne.symm hjm_ne,
                  Equiv.swap_apply_of_ne_of_ne him_ne.symm hjm_ne.symm]
              · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_of_ne_of_ne hkj hkm,
                  Equiv.swap_apply_of_ne_of_ne hki hkm]
        have hprod : signedPermHat (Equiv.swap bj bm) (fun _ => false) *
            (signedPermHat (Equiv.swap bi bm) (fun _ => false) *
            signedPermHat (Equiv.swap bj bm) (fun _ => false)) =
            signedPermHat (Equiv.swap bi bj) (fun _ => false) := by
          rw [signedPermHat_mul, signedPermHat_mul, hconj]; rfl
        rw [← hprod]; exact Δ.mul_mem h2 (Δ.mul_mem h1 h2)
  have hswap_block : ∀ (b : Fin r) (i j : Fin q), i ≠ j →
      signedPermHat (Equiv.swap (blockIdx b i) (blockIdx b j)) (fun _ => false) ∈ Δ := by
    intro b i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · exact hswap_lt _ b i j hlt rfl
    · rw [Equiv.swap_comm]; exact hswap_lt _ b j i hgt rfl
  -- Step 3: Lift any permutation `σ : Equiv.Perm (Fin q)` onto block `b` (fixing all other blocks).
  let liftB (b : Fin r) (σ : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (q * r)) :=
    (blockEquiv q r hr).symm.trans
      ((Equiv.ofBijective (fun p : Fin r × Fin q => if p.1 = b then (p.1, σ p.2) else p)
        ⟨fun p₁ p₂ h => by
          rcases p₁ with ⟨b₁, i₁⟩; rcases p₂ with ⟨b₂, i₂⟩
          dsimp only at h
          split_ifs at h with h1 h2 h2
          · subst h1; subst h2; exact Prod.ext rfl (σ.injective (Prod.mk.inj h).2)
          · exact (h2 ((Prod.mk.inj h).1.symm.trans h1)).elim
          · exact (h1 ((Prod.mk.inj h).1.trans h2)).elim
          · exact h,
        fun ⟨b₁, i₁⟩ => by
          by_cases hb : b₁ = b
          · subst hb; exact ⟨(b₁, σ.symm i₁), by simp⟩
          · exact ⟨(b₁, i₁), by simp [hb]⟩⟩).trans (blockEquiv q r hr))
  have hliftB_one : ∀ b : Fin r, liftB b 1 = 1 := fun b => by
    ext k; dsimp only [liftB, Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.Perm.one_apply]
    split_ifs <;> simp
  have hliftB_swap : ∀ (b : Fin r) (i j : Fin q),
      liftB b (Equiv.swap i j) = Equiv.swap (blockIdx b i) (blockIdx b j) := by
    intro b i j; apply Equiv.ext; intro k
    dsimp only [liftB, Equiv.trans_apply, Equiv.ofBijective_apply]
    obtain ⟨⟨b', i'⟩, rfl⟩ := (blockEquiv q r hr).surjective k
    rw [Equiv.symm_apply_apply]
    change (blockEquiv q r hr (if b' = b then (b', Equiv.swap i j i') else (b', i'))) =
      Equiv.swap (blockIdx b i) (blockIdx b j) (blockIdx b' i')
    by_cases hb : b' = b
    · subst hb; simp only [↓reduceIte]; change blockIdx b' (Equiv.swap i j i') = _
      by_cases h1 : i' = i
      · subst h1; simp
      · by_cases h2 : i' = j
        · subst h2; simp
        · have h1' : blockIdx b' i' ≠ blockIdx b' i := fun h => h1 (blockIdx_inj hr h).2
          have h2' : blockIdx b' i' ≠ blockIdx b' j := fun h => h2 (blockIdx_inj hr h).2
          simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
    · simp only [hb, ↓reduceIte]; change blockIdx b' i' = _
      have h1' : blockIdx b' i' ≠ blockIdx b i := fun h => hb (blockIdx_inj hr h).1
      have h2' : blockIdx b' i' ≠ blockIdx b j := fun h => hb (blockIdx_inj hr h).1
      rw [Equiv.swap_apply_of_ne_of_ne h1' h2']
  have hliftB_mul : ∀ (b : Fin r) (σ₁ σ₂ : Equiv.Perm (Fin q)),
      liftB b (σ₁ * σ₂) = liftB b σ₁ * liftB b σ₂ := by
    intro b σ₁ σ₂; ext k
    obtain ⟨⟨b', i'⟩, rfl⟩ := (blockEquiv q r hr).surjective k
    simp only [liftB, Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.ofBijective_apply]
    by_cases hb : b' = b
    · subst hb; simp
    · simp [hb]
  have hliftB_mem : ∀ (b : Fin r) (σ : Equiv.Perm (Fin q)),
      signedPermHat (liftB b σ) (fun _ => false) ∈ Δ := by
    intro b σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => rw [hliftB_one, signedPermHat_one]; exact Δ.one_mem
    | swap_mul f i j hij ih =>
      rw [hliftB_mul, hliftB_swap]
      have hmul : signedPermHat (liftB b f) (fun _ => false) *
          signedPermHat (Equiv.swap (blockIdx b i) (blockIdx b j)) (fun _ => false) =
          signedPermHat (Equiv.swap (blockIdx b i) (blockIdx b j) * liftB b f) (fun _ => false) := by
        rw [signedPermHat_mul]; rfl
      rw [← hmul]; exact Δ.mul_mem ih (hswap_block b i j hij)
  -- Step 4: Decompose `π` into the product of `liftB b (σ b)` over all blocks `b : Fin r`!
  let σ : Fin r → Equiv.Perm (Fin q) := fun b =>
    Equiv.ofBijective
      (fun i : Fin q => ((blockEquiv q r hr).symm (π (blockIdx b i))).2)
      ⟨fun i₁ i₂ h => by
        have h1 : (π (blockIdx b i₁)).val % r = b.val := by rw [hπ, blockIdx_mod]
        have h2 : (π (blockIdx b i₂)).val % r = b.val := by rw [hπ, blockIdx_mod]
        have hpair : (blockEquiv q r hr).symm (π (blockIdx b i₁)) =
            (blockEquiv q r hr).symm (π (blockIdx b i₂)) :=
          Prod.ext (Fin.ext (by change (π (blockIdx b i₁)).val % r = (π (blockIdx b i₂)).val % r; rw [h1, h2])) h
        exact (blockIdx_inj hr (π.injective ((blockEquiv q r hr).symm.injective hpair))).2,
      fun j => by
        let k := π.symm (blockIdx b j)
        have hk_mod : k.val % r = b.val := by
          have := hπ k; rw [Equiv.apply_symm_apply, blockIdx_mod] at this; exact this.symm
        let i : Fin q := ((blockEquiv q r hr).symm k).2
        have hk_eq : blockIdx b i = k := by
          have h1 : (blockEquiv q r hr).symm k = (b, i) :=
            Prod.ext (Fin.ext hk_mod) rfl
          exact (congrArg (blockEquiv q r hr) h1.symm).trans ((blockEquiv q r hr).apply_symm_apply k)
        refine ⟨i, ?_⟩
        dsimp only; rw [hk_eq, Equiv.apply_symm_apply]
        exact congrArg Prod.snd ((blockEquiv q r hr).symm_apply_apply (b, j))⟩
  -- Prove by induction on `m ≤ r` that `∏_{b < m} liftB b (σ b)` agrees with `π` on blocks `< m`
  -- and fixes blocks `≥ m`, and lies in `Δ`!
  have hprefix : ∀ m : ℕ, (hm : m ≤ r) →
      ∃ τ : Equiv.Perm (Fin (q * r)),
        signedPermHat τ (fun _ => false) ∈ Δ ∧
        (∀ (b : Fin r) (i : Fin q),
          τ (blockIdx b i) = if b.val < m then π (blockIdx b i) else blockIdx b i) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, by rw [signedPermHat_one]; exact Δ.one_mem, fun b i => by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨τ, hτ_mem, hτ_app⟩ := ih (by omega)
      let bm : Fin r := ⟨m, by omega⟩
      refine ⟨liftB bm (σ bm) * τ, ?_, ?_⟩
      · have hmul : signedPermHat τ (fun _ => false) *
            signedPermHat (liftB bm (σ bm)) (fun _ => false) =
            signedPermHat (liftB bm (σ bm) * τ) (fun _ => false) := by
          rw [signedPermHat_mul]; rfl
        rw [← hmul]; exact Δ.mul_mem hτ_mem (hliftB_mem bm (σ bm))
      · intro b i
        rw [Equiv.Perm.mul_apply, hτ_app b i]
        by_cases hbm : b.val < m
        · simp only [hbm, ↓reduceIte, show b.val < m + 1 by omega]
          -- `π (blockIdx b i)` lies in block `b ≠ bm`, so `liftB bm _` fixes it!
          have hmod : (π (blockIdx b i)).val % r = b.val := by rw [hπ, blockIdx_mod]
          have hne_bm : ((blockEquiv q r hr).symm (π (blockIdx b i))).1 ≠ bm := by
            intro h; have := congrArg Fin.val h; change (π (blockIdx b i)).val % r = m at this; omega
          simp only [liftB, Equiv.trans_apply, Equiv.ofBijective_apply, hne_bm, ↓reduceIte,
            Equiv.apply_symm_apply]
        · simp only [hbm, ↓reduceIte]
          by_cases hbeq : b.val = m
          · have hbe : b = bm := Fin.ext hbeq
            subst hbe
            simp only [bm, show m < m + 1 by omega, ↓reduceIte]
            simp only [liftB, Equiv.trans_apply, Equiv.ofBijective_apply]
            have h1 : (blockEquiv q r hr).symm (blockIdx ⟨m, by omega⟩ i) = (⟨m, by omega⟩, i) :=
              (blockEquiv q r hr).symm_apply_apply (⟨m, by omega⟩, i)
            rw [h1]; simp only [↓reduceIte]
            have hσ : σ ⟨m, by omega⟩ i = ((blockEquiv q r hr).symm (π (blockIdx ⟨m, by omega⟩ i))).2 := rfl
            rw [hσ]
            have hmod : ((blockEquiv q r hr).symm (π (blockIdx ⟨m, by omega⟩ i))).1 = ⟨m, by omega⟩ :=
              Fin.ext (by change (π (blockIdx ⟨m, by omega⟩ i)).val % r = m; rw [hπ, blockIdx_mod])
            have hpair : (⟨m, by omega⟩, ((blockEquiv q r hr).symm (π (blockIdx ⟨m, by omega⟩ i))).2) =
                (blockEquiv q r hr).symm (π (blockIdx ⟨m, by omega⟩ i)) := Prod.ext hmod.symm rfl
            rw [hpair]; exact (blockEquiv q r hr).apply_symm_apply _
          · have hlt : ¬ b.val < m + 1 := by omega
            have hne_bm : b ≠ bm := fun h => hbeq (congrArg Fin.val h)
            simp only [hlt, ↓reduceIte, liftB, Equiv.trans_apply, Equiv.ofBijective_apply]
            have h1 : (blockEquiv q r hr).symm (blockIdx b i) = (b, i) :=
              (blockEquiv q r hr).symm_apply_apply (b, i)
            rw [h1]; simp [hne_bm, blockEquiv]
  obtain ⟨τ, hτ_mem, hτ_app⟩ := hprefix r le_rfl
  have hτ_eq : τ = π := by
    apply Equiv.ext; intro k
    obtain ⟨⟨b, i⟩, rfl⟩ := (blockEquiv q r hr).surjective k
    have h := hτ_app b i
    simp only [b.isLt, ↓reduceIte] at h
    exact h
  rwa [← hτ_eq]

open Classical in
/-- Finite family of reflection hyperplanes `u_{b, i} - u_{b, j} = 0` inside `Ablock_C_star q r`. -/
private noncomputable def Ablock_walls (q r : ℕ) : Finset (HatR (q * r) →ₗ[ℝ] ℝ) :=
  (Finset.univ.filter (fun p : Fin r × Fin q × Fin q => p.2.1 ≠ p.2.2)).image (fun p =>
    ({ toFun := fun x : HatR (q * r) =>
         x.2.1.ofLp (blockIdx p.1 p.2.1) - x.2.1.ofLp (blockIdx p.1 p.2.2)
       map_add' := fun x y => by simp; ring
       map_smul' := fun a x => by simp; ring } : HatR (q * r) →ₗ[ℝ] ℝ))

/-- **Explicit `CoxeterStarData (q * r)` for the `A_{q-1}^{\oplus r}` alcove star (`q ≥ 3, r ≥ 1`)**! -/
def Ablock_coxeterStarData {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) : CoxeterStarData (q * r) where
  ι := AblockIdx q r
  r := Ablock_wallRoot hq
  r_diag := Ablock_wallRoot_diag hq hr
  r_off := Ablock_wallRoot_off hq hr
  W0 := {g | ∃ π : Equiv.Perm (Fin (q * r)),
    (∀ k : Fin (q * r), (π k).val % r = k.val % r) ∧ g = signedPermHat π (fun _ => false)}
  W0_finite := by
    refine (hyperoctGroup_finite (q * r)).subset ?_
    rintro _ ⟨π, _, rfl⟩; exact ⟨⟨π, fun _ => false⟩, rfl⟩
  W0_sub_Δ := by
    rintro _ ⟨π, hπ, rfl⟩
    exact blockPerm_mem_Ablock_Δ hq hr π hπ
  C_star := Ablock_C_star q r
  C_star_open := by
    have h1 : IsOpen {x : HatR (q * r) | 0 < x.2.2} :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
    have h2 : IsOpen {x : HatR (q * r) | ∀ (b : Fin r) (i j : Fin q),
        |x.2.1.ofLp (blockIdx b i) - x.2.1.ofLp (blockIdx b j)| < x.2.2} := by
      have : {x : HatR (q * r) | ∀ (b : Fin r) (i j : Fin q),
          |x.2.1.ofLp (blockIdx b i) - x.2.1.ofLp (blockIdx b j)| < x.2.2} =
          ⋂ (p : Fin r × Fin q × Fin q),
            {x : HatR (q * r) |
              |x.2.1.ofLp (blockIdx p.1 p.2.1) - x.2.1.ofLp (blockIdx p.1 p.2.2)| < x.2.2} := by
        ext x; simp
      rw [this]
      refine isOpen_iInter_of_finite fun p => isOpen_lt ?_ (continuous_snd.comp continuous_snd)
      exact (((PiLp.continuous_apply 2 _ (blockIdx p.1 p.2.1)).comp (continuous_fst.comp continuous_snd)).sub
        ((PiLp.continuous_apply 2 _ (blockIdx p.1 p.2.2)).comp (continuous_fst.comp continuous_snd))).abs
    have h3 : IsOpen {x : HatR (q * r) | 2 * x.2.2 < x.1} :=
      isOpen_lt (continuous_const.mul (continuous_snd.comp continuous_snd)) continuous_fst
    exact h1.inter (h2.inter h3)
  C_star_cone := by
    intro c hc x ⟨ht, hbd, hs⟩
    refine ⟨mul_pos hc ht, fun b i j => ?_, by change 2 * (c * x.2.2) < c * x.1; nlinarith⟩
    have h1 := hbd b i j
    change |c * x.2.1.ofLp (blockIdx b i) - c * x.2.1.ofLp (blockIdx b j)| < c * x.2.2
    rw [← mul_sub, abs_mul, abs_of_pos hc]; nlinarith
  C_star_future := by
    intro x ⟨ht, _, hs⟩; change 0 < (x.1 + x.2.2) / 2; linarith
  walls := Ablock_walls q r
  walls_ne_zero := by
    classical
    intro φ hφ
    obtain ⟨⟨b, i, j⟩, hp, rfl⟩ := Finset.mem_image.mp hφ
    have hij : i ≠ j := (Finset.mem_filter.mp hp).2
    have hbij : blockIdx b i ≠ blockIdx b j := fun h => hij (blockIdx_inj hr h).2
    intro h0
    have := LinearMap.congr_fun h0 (0, eucBasis (blockIdx b i), 0)
    simp [eucBasis_ofLp, hbij.symm] at this
  chamber_cover := by
    classical
    intro x ⟨ht, hbd, hs⟩ hwalls
    -- Within each block `b : Fin r`, all coordinates `x.2.1 (blockIdx b i)` are pairwise distinct!
    have hdist : ∀ b : Fin r, Function.Injective (fun i : Fin q => x.2.1.ofLp (blockIdx b i)) := by
      intro b i j hij
      by_contra hne
      let φ : HatR (q * r) →ₗ[ℝ] ℝ :=
        { toFun := fun z => z.2.1.ofLp (blockIdx b i) - z.2.1.ofLp (blockIdx b j)
          map_add' := fun z w => by simp; ring
          map_smul' := fun a z => by simp; ring }
      have hmem : φ ∈ Ablock_walls q r :=
        Finset.mem_image.mpr ⟨(b, i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩
      exact hwalls φ hmem (sub_eq_zero.mpr hij)
    -- Sort each block `b` independently in strictly increasing order via `Finset.orderIsoOfFin`!
    let σ : Fin r → Equiv.Perm (Fin q) := fun b =>
      let S_vals : Finset ℝ := Finset.univ.image (fun i : Fin q => x.2.1.ofLp (blockIdx b i))
      have hS_card : S_vals.card = q := by
        rw [Finset.card_image_of_injective _ (hdist b), Finset.card_univ, Fintype.card_fin]
      let o : Fin q ≃o S_vals := S_vals.orderIsoOfFin hS_card
      let f_val : Fin q → S_vals := fun i =>
        ⟨x.2.1.ofLp (blockIdx b i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      have hf_bij : Function.Bijective f_val :=
        ⟨fun i j h => hdist b (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy; exact ⟨i, Subtype.ext hi⟩⟩
      o.toEquiv.trans (Equiv.ofBijective f_val hf_bij).symm
    have hstrict : ∀ b : Fin r, StrictMono (fun i : Fin q => x.2.1.ofLp (blockIdx b (σ b i))) := by
      intro b i₁ i₂ hlt
      dsimp only [σ]
      set S_vals : Finset ℝ := Finset.univ.image (fun i : Fin q => x.2.1.ofLp (blockIdx b i))
      have hS_card : S_vals.card = q := by
        rw [Finset.card_image_of_injective _ (hdist b), Finset.card_univ, Fintype.card_fin]
      let o : Fin q ≃o S_vals := S_vals.orderIsoOfFin hS_card
      let f_val : Fin q → S_vals := fun i =>
        ⟨x.2.1.ofLp (blockIdx b i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      have hf_bij : Function.Bijective f_val :=
        ⟨fun i j h => hdist b (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy; exact ⟨i, Subtype.ext hi⟩⟩
      have hval : ∀ k : Fin q,
          x.2.1.ofLp (blockIdx b ((o.toEquiv.trans (Equiv.ofBijective f_val hf_bij).symm) k)) =
            (o k).val := fun k =>
        congrArg Subtype.val ((Equiv.ofBijective f_val hf_bij).apply_symm_apply (o k))
      rw [hval i₁, hval i₂]
      exact o.strictMono hlt
    -- Combine block permutations into a single block-preserving permutation `π : Equiv.Perm (Fin (q * r))`!
    let π : Equiv.Perm (Fin (q * r)) :=
      (blockEquiv q r hr).symm.trans
        ((Equiv.ofBijective (fun p : Fin r × Fin q => (p.1, σ p.1 p.2))
          ⟨fun p₁ p₂ h => by
            have hb : p₁.1 = p₂.1 := (Prod.mk.inj h).1
            rcases p₁ with ⟨b₁, i₁⟩; rcases p₂ with ⟨b₂, i₂⟩
            dsimp only at hb h; subst hb
            exact Prod.ext rfl ((σ b₁).injective (Prod.mk.inj h).2),
          fun ⟨b, j⟩ => ⟨(b, (σ b).symm j), by simp⟩⟩).trans (blockEquiv q r hr))
    have hπ_app : ∀ (b : Fin r) (i : Fin q), π (blockIdx b i) = blockIdx b (σ b i) := fun b i => by
      simp only [π, Equiv.trans_apply, Equiv.ofBijective_apply]
      have h1 : (blockEquiv q r hr).symm (blockIdx b i) = (b, i) :=
        (blockEquiv q r hr).symm_apply_apply (b, i)
      rw [h1]; rfl
    have hπ_mod : ∀ k : Fin (q * r), (π k).val % r = k.val % r := fun k => by
      obtain ⟨⟨b, i⟩, rfl⟩ := (blockEquiv q r hr).surjective k
      change (π (blockIdx b i)).val % r = (blockIdx b i).val % r
      rw [hπ_app, blockIdx_mod, blockIdx_mod]
    refine ⟨signedPermHat π (fun _ => false), ⟨π, hπ_mod, rfl⟩, fun idx => ?_⟩
    have hw_coord : ∀ (b : Fin r) (i : Fin q),
        (signedPermHat π (fun _ => false) x).2.1.ofLp (blockIdx b i) =
          x.2.1.ofLp (blockIdx b (σ b i)) := fun b i => by
      simp [signedPermHat, hπ_app]
    rcases idx with ⟨b, i⟩ | b | ⟨⟩
    · simp only [Ablock_wallRoot, Q2R_apply, inner_neg_right, inner_sub_right,
        inner_eucBasis_right, mul_zero, add_zero, zero_sub, hw_coord]
      have hlt := hstrict b (show (⟨i.val, by omega⟩ : Fin q) < ⟨i.val + 1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by omega))
      linarith
    · simp only [Ablock_wallRoot, Q2R_apply, inner_sub_right, inner_eucBasis_right, hw_coord]
      have h1 : (signedPermHat π (fun _ => false) x).2.2 = x.2.2 := rfl
      have hlt := hbd b (σ b ⟨q - 1, by omega⟩) (σ b ⟨0, by omega⟩)
      have habs := le_abs_self (x.2.1.ofLp (blockIdx b (σ b ⟨q - 1, by omega⟩)) -
        x.2.1.ofLp (blockIdx b (σ b ⟨0, by omega⟩)))
      rw [h1]; linarith
    · simp only [Ablock_wallRoot, Q2R_apply, inner_zero_right]
      have h1 : (signedPermHat π (fun _ => false) x).1 = x.1 := rfl
      have h2 : (signedPermHat π (fun _ => false) x).2.2 = x.2.2 := rfl
      rw [h1, h2]; linarith

/-- Translation by ANY same-block root `e_{b, i} - e_{b, j}` (`i ≠ j`) lies in
`(Ablock_coxeterStarData hq hr).Δ`! -/
theorem transHatR_Ablock_root_mem_Δ {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r)
    (b : Fin r) (i j : Fin q) (hij : i ≠ j) :
    transHatR (eucBasis (blockIdx b i) - eucBasis (blockIdx b j)) ∈
      (Ablock_coxeterStarData hq hr).Δ := by
  let cs := Ablock_coxeterStarData hq hr
  let iA : Fin q := ⟨q - 1, by omega⟩
  let iB : Fin q := ⟨0, by omega⟩
  have hAB : iA ≠ iB := by simp [iA, iB, Fin.ext_iff]; omega
  have hbAB : blockIdx b iA ≠ blockIdx b iB := fun h => hAB (blockIdx_inj hr h).2
  -- Step 1: `transHatR (e_{b, q-1} - e_{b, 0}) = aff_b * swap (b, q-1) (b, 0) ∈ Δ`!
  have hθ_trans : transHatR (eucBasis (blockIdx b iA) - eucBasis (blockIdx b iB)) ∈ cs.Δ := by
    have haff : HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
        (Ablock_wallRoot hq (Sum.inr (Sum.inl b)))
        (Ablock_wallRoot_diag hq hr (Sum.inr (Sum.inl b))) ∈ cs.Δ :=
      Subgroup.subset_closure ⟨Sum.inr (Sum.inl b), rfl⟩
    have hsw : signedPermHat (Equiv.swap (blockIdx b iA) (blockIdx b iB)) (fun _ => false) ∈ cs.Δ := by
      refine blockPerm_mem_Ablock_Δ hq hr _ fun k => ?_
      by_cases h1 : k = blockIdx b iA
      · subst h1; simp [blockIdx_mod]
      · by_cases h2 : k = blockIdx b iB
        · subst h2; simp [blockIdx_mod]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have heq := rootRefl_aff_sub_mul_swap_eq_trans (blockIdx b iA) (blockIdx b iB) hbAB
    rw [← heq]; exact cs.Δ.mul_mem haff hsw
  -- Step 2: Conjugate by a within-block permutation `π` with `π (b, i) = (b, q-1)` and `π (b, j) = (b, 0)`!
  let bi := blockIdx b i; let bj := blockIdx b j
  let bA := blockIdx b iA; let bB := blockIdx b iB
  have hbij : bi ≠ bj := fun h => hij (blockIdx_inj hr h).2
  let τ₁ : Equiv.Perm (Fin (q * r)) := Equiv.swap bi bA
  let bj' := τ₁ bj
  have hbj'_ne : bj' ≠ bA := by
    intro h; have := τ₁.injective (h.trans (Equiv.swap_apply_left bi bA).symm); exact hbij this.symm
  let π : Equiv.Perm (Fin (q * r)) := Equiv.swap bj' bB * τ₁
  have hπi : π bi = bA := by
    simp only [π, Equiv.Perm.mul_apply, τ₁, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hbj'_ne.symm hbAB
  have hπj : π bj = bB := by simp [π, bj']
  have hτ₁_mod : ∀ k : Fin (q * r), (τ₁ k).val % r = k.val % r := fun k => by
    by_cases h1 : k = bi
    · subst h1; simp [τ₁, bi, bA, blockIdx_mod]
    · by_cases h2 : k = bA
      · subst h2; simp [τ₁, bi, bA, blockIdx_mod]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hbj'_mod : bj'.val % r = b.val := by rw [hτ₁_mod bj]; exact blockIdx_mod b j
  have hπ_mod : ∀ k : Fin (q * r), (π k).val % r = k.val % r := fun k => by
    simp only [π, Equiv.Perm.mul_apply]
    have hsw2 : ∀ m : Fin (q * r), (Equiv.swap bj' bB m).val % r = m.val % r := fun m => by
      by_cases h1 : m = bj'
      · subst h1; simp [hbj'_mod, bB, blockIdx_mod]
      · by_cases h2 : m = bB
        · subst h2; simp [hbj'_mod, bB, blockIdx_mod]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hsw2, hτ₁_mod]
  have himg : (signedPermHat π (fun _ => false) (0, eucBasis bA - eucBasis bB, 0)).2.1 =
      eucBasis bi - eucBasis bj := by
    ext k
    simp only [signedPermHat, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.sub_apply, eucBasis_ofLp, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hA : π k = bA ↔ k = bi := by rw [← hπi, π.injective.eq_iff]
    have hB : π k = bB ↔ k = bj := by rw [← hπj, π.injective.eq_iff]
    simp [hA, hB]
  have hconj := signedPermHat_conj_transHatR π (fun _ => false) (eucBasis bA - eucBasis bB)
  rw [himg] at hconj
  rw [← hconj]
  have hw := blockPerm_mem_Ablock_Δ hq hr π hπ_mod
  exact cs.Δ.mul_mem (cs.Δ.mul_mem hw hθ_trans) (cs.Δ.inv_mem hw)

/-- Finite normalizer subgroup `H(A_{q-1}^{\oplus r}) ≤ B_{qr}` consisting of global-sign
block-partition-preserving permutations `signedPermHat π (fun _ => s)`. -/
def Ablock_normGroup (q r : ℕ) : Subgroup (HatR (q * r) ≃ₗ[ℝ] HatR (q * r)) where
  carrier := {g | ∃ (π : Equiv.Perm (Fin (q * r))) (s : Bool),
    (∀ i j : Fin (q * r), i.val % r = j.val % r ↔ (π i).val % r = (π j).val % r) ∧
    g = signedPermHat π (fun _ => s)}
  one_mem' := ⟨1, false, fun _ _ => Iff.rfl, signedPermHat_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨π₁, s₁, h₁, rfl⟩ ⟨π₂, s₂, h₂, rfl⟩
    refine ⟨π₁.trans π₂, xor s₁ s₂, fun i j => ?_, signedPermHat_mul π₁ π₂ _ _⟩
    simp only [Equiv.trans_apply]
    exact (h₁ i j).trans (h₂ (π₁ i) (π₁ j))
  inv_mem' := by
    rintro _ ⟨π, s, hπ, rfl⟩
    refine ⟨π⁻¹, s, fun i j => ?_, signedPermHat_inv π _⟩
    have hi : π (π⁻¹ i) = i := Equiv.apply_symm_apply π i
    have hj : π (π⁻¹ j) = j := Equiv.apply_symm_apply π j
    have h1 := hπ (π⁻¹ i) (π⁻¹ j)
    rw [hi, hj] at h1
    exact h1.symm

theorem Ablock_normGroup_le_hyperoct (q r : ℕ) :
    Ablock_normGroup q r ≤ hyperoctGroup (q * r) := by
  rintro _ ⟨π, s, _, rfl⟩; exact ⟨⟨π, fun _ => s⟩, rfl⟩

theorem Ablock_normGroup_finite (q r : ℕ) :
    (Ablock_normGroup q r : Set (HatR (q * r) ≃ₗ[ℝ] HatR (q * r))).Finite :=
  (hyperoctGroup_finite (q * r)).subset (Ablock_normGroup_le_hyperoct q r)

theorem Ablock_normGroup_preserves_C_star {q r : ℕ} (hr : 1 ≤ r)
    {h : HatR (q * r) ≃ₗ[ℝ] HatR (q * r)} (hh : h ∈ Ablock_normGroup q r)
    {x : HatR (q * r)} (hx : x ∈ Ablock_C_star q r) :
    h x ∈ Ablock_C_star q r := by
  obtain ⟨π, s, hπ, rfl⟩ := hh
  rcases hx with ⟨ht, hbd, hs⟩
  refine ⟨ht, fun b i j => ?_, hs⟩
  have hsame : (π (blockIdx b i)).val % r = (π (blockIdx b j)).val % r :=
    (hπ (blockIdx b i) (blockIdx b j)).mp (by rw [blockIdx_mod, blockIdx_mod])
  let b' : Fin r := ⟨(π (blockIdx b i)).val % r, Nat.mod_lt _ (by omega)⟩
  let i' : Fin q := ((blockEquiv q r hr).symm (π (blockIdx b i))).2
  let j' : Fin q := ((blockEquiv q r hr).symm (π (blockIdx b j))).2
  have hpi : π (blockIdx b i) = blockIdx b' i' := by
    have h1 : (blockEquiv q r hr).symm (π (blockIdx b i)) = (b', i') := rfl
    exact ((blockEquiv q r hr).apply_symm_apply _).symm.trans (congrArg (blockEquiv q r hr) h1)
  have hpj : π (blockIdx b j) = blockIdx b' j' := by
    have h1 : (blockEquiv q r hr).symm (π (blockIdx b j)) = (b', j') :=
      Prod.ext (Fin.ext hsame.symm) rfl
    exact ((blockEquiv q r hr).apply_symm_apply _).symm.trans (congrArg (blockEquiv q r hr) h1)
  change |(if s = true then (-1 : ℝ) else 1) * x.2.1.ofLp (π (blockIdx b i)) -
      (if s = true then (-1 : ℝ) else 1) * x.2.1.ofLp (π (blockIdx b j))| < x.2.2
  rw [hpi, hpj, ← mul_sub, abs_mul]
  have hs1 : |(if s = true then (-1 : ℝ) else 1)| = 1 := by cases s <;> norm_num
  rw [hs1, one_mul]
  exact hbd b' i' j'

theorem Ablock_normGroup_normalizes_Δ {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r)
    {h : HatR (q * r) ≃ₗ[ℝ] HatR (q * r)} (hh : h ∈ Ablock_normGroup q r)
    {δ : HatR (q * r) ≃ₗ[ℝ] HatR (q * r)} (hδ : δ ∈ (Ablock_coxeterStarData hq hr).Δ) :
    h * δ * h⁻¹ ∈ (Ablock_coxeterStarData hq hr).Δ := by
  obtain ⟨π, s, hπ, rfl⟩ := hh
  let cs := Ablock_coxeterStarData hq hr
  have hconj_refl : ∀ (u : HatR (q * r)) (hu : Q2R (q * r) u u = -2),
      signedPermHat π (fun _ => s) * HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r)) u hu *
        (signedPermHat π (fun _ => s))⁻¹ =
      HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r)) (signedPermHat π (fun _ => s) u)
        (by rw [signedPermHat_isom, hu]) := by
    intro u hu; apply LinearEquiv.ext; intro x
    simp only [LinearEquiv.mul_apply, HGM.Core.CoxeterTits.rootReflEquiv_apply, map_add, map_smul]
    have h1 : signedPermHat π (fun _ => s) ((signedPermHat π (fun _ => s))⁻¹ x) = x := by
      rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]
    have h2 : Q2R (q * r) ((signedPermHat π (fun _ => s))⁻¹ x) u =
        Q2R (q * r) x (signedPermHat π (fun _ => s) u) := by
      rw [← signedPermHat_isom π (fun _ => s), h1]
    rw [h1, h2]
  have himg_diff : ∀ (b : Fin r) (i j : Fin q), i ≠ j →
      ∃ (b' : Fin r) (i' j' : Fin q), i' ≠ j' ∧
        (signedPermHat π (fun _ => s) (0, eucBasis (blockIdx b i) - eucBasis (blockIdx b j), 0)).2.1 =
          eucBasis (blockIdx b' i') - eucBasis (blockIdx b' j') := by
    intro b i j hij
    let k₁ := π⁻¹ (blockIdx b i)
    let k₂ := π⁻¹ (blockIdx b j)
    have hk_ne : k₁ ≠ k₂ := fun h => hij (blockIdx_inj hr (π⁻¹.injective h)).2
    have hk_same : k₁.val % r = k₂.val % r := by
      have := (hπ k₁ k₂).mpr (by simp [k₁, k₂, blockIdx_mod])
      exact this
    let b' : Fin r := ⟨k₁.val % r, Nat.mod_lt _ (by omega)⟩
    let i₁ : Fin q := ((blockEquiv q r hr).symm k₁).2
    let j₁ : Fin q := ((blockEquiv q r hr).symm k₂).2
    have hk1_eq : k₁ = blockIdx b' i₁ := by
      have h1 : (blockEquiv q r hr).symm k₁ = (b', i₁) := rfl
      exact ((blockEquiv q r hr).apply_symm_apply k₁).symm.trans (congrArg (blockEquiv q r hr) h1)
    have hk2_eq : k₂ = blockIdx b' j₁ := by
      have h1 : (blockEquiv q r hr).symm k₂ = (b', j₁) := Prod.ext (Fin.ext hk_same.symm) rfl
      exact ((blockEquiv q r hr).apply_symm_apply k₂).symm.trans (congrArg (blockEquiv q r hr) h1)
    have hij₁ : i₁ ≠ j₁ := fun h => hk_ne (by rw [hk1_eq, hk2_eq, h])
    have heq_sign : (signedPermHat π (fun _ => s) (0, eucBasis (blockIdx b i) - eucBasis (blockIdx b j), 0)).2.1 =
        (if s = true then (-1 : ℝ) else 1) • (eucBasis (blockIdx b' i₁) - eucBasis (blockIdx b' j₁)) := by
      ext k
      simp only [signedPermHat, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eucBasis_ofLp]
      have h1 : π k = blockIdx b i ↔ k = blockIdx b' i₁ := by
        rw [← hk1_eq]; exact Equiv.apply_eq_iff_eq_symm_apply π
      have h2 : π k = blockIdx b j ↔ k = blockIdx b' j₁ := by
        rw [← hk2_eq]; exact Equiv.apply_eq_iff_eq_symm_apply π
      simp [h1, h2]
    cases s
    · refine ⟨b', i₁, j₁, hij₁, ?_⟩; simpa using heq_sign
    · refine ⟨b', j₁, i₁, hij₁.symm, ?_⟩
      rw [heq_sign]; simp
  induction hδ using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨idx, rfl⟩ := hg
    rw [hconj_refl]
    rcases idx with ⟨b, i⟩ | b | ⟨⟩
    · have hij : (⟨i.val + 1, by omega⟩ : Fin q) ≠ ⟨i.val, by omega⟩ := by
        simp [Fin.ext_iff]
      obtain ⟨b', i', j', hij', himg⟩ := himg_diff b ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ hij
      have hroot : signedPermHat π (fun _ => s) (Ablock_wallRoot hq (Sum.inl (b, i))) =
          (0, -(eucBasis (blockIdx b' i') - eucBasis (blockIdx b' j')), 0) := by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        have hneg := congrArg Neg.neg himg
        rw [← hneg]
        ext k
        simp only [Ablock_wallRoot, signedPermHat, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, PiLp.neg_apply, mul_neg]
      have hbij' : blockIdx b' i' ≠ blockIdx b' j' := fun h => hij' (blockIdx_inj hr h).2
      have hrefl : HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
          (signedPermHat π (fun _ => s) (Ablock_wallRoot hq (Sum.inl (b, i))))
          (by rw [signedPermHat_isom, Ablock_wallRoot_diag hq hr]) =
          signedPermHat (Equiv.swap (blockIdx b' i') (blockIdx b' j')) (fun _ => false) := by
        rw [← rootRefl_sub_eq_swap_loc (blockIdx b' i') (blockIdx b' j') hbij']
        apply LinearEquiv.ext; intro x
        simp only [HGM.Core.CoxeterTits.rootReflEquiv_apply]; rw [hroot]
      change HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
          (signedPermHat π (fun _ => s) (Ablock_wallRoot hq (Sum.inl (b, i))))
          (by rw [signedPermHat_isom, Ablock_wallRoot_diag hq hr]) ∈ cs.Δ
      rw [hrefl]
      refine blockPerm_mem_Ablock_Δ hq hr _ fun k => ?_
      by_cases h1 : k = blockIdx b' i'
      · subst h1; simp [blockIdx_mod]
      · by_cases h2 : k = blockIdx b' j'
        · subst h2; simp [blockIdx_mod]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · have hij : (⟨q - 1, by omega⟩ : Fin q) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]; omega
      obtain ⟨b', i', j', hij', himg⟩ := himg_diff b ⟨q - 1, by omega⟩ ⟨0, by omega⟩ hij
      have hroot : signedPermHat π (fun _ => s) (Ablock_wallRoot hq (Sum.inr (Sum.inl b))) =
          (2, eucBasis (blockIdx b' i') - eucBasis (blockIdx b' j'), 0) := by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        simpa [Ablock_wallRoot] using himg
      have hbij' : blockIdx b' i' ≠ blockIdx b' j' := fun h => hij' (blockIdx_inj hr h).2
      have htrans_eq := rootRefl_aff_sub_mul_swap_eq_trans (blockIdx b' i') (blockIdx b' j') hbij'
      let sw := signedPermHat (Equiv.swap (blockIdx b' i') (blockIdx b' j')) (fun _ => false)
      have hsw_sq : sw * sw = 1 := by
        rw [signedPermHat_mul]
        have h1 : (Equiv.swap (blockIdx b' i') (blockIdx b' j')).trans
            (Equiv.swap (blockIdx b' i') (blockIdx b' j')) = 1 := by ext k; simp
        have h2 : (fun _ : Fin (q * r) => xor false false) = (fun _ => false) := rfl
        rw [h1, h2, signedPermHat_one]
      have haff_eq : HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
          (signedPermHat π (fun _ => s) (Ablock_wallRoot hq (Sum.inr (Sum.inl b))))
          (by rw [signedPermHat_isom, Ablock_wallRoot_diag hq hr]) =
          transHatR (eucBasis (blockIdx b' i') - eucBasis (blockIdx b' j')) * sw := by
        have h1 : HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
            (signedPermHat π (fun _ => s) (Ablock_wallRoot hq (Sum.inr (Sum.inl b))))
            (by rw [signedPermHat_isom, Ablock_wallRoot_diag hq hr]) =
            HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
              (2, eucBasis (blockIdx b' i') - eucBasis (blockIdx b' j'), 0)
              (by simp only [Q2R_apply, inner_sub_left, inner_sub_right, inner_eucBasis_eucBasis,
                    ↓reduceIte, hbij', hbij'.symm]; ring) := by
          apply LinearEquiv.ext; intro x
          simp only [HGM.Core.CoxeterTits.rootReflEquiv_apply]; rw [hroot]
        rw [h1, ← htrans_eq, mul_assoc, hsw_sq, mul_one]
      change HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
          (signedPermHat π (fun _ => s) (Ablock_wallRoot hq (Sum.inr (Sum.inl b))))
          (by rw [signedPermHat_isom, Ablock_wallRoot_diag hq hr]) ∈ cs.Δ
      rw [haff_eq]
      have hsw_mem : sw ∈ cs.Δ := by
        refine blockPerm_mem_Ablock_Δ hq hr _ fun k => ?_
        by_cases h1 : k = blockIdx b' i'
        · subst h1; simp [blockIdx_mod]
        · by_cases h2 : k = blockIdx b' j'
          · subst h2; simp [blockIdx_mod]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact cs.Δ.mul_mem (transHatR_Ablock_root_mem_Δ hq hr b' i' j' hij') hsw_mem
    · have hroot : signedPermHat π (fun _ => s) (Ablock_wallRoot hq (Sum.inr (Sum.inr ()))) =
          Ablock_wallRoot hq (Sum.inr (Sum.inr ())) := by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        ext k; simp [Ablock_wallRoot, signedPermHat]
      have h1 : HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
          (signedPermHat π (fun _ => s) (Ablock_wallRoot hq (Sum.inr (Sum.inr ()))))
          (by rw [signedPermHat_isom, Ablock_wallRoot_diag hq hr]) =
          HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
            (Ablock_wallRoot hq (Sum.inr (Sum.inr ())))
            (Ablock_wallRoot_diag hq hr (Sum.inr (Sum.inr ()))) := by
        apply LinearEquiv.ext; intro x
        simp only [HGM.Core.CoxeterTits.rootReflEquiv_apply]; rw [hroot]
      change HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
          (signedPermHat π (fun _ => s) (Ablock_wallRoot hq (Sum.inr (Sum.inr ()))))
          (by rw [signedPermHat_isom, Ablock_wallRoot_diag hq hr]) ∈ cs.Δ
      rw [h1]; exact Subgroup.subset_closure ⟨Sum.inr (Sum.inr ()), rfl⟩
  | one => simp
  | mul a b _ _ ha hb =>
    have hmul : signedPermHat π (fun _ => s) * (a * b) * (signedPermHat π (fun _ => s))⁻¹ =
        (signedPermHat π (fun _ => s) * a * (signedPermHat π (fun _ => s))⁻¹) *
        (signedPermHat π (fun _ => s) * b * (signedPermHat π (fun _ => s))⁻¹) := by group
    rw [hmul]; exact cs.Δ.mul_mem ha hb
  | inv a _ ha =>
    have hinv : signedPermHat π (fun _ => s) * a⁻¹ * (signedPermHat π (fun _ => s))⁻¹ =
        (signedPermHat π (fun _ => s) * a * (signedPermHat π (fun _ => s))⁻¹)⁻¹ := by group
    rw [hinv]; exact cs.Δ.inv_mem ha

theorem JHatR_mem_Ablock_ext {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) :
    JHatR (q * r) ∈ Subgroup.closure
      (((Ablock_coxeterStarData hq hr).Δ : Set (HatR (q * r) ≃ₗ[ℝ] HatR (q * r))) ∪
        (Ablock_normGroup q r : Set (HatR (q * r) ≃ₗ[ℝ] HatR (q * r))) ∪ {LinearEquiv.neg ℝ}) := by
  let cs := Ablock_coxeterStarData hq hr
  let Δ'' := Subgroup.closure
    ((cs.Δ : Set (HatR (q * r) ≃ₗ[ℝ] HatR (q * r))) ∪
      (Ablock_normGroup q r : Set (HatR (q * r) ≃ₗ[ℝ] HatR (q * r))) ∪ {LinearEquiv.neg ℝ})
  have hgen : HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
      (Ablock_wallRoot hq (Sum.inr (Sum.inr ())))
      (Ablock_wallRoot_diag hq hr (Sum.inr (Sum.inr ()))) ∈ cs.Δ :=
    Subgroup.subset_closure ⟨Sum.inr (Sum.inr ()), rfl⟩
  have hneg_u : signedPermHat (1 : Equiv.Perm (Fin (q * r))) (fun _ => true) ∈ Ablock_normGroup q r :=
    ⟨1, true, fun _ _ => Iff.rfl, rfl⟩
  have heq : signedPermHat (1 : Equiv.Perm (Fin (q * r))) (fun _ => true) *
      HGM.Core.CoxeterTits.rootReflEquiv (Q2R (q * r))
        (Ablock_wallRoot hq (Sum.inr (Sum.inr ())))
        (Ablock_wallRoot_diag hq hr (Sum.inr (Sum.inr ()))) = JHatR (q * r) := by
    apply LinearEquiv.ext; intro x
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [HGM.Core.CoxeterTits.rootReflEquiv_apply, Ablock_wallRoot, Q2R_apply, JHatR,
        signedPermHat]; ring
    · ext k
      simp [HGM.Core.CoxeterTits.rootReflEquiv_apply, Ablock_wallRoot, Q2R_apply, JHatR,
        signedPermHat]
    · simp [HGM.Core.CoxeterTits.rootReflEquiv_apply, Ablock_wallRoot, Q2R_apply, JHatR,
        signedPermHat]; ring
  rw [← heq]
  exact Δ''.mul_mem
    (Subgroup.subset_closure (Or.inl (Or.inr hneg_u)))
    (Subgroup.subset_closure (Or.inl (Or.inl hgen)))

/-- The unsigned (`negFlag = false`) or negated (`negFlag = true`) cyclic shift `±P_{qr}`
belongs to `Ablock_normGroup q r`. -/
theorem signedCyclePerm_mem_Ablock_normGroup {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) (negFlag : Bool) :
    signedPermHat (signedCyclePerm (by nlinarith : 1 ≤ q * r)) (fun _ => negFlag) ∈
      Ablock_normGroup q r := by
  refine ⟨signedCyclePerm (by nlinarith : 1 ≤ q * r), negFlag, fun i j => ?_, rfl⟩
  have hN : 1 ≤ q * r := by nlinarith
  have hmod_step : ∀ k : Fin (q * r),
      ((signedCyclePerm hN k).val % r) = (k.val + q * r - 1) % r := fun k => by
    change ((k.val + q * r - 1) % (q * r)) % r = (k.val + q * r - 1) % r
    exact Nat.mod_mod_of_dvd _ (dvd_mul_left r q)
  rw [hmod_step i, hmod_step j]
  have hmod_eq : ∀ k : Fin (q * r),
      (k.val + q * r - 1) % r = if k.val % r = 0 then r - 1 else k.val % r - 1 := fun k => by
    have hq1 : 1 ≤ q * r := hN
    have hrew : k.val + q * r - 1 = k.val + (q * r - 1) := by omega
    rw [hrew, Nat.add_mod]
    have hqr : (q * r - 1) % r = r - 1 := by
      have : q * r - 1 = (q - 1) * r + (r - 1) := by
        have hq' : 1 ≤ q := by omega
        calc q * r - 1 = ((q - 1) + 1) * r - 1 := by rw [Nat.sub_add_cancel hq']
          _ = (q - 1) * r + (r - 1) := by rw [add_mul, one_mul]; omega
      rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hqr]
    by_cases h0 : k.val % r = 0
    · simp [h0, Nat.mod_eq_of_lt (by omega : r - 1 < r)]
    · have hlt := Nat.mod_lt k.val (by omega : 0 < r)
      have hsum : k.val % r + (r - 1) = (k.val % r - 1) + r := by omega
      rw [if_neg h0, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod_eq i, hmod_eq j]
  have hi := Nat.mod_lt i.val (by omega : 0 < r)
  have hj := Nat.mod_lt j.val (by omega : 0 < r)
  split_ifs <;> omega

/-! ### 4. Unified `A_{q-1}^{\oplus r}` Block-Sum-Zero Hemisphere Engine -/

/-- Block-sum-zero spatial subspace `Ablock_S q r = {u | ∀ b : Fin r, ∑_{i : Fin q} u_{b + i r} = 0}`. -/
def Ablock_S (q r : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (q * r))) where
  carrier := {u | ∀ b : Fin r, ∑ i : Fin q, u.ofLp (blockIdx b i) = 0}
  zero_mem' := fun _ => by simp
  add_mem' := fun hu hv b => by simp [Finset.sum_add_distrib, hu b, hv b]
  smul_mem' := fun c _ hu b => by simp [← Finset.mul_sum, hu b]

theorem Ablock_S_finrank {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) :
    Module.finrank ℝ (Ablock_S q r) = (q - 1) * r := by
  let f : EuclideanSpace ℝ (Fin (q * r)) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun u b => ∑ i : Fin q, u.ofLp (blockIdx b i)
      map_add' := fun u v => by ext b; simp [Finset.sum_add_distrib]
      map_smul' := fun c u => by ext b; simp [← Finset.mul_sum] }
  have hker : LinearMap.ker f = Ablock_S q r := by
    ext u; simp [f, Ablock_S, funext_iff]
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨∑ b : Fin r, y b • eucBasis (blockIdx b ⟨0, by omega⟩), ?_⟩
    ext b₀
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, eucBasis_ofLp]
    rw [Finset.sum_eq_single b₀]
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin q)]
      · simp
      · intro i _ hi0
        have hne : blockIdx b₀ i ≠ blockIdx b₀ ⟨0, by omega⟩ := fun h => hi0 (blockIdx_inj hr h).2
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hne
      have h0 : ∑ i : Fin q, (if blockIdx b₀ i = blockIdx b ⟨0, by omega⟩ then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        have hne' : blockIdx b₀ i ≠ blockIdx b ⟨0, by omega⟩ := fun h => hne (blockIdx_inj hr h).1.symm
        simp [hne']
      rw [h0, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, finrank_top, Module.finrank_pi, Fintype.card_fin,
    finrank_euclideanSpace_fin] at hrank
  have hqr : (q - 1) * r + r = q * r := by
    have : q - 1 + 1 = q := by omega
    calc (q - 1) * r + r = (q - 1 + 1) * r := by ring
      _ = q * r := by rw [this]
  omega

/-- Global-signed cyclic shift `±P_{qr}` on `EuclideanSpace ℝ (Fin (q * r))`. -/
def blockCycleR {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) (negFlag : Bool) :
    EuclideanSpace ℝ (Fin (q * r)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (q * r)) where
  toFun u := WithLp.toLp 2 fun k =>
    (if negFlag then (-1 : ℝ) else 1) * u.ofLp (signedCyclePerm (by nlinarith : 1 ≤ q * r) k)
  invFun u := WithLp.toLp 2 fun k =>
    (if negFlag then (-1 : ℝ) else 1) * u.ofLp ((signedCyclePerm (by nlinarith : 1 ≤ q * r)).symm k)
  left_inv u := by
    ext k; dsimp only; rw [Equiv.apply_symm_apply]; cases negFlag <;> simp
  right_inv u := by
    ext k; dsimp only; rw [Equiv.symm_apply_apply]; cases negFlag <;> simp
  map_add' u v := by ext k; exact mul_add _ _ _
  map_smul' c u := by ext k; exact mul_left_comm _ _ _

theorem blockCycleR_isom {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) (negFlag : Bool)
    (u v : EuclideanSpace ℝ (Fin (q * r))) :
    inner ℝ (blockCycleR hq hr negFlag u) (blockCycleR hq hr negFlag v) = inner ℝ u v := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Fintype.sum_equiv (signedCyclePerm (by nlinarith : 1 ≤ q * r)) _ _ fun k => ?_
  simp only [blockCycleR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    RCLike.inner_apply, conj_trivial]
  cases negFlag <;> simp

theorem XHatR_blockCycleR_eq {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) (negFlag : Bool)
    (β : EuclideanSpace ℝ (Fin (q * r))) :
    XHatR (blockCycleR hq hr negFlag) (blockCycleR_isom hq hr negFlag) β =
      transHatR β * signedPermHat (signedCyclePerm (by nlinarith : 1 ≤ q * r)) (fun _ => negFlag) := by
  apply LinearEquiv.ext; rintro ⟨s, u, t⟩
  rfl

theorem blockCycleR_pow_coord {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) (negFlag : Bool)
    (m : ℕ) (u : EuclideanSpace ℝ (Fin (q * r))) (k : Fin (q * r)) :
    (((blockCycleR hq hr negFlag) ^ m) u).ofLp k =
      ((if negFlag then (-1 : ℝ) else 1) ^ m) *
        u.ofLp (((signedCyclePerm (by nlinarith : 1 ≤ q * r)) ^ m) k) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', LinearEquiv.mul_apply]
    change (if negFlag then (-1 : ℝ) else 1) *
      (((blockCycleR hq hr negFlag) ^ m) u).ofLp (signedCyclePerm (by nlinarith : 1 ≤ q * r) k) = _
    rw [ih]
    have hperm : ((signedCyclePerm (by nlinarith : 1 ≤ q * r)) ^ m)
        (signedCyclePerm (by nlinarith : 1 ≤ q * r) k) =
        ((signedCyclePerm (by nlinarith : 1 ≤ q * r)) ^ (m + 1)) k := by
      rw [pow_succ, Equiv.Perm.mul_apply]
    rw [hperm, pow_succ']; ring

theorem signedCyclePerm_pow_val {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (k : Fin N) :
    (((signedCyclePerm hN) ^ m) k).val = (k.val + m * (N - 1)) % N := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt k.isLt]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change ((((signedCyclePerm hN) ^ m) k).val + N - 1) % N = _
    rw [ih]
    have h1 : (k.val + m * (N - 1)) % N + N - 1 = (k.val + m * (N - 1)) % N + (N - 1) := by omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; ring

theorem blockCycleR_mem_Ablock_S {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) (negFlag : Bool)
    {u : EuclideanSpace ℝ (Fin (q * r))} (hu : u ∈ Ablock_S q r) :
    blockCycleR hq hr negFlag u ∈ Ablock_S q r := by
  intro b
  let hN : 1 ≤ q * r := by nlinarith
  have h1 : ∀ i : Fin q, (blockCycleR hq hr negFlag u).ofLp (blockIdx b i) =
      (if negFlag then (-1 : ℝ) else 1) * u.ofLp (signedCyclePerm hN (blockIdx b i)) := fun _ => rfl
  simp_rw [h1, ← Finset.mul_sum]
  let b' : Fin r := ⟨if b.val = 0 then r - 1 else b.val - 1, by split_ifs <;> omega⟩
  have hperm_block : ∀ i : Fin q,
      signedCyclePerm hN (blockIdx b i) =
        blockIdx b' ⟨if b.val = 0 then (i.val + q - 1) % q else i.val, by
          split_ifs
          · exact Nat.mod_lt _ (by omega)
          · exact i.isLt⟩ := by
    intro i; apply Fin.ext
    change (b.val + i.val * r + q * r - 1) % (q * r) = _
    by_cases hb0 : b.val = 0
    · simp only [hb0, ↓reduceIte, b', blockIdx]
      by_cases hi0 : i.val = 0
      · simp only [hi0, zero_mul, zero_add]
        have hq1 : (q - 1) % q = q - 1 := Nat.mod_eq_of_lt (by omega)
        rw [hq1]
        have hqr : q * r - 1 = (r - 1) + (q - 1) * r := by
          zify [show 1 ≤ q by omega, hr, show 1 ≤ q * r by nlinarith]; ring
        rw [Nat.mod_eq_of_lt (by omega : q * r - 1 < q * r), hqr]
      · have hmod : (i.val + q - 1) % q = i.val - 1 := by
          rw [show i.val + q - 1 = (i.val - 1) + q by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have hqr : i.val * r + q * r - 1 = ((r - 1) + (i.val - 1) * r) + q * r := by
          zify [show 1 ≤ i.val by omega, hr, show 1 ≤ i.val * r + q * r by nlinarith]; ring
        have hlt : (r - 1) + (i.val - 1) * r < q * r := by
          have : (i.val - 1 + 1) * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
          zify [show 1 ≤ i.val by omega, hr] at this ⊢; linarith
        rw [zero_add, hqr, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · simp only [hb0, ↓reduceIte, b', blockIdx]
      have hqr : b.val + i.val * r + q * r - 1 = ((b.val - 1) + i.val * r) + q * r := by omega
      have hlt : (b.val - 1) + i.val * r < q * r := by
        have := (blockIdx b i).isLt; change b.val + i.val * r < q * r at this; omega
      rw [hqr, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  have hsum_eq : ∑ i : Fin q, u.ofLp (signedCyclePerm hN (blockIdx b i)) =
      ∑ j : Fin q, u.ofLp (blockIdx b' j) := by
    simp_rw [hperm_block]
    let e : Fin q ≃ Fin q :=
      if b.val = 0 then (signedCyclePerm (by omega : 1 ≤ q)) else Equiv.refl _
    refine Fintype.sum_equiv e _ _ fun i => ?_
    dsimp [e]; split_ifs <;> rfl
  rw [hsum_eq, hu b', mul_zero]

theorem blockCycleR_symm_mem_Ablock_S {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) (negFlag : Bool)
    {u : EuclideanSpace ℝ (Fin (q * r))} (hu : u ∈ Ablock_S q r) :
    (blockCycleR hq hr negFlag).symm u ∈ Ablock_S q r := by
  let R := blockCycleR hq hr negFlag
  have hN : 1 ≤ q * r := by nlinarith
  have hRN : ∀ v : EuclideanSpace ℝ (Fin (q * r)),
      (R ^ (q * r)) v = ((if negFlag then (-1 : ℝ) else 1) ^ (q * r)) • v := by
    intro v; ext k
    rw [blockCycleR_pow_coord, PiLp.smul_apply, smul_eq_mul]
    have hk : ((signedCyclePerm hN) ^ (q * r)) k = k := by
      apply Fin.ext; rw [signedCyclePerm_pow_val]
      have : k.val + q * r * (q * r - 1) = k.val + (q * r - 1) * (q * r) := by ring
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    rw [hk]
  have hsymm_eq : R.symm u = ((if negFlag then (-1 : ℝ) else 1) ^ (q * r)) • (R ^ (q * r - 1)) u := by
    have h1 : R (((if negFlag then (-1 : ℝ) else 1) ^ (q * r)) • (R ^ (q * r - 1)) u) = u := by
      rw [map_smul, ← LinearEquiv.mul_apply, ← pow_succ', Nat.sub_add_cancel hN, hRN, smul_smul,
        ← mul_pow]
      have hsq : (if negFlag then (-1 : ℝ) else 1) * (if negFlag then (-1 : ℝ) else 1) = 1 := by
        cases negFlag <;> norm_num
      rw [hsq, one_pow, one_smul]
    exact R.symm_apply_eq.mpr h1.symm
  rw [hsymm_eq]
  apply Submodule.smul_mem
  have hpow : ∀ m, (R ^ m) u ∈ Ablock_S q r := by
    intro m; induction m with
    | zero => simpa using hu
    | succ m ih => rw [pow_succ', LinearEquiv.mul_apply]; exact blockCycleR_mem_Ablock_S hq hr negFlag ih
  exact hpow (q * r - 1)

/-- The canonical block-annihilating polynomial `∑_{m=0}^{q-1} (±1)^{r m} X^{r m}` kills
EVERY vector in `Ablock_S q r` under `blockCycleR hq hr negFlag`! -/
theorem blockCycleR_ann_Ablock_S {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) (negFlag : Bool)
    (u : EuclideanSpace ℝ (Fin (q * r))) (hu : u ∈ Ablock_S q r) :
    Polynomial.aeval (blockCycleR hq hr negFlag).toLinearMap
      (∑ m ∈ Finset.range q, C ((if negFlag then (-1 : ℝ) else 1) ^ (r * m)) * X ^ (r * m)) u = 0 := by
  rw [map_sum, LinearMap.sum_apply]
  ext k
  obtain ⟨⟨b, j⟩, rfl⟩ := (blockEquiv q r hr).surjective k
  rw [← inner_eucBasis_left, inner_sum]
  simp_rw [inner_eucBasis_left]
  have hterm : ∀ m ∈ Finset.range q,
      (Polynomial.aeval (blockCycleR hq hr negFlag).toLinearMap
        (C ((if negFlag then (-1 : ℝ) else 1) ^ (r * m)) * X ^ (r * m)) u).ofLp (blockIdx b j) =
      u.ofLp (blockIdx b ⟨(j.val + m * (q - 1)) % q, Nat.mod_lt _ (by omega)⟩) := by
    intro m _
    simp only [map_mul, Polynomial.aeval_C, aeval_linearEquiv_pow_loc,
      Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, LinearMap.smul_apply,
      Module.End.one_apply, PiLp.smul_apply, smul_eq_mul, blockCycleR_pow_coord]
    have hsq : ((if negFlag then (-1 : ℝ) else 1) ^ (r * m)) *
        ((if negFlag then (-1 : ℝ) else 1) ^ (r * m)) = 1 := by
      rw [← mul_pow]; cases negFlag <;> simp
    rw [← mul_assoc, hsq, one_mul]
    have hidx : ((signedCyclePerm (by nlinarith : 1 ≤ q * r)) ^ (r * m)) (blockIdx b j) =
        blockIdx b ⟨(j.val + m * (q - 1)) % q, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      rw [signedCyclePerm_pow_val]
      change (b.val + j.val * r + r * m * (q * r - 1)) % (q * r) =
        b.val + (j.val + m * (q - 1)) % q * r
      have h1 : b.val + j.val * r + r * m * (q * r - 1) =
          b.val + (j.val + m * (q - 1)) * r + (m * (r - 1)) * (q * r) := by
        zify [hr, show 1 ≤ q by omega, show 1 ≤ q * r by nlinarith]; ring
      rw [h1, Nat.add_mul_mod_self_right]
      have hdiv := Nat.div_add_mod (j.val + m * (q - 1)) q
      have h2 : b.val + (j.val + m * (q - 1)) * r =
          (b.val + (j.val + m * (q - 1)) % q * r) + ((j.val + m * (q - 1)) / q) * (q * r) := by
        have : (j.val + m * (q - 1)) * r = (q * ((j.val + m * (q - 1)) / q) + (j.val + m * (q - 1)) % q) * r := by
          rw [hdiv]
        linarith
      have hlt : b.val + (j.val + m * (q - 1)) % q * r < q * r := by
        have hm := Nat.mod_lt (j.val + m * (q - 1)) (by omega : 0 < q)
        have hb := b.isLt
        have : ((j.val + m * (q - 1)) % q + 1) * r ≤ q * r := Nat.mul_le_mul_right r hm
        nlinarith
      rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [hidx]
  change ∑ m ∈ Finset.range q,
      (Polynomial.aeval (blockCycleR hq hr negFlag).toLinearMap
        (C ((if negFlag then (-1 : ℝ) else 1) ^ (r * m)) * X ^ (r * m)) u).ofLp (blockIdx b j) = 0
  rw [Finset.sum_congr rfl hterm, ← Fin.sum_univ_eq_sum_range]
  let e : Fin q ≃ Fin q :=
    { toFun := fun m => ⟨(j.val + m.val * (q - 1)) % q, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(j.val + (q - i.val)) % q, Nat.mod_lt _ (by omega)⟩
      left_inv := fun m => by
        apply Fin.ext; dsimp only
        have hm := m.isLt; have hj := j.isLt
        have hlt : (j.val + m.val * (q - 1)) % q < q := Nat.mod_lt _ (by omega)
        have hstep : (j.val + (q - (j.val + m.val * (q - 1)) % q)) % q = m.val := by
          have hcong : (j.val + (q - (j.val + m.val * (q - 1)) % q)) +
              (j.val + m.val * (q - 1)) % q = j.val + q := by omega
          have hmod1 : (j.val + m.val * (q - 1)) + m.val = j.val + m.val * q := by
            have : m.val * (q - 1) + m.val = m.val * q := by
              calc m.val * (q - 1) + m.val = m.val * ((q - 1) + 1) := by ring
                _ = m.val * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
            omega
          have hmod2 : ((j.val + (q - (j.val + m.val * (q - 1)) % q)) +
              (j.val + m.val * (q - 1)) % q) % q = j.val % q := by
            rw [hcong, Nat.add_mod_right]
          have hmod3 : (m.val + (j.val + m.val * (q - 1)) % q) % q = j.val % q := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_comm m.val, hmod1,
              Nat.add_mul_mod_self_right]
          set a := (j.val + (q - (j.val + m.val * (q - 1)) % q)) % q
          set c := (j.val + m.val * (q - 1)) % q
          have ha : a < q := Nat.mod_lt _ (by omega)
          have hc : c < q := hlt
          have h1' : (a + c) % q = j.val % q := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmod2
          have h3' : (a + c) % q = (m.val + c) % q := h1'.trans hmod3.symm
          by_cases hac : a + c < q <;> by_cases hmc : m.val + c < q
          · rw [Nat.mod_eq_of_lt hac, Nat.mod_eq_of_lt hmc] at h3'; omega
          · rw [Nat.mod_eq_of_lt hac, show m.val + c = (m.val + c - q) + q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3'; omega
          · rw [Nat.mod_eq_of_lt hmc, show a + c = (a + c - q) + q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3'; omega
          · rw [show a + c = (a + c - q) + q by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), show m.val + c = (m.val + c - q) + q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3'; omega
        exact hstep
      right_inv := fun i => by
        apply Fin.ext; dsimp only
        have hi := i.isLt; have hj := j.isLt
        set m := (j.val + (q - i.val)) % q
        have hstep : (j.val + m * (q - 1)) % q = i.val := by
          have hm1 : (j.val + m * (q - 1) + m) % q = j.val % q := by
            have : m * (q - 1) + m = m * q := by
              calc m * (q - 1) + m = m * ((q - 1) + 1) := by ring
                _ = m * q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
            rw [add_assoc, this, Nat.add_mul_mod_self_right]
          have hm2 : (i.val + m) % q = j.val % q := by
            dsimp [m]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i.val + (j.val + (q - i.val)) = j.val + q by omega, Nat.add_mod_right]
          set a := (j.val + m * (q - 1)) % q
          have ha : a < q := Nat.mod_lt _ (by omega)
          have hm_lt : m < q := Nat.mod_lt _ (by omega)
          have h3' : (a + m) % q = (i.val + m) % q := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hm1.trans hm2.symm
          by_cases ham : a + m < q <;> by_cases him : i.val + m < q
          · rw [Nat.mod_eq_of_lt ham, Nat.mod_eq_of_lt him] at h3'; omega
          · rw [Nat.mod_eq_of_lt ham, show i.val + m = (i.val + m - q) + q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3'; omega
          · rw [Nat.mod_eq_of_lt him, show a + m = (a + m - q) + q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3'; omega
          · rw [show a + m = (a + m - q) + q by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), show i.val + m = (i.val + m - q) + q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3'; omega
        exact hstep }
  have hsum : ∑ m : Fin q, u.ofLp (blockIdx b ⟨(j.val + m.val * (q - 1)) % q, Nat.mod_lt _ (by omega)⟩) =
      ∑ i : Fin q, u.ofLp (blockIdx b i) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum, hu b]

/-- Invariant hemisphere subspace `Ablock_V q r z₀ = {(2 t + 2⟨z₀, u⟩, u, t) | u ∈ Ablock_S q r}`. -/
def Ablock_V (q r : ℕ) (z₀ : EuclideanSpace ℝ (Fin (q * r))) : Submodule ℝ (HatR (q * r)) where
  carrier := {x | x.2.1 ∈ Ablock_S q r ∧ x.1 = 2 * x.2.2 + 2 * inner ℝ z₀ x.2.1}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := fun ⟨hxS, hxs⟩ ⟨hyS, hys⟩ =>
    ⟨Submodule.add_mem _ hxS hyS, by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; linarith⟩
  smul_mem' := fun c _ ⟨hxS, hxs⟩ =>
    ⟨Submodule.smul_mem _ c hxS, by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right, hxs]; ring⟩

/-- **Unified `A_{q-1}^{\oplus r}` Star-Witness Thinness Theorem**:
Given any odd-degree (`d ≥ 5`) triple `T` whose transfer function matches `(blockCycleR, β)`
with `z₀ ∈ Ablock_S q r \ {0}`, `z₀ - R z₀ = β`, `transHatR β ∈ Δ`, `(q - 1) * r + 1 ≤ T.d`,
and an explicit witness `y ∈ Ablock_S q r ∩ z₀^⊥ ∩ Ablock_K q r` with `‖y‖^2 > 2`,
concludes `HGM.CompanionCoordinates.Thin T P Q hP hQ` unconditionally. -/
theorem Ablock_hemisphere_thin {q r : ℕ} (hq : 3 ≤ q) (hr : 1 ≤ r) (negFlag : Bool)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d)
    (huc : T.UnitCircle)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hdim_le : (q - 1) * r + 1 ≤ T.d)
    (β z₀ y : EuclideanSpace ℝ (Fin (q * r)))
    (hβ_ne : β ≠ 0)
    (hz₀_S : z₀ ∈ Ablock_S q r) (hz₀_ne : z₀ ≠ 0)
    (hdiff : z₀ - blockCycleR hq hr negFlag z₀ = β)
    (hβ_trans : transHatR β ∈ (Ablock_coxeterStarData hq hr).Δ)
    (hdelta_eq : T.delta = -((X - 1) *
        ∑ m ∈ Finset.range q, C ((if negFlag then (-1 : ℝ) else 1) ^ (r * m)) * X ^ (r * m)))
    (hmom : ∀ k : ℕ,
      Q2R (q * r) (eHatR (q * r))
        (((XHatR (blockCycleR hq hr negFlag) (blockCycleR_isom hq hr negFlag) β) ^ k) (eHatR (q * r))) =
        PowerSeries.coeff k (1 + T.functionSeries))
    (hy_S : y ∈ Ablock_S q r) (hy_ort : inner ℝ z₀ y = 0)
    (hy_K : y ∈ Ablock_K q r) (hy_2 : 2 < inner ℝ y y) :
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  let R := blockCycleR hq hr negFlag
  let hR := blockCycleR_isom hq hr negFlag
  let XH := XHatR R hR β
  let V := Ablock_V q r z₀
  have hdiff' : z₀ - R z₀ = β := hdiff
  have hβ_S : β ∈ Ablock_S q r := by
    rw [← hdiff']
    exact Submodule.sub_mem _ hz₀_S (blockCycleR_mem_Ablock_S hq hr negFlag hz₀_S)
  have he_V : eHatR (q * r) ∈ V := ⟨Submodule.zero_mem _, by simp [eHatR]⟩
  have hX_V : ∀ v ∈ V, XH v ∈ V := by
    rintro ⟨s, u, t⟩ ⟨huS, hs⟩
    refine ⟨Submodule.add_mem _ (blockCycleR_mem_Ablock_S hq hr negFlag huS)
      (Submodule.smul_mem _ t hβ_S), ?_⟩
    change s + 2 * inner ℝ β (R u) + inner ℝ β β * t = 2 * t + 2 * inner ℝ z₀ (R u + t • β)
    dsimp only at hs; rw [hs, ← hdiff']
    simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_comm (R z₀) z₀]
    rw [hR z₀ u, hR z₀ z₀]; ring
  have hX_symm_V : ∀ v ∈ V, XH.symm v ∈ V := by
    have hR_adj : ∀ a b, inner ℝ a (R.symm b) = inner ℝ (R a) b := fun a b => by
      have := hR a (R.symm b); rw [R.apply_symm_apply] at this; exact this.symm
    rintro ⟨s, u, t⟩ ⟨huS, hs⟩
    refine ⟨blockCycleR_symm_mem_Ablock_S hq hr negFlag
      (Submodule.sub_mem _ huS (Submodule.smul_mem _ t hβ_S)), ?_⟩
    change s - 2 * inner ℝ β u + inner ℝ β β * t = 2 * t + 2 * inner ℝ z₀ (R.symm (u - t • β))
    dsimp only at hs; rw [hs, hR_adj, ← hdiff']
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_right, real_inner_comm (R z₀) z₀]
    rw [hR z₀ z₀]; ring
  have hV_dim : Module.finrank ℝ V ≤ T.d := by
    let e : (Ablock_S q r × ℝ) ≃ₗ[ℝ] V :=
      { toFun := fun p => ⟨(2 * p.2 + 2 * inner ℝ z₀ p.1.val, p.1.val, p.2), ⟨p.1.property, rfl⟩⟩
        invFun := fun v => (⟨v.val.2.1, v.property.1⟩, v.val.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, ⟨_, hs⟩⟩ => Subtype.ext (Prod.ext hs.symm (Prod.ext rfl rfl))
        map_add' := fun _ _ => Subtype.ext (Prod.ext (by simp [inner_add_right]; ring) (Prod.ext rfl rfl))
        map_smul' := fun _ _ => Subtype.ext (Prod.ext (by simp [real_inner_smul_right]; ring) (Prod.ext rfl rfl)) }
    rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self, Ablock_S_finrank hq hr]
    exact hdim_le
  have hann : ∀ v ∈ V, Polynomial.aeval XH.toLinearMap T.delta v = 0 := by
    let qP : ℝ[X] := ∑ m ∈ Finset.range q, C ((if negFlag then (-1 : ℝ) else 1) ^ (r * m)) * X ^ (r * m)
    let v_fix : HatR (q * r) := (2 + 2 * inner ℝ z₀ z₀, z₀, 1)
    have hv_fix : XH v_fix = v_fix := by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · change 2 + 2 * inner ℝ z₀ z₀ + 2 * inner ℝ β (R z₀) + inner ℝ β β * 1 =
          2 + 2 * inner ℝ z₀ z₀
        rw [← hdiff']
        simp only [inner_sub_left, inner_sub_right, real_inner_comm (R z₀) z₀]
        rw [hR z₀ z₀]; ring
      · change R z₀ + (1 : ℝ) • β = z₀; rw [one_smul, ← hdiff']; abel
    let lift : EuclideanSpace ℝ (Fin (q * r)) →ₗ[ℝ] HatR (q * r) :=
      { toFun := fun w => (2 * inner ℝ z₀ w, w, 0)
        map_add' := fun _ _ => Prod.ext (by simp [inner_add_right]; ring) (Prod.ext rfl (by simp))
        map_smul' := fun _ _ => Prod.ext (by simp [real_inner_smul_right]; ring) (Prod.ext rfl (by simp)) }
    have hlift_X : ∀ w, XH (lift w) = lift (R w) := fun w => by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · change 2 * inner ℝ z₀ w + 2 * inner ℝ β (R w) + inner ℝ β β * 0 = 2 * inner ℝ z₀ (R w)
        rw [← hdiff', inner_sub_left, hR]; ring
      · change R w + (0 : ℝ) • β = R w; simp
    have hlift_poly : ∀ (F : ℝ[X]) (w : EuclideanSpace ℝ (Fin (q * r))),
        Polynomial.aeval XH.toLinearMap F (lift w) = lift (Polynomial.aeval R.toLinearMap F w) := by
      intro F
      induction F using Polynomial.induction_on' with
      | add p1 p2 hp1 hp2 => intro w; simp [map_add, hp1, hp2]
      | monomial k c =>
        intro w
        have hpow : ∀ m u, (XH.toLinearMap ^ m) (lift u) = lift ((R.toLinearMap ^ m) u) := by
          intro m; induction m with
          | zero => intro u; rfl
          | succ m ih =>
            intro u
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih,
              LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, hlift_X]
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
          LinearMap.smul_apply, Module.End.one_apply, hpow, map_smul]
    rintro ⟨s, u, t⟩ ⟨huS, hs⟩
    dsimp only at hs
    have hdecomp : ((s, u, t) : HatR (q * r)) = t • v_fix + lift (u - t • z₀) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change s = t * (2 + 2 * inner ℝ z₀ z₀) + 2 * inner ℝ z₀ (u - t • z₀)
        rw [hs, inner_sub_right, real_inner_smul_right]; ring
      · change u = t • z₀ + (u - t • z₀); abel
      · change t = t * 1 + 0; ring
    rw [hdelta_eq, map_neg, LinearMap.neg_apply, hdecomp, map_add, map_smul]
    have h1 : Polynomial.aeval XH.toLinearMap ((X - 1) * qP) v_fix = 0 := by
      rw [mul_comm (X - 1 : ℝ[X]) qP, map_mul, Module.End.mul_apply,
        show Polynomial.aeval XH.toLinearMap (X - 1 : ℝ[X]) v_fix = 0 by simp [hv_fix], map_zero]
    have h2 : Polynomial.aeval XH.toLinearMap ((X - 1) * qP) (lift (u - t • z₀)) = 0 := by
      rw [map_mul, Module.End.mul_apply, hlift_poly,
        blockCycleR_ann_Ablock_S hq hr negFlag _ (Submodule.sub_mem _ huS (Submodule.smul_mem _ t hz₀_S)),
        map_zero, map_zero]
    rw [h1, h2, smul_zero, add_zero, neg_zero]
  -- Apply `star_witness_hemisphere` and `star_restriction_thin`!
  obtain ⟨y'', hy''S, hy''_int, hy''_2, hy''_hemi⟩ :=
    star_witness_hemisphere hz₀_S hz₀_ne
      (Ablock_K_scale (q := q) (r := r)) (Ablock_K_convex q r).interior
      (Ablock_zero_mem_interior q r) hy_S hy_ort hy_K hy_2
  have huStar_V : bdryHat y'' ∈ V :=
    ⟨hy''S, by change inner ℝ y'' y'' = 2 * 1 + 2 * inner ℝ z₀ y''; linarith⟩
  have huStar_star : bdryHat y'' ∈ (Ablock_coxeterStarData hq hr).C_star :=
    bdryHat_mem_Ablock_C_star hr hy''_int hy''_2
  let cs := Ablock_coxeterStarData hq hr
  let H := Ablock_normGroup q r
  let Δ'' := Subgroup.closure
    ((cs.Δ : Set (HatR (q * r) ≃ₗ[ℝ] HatR (q * r))) ∪
      (H : Set (HatR (q * r) ≃ₗ[ℝ] HatR (q * r))) ∪ {LinearEquiv.neg ℝ})
  have hX_mem : XH ∈ Δ'' := by
    change XHatR (blockCycleR hq hr negFlag) (blockCycleR_isom hq hr negFlag) β ∈ Δ''
    rw [XHatR_blockCycleR_eq]
    exact Δ''.mul_mem
      (Subgroup.subset_closure (Or.inl (Or.inl hβ_trans)))
      (Subgroup.subset_closure (Or.inl (Or.inr (signedCyclePerm_mem_Ablock_normGroup hq hr negFlag))))
  have hJ_mem : JHatR (q * r) ∈ Δ'' := JHatR_mem_Ablock_ext hq hr
  exact (star_restriction_thin T hadm hodd hd5 huc P Q hP hQ R hR β hβ_ne V
    he_V hX_V hX_symm_V hann hmom cs H (Ablock_normGroup_finite q r)
    (fun h hh δ hδ => Ablock_normGroup_normalizes_Δ hq hr hh hδ)
    (fun h hh x hx => Ablock_normGroup_preserves_C_star hr hh hx)
    (fun h hh x hx => hyperoctGroup_preserves_futureTimelike (Ablock_normGroup_le_hyperoct q r hh) x hx)
    hX_mem hJ_mem (bdryHat y'') huStar_V huStar_star (bdryHat_null y'') (bdryHat_ne_zero y'')
    (bdryHat_eHatR_nonneg y'') hV_dim).2.2

/-! ### 5. The Three Rank-9 `A`-Block Star Witnesses (`N_3(4, 8, 9)`, `N_2(2, 4, 9)`, `N_2(1, 2, 9)`) -/

/-- Helper: finite-support concrete vector in `EuclideanSpace ℝ (Fin N)` from `Fin N → ℝ`. -/
private def mkEuc {N : ℕ} (v : Fin N → ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 v

/-- **Proposition 3.7(iii) (Part 2)**: `N_3(4, 8, 9)` is thin via `A_8` on `ℝ^9` with
`R = -P_9`, `z₀ = (1, -2, 2, -2, 1, 0, 0, 0, 0)`, and `y_9 = ω({0..8}, {1, 2, 5, 6})` (`‖y_9‖^2 = 20/9`). -/
theorem thin_N3_4_8_9 (h : (FMSParam.N3 4 8 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N3 4 8 9).pInt (FMSParam.N3 4 8 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  let T := FMSParam.toTriple h
  have hq : (3 : ℕ) ≤ 9 := by decide
  have hr : (1 : ℕ) ≤ 1 := le_rfl
  let R := blockCycleR hq hr true
  let hR := blockCycleR_isom hq hr true
  let β : EuclideanSpace ℝ (Fin (9 * 1)) :=
    (eucBasis ⟨0, by decide⟩ - eucBasis ⟨1, by decide⟩) +
      (eucBasis ⟨5, by decide⟩ - eucBasis ⟨4, by decide⟩)
  let z₀ : EuclideanSpace ℝ (Fin (9 * 1)) := mkEuc ![1, -2, 2, -2, 1, 0, 0, 0, 0]
  let y : EuclideanSpace ℝ (Fin (9 * 1)) :=
    mkEuc ![-4/9, 5/9, 5/9, -4/9, -4/9, 5/9, 5/9, -4/9, -4/9]
  -- 1. Check `β ≠ 0`, `z₀ ∈ Ablock_S`, `z₀ ≠ 0`, `z₀ - R z₀ = β`, `transHatR β ∈ Δ`:
  have hβ_ne : β ≠ 0 := by
    intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 9) => v.ofLp ⟨0, by decide⟩) h0
    norm_num [β, eucBasis_ofLp] at this
  have hz₀_S : z₀ ∈ Ablock_S 9 1 := by
    intro b; fin_cases b
    simp [z₀, mkEuc, blockIdx, Fin.sum_univ_succ]; norm_num
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 9) => v.ofLp ⟨0, by decide⟩) h0
    norm_num [z₀, mkEuc] at this
  have hdiff : z₀ - R z₀ = β := by
    ext k; fin_cases k <;> simp [z₀, R, blockCycleR, signedCyclePerm, mkEuc, β, eucBasis_ofLp] <;> norm_num
  have hβ_trans : transHatR β ∈ (Ablock_coxeterStarData hq hr).Δ := by
    dsimp only [β]; rw [transHatR_add]
    exact (Ablock_coxeterStarData hq hr).Δ.mul_mem
      (transHatR_Ablock_root_mem_Δ hq hr ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
      (transHatR_Ablock_root_mem_Δ hq hr ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨4, by decide⟩ (by decide))
  -- 2. Check `T.delta = -((X - 1) * ∑_{m<9} (-1)^m X^m)`:
  have hdelta_eq : T.delta = -((X - 1) *
      ∑ m ∈ Finset.range 9, C ((if true then (-1 : ℝ) else 1) ^ (1 * m)) * X ^ (1 * m)) := by
    have hκ2 : T.kappa2 = 1 := FMSParam.toTriple_kappa2 h
    obtain ⟨_, _, hdel⟩ := triple_delta_factor_odd_kappa2_loc T (by rw [hκ2]; exact odd_one)
    rw [hκ2, pow_one] at hdel
    rw [hdel]; congr 2
    rw [← FMSParam.toTriple_q_map h]
    have hZ : ((FMSParam.N3 4 8 9).qInt.comp (-X)).map (Int.castRingHom ℝ) =
        ∑ m ∈ Finset.range 9, C ((-1 : ℝ) ^ m) * X ^ m := by
      simp [FMSParam.qInt, blockGeomSum, Finset.sum_range_succ, Polynomial.add_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.map_add,
        Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_one]
      ring
    rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X] at hZ
    simpa only [↓reduceIte, one_mul] using hZ
  -- 3. Moments via diagonal sign conjugation `D = diag((-1)^i)` from `signedCycleR 9 (-1)`!
  have hmom : ∀ k : ℕ,
      Q2R (9 * 1) (eHatR (9 * 1)) (((XHatR R hR β) ^ k) (eHatR (9 * 1))) =
        PowerSeries.coeff k (1 + T.functionSeries) := by
    let D := signedPermHat (1 : Equiv.Perm (Fin 9)) (fun i => decide (Odd i.val))
    let Rs := signedCycleR (by decide : 1 ≤ 9) (-1) (Or.inr rfl)
    let hRs := signedCycleR_isom (by decide : 1 ≤ 9) (-1) (Or.inr rfl)
    let βs := betaCycle (by decide : 3 ≤ 9) (-1) (Or.inr rfl) 4 (-1)
    have hβs_val : βs = (eucBasis ⟨0, by decide⟩ + eucBasis ⟨1, by decide⟩) -
        (eucBasis ⟨4, by decide⟩ + eucBasis ⟨5, by decide⟩) := by
      dsimp only [βs, betaCycle]
      have h1 : signedCycleR (by decide : 1 ≤ 9) (-1) (Or.inr rfl) (eucBasis ⟨0, by decide⟩) =
          eucBasis ⟨1, by decide⟩ := by
        simpa using signedCycleR_pow_eucBasis_zero (by decide : 1 ≤ 9) (-1) (Or.inr rfl) 1 (by decide)
      have h4 := signedCycleR_pow_eucBasis_zero (by decide : 1 ≤ 9) (-1) (Or.inr rfl) 4 (by decide)
      have h5 := signedCycleR_pow_eucBasis_zero (by decide : 1 ≤ 9) (-1) (Or.inr rfl) 5 (by decide)
      rw [h1, h4, h5]; simp only [neg_one_smul]; abel
    have hD_inv : D⁻¹ = D := by
      rw [signedPermHat_inv]; congr 1
    have hD_e : D (eHatR 9) = eHatR 9 := by
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      ext k; simp [D, signedPermHat, eHatR]
    have hD_conj : D * XHatR Rs hRs βs * D⁻¹ = XHatR R hR β := by
      apply LinearEquiv.ext; rintro ⟨s, u, t⟩
      have hDu_R : ∀ w : EuclideanSpace ℝ (Fin 9),
          (D (0, Rs (D (0, w, 0)).2.1, 0)).2.1 = R w := fun w => by
        ext k; fin_cases k <;>
          simp [D, Rs, R, signedPermHat, signedCycleR, blockCycleR, signedCyclePerm] <;> norm_num
      have hDβ : (D (0, βs, 0)).2.1 = β := by
        rw [hβs_val]
        ext k; fin_cases k <;> simp [D, β, signedPermHat, eucBasis_ofLp] <;> norm_num
      have hD_isom_euc : ∀ a b : EuclideanSpace ℝ (Fin 9),
          inner ℝ (D (0, a, 0)).2.1 (D (0, b, 0)).2.1 = inner ℝ a b := fun a b => by
        have h1 := signedPermHat_isom (1 : Equiv.Perm (Fin 9)) (fun i => decide (Odd i.val)) (0, a, 0) (0, b, 0)
        change (0 * 0 + 0 * 0 - 2 * inner ℝ (D (0, a, 0)).2.1 (D (0, b, 0)).2.1) / 2 =
          (0 * 0 + 0 * 0 - 2 * inner ℝ a b) / 2 at h1
        linarith
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · rw [hD_inv]
        change (s + 2 * inner ℝ βs (Rs (D (0, u, 0)).2.1) + inner ℝ βs βs * t) =
          s + 2 * inner ℝ β (R u) + inner ℝ β β * t
        have h1 : inner ℝ βs (Rs (D (0, u, 0)).2.1) = inner ℝ β (R u) := by
          rw [← hD_isom_euc, hDβ, hDu_R]
        have h2 : inner ℝ βs βs = inner ℝ β β := by rw [← hD_isom_euc, hDβ]
        rw [h1, h2]
      · rw [hD_inv]
        change (D (0, Rs (D (0, u, 0)).2.1 + t • βs, 0)).2.1 = R u + t • β
        have hsplit : ((0 : ℝ), Rs (D (0, u, 0)).2.1 + t • βs, (0 : ℝ)) =
            ((0 : ℝ), Rs (D (0, u, 0)).2.1, (0 : ℝ)) + t • ((0 : ℝ), βs, (0 : ℝ)) :=
          Prod.ext (by simp) (Prod.ext (by simp) (by simp))
        rw [hsplit, map_add, map_smul]
        change (D (0, Rs (D (0, u, 0)).2.1, 0)).2.1 + t • (D (0, βs, 0)).2.1 = R u + t • β
        rw [hDu_R, hDβ]
    have hpow_eq : ∀ k : ℕ,
        Q2R 9 (eHatR 9) (((XHatR R hR β) ^ k) (eHatR 9)) =
          Q2R 9 (eHatR 9) (((XHatR Rs hRs βs) ^ k) (eHatR 9)) := fun k => by
      have hconj_pow : (XHatR R hR β) ^ k = D * (XHatR Rs hRs βs) ^ k * D⁻¹ := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, ih, ← hD_conj]; group
      rw [hconj_pow, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hD_inv, hD_e]
      have h1 := signedPermHat_isom (1 : Equiv.Perm (Fin 9)) (fun i => decide (Odd i.val))
        (eHatR 9) (((XHatR Rs hRs βs) ^ k) (eHatR 9))
      change Q2R 9 (D (eHatR 9)) (D (((XHatR Rs hRs βs) ^ k) (eHatR 9))) = _ at h1
      rw [hD_e] at h1; exact h1
    have hser := signed_cycle_moment_series (by decide : 3 ≤ 9) (-1) (Or.inr rfl) 4
      (by decide) (by decide) (-1) (Or.inr rfl)
    have hpoly_W : ((1 - X) ^ 2 * (1 - C (-1 : ℝ) * X ^ 9) : ℝ[X]) * (-(T.f.comp (-X))) =
        ((1 + X) ^ 2 * (1 + C (-1 : ℝ) * X ^ 4) * (1 + C ((-1 : ℝ) * (-1)) * X ^ (9 - 4))) * T.delta := by
      have hcombZ : (1 - X : ℤ[X]) ^ 2 * (1 + X ^ 9) * (-(FMSParam.N3 4 8 9).fInt.comp (-X)) =
          (1 + X) ^ 2 * (1 - X ^ 4) * (1 + X ^ 5) * (FMSParam.N3 4 8 9).gInt.comp (-X) := by
        simp [FMSParam.fInt, FMSParam.gInt, FMSParam.pInt, FMSParam.qInt, FMSParam.kappa1,
          FMSParam.kappa2, blockGeomSum, geomSum, altSum, Nat.even_iff,
          Finset.sum_range_succ, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp,
          Polynomial.X_comp, Polynomial.one_comp]
        ring
      have h1 := map_int_eq_real_loc hcombZ
      have hfR : T.f.comp (-X) = ((FMSParam.N3 4 8 9).fInt.comp (-X)).map (Int.castRingHom ℝ) := by
        rw [FMSParam.toTriple_f_eq_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
      have hgR : T.delta = ((FMSParam.N3 4 8 9).gInt.comp (-X)).map (Int.castRingHom ℝ) := by
        change T.g.comp (-X) = _
        rw [FMSParam.toTriple_g_eq_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
      rw [hfR, hgR]
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_neg, Polynomial.map_X, Polynomial.map_one] at h1
      simpa only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add, neg_neg] using h1
    have hD0 : (((1 - X) ^ 2 * (1 - C (-1 : ℝ) * X ^ 9) : ℝ[X])).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; norm_num
    have hW_eq := functionSeries_eq_of_poly_mul T h.odd_dim _ _ _ hD0 hser hpoly_W
    intro k
    rw [hpow_eq k]
    have hc := congrArg (PowerSeries.coeff k) (congrArg (1 + ·) hW_eq)
    simpa only [add_sub_cancel, PowerSeries.coeff_mk] using hc
  -- 4. Verify witness `y`: `y ∈ Ablock_S`, `⟨z₀, y⟩ = 0`, `y ∈ Ablock_K`, `‖y‖^2 = 20/9 > 2`!
  have hy_S : y ∈ Ablock_S 9 1 := by
    intro b; fin_cases b
    simp [y, mkEuc, blockIdx, Fin.sum_univ_succ]; norm_num
  have hy_ort : inner ℝ z₀ y = 0 := by
    rw [PiLp.inner_apply]
    simp [z₀, y, mkEuc, Fin.sum_univ_succ]; norm_num
  have hy_K : y ∈ Ablock_K 9 1 := by
    have hbd : ∀ k : Fin 9, -4/9 ≤ y.ofLp k ∧ y.ofLp k ≤ 5/9 := fun k => by
      fin_cases k <;> simp [y, mkEuc] <;> norm_num
    intro b i j
    obtain ⟨hi1, hi2⟩ := hbd (blockIdx b i)
    obtain ⟨hj1, hj2⟩ := hbd (blockIdx b j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hy_2 : 2 < inner ℝ y y := by
    rw [PiLp.inner_apply]
    simp [y, mkEuc, Fin.sum_univ_succ]; norm_num
  exact Ablock_hemisphere_thin hq hr true T (FMSParam.toTriple_admissible h) h.odd_dim h.five_le_dim
    (FMSParam.toTriple_unitCircle h) _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)
    (show (9 - 1) * 1 + 1 ≤ 9 by decide) β z₀ y hβ_ne hz₀_S hz₀_ne hdiff hβ_trans hdelta_eq hmom hy_S hy_ort hy_K hy_2

/-- **Proposition 3.7(iii) (Part 3)**: `N_2(2, 4, 9)` is thin via `A_4^{\oplus 2}` on `ℝ^{10}` (in dual
orientation) with `R = P_{10}`, `z₀ = (1, 2, 2, 2, 1, 0, 0, 0, 0, 0) - (4/5)•1_{10}`,
and `y_{10} = ω({0,2,4,6,8},{0,4}) + ω({1,3,5,7,9},{1,5,7})` (`‖y_{10}‖^2 = 12/5`). -/
theorem thin_N2_2_4_9 (h : (FMSParam.N2 2 4 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N2 2 4 9).pInt (FMSParam.N2 2 4 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  let T := FMSParam.toTriple h
  have hT_adm := FMSParam.toTriple_admissible h
  let Td := T.dual hT_adm
  have hTd_uc : Td.UnitCircle := by
    have huc := FMSParam.toTriple_unitCircle h
    constructor
    · intro z hz
      have : Polynomial.aeval (-z) T.q.poly = 0 := by
        change Polynomial.aeval z (T.q.poly.comp (-X)) = 0 at hz
        simpa [Polynomial.aeval_comp] using hz
      simpa using huc.2 (-z) this
    · intro z hz
      have : Polynomial.aeval (-z) T.p.poly = 0 := by
        change Polynomial.aeval z (T.p.poly.comp (-X)) = 0 at hz
        simpa [Polynomial.aeval_comp] using hz
      simpa using huc.1 (-z) this
  have hq : (3 : ℕ) ≤ 5 := by decide
  have hr : (1 : ℕ) ≤ 2 := by decide
  let R := blockCycleR hq hr false
  let hR := blockCycleR_isom hq hr false
  let β : EuclideanSpace ℝ (Fin (5 * 2)) :=
    (eucBasis ⟨0, by decide⟩ - eucBasis ⟨4, by decide⟩) +
      (eucBasis ⟨1, by decide⟩ - eucBasis ⟨5, by decide⟩)
  let z₀ : EuclideanSpace ℝ (Fin (5 * 2)) :=
    mkEuc ![1/5, 6/5, 6/5, 6/5, 1/5, -4/5, -4/5, -4/5, -4/5, -4/5]
  let y : EuclideanSpace ℝ (Fin (5 * 2)) :=
    mkEuc ![3/5, 2/5, -2/5, -3/5, 3/5, 2/5, -2/5, 2/5, -2/5, -3/5]
  have hβ_ne : β ≠ 0 := by
    intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 10) => v.ofLp ⟨0, by decide⟩) h0
    norm_num [β, eucBasis_ofLp] at this
  have hz₀_S : z₀ ∈ Ablock_S 5 2 := by
    intro b; fin_cases b <;> simp [z₀, mkEuc, blockIdx, Fin.sum_univ_five] <;> norm_num
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 10) => v.ofLp ⟨0, by decide⟩) h0
    norm_num [z₀, mkEuc] at this
  have hdiff : z₀ - R z₀ = β := by
    ext k; fin_cases k <;> simp [z₀, R, blockCycleR, signedCyclePerm, mkEuc, β, eucBasis_ofLp] <;> norm_num
  have hβ_trans : transHatR β ∈ (Ablock_coxeterStarData hq hr).Δ := by
    dsimp only [β]; rw [transHatR_add]
    exact (Ablock_coxeterStarData hq hr).Δ.mul_mem
      (transHatR_Ablock_root_mem_Δ hq hr ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))
      (transHatR_Ablock_root_mem_Δ hq hr ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide))
  have hTd_del : Td.delta = -T.f := by
    have hnu : T.nu = -1 := h.odd_dim.neg_one_pow
    change Td.g.comp (-X) = -T.f
    rw [T.dual_g hT_adm, hnu, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc,
      Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X, map_neg, map_one,
      neg_one_mul]
  have hTd_f : -(Td.f.comp (-X)) = T.g := by
    have hnu : T.nu = -1 := h.odd_dim.neg_one_pow
    rw [T.dual_f hT_adm, hnu, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc,
      Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X, map_neg, map_one,
      neg_one_mul, neg_neg]
  have hdelta_eq : Td.delta = -((X - 1) *
      ∑ m ∈ Finset.range 5, C ((if false then (-1 : ℝ) else 1) ^ (2 * m)) * X ^ (2 * m)) := by
    rw [hTd_del, FMSParam.toTriple_f_eq_map h]
    have hZ : (FMSParam.N2 2 4 9).fInt = (X - 1) * (1 + X ^ 2 + X ^ 4 + X ^ 6 + X ^ 8) := by
      simp [FMSParam.fInt, FMSParam.pInt, FMSParam.kappa1, blockGeomSum, Finset.sum_range_succ]
    rw [hZ]
    simp [Finset.sum_range_succ, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have hmom : ∀ k : ℕ,
      Q2R (5 * 2) (eHatR (5 * 2)) (((XHatR R hR β) ^ k) (eHatR (5 * 2))) =
        PowerSeries.coeff k (1 + Td.functionSeries) := by
    have hR_eq : R = signedCycleR (by decide : 1 ≤ 10) 1 (Or.inl rfl) := by
      apply LinearEquiv.ext; intro u; ext k; simp [R, blockCycleR, signedCycleR]
    have hβ_eq : β = betaCycle (by decide : 3 ≤ 10) 1 (Or.inl rfl) 4 (-1) := by
      dsimp only [betaCycle]
      have h1 : signedCycleR (by decide : 1 ≤ 10) 1 (Or.inl rfl) (eucBasis ⟨0, by decide⟩) =
          eucBasis ⟨1, by decide⟩ := by
        simpa using signedCycleR_pow_eucBasis_zero (by decide : 1 ≤ 10) 1 (Or.inl rfl) 1 (by decide)
      have h4 := signedCycleR_pow_eucBasis_zero (by decide : 1 ≤ 10) 1 (Or.inl rfl) 4 (by decide)
      have h5 := signedCycleR_pow_eucBasis_zero (by decide : 1 ≤ 10) 1 (Or.inl rfl) 5 (by decide)
      rw [h1, h4, h5]; simp only [neg_one_smul]; dsimp only [β]; abel
    have hXH_eq : XHatR R hR β =
        XHatR (signedCycleR (by decide : 1 ≤ 10) 1 (Or.inl rfl))
          (signedCycleR_isom (by decide : 1 ≤ 10) 1 (Or.inl rfl))
          (betaCycle (by decide : 3 ≤ 10) 1 (Or.inl rfl) 4 (-1)) := by
      apply LinearEquiv.ext; intro x
      simp only [XHatR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hR_eq, hβ_eq]
    have hser := signed_cycle_moment_series (by decide : 3 ≤ 10) 1 (Or.inl rfl) 4
      (by decide) (by decide) (-1) (Or.inr rfl)
    have hpoly_W : ((1 - X) ^ 2 * (1 - C (1 : ℝ) * X ^ 10) : ℝ[X]) * (-(Td.f.comp (-X))) =
        ((1 + X) ^ 2 * (1 + C (-1 : ℝ) * X ^ 4) * (1 + C ((-1 : ℝ) * 1) * X ^ (10 - 4))) * Td.delta := by
      rw [hTd_f, hTd_del, FMSParam.toTriple_f_eq_map h, FMSParam.toTriple_g_eq_map h]
      have hcombZ : (1 - X : ℤ[X]) ^ 2 * (1 - X ^ 10) * (FMSParam.N2 2 4 9).gInt =
          (1 + X) ^ 2 * (1 - X ^ 4) * (1 - X ^ 6) * (-(FMSParam.N2 2 4 9).fInt) := by
        simp [FMSParam.fInt, FMSParam.gInt, FMSParam.pInt, FMSParam.qInt, FMSParam.kappa1,
          FMSParam.kappa2, blockGeomSum, evenGeomSum, Finset.sum_range_succ]
        ring
      have h1 := map_int_eq_real_loc hcombZ
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_neg, Polynomial.map_X, Polynomial.map_one] at h1
      simpa only [map_neg, map_one, neg_mul, one_mul, sub_eq_add_neg] using h1
    have hD0 : (((1 - X) ^ 2 * (1 - C (1 : ℝ) * X ^ 10) : ℝ[X])).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; norm_num
    have hW_eq := functionSeries_eq_of_poly_mul Td h.odd_dim _ _ _ hD0 hser hpoly_W
    intro k; rw [hXH_eq]
    have hc := congrArg (PowerSeries.coeff k) (congrArg (1 + ·) hW_eq)
    simpa only [add_sub_cancel, PowerSeries.coeff_mk] using hc
  have hy_S : y ∈ Ablock_S 5 2 := by
    intro b; fin_cases b <;> simp [y, mkEuc, blockIdx, Fin.sum_univ_five] <;> norm_num
  have hy_ort : inner ℝ z₀ y = 0 := by
    rw [PiLp.inner_apply]
    simp [z₀, y, mkEuc, Fin.sum_univ_succ]; norm_num
  have hy_K : y ∈ Ablock_K 5 2 := by
    intro b i j; fin_cases b <;> fin_cases i <;> fin_cases j <;>
      simp [y, mkEuc, blockIdx] <;> norm_num
  have hy_2 : 2 < inner ℝ y y := by
    rw [PiLp.inner_apply]
    simp [y, mkEuc, Fin.sum_univ_succ]; norm_num
  have hthin_d := Ablock_hemisphere_thin hq hr false Td (T.dual_admissible hT_adm)
    h.odd_dim h.five_le_dim hTd_uc
    ((FMSParam.N2 2 4 9).qInt.comp (-X)) ((FMSParam.N2 2 4 9).pInt.comp (-X))
    (T.dual_p_map_int hT_adm _ (FMSParam.toTriple_q_map h))
    (T.dual_q_map_int hT_adm _ (FMSParam.toTriple_p_map h))
    (show (5 - 1) * 2 + 1 ≤ 9 by decide) β z₀ y hβ_ne hz₀_S hz₀_ne hdiff hβ_trans hdelta_eq hmom hy_S hy_ort hy_K hy_2
  exact (T.dual_thin_iff hT_adm _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)).mpr hthin_d

/-- **Proposition 3.7(iii) (Part 4)**: `N_2(1, 2, 9)` is thin via `A_2^{\oplus 4}` on `ℝ^{12}` (in dual
orientation) with `R = P_{12}`, `z₀ = (1, 2, 2, 2, 1, 0, ..., 0) - (2/3)•1_{12}`,
and `y_{12} = ω({0,4,8},{0,4}) + ω({1,5,9},{5,9}) + ω({2,6,10},{2}) + ω({3,7,11},{7})` (`‖y_{12}‖^2 = 8/3`). -/
theorem thin_N2_1_2_9 (h : (FMSParam.N2 1 2 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N2 1 2 9).pInt (FMSParam.N2 1 2 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  let T := FMSParam.toTriple h
  have hT_adm := FMSParam.toTriple_admissible h
  let Td := T.dual hT_adm
  have hTd_uc : Td.UnitCircle := by
    have huc := FMSParam.toTriple_unitCircle h
    constructor
    · intro z hz
      have : Polynomial.aeval (-z) T.q.poly = 0 := by
        change Polynomial.aeval z (T.q.poly.comp (-X)) = 0 at hz
        simpa [Polynomial.aeval_comp] using hz
      simpa using huc.2 (-z) this
    · intro z hz
      have : Polynomial.aeval (-z) T.p.poly = 0 := by
        change Polynomial.aeval z (T.p.poly.comp (-X)) = 0 at hz
        simpa [Polynomial.aeval_comp] using hz
      simpa using huc.1 (-z) this
  have hq : (3 : ℕ) ≤ 3 := le_rfl
  have hr : (1 : ℕ) ≤ 4 := by decide
  let R := blockCycleR hq hr false
  let hR := blockCycleR_isom hq hr false
  let β : EuclideanSpace ℝ (Fin (3 * 4)) :=
    (eucBasis ⟨0, by decide⟩ - eucBasis ⟨4, by decide⟩) +
      (eucBasis ⟨1, by decide⟩ - eucBasis ⟨5, by decide⟩)
  let z₀ : EuclideanSpace ℝ (Fin (3 * 4)) :=
    mkEuc ![1/3, 4/3, 4/3, 4/3, 1/3, -2/3, -2/3, -2/3, -2/3, -2/3, -2/3, -2/3]
  let y : EuclideanSpace ℝ (Fin (3 * 4)) :=
    mkEuc ![1/3, -2/3, 2/3, -1/3, 1/3, 1/3, -1/3, 2/3, -2/3, 1/3, -1/3, -1/3]
  have hβ_ne : β ≠ 0 := by
    intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 12) => v.ofLp ⟨0, by decide⟩) h0
    norm_num [β, eucBasis_ofLp] at this
  have hz₀_S : z₀ ∈ Ablock_S 3 4 := by
    intro b; fin_cases b <;> simp [z₀, mkEuc, blockIdx, Fin.sum_univ_three] <;> norm_num
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 12) => v.ofLp ⟨0, by decide⟩) h0
    norm_num [z₀, mkEuc] at this
  have hdiff : z₀ - R z₀ = β := by
    ext k; fin_cases k <;> simp [z₀, R, blockCycleR, signedCyclePerm, mkEuc, β, eucBasis_ofLp] <;> norm_num
  have hβ_trans : transHatR β ∈ (Ablock_coxeterStarData hq hr).Δ := by
    dsimp only [β]; rw [transHatR_add]
    exact (Ablock_coxeterStarData hq hr).Δ.mul_mem
      (transHatR_Ablock_root_mem_Δ hq hr ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
      (transHatR_Ablock_root_mem_Δ hq hr ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide))
  have hTd_del : Td.delta = -T.f := by
    have hnu : T.nu = -1 := h.odd_dim.neg_one_pow
    change Td.g.comp (-X) = -T.f
    rw [T.dual_g hT_adm, hnu, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc,
      Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X, map_neg, map_one,
      neg_one_mul]
  have hTd_f : -(Td.f.comp (-X)) = T.g := by
    have hnu : T.nu = -1 := h.odd_dim.neg_one_pow
    rw [T.dual_f hT_adm, hnu, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc,
      Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X, map_neg, map_one,
      neg_one_mul, neg_neg]
  have hdelta_eq : Td.delta = -((X - 1) *
      ∑ m ∈ Finset.range 3, C ((if false then (-1 : ℝ) else 1) ^ (4 * m)) * X ^ (4 * m)) := by
    rw [hTd_del, FMSParam.toTriple_f_eq_map h]
    have hZ : (FMSParam.N2 1 2 9).fInt = (X - 1) * (1 + X ^ 4 + X ^ 8) := by
      simp [FMSParam.fInt, FMSParam.pInt, FMSParam.kappa1, blockGeomSum, Finset.sum_range_succ]
    rw [hZ]
    simp [Finset.sum_range_succ, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have hmom : ∀ k : ℕ,
      Q2R (3 * 4) (eHatR (3 * 4)) (((XHatR R hR β) ^ k) (eHatR (3 * 4))) =
        PowerSeries.coeff k (1 + Td.functionSeries) := by
    have hR_eq : R = signedCycleR (by decide : 1 ≤ 12) 1 (Or.inl rfl) := by
      apply LinearEquiv.ext; intro u; ext k; simp [R, blockCycleR, signedCycleR]
    have hβ_eq : β = betaCycle (by decide : 3 ≤ 12) 1 (Or.inl rfl) 4 (-1) := by
      dsimp only [betaCycle]
      have h1 : signedCycleR (by decide : 1 ≤ 12) 1 (Or.inl rfl) (eucBasis ⟨0, by decide⟩) =
          eucBasis ⟨1, by decide⟩ := by
        simpa using signedCycleR_pow_eucBasis_zero (by decide : 1 ≤ 12) 1 (Or.inl rfl) 1 (by decide)
      have h4 := signedCycleR_pow_eucBasis_zero (by decide : 1 ≤ 12) 1 (Or.inl rfl) 4 (by decide)
      have h5 := signedCycleR_pow_eucBasis_zero (by decide : 1 ≤ 12) 1 (Or.inl rfl) 5 (by decide)
      rw [h1, h4, h5]; simp only [neg_one_smul]; dsimp only [β]; abel
    have hXH_eq : XHatR R hR β =
        XHatR (signedCycleR (by decide : 1 ≤ 12) 1 (Or.inl rfl))
          (signedCycleR_isom (by decide : 1 ≤ 12) 1 (Or.inl rfl))
          (betaCycle (by decide : 3 ≤ 12) 1 (Or.inl rfl) 4 (-1)) := by
      apply LinearEquiv.ext; intro x
      simp only [XHatR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hR_eq, hβ_eq]
    have hser := signed_cycle_moment_series (by decide : 3 ≤ 12) 1 (Or.inl rfl) 4
      (by decide) (by decide) (-1) (Or.inr rfl)
    have hpoly_W : ((1 - X) ^ 2 * (1 - C (1 : ℝ) * X ^ 12) : ℝ[X]) * (-(Td.f.comp (-X))) =
        ((1 + X) ^ 2 * (1 + C (-1 : ℝ) * X ^ 4) * (1 + C ((-1 : ℝ) * 1) * X ^ (12 - 4))) * Td.delta := by
      rw [hTd_f, hTd_del, FMSParam.toTriple_f_eq_map h, FMSParam.toTriple_g_eq_map h]
      have hcombZ : (1 - X : ℤ[X]) ^ 2 * (1 - X ^ 12) * (FMSParam.N2 1 2 9).gInt =
          (1 + X) ^ 2 * (1 - X ^ 4) * (1 - X ^ 8) * (-(FMSParam.N2 1 2 9).fInt) := by
        simp [FMSParam.fInt, FMSParam.gInt, FMSParam.pInt, FMSParam.qInt, FMSParam.kappa1,
          FMSParam.kappa2, blockGeomSum, evenGeomSum, Finset.sum_range_succ, Nat.even_iff]
        ring
      have h1 := map_int_eq_real_loc hcombZ
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_neg, Polynomial.map_X, Polynomial.map_one] at h1
      simpa only [map_neg, map_one, neg_mul, one_mul, sub_eq_add_neg] using h1
    have hD0 : (((1 - X) ^ 2 * (1 - C (1 : ℝ) * X ^ 12) : ℝ[X])).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; norm_num
    have hW_eq := functionSeries_eq_of_poly_mul Td h.odd_dim _ _ _ hD0 hser hpoly_W
    intro k; rw [hXH_eq]
    have hc := congrArg (PowerSeries.coeff k) (congrArg (1 + ·) hW_eq)
    simpa only [add_sub_cancel, PowerSeries.coeff_mk] using hc
  have hy_S : y ∈ Ablock_S 3 4 := by
    intro b; fin_cases b <;> simp [y, mkEuc, blockIdx, Fin.sum_univ_three] <;> norm_num
  have hy_ort : inner ℝ z₀ y = 0 := by
    rw [PiLp.inner_apply]
    simp [z₀, y, mkEuc, Fin.sum_univ_succ]; norm_num
  have hy_K : y ∈ Ablock_K 3 4 := by
    intro b i j; fin_cases b <;> fin_cases i <;> fin_cases j <;>
      simp [y, mkEuc, blockIdx] <;> norm_num
  have hy_2 : 2 < inner ℝ y y := by
    rw [PiLp.inner_apply]
    simp [y, mkEuc, Fin.sum_univ_succ]; norm_num
  have hthin_d := Ablock_hemisphere_thin hq hr false Td (T.dual_admissible hT_adm)
    h.odd_dim h.five_le_dim hTd_uc
    ((FMSParam.N2 1 2 9).qInt.comp (-X)) ((FMSParam.N2 1 2 9).pInt.comp (-X))
    (T.dual_p_map_int hT_adm _ (FMSParam.toTriple_q_map h))
    (T.dual_q_map_int hT_adm _ (FMSParam.toTriple_p_map h))
    (show (3 - 1) * 4 + 1 ≤ 9 by decide) β z₀ y hβ_ne hz₀_S hz₀_ne hdiff hβ_trans hdelta_eq hmom hy_S hy_ort hy_K hy_2
  exact (T.dual_thin_iff hT_adm _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)).mpr hthin_d

/-- **Proposition 3.7(iii) (`prop:star-witnesses`, exported as `proposition_5_6_low_rank_stars`)**:
The five low-rank star groups `M_3(5, 7)`, `M_3(7, 9)`, `N_3(4, 8, 9)`, `N_2(2, 4, 9)`, and
`N_2(1, 2, 9)` are all unconditionally thin. -/
theorem proposition_5_6_low_rank_stars :
    (∀ h : (FMSParam.M3 5 7).Admissible,
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.M3 5 7).pInt (FMSParam.M3 5 7).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (∀ h : (FMSParam.M3 7 9).Admissible,
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.M3 7 9).pInt (FMSParam.M3 7 9).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (∀ h : (FMSParam.N3 4 8 9).Admissible,
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.N3 4 8 9).pInt (FMSParam.N3 4 8 9).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (∀ h : (FMSParam.N2 2 4 9).Admissible,
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.N2 2 4 9).pInt (FMSParam.N2 2 4 9).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (∀ h : (FMSParam.N2 1 2 9).Admissible,
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.N2 1 2 9).pInt (FMSParam.N2 1 2 9).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) :=
  ⟨thin_M3_5_7, thin_M3_7_9, thin_N3_4_8_9, thin_N2_2_4_9, thin_N2_1_2_9⟩

end HGM.Lorentzian
