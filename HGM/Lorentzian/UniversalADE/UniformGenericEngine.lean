import HGM.Lorentzian.Classification.Bridge
import HGM.Lorentzian.RationalCore.SignedCycle

/-!
# Part II, §8.3: Universal High-Rank Generic-Seed Engine (`A(m, j)` and `D(m, j)`, `n ≥ 11`)

This module proves that EVERY admissible generic `FiniteCoreOrigin` (`A(m, j)` or `D(m, j)`,
either pre-dilation sign `negSign ∈ {false, true}`, any dilation `ℓ ≥ 1`, and any of the four
endpoint surgeries `S0, S2, Splus, Sminus`) of odd degree `n ≥ 11` is realized by a signed-cycle
model (`SignedCycle.hemisphere_model_results` or `SignedCycle.vertical_model_results`, directly on
`T` or via spectral duality on `T.dual`), yielding `T.Lorentzian`, Zariski density in `O(Q)`, and
`HGM.CompanionCoordinates.Thin` unconditionally.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.UniformGenericEngine

open HGM.Lorentzian
open HGM.Lorentzian.Classification
open HGM.Lorentzian.ClassificationBridge

/-! ### 1. Shared duality, degree, and polynomial helper lemmas -/

/-- For any odd-dimensional admissible triple `T`, `-((T.dual ha).f(-X)) = T.g` and
`(T.dual ha).delta = -T.f`. -/
theorem dual_neg_f_comp_neg_and_delta (T : HGM.Triple) (ha : T.Admissible) (hodd : Odd T.d) :
    -((T.dual ha).f.comp (-X)) = T.g ∧ (T.dual ha).delta = -T.f := by
  have hnu : T.nu = -1 := hodd.neg_one_pow
  constructor
  · rw [T.dual_f ha, hnu, map_neg, map_one, neg_one_mul, Polynomial.neg_comp, neg_neg,
      Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]
  · change (T.dual ha).g.comp (-X) = -T.f
    rw [T.dual_g ha, hnu, map_neg, map_one, neg_one_mul, Polynomial.neg_comp,
      Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]

/-- Spectral duality preserves `UnitCircle`. -/
theorem dual_unitCircle (T : HGM.Triple) (ha : T.Admissible) (huc : T.UnitCircle) :
    (T.dual ha).UnitCircle := by
  constructor
  · intro z hz
    have hq : Polynomial.aeval (-z) T.q.poly = 0 := by
      change Polynomial.aeval z (T.q.poly.comp (-X)) = 0 at hz
      simpa [Polynomial.aeval_comp] using hz
    simpa using huc.2 (-z) hq
  · intro z hz
    have hp : Polynomial.aeval (-z) T.p.poly = 0 := by
      change Polynomial.aeval z (T.p.poly.comp (-X)) = 0 at hz
      simpa [Polynomial.aeval_comp] using hz
    simpa using huc.1 (-z) hp

/-- Transfer `(Lorentzian, ZariskiDense, Thin)` from `T.dual ha` back to `T`. -/
theorem transfer_from_dual (T : HGM.Triple) (ha : T.Admissible) (hodd : Odd T.d)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hL : (T.dual ha).Lorentzian) (hδ : 2 < |(T.dual ha).traceDifference|)
    (hThin : HGM.CompanionCoordinates.Thin (T.dual ha) (Q.comp (-X)) (P.comp (-X))
      (T.dual_p_map_int ha Q hQ) (T.dual_q_map_int ha P hP)) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  have ⟨hL', _, hZ'⟩ := lorentzian_zariski_of_dual T ha hodd hL hδ
  exact ⟨hL', hZ', (T.dual_thin_iff ha P Q hP hQ).mpr hThin⟩

/-- Any admissible `FiniteCoreOrigin` realizing `T` has `o.degree = T.d`. -/
theorem realizesOrigin_degree (o : FiniteCoreOrigin) (ho : o.Admissible)
    (T : HGM.Triple) (hreal : RealizesOrigin o T) : o.degree = T.d := by
  obtain ⟨hseed_adm, hℓ1, _, hdeg5⟩ := ho
  set P₁ := (seedPolyPair o.seed o.negSign).1
  set P₀ := P₁.comp (X ^ o.dilation)
  have hP₀_deg : P₀.natDegree = o.coreRank := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    dsimp only [FiniteCoreOrigin.coreRank]
    cases hs : o.seed with
    | inl g =>
      rw [hs] at hseed_adm
      cases g with
      | A m j =>
        have h := seedPolyPair_fst_natDegree (.inl (.A m j)) o.negSign hseed_adm
        dsimp only [P₁]; rw [hs, h]
      | D m j =>
        have h := seedPolyPair_fst_natDegree (.inl (.D m j)) o.negSign hseed_adm
        dsimp only [P₁]; rw [hs, h]
    | inr sp =>
      rw [hs] at hseed_adm
      have h := seedPolyPair_fst_natDegree (.inr sp) o.negSign hseed_adm
      dsimp only [P₁]; rw [hs, h]
  have hcr_pos : 1 ≤ o.coreRank := by
    dsimp only [FiniteCoreOrigin.degree] at hdeg5
    cases hsu : o.surgery <;> simp only [hsu] at hdeg5 <;> omega
  have hP₀R_deg : (P₀.map (Int.castRingHom ℝ)).natDegree = o.coreRank := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP₀_deg]
  have hP₀R_ne : P₀.map (Int.castRingHom ℝ) ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hP₀R_deg; omega
  have hX1_ne : (X - 1 : ℝ[X]) ≠ 0 := (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero
  have hXm1_ne : (X + 1 : ℝ[X]) ≠ 0 := (Polynomial.monic_X_add_C (1 : ℝ)).ne_zero
  have hX1_deg : (X - 1 : ℝ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C (1 : ℝ)
  have hXm1_deg : (X + 1 : ℝ[X]).natDegree = 1 := Polynomial.natDegree_X_add_C (1 : ℝ)
  have hf_ne : T.f ≠ 0 := T.f_monic.ne_zero
  have hg_ne : T.g ≠ 0 := T.g_monic.ne_zero
  dsimp only [RealizesOrigin, FiniteCoreOrigin.dilatedPair] at hreal
  change match o.surgery with
    | .S0 => (X + 1) * T.f = (X - 1) * P₀.map (Int.castRingHom ℝ) ∧ _
    | .S2 => _ ∧ T.g = (X + 1) ^ 2 * P₀.map (Int.castRingHom ℝ)
    | .Splus => T.f = (X - 1) * P₀.map (Int.castRingHom ℝ) ∧ _
    | .Sminus => _ ∧ T.g = (X + 1) * P₀.map (Int.castRingHom ℝ) at hreal
  cases hsu : o.surgery <;> simp only [hsu] at hreal <;> simp only [FiniteCoreOrigin.degree, hsu]
  · have h := congrArg Polynomial.natDegree hreal.1
    rw [Polynomial.natDegree_mul hXm1_ne hf_ne, Polynomial.natDegree_mul hX1_ne hP₀R_ne,
      hXm1_deg, hX1_deg, T.f_natDegree, hP₀R_deg] at h
    omega
  · have h := congrArg Polynomial.natDegree hreal.2
    have hsq_ne : ((X + 1 : ℝ[X]) ^ 2) ≠ 0 := pow_ne_zero 2 hXm1_ne
    have hsq_deg : ((X + 1 : ℝ[X]) ^ 2).natDegree = 2 := by rw [Polynomial.natDegree_pow, hXm1_deg]
    rw [T.g_natDegree, Polynomial.natDegree_mul hsq_ne hP₀R_ne, hsq_deg, hP₀R_deg] at h
    omega
  · have h := congrArg Polynomial.natDegree hreal.1
    rw [T.f_natDegree, Polynomial.natDegree_mul hX1_ne hP₀R_ne, hX1_deg, hP₀R_deg] at h
    omega
  · have h := congrArg Polynomial.natDegree hreal.2
    rw [T.g_natDegree, Polynomial.natDegree_mul hXm1_ne hP₀R_ne, hXm1_deg, hP₀R_deg] at h
    omega

private theorem map_int_eq_real {A B : ℤ[X]} (h : A = B) :
    A.map (Int.castRingHom ℝ) = B.map (Int.castRingHom ℝ) :=
  congrArg (Polynomial.map (Int.castRingHom ℝ)) h

private theorem map_comp_neg_X (P : ℤ[X]) :
    (P.map (Int.castRingHom ℝ)).comp (-X) = (P.comp (-X)).map (Int.castRingHom ℝ) := by
  rw [show (-X : ℝ[X]) = (-X : ℤ[X]).map (Int.castRingHom ℝ) by simp, ← Polynomial.map_comp]

private theorem triple_delta_eq (T : HGM.Triple) : T.delta = T.g.comp (-X) := rfl

private theorem neg_X_pow_even {k : ℕ} (hk : Even k) : ((-X : ℤ[X]) ^ k) = X ^ k := by
  rw [neg_pow (X : ℤ[X]) k, hk.neg_one_pow, one_mul]

private theorem neg_X_pow_odd {k : ℕ} (hk : Odd k) : ((-X : ℤ[X]) ^ k) = -(X ^ k) := by
  rw [neg_pow (X : ℤ[X]) k, hk.neg_one_pow]; ring

private theorem geomSum_mul_eq (ℓ j : ℕ) :
    geomSum (ℓ * j) = geomSum ℓ * blockGeomSum ℓ j := by
  have hne : (X - 1 : ℤ[X]) ≠ 0 := (Polynomial.monic_X_sub_C (1 : ℤ)).ne_zero
  apply mul_left_cancel₀ hne
  rw [X_sub_one_mul_geomSum, ← mul_assoc, X_sub_one_mul_geomSum, X_pow_sub_one_mul_blockGeomSum]

private theorem geomSum_even_mul (ℓ m : ℕ) :
    geomSum (ℓ * (2 * m)) = (X ^ ℓ + 1) * geomSum ℓ * blockGeomSum (2 * ℓ) m := by
  have hne : (X - 1 : ℤ[X]) ≠ 0 := (Polynomial.monic_X_sub_C (1 : ℤ)).ne_zero
  apply mul_left_cancel₀ hne
  rw [X_sub_one_mul_geomSum]
  have hsq : (X ^ ℓ + 1 : ℤ[X]) * (X ^ ℓ - 1) = X ^ (2 * ℓ) - 1 := by
    rw [mul_comm 2 ℓ, pow_mul]; ring
  symm
  calc (X - 1 : ℤ[X]) * ((X ^ ℓ + 1) * geomSum ℓ * blockGeomSum (2 * ℓ) m)
      = ((X ^ ℓ + 1) * ((X - 1) * geomSum ℓ)) * blockGeomSum (2 * ℓ) m := by ring
    _ = (X ^ (2 * ℓ) - 1) * blockGeomSum (2 * ℓ) m := by rw [X_sub_one_mul_geomSum, hsq]
    _ = X ^ (ℓ * (2 * m)) - 1 := by rw [X_pow_sub_one_mul_blockGeomSum]; congr 1; ring

private theorem X_add_one_mul_blockGeomSum_two (t : ℕ) :
    (X + 1 : ℤ[X]) * blockGeomSum 2 t = geomSum (2 * t) := by
  have hne : (X - 1 : ℤ[X]) ≠ 0 := (Polynomial.monic_X_sub_C (1 : ℤ)).ne_zero
  apply mul_left_cancel₀ hne
  rw [X_sub_one_mul_geomSum, ← mul_assoc, show (X - 1 : ℤ[X]) * (X + 1) = X ^ 2 - 1 by ring,
    X_pow_sub_one_mul_blockGeomSum]

private theorem geomSum_comp_X_pow (m ℓ : ℕ) :
    (geomSum m).comp (X ^ ℓ) = blockGeomSum ℓ m := by
  unfold geomSum blockGeomSum
  rw [Polynomial.sum_comp]
  apply Finset.sum_congr rfl; intro i _
  rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm]

private theorem geomSum_eval_neg_one_odd {m : ℕ} (hm : Odd m) :
    (geomSum (m + 1)).eval (-1) = 0 := by
  have h := congrArg (fun P : ℤ[X] => P.eval (-1)) (X_sub_one_mul_geomSum (m + 1))
  have hev : Even (m + 1) := by obtain ⟨r, rfl⟩ := hm; exact ⟨r + 1, by omega⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, hev.neg_one_pow, sub_self] at h
  omega

private theorem geomSum_eval_neg_one_even {m : ℕ} (hm : Even m) :
    (geomSum (m + 1)).eval (-1) = 1 := by
  have h := congrArg (fun P : ℤ[X] => P.eval (-1)) (X_sub_one_mul_geomSum (m + 1))
  have hod : Odd (m + 1) := by obtain ⟨r, rfl⟩ := hm; exact ⟨r, by omega⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, hod.neg_one_pow] at h
  omega

private theorem blockGeomSum_monic_deg {ℓ k : ℕ} (hℓ : 0 < ℓ) (hk : 1 ≤ k) :
    (blockGeomSum ℓ k).Monic ∧ (blockGeomSum ℓ k).natDegree = ℓ * (k - 1) :=
  ⟨(blockGeomSum_natDegree_and_monic hℓ hk).2, (blockGeomSum_natDegree_and_monic hℓ hk).1⟩

private theorem blockAltSum_monic_deg {ℓ k : ℕ} (hℓ : 0 < ℓ) (hodd : Odd k) :
    (blockAltSum ℓ k).Monic ∧ (blockAltSum ℓ k).natDegree = ℓ * (k - 1) :=
  ⟨(blockAltSum_natDegree_and_monic hℓ hodd).2, (blockAltSum_natDegree_and_monic hℓ hodd).1⟩

private theorem poly_X_pow_sub_one_ne_zero {k : ℕ} (hk : 1 ≤ k) : (X ^ k - 1 : ℝ[X]) ≠ 0 := by
  intro h0
  have := congrArg (fun P : ℝ[X] => P.coeff 0) h0
  simp [show (0 : ℕ) ≠ k by omega] at this

private theorem poly_X_pow_add_one_ne_zero {k : ℕ} (hk : 1 ≤ k) : (X ^ k + 1 : ℝ[X]) ≠ 0 := by
  intro h0
  have := congrArg (fun P : ℝ[X] => P.coeff 0) h0
  simp [show (0 : ℕ) ≠ k by omega] at this

/-! ### 2. Three universal signed-cycle annihilation lemmas via polynomial divisibility -/

private theorem aeval_linearEquiv_pow {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] V) (k : ℕ) (v : V) :
    Polynomial.aeval L.toLinearMap (X ^ k : ℝ[X]) v = (L ^ k) v := by
  rw [map_pow, Polynomial.aeval_X, linearEquiv_toLinearMap_pow_apply]

private theorem hemisphereRawZ_eq_aeval {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (a : ℕ) :
    hemisphereRawZ hN σ hσ a =
      Polynomial.aeval (signedCycleR (by omega : 1 ≤ N) σ hσ).toLinearMap
        (((1 + X) * (geomSum a).map (Int.castRingHom ℝ)) : ℝ[X])
        (eucBasis ⟨0, by omega⟩) := by
  have hg : (geomSum a).map (Int.castRingHom ℝ) = ∑ i ∈ Finset.range a, (X : ℝ[X]) ^ i := by
    simp [geomSum, Polynomial.map_sum]
  rw [hg, map_mul, Module.End.mul_apply, map_sum, LinearMap.sum_apply, map_add, map_one,
    Polynomial.aeval_X, LinearMap.add_apply, Module.End.one_apply, map_sum]
  unfold hemisphereRawZ
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [aeval_linearEquiv_pow, pow_succ', LinearEquiv.mul_apply]; rfl

private theorem betaCycle_pos_eq_aeval {N : ℕ} (hN : 3 ≤ N) (a : ℕ) :
    betaCycle hN 1 (Or.inl rfl) a 1 =
      Polynomial.aeval (signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)).toLinearMap
        (((1 + X) * (1 + X ^ a)) : ℝ[X])
        (eucBasis ⟨0, by omega⟩) := by
  let R := signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)
  let e0 : EuclideanSpace ℝ (Fin N) := eucBasis ⟨0, by omega⟩
  have hexp : ((1 + X) * (1 + X ^ a) : ℝ[X]) = 1 + X + X ^ a + X ^ (a + 1) := by ring
  rw [hexp]
  simp only [map_add, map_one, Polynomial.aeval_X, aeval_linearEquiv_pow, LinearMap.add_apply,
    Module.End.one_apply, betaCycle, one_smul]
  change (e0 + R e0) + ((R ^ a) e0 + (R ^ (a + 1)) e0) = ((e0 + R e0) + (R ^ a) e0) + (R ^ (a + 1)) e0
  abel

private theorem aeval_signedCycleR_onesVec_real {N : ℕ} (hN : 1 ≤ N) (P : ℝ[X]) :
    Polynomial.aeval (signedCycleR hN 1 (Or.inl rfl)).toLinearMap P (onesVec N) =
      P.eval 1 • onesVec N := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply, linearEquiv_toLinearMap_pow_apply,
      signedCycleR_pow_onesVec, Polynomial.eval_monomial, one_pow, mul_one]

private theorem aeval_geomSum_e0_onesVec {N : ℕ} (hN : 1 ≤ N) :
    Polynomial.aeval (signedCycleR hN 1 (Or.inl rfl)).toLinearMap
      ((geomSum N).map (Int.castRingHom ℝ)) (eucBasis ⟨0, by omega⟩) = onesVec N := by
  have hg : (geomSum N).map (Int.castRingHom ℝ) = ∑ i ∈ Finset.range N, (X : ℝ[X]) ^ i := by
    simp [geomSum, Polynomial.map_sum]
  rw [hg, map_sum, LinearMap.sum_apply]
  have h1 : ∀ i ∈ Finset.range N,
      Polynomial.aeval (signedCycleR hN 1 (Or.inl rfl)).toLinearMap (X ^ i : ℝ[X])
        (eucBasis ⟨0, by omega⟩) =
      ((signedCycleR hN 1 (Or.inl rfl)) ^ i) (eucBasis ⟨0, by omega⟩) :=
    fun i _ => aeval_linearEquiv_pow _ i _
  rw [Finset.sum_congr rfl h1, signedCycleR_sum_orbit_eq_onesVec hN]

/-- Universal hemisphere annihilation for `σ = -1`:
if `(X^N + 1) ∣ qX * ((1 + X) * geomSum a)`, then `qX(R) z₀ = 0`. -/
private theorem hemisphere_ann_of_dvd_neg {N : ℕ} (hN : 3 ≤ N) (a : ℕ)
    (qX H : ℝ[X])
    (hdvd : qX * ((1 + X) * (geomSum a).map (Int.castRingHom ℝ)) = (X ^ N + 1) * H) :
    Polynomial.aeval (signedCycleR (by omega : 1 ≤ N) (-1) (Or.inr rfl)).toLinearMap qX
      (hemisphereCenter hN (-1) (Or.inr rfl) a) = 0 := by
  rw [hemisphereCenter, if_neg (by norm_num), hemisphereRawZ_eq_aeval, ← Module.End.mul_apply,
    ← map_mul, hdvd, map_mul, Module.End.mul_apply, map_add, map_one, LinearMap.add_apply,
    Module.End.one_apply, aeval_linearEquiv_pow, signedCycleR_pow_N]
  simp

/-- Universal hemisphere annihilation for `σ = +1`:
if `geomSum N ∣ qX * ((1 + X) * geomSum a)`, then `qX(R) z₀ = 0` automatically (the scalar
evaluation at `1` forces `H(1) = (2a/N) qX(1)`!). -/
private theorem hemisphere_ann_of_dvd_pos {N : ℕ} (hN : 3 ≤ N) (a : ℕ)
    (qX H : ℝ[X])
    (hdvd : qX * ((1 + X) * (geomSum a).map (Int.castRingHom ℝ)) =
      H * (geomSum N).map (Int.castRingHom ℝ)) :
    Polynomial.aeval (signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)).toLinearMap qX
      (hemisphereCenter hN 1 (Or.inl rfl) a) = 0 := by
  have hev := congrArg (fun P : ℝ[X] => P.eval 1) hdvd
  have hga : ((geomSum a).map (Int.castRingHom ℝ)).eval 1 = (a : ℝ) := by
    simp [geomSum, Polynomial.map_sum, Polynomial.eval_finset_sum]
  have hgN : ((geomSum N).map (Int.castRingHom ℝ)).eval 1 = (N : ℝ) := by
    simp [geomSum, Polynomial.map_sum, Polynomial.eval_finset_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    hga, hgN] at hev
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hH1 : H.eval 1 = (2 * (a : ℝ) / (N : ℝ)) * qX.eval 1 := by
    field_simp [hN_ne]; linarith
  rw [hemisphereCenter, if_pos rfl, map_sub, map_smul, hemisphereRawZ_eq_aeval,
    ← Module.End.mul_apply, ← map_mul, hdvd, map_mul, Module.End.mul_apply,
    aeval_geomSum_e0_onesVec, aeval_signedCycleR_onesVec_real, aeval_signedCycleR_onesVec_real,
    smul_smul, hH1, sub_self]

/-- Universal vertical annihilation (`σ = ε = +1`):
if `geomSum N ∣ qX * ((1 + X) * (1 + X^a))`, then `qX(R) β' = 0` automatically! -/
private theorem vertical_ann_of_dvd {N : ℕ} (hN : 3 ≤ N) (a : ℕ)
    (qX H : ℝ[X])
    (hdvd : qX * ((1 + X) * (1 + X ^ a)) = H * (geomSum N).map (Int.castRingHom ℝ)) :
    Polynomial.aeval (signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)).toLinearMap qX
      (verticalBetaPrime hN a) = 0 := by
  have hev := congrArg (fun P : ℝ[X] => P.eval 1) hdvd
  have hgN : ((geomSum N).map (Int.castRingHom ℝ)).eval 1 = (N : ℝ) := by
    simp [geomSum, Polynomial.map_sum, Polynomial.eval_finset_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_pow, one_pow, hgN] at hev
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hH1 : H.eval 1 = (4 / (N : ℝ)) * qX.eval 1 := by
    field_simp [hN_ne]; linarith
  rw [verticalBetaPrime, map_sub, map_smul, betaCycle_pos_eq_aeval,
    ← Module.End.mul_apply, ← map_mul, hdvd, map_mul, Module.End.mul_apply,
    aeval_geomSum_e0_onesVec, aeval_signedCycleR_onesVec_real, aeval_signedCycleR_onesVec_real,
    smul_smul, hH1, sub_self]

/-! ### 3. Generic seed family `A(m, j)` (all signs, dilations, surgeries, `n ≥ 11`) -/

/-- Unified hemisphere/vertical solver for an `A(m, j)` dilated core pair once the effective
triple `T_eff` satisfies the exact `(1 - s x^ℓ)` cleared relations. -/
private theorem generic_A_hemi_pos {N ℓ j : ℕ} (hN : 3 ≤ N)
    (ha1 : 1 ≤ ℓ * j) (haN : ℓ * j < N)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d) (hd11 : 11 ≤ T.d)
    (huc : T.UnitCircle) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly) (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (qZ : ℤ[X]) (hqZ_mon : qZ.Monic) (hqZ_deg : qZ.natDegree + 1 ≤ T.d)
    (hdel : T.delta = -((X - 1) * qZ.map (Int.castRingHom ℝ)))
    (hqZ_dvd : qZ * (1 + X) * geomSum ℓ = geomSum N ∨ qZ * geomSum ℓ = geomSum N)
    (hpoly_W : ((1 - X) ^ 2 * (1 - C (1 : ℝ) * X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
      ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - C (1 : ℝ) * X ^ (N - ℓ * j))) * T.delta) :
    T.Lorentzian ∧ 2 < |T.traceDifference| ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  have hqR_ne : qZ.map (Int.castRingHom ℝ) ≠ 0 := (hqZ_mon.map (Int.castRingHom ℝ)).ne_zero
  have hqR_deg : (qZ.map (Int.castRingHom ℝ)).natDegree + 1 ≤ T.d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; exact hqZ_deg
  have hqz : Polynomial.aeval (signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)).toLinearMap
      (qZ.map (Int.castRingHom ℝ)) (hemisphereCenter hN 1 (Or.inl rfl) (ℓ * j)) = 0 := by
    rcases hqZ_dvd with h1 | h2
    · apply hemisphere_ann_of_dvd_pos hN (ℓ * j) (qZ.map (Int.castRingHom ℝ))
        ((blockGeomSum ℓ j).map (Int.castRingHom ℝ))
      have hZ : qZ * ((1 + X) * geomSum (ℓ * j)) = blockGeomSum ℓ j * geomSum N := by
        rw [geomSum_mul_eq]
        calc qZ * ((1 + X) * (geomSum ℓ * blockGeomSum ℓ j))
            = blockGeomSum ℓ j * (qZ * (1 + X) * geomSum ℓ) := by ring
          _ = blockGeomSum ℓ j * geomSum N := by rw [h1]
      simpa [Polynomial.map_mul, Polynomial.map_add] using map_int_eq_real hZ
    · apply hemisphere_ann_of_dvd_pos hN (ℓ * j) (qZ.map (Int.castRingHom ℝ))
        (((1 + X) * blockGeomSum ℓ j).map (Int.castRingHom ℝ))
      have hZ : qZ * ((1 + X) * geomSum (ℓ * j)) = (1 + X) * blockGeomSum ℓ j * geomSum N := by
        rw [geomSum_mul_eq]
        calc qZ * ((1 + X) * (geomSum ℓ * blockGeomSum ℓ j))
            = (1 + X) * blockGeomSum ℓ j * (qZ * geomSum ℓ) := by ring
          _ = (1 + X) * blockGeomSum ℓ j * geomSum N := by rw [h2]
      simpa [Polynomial.map_mul, Polynomial.map_add] using map_int_eq_real hZ
  obtain ⟨⟨hL, hδ, hZ⟩, hTh⟩ := hemisphere_model_results hN 1 (Or.inl rfl) (ℓ * j) ha1 haN T
    hadm hodd hd5 huc P Q hP hQ (qZ.map (Int.castRingHom ℝ)) hqR_ne hqR_deg (Or.inl hdel) hqz hpoly_W
  exact ⟨hL, hδ, hZ, hTh hd11⟩

private theorem generic_A_hemi_neg {N ℓ r : ℕ} (hN : 3 ≤ N) (hr_ev : Even r)
    (ha1 : 1 ≤ ℓ * r) (haN : ℓ * r < N)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d) (hd11 : 11 ≤ T.d)
    (huc : T.UnitCircle) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly) (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (qZ : ℤ[X]) (hqZ_mon : qZ.Monic) (hqZ_deg : qZ.natDegree + 1 ≤ T.d)
    (hdel : T.delta = -((X - 1) * qZ.map (Int.castRingHom ℝ)))
    (hqZ_dvd : (X ^ ℓ + 1) * qZ = X ^ N + 1)
    (hpoly_W : ((1 - X) ^ 2 * (1 - C (-1 : ℝ) * X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
      ((1 + X) ^ 2 * (1 - X ^ (ℓ * r)) * (1 - C (-1 : ℝ) * X ^ (N - ℓ * r))) * T.delta) :
    T.Lorentzian ∧ 2 < |T.traceDifference| ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  have hqR_ne : qZ.map (Int.castRingHom ℝ) ≠ 0 := (hqZ_mon.map (Int.castRingHom ℝ)).ne_zero
  have hqR_deg : (qZ.map (Int.castRingHom ℝ)).natDegree + 1 ≤ T.d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; exact hqZ_deg
  obtain ⟨t, ht⟩ := hr_ev
  have hr2 : r = 2 * t := by omega
  have hqz : Polynomial.aeval (signedCycleR (by omega : 1 ≤ N) (-1) (Or.inr rfl)).toLinearMap
      (qZ.map (Int.castRingHom ℝ)) (hemisphereCenter hN (-1) (Or.inr rfl) (ℓ * r)) = 0 := by
    apply hemisphere_ann_of_dvd_neg hN (ℓ * r) (qZ.map (Int.castRingHom ℝ))
      (((1 + X) * geomSum ℓ * blockGeomSum (2 * ℓ) t).map (Int.castRingHom ℝ))
    have hZ : qZ * ((1 + X) * geomSum (ℓ * r)) =
        (X ^ N + 1) * ((1 + X) * geomSum ℓ * blockGeomSum (2 * ℓ) t) := by
      rw [hr2, geomSum_even_mul]
      calc qZ * ((1 + X) * ((X ^ ℓ + 1) * geomSum ℓ * blockGeomSum (2 * ℓ) t))
          = ((X ^ ℓ + 1) * qZ) * ((1 + X) * geomSum ℓ * blockGeomSum (2 * ℓ) t) := by ring
        _ = _ := by rw [hqZ_dvd]
    simpa [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow] using map_int_eq_real hZ
  obtain ⟨⟨hL, hδ, hZ⟩, hTh⟩ := hemisphere_model_results hN (-1) (Or.inr rfl) (ℓ * r) ha1 haN T
    hadm hodd hd5 huc P Q hP hQ (qZ.map (Int.castRingHom ℝ)) hqR_ne hqR_deg (Or.inl hdel) hqz hpoly_W
  exact ⟨hL, hδ, hZ, hTh hd11⟩

private theorem generic_A_vert {N ℓ j : ℕ} (hN : 3 ≤ N) (hj_odd : Odd j)
    (ha1 : 1 ≤ ℓ * j) (haN : ℓ * j < N)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d) (hd11 : 11 ≤ T.d)
    (huc : T.UnitCircle) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly) (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (qZ : ℤ[X]) (hqZ_mon : qZ.Monic) (hqZ_deg : qZ.natDegree + 3 ≤ T.d)
    (hdel : T.delta = -((X - 1) ^ 3 * qZ.map (Int.castRingHom ℝ)))
    (hqZ_dvd : (X + 1) * (X ^ ℓ + 1) * qZ = geomSum N ∨ (X ^ ℓ + 1) * qZ = geomSum N)
    (hpoly_W : ((1 - X) ^ 2 * (1 - X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
      ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j))) * T.delta) :
    T.Lorentzian ∧ 2 < |T.traceDifference| ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  have hqR_ne : qZ.map (Int.castRingHom ℝ) ≠ 0 := (hqZ_mon.map (Int.castRingHom ℝ)).ne_zero
  have hqR_deg : (qZ.map (Int.castRingHom ℝ)).natDegree + 3 ≤ T.d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; exact hqZ_deg
  have hba : (X ^ ℓ + 1 : ℤ[X]) * blockAltSum ℓ j = 1 + X ^ (ℓ * j) := by
    rw [X_pow_add_one_mul_blockAltSum hj_odd, add_comm]
  have hqβ : Polynomial.aeval (signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)).toLinearMap
      (qZ.map (Int.castRingHom ℝ)) (verticalBetaPrime hN (ℓ * j)) = 0 := by
    rcases hqZ_dvd with h1 | h2
    · apply vertical_ann_of_dvd hN (ℓ * j) (qZ.map (Int.castRingHom ℝ))
        ((blockAltSum ℓ j).map (Int.castRingHom ℝ))
      have hZ : qZ * ((1 + X) * (1 + X ^ (ℓ * j))) = blockAltSum ℓ j * geomSum N := by
        rw [← hba]
        calc qZ * ((1 + X) * ((X ^ ℓ + 1) * blockAltSum ℓ j))
            = blockAltSum ℓ j * ((X + 1) * (X ^ ℓ + 1) * qZ) := by ring
          _ = blockAltSum ℓ j * geomSum N := by rw [h1]
      simpa [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow] using map_int_eq_real hZ
    · apply vertical_ann_of_dvd hN (ℓ * j) (qZ.map (Int.castRingHom ℝ))
        (((1 + X) * blockAltSum ℓ j).map (Int.castRingHom ℝ))
      have hZ : qZ * ((1 + X) * (1 + X ^ (ℓ * j))) = (1 + X) * blockAltSum ℓ j * geomSum N := by
        rw [← hba]
        calc qZ * ((1 + X) * ((X ^ ℓ + 1) * blockAltSum ℓ j))
            = (1 + X) * blockAltSum ℓ j * ((X ^ ℓ + 1) * qZ) := by ring
          _ = (1 + X) * blockAltSum ℓ j * geomSum N := by rw [h2]
      simpa [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow] using map_int_eq_real hZ
  obtain ⟨⟨hL, hδ, hZ⟩, hTh⟩ := vertical_model_results hN (ℓ * j) ha1 haN T
    hadm hodd hd5 huc P Q hP hQ (qZ.map (Int.castRingHom ℝ)) hqR_ne hqR_deg (Or.inl hdel) hqβ hpoly_W
  exact ⟨hL, hδ, hZ, hTh hd11⟩

set_option maxHeartbeats 800000 in
/-- **Generic `A(m, j)` universal high-rank theorem**: every admissible `A(m, j)` origin of odd
degree `n ≥ 11` is Lorentzian, Zariski dense, and thin. -/
theorem generic_A_thin (m j : ℕ) (negSign : Bool) (ℓ : ℕ) (surg : EndpointSurgery)
    (ho : (⟨.inl (.A m j), negSign, ℓ, surg⟩ : FiniteCoreOrigin).Admissible)
    (hd11 : 11 ≤ (⟨.inl (.A m j), negSign, ℓ, surg⟩ : FiniteCoreOrigin).degree)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d) (huc : T.UnitCircle)
    (P Q : ℤ[X]) (hreal : RealizesOrigin ⟨.inl (.A m j), negSign, ℓ, surg⟩ T)
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly) (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  have ho_deg : (⟨.inl (.A m j), negSign, ℓ, surg⟩ : FiniteCoreOrigin).degree = T.d :=
    realizesOrigin_degree _ ho T hreal
  have hTd11 : 11 ≤ T.d := by omega
  obtain ⟨⟨hm1, hj1, h2j, hcop⟩, hℓ1, hpar, _⟩ := ho
  change 1 ≤ ℓ at hℓ1
  set N := ℓ * (m + 1)
  have hM_ge : 9 ≤ m * ℓ := by
    dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at hd11
    cases surg <;> simp only at hd11 <;> omega
  have hN3 : 3 ≤ N := by dsimp [N]; nlinarith
  have ha1 : 1 ≤ ℓ * j := Nat.mul_pos (by omega) hj1
  have haN : ℓ * j < N := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hb_eq : N - ℓ * j = ℓ * (m + 1 - j) := by dsimp [N]; rw [← Nat.mul_sub_left_distrib]
  have hb1 : 1 ≤ ℓ * (m + 1 - j) := Nat.mul_pos (by omega) (by omega)
  have hbN : ℓ * (m + 1 - j) < N := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  -- Raw dilated polynomial identities `(X^ℓ - 1) * P_raw(X^ℓ) = X^N - 1` and `(X^ℓ - 1) * Q_raw(X^ℓ) = ...`
  let Pr : ℤ[X] := (geomSum (m + 1)).comp (X ^ ℓ)
  let Qr : ℤ[X] := ((X ^ j - 1) * geomSum (m + 1 - j)).comp (X ^ ℓ)
  have hPr_eq : Pr = blockGeomSum ℓ (m + 1) := geomSum_comp_X_pow (m + 1) ℓ
  have hPr_mul : (X ^ ℓ - 1 : ℤ[X]) * Pr = X ^ N - 1 := by
    rw [hPr_eq]; exact X_pow_sub_one_mul_blockGeomSum ℓ (m + 1)
  have hQr_mul : (X ^ ℓ - 1 : ℤ[X]) * Qr = (X ^ (ℓ * j) - 1) * (X ^ (N - ℓ * j) - 1) := by
    rw [hb_eq]
    dsimp only [Qr]
    rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.one_comp, geomSum_comp_X_pow, ← pow_mul]
    calc (X ^ ℓ - 1) * ((X ^ (ℓ * j) - 1) * blockGeomSum ℓ (m + 1 - j))
        = (X ^ (ℓ * j) - 1) * ((X ^ ℓ - 1) * blockGeomSum ℓ (m + 1 - j)) := by ring
      _ = (X ^ (ℓ * j) - 1) * (X ^ (ℓ * (m + 1 - j)) - 1) := by rw [X_pow_sub_one_mul_blockGeomSum]
  have hX1_ne : (X - 1 : ℝ[X]) ≠ 0 := (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero
  have hXm1_ne : (X + 1 : ℝ[X]) ≠ 0 := (Polynomial.monic_X_add_C (1 : ℝ)).ne_zero
  have hXl_sub_ne : (X ^ ℓ - 1 : ℝ[X]) ≠ 0 := poly_X_pow_sub_one_ne_zero hℓ1
  have hXl_add_ne : (X ^ ℓ + 1 : ℝ[X]) ≠ 0 := poly_X_pow_add_one_ne_zero hℓ1
  have hTd_adm := T.dual_admissible hadm
  have hTd_uc := dual_unitCircle T hadm huc
  have ⟨hTd_f, hTd_del⟩ := dual_neg_f_comp_neg_and_delta T hadm hodd
  -- Helper: when `Odd m`, `m + 1` is even and both `j` and `m + 1 - j` are odd!
  have hodd_m_props : Odd m → ∃ h : ℕ, 1 ≤ h ∧ m + 1 = 2 * h ∧ Odd j ∧ Odd (m + 1 - j) := by
    intro hm_odd
    obtain ⟨r, rfl⟩ := hm_odd
    have hj_odd : Odd j := by
      rcases Nat.even_or_odd j with hj_ev | hj_odd
      · exfalso
        have h2 : 2 ∣ Nat.gcd j (2 * r + 1 + 1) :=
          Nat.dvd_gcd (even_iff_two_dvd.mp hj_ev) ⟨r + 1, by omega⟩
        rw [hcop.gcd_eq_one] at h2; omega
      · exact hj_odd
    obtain ⟨s, rfl⟩ := hj_odd
    exact ⟨r + 1, by omega, by omega, ⟨s, rfl⟩, ⟨r - s, by omega⟩⟩
  -- Helper for `P_0 = blockGeomSum ℓ (m + 1)` vs `P_0 = blockAltSum ℓ (m + 1)`
  have hPr_neg_odd_m : ∀ (hm_odd : Odd m) (hℓ_odd : Odd ℓ),
      (X ^ ℓ + 1 : ℤ[X]) * (-(Pr.comp (-X))) = X ^ N - 1 := by
    intro hm_odd hℓ_odd
    obtain ⟨h, _, hm1_eq, _, _⟩ := hodd_m_props hm_odd
    have hN_ev : Even N := ⟨ℓ * h, by dsimp [N]; rw [hm1_eq]; ring⟩
    have h1 := congrArg (fun p : ℤ[X] => p.comp (-X)) hPr_mul
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.one_comp, neg_X_pow_odd hℓ_odd, neg_X_pow_even hN_ev] at h1
    linear_combination h1
  have hPr_neg_even_m : ∀ (hm_ev : Even m) (hℓ_odd : Odd ℓ),
      (X ^ ℓ + 1 : ℤ[X]) * (Pr.comp (-X)) = X ^ N + 1 := by
    intro hm_ev hℓ_odd
    have hN_odd : Odd N := hℓ_odd.mul (by obtain ⟨r, rfl⟩ := hm_ev; exact ⟨r, by omega⟩)
    have h1 := congrArg (fun p : ℤ[X] => p.comp (-X)) hPr_mul
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.one_comp, neg_X_pow_odd hℓ_odd, neg_X_pow_odd hN_odd] at h1
    linear_combination -h1
  -- Split on `negSign` and parity of `m`:
  cases negSign with
  | false =>
    -- `o.dilatedPair = (Pr, Qr)`
    have hreal' : SurgeryRel Pr Qr surg T := hreal
    cases surg with
    | S0 =>
      have hM_odd : Odd (m * ℓ) := hpar
      have hm_odd : Odd m := (Nat.odd_mul.mp hM_odd).1
      have hℓ_odd : Odd ℓ := (Nat.odd_mul.mp hM_odd).2
      obtain ⟨h, hh1, hm1_eq, _, _⟩ := hodd_m_props hm_odd
      let qZ : ℤ[X] := altSum ℓ * blockGeomSum (2 * ℓ) h
      have hmA : (altSum ℓ).Monic := by
        rw [altSum_eq_blockAltSum]; exact (blockAltSum_monic_deg (by omega) hℓ_odd).1
      have hqZ_mon : qZ.Monic := hmA.mul (blockGeomSum_monic_deg (by omega) hh1).1
      have hqZ_deg : qZ.natDegree + 1 ≤ T.d := by
        have h1 : (altSum ℓ).natDegree = ℓ - 1 := by
          rw [altSum_eq_blockAltSum]; simpa using (blockAltSum_natDegree_and_monic (by omega : 0 < 1) hℓ_odd).1
        have h2 : (blockGeomSum (2 * ℓ) h).natDegree = 2 * ℓ * (h - 1) :=
          (blockGeomSum_natDegree_and_monic (by omega) hh1).1
        dsimp only [qZ]
        rw [hmA.natDegree_mul (blockGeomSum_monic_deg (by omega) hh1).1, h1, h2]
        have hTd : T.d = m * ℓ := by
          dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
        have : m * ℓ = ℓ * (2 * h - 1) := by rw [mul_comm m ℓ]; congr 1; omega
        have : 2 * ℓ * (h - 1) + (ℓ - 1) + 1 = ℓ * (2 * h - 1) := by
          zify [show 1 ≤ ℓ by omega, show 1 ≤ h by omega, show 1 ≤ 2 * h by omega]; ring
        omega
      have hqZ_mul_P : (X + 1 : ℤ[X]) * qZ = Pr := by
        have hne : (X ^ ℓ - 1 : ℤ[X]) ≠ 0 := by
          intro h0; have := congrArg (fun p => p.coeff 0) h0; simp [show (0 : ℕ) ≠ ℓ by omega] at this
        apply mul_left_cancel₀ hne
        rw [hPr_mul]
        have hN2 : N = (2 * ℓ) * h := by dsimp [N]; rw [hm1_eq]; ring
        rw [hN2, ← X_pow_sub_one_mul_blockGeomSum (2 * ℓ) h]
        have hsq : (X ^ ℓ - 1 : ℤ[X]) * (X ^ ℓ + 1) = X ^ (2 * ℓ) - 1 := by
          rw [mul_comm 2 ℓ, pow_mul]; ring
        calc (X ^ ℓ - 1 : ℤ[X]) * ((X + 1) * (altSum ℓ * blockGeomSum (2 * ℓ) h))
            = (X ^ ℓ - 1) * ((X + 1) * altSum ℓ) * blockGeomSum (2 * ℓ) h := by ring
          _ = (X ^ ℓ - 1) * (X ^ ℓ + 1) * blockGeomSum (2 * ℓ) h := by rw [X_add_one_mul_altSum hℓ_odd]
          _ = (X ^ (2 * ℓ) - 1) * blockGeomSum (2 * ℓ) h := by rw [hsq]
      have hqZ_dvd : qZ * (1 + X) * geomSum ℓ = geomSum N := by
        have h1 : qZ * (1 + X) = Pr := by rw [← hqZ_mul_P]; ring
        rw [h1, hPr_eq, mul_comm, ← geomSum_mul_eq]
      have hdel_d : (T.dual hadm).delta = -((X - 1) * qZ.map (Int.castRingHom ℝ)) := by
        apply mul_left_cancel₀ hXm1_ne
        have h1 := hreal'.1
        have h2 := map_int_eq_real hqZ_mul_P
        simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one] at h2
        rw [hTd_del]
        linear_combination -h1 + (X - 1) * h2
      have hpoly_W : ((1 - X) ^ 2 * (1 - C (1 : ℝ) * X ^ N) : ℝ[X]) * (-((T.dual hadm).f.comp (-X))) =
          ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - C (1 : ℝ) * X ^ (N - ℓ * j))) * (T.dual hadm).delta := by
        rw [hTd_f, hTd_del]
        simp only [map_one, one_mul]
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hX1_ne hXm1_ne) hXl_sub_ne)
        have hPrR := map_int_eq_real hPr_mul
        have hQrR := map_int_eq_real hQr_mul
        simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_one] at hPrR hQrR
        have hf := hreal'.1
        have hg := hreal'.2
        calc ((X - 1) * (X + 1) * (X ^ ℓ - 1)) * ((1 - X) ^ 2 * (1 - X ^ N) * T.g)
            = (1 - X) ^ 2 * (1 - X ^ N) * (X + 1) * (X ^ ℓ - 1) * ((X - 1) * T.g) := by ring
          _ = (1 - X) ^ 2 * (1 - X ^ N) * (X + 1) * (X ^ ℓ - 1) * ((X + 1) * Qr.map (Int.castRingHom ℝ)) := by rw [hg]
          _ = (1 - X) ^ 2 * (1 - X ^ N) * (X + 1) ^ 2 * ((X ^ ℓ - 1) * Qr.map (Int.castRingHom ℝ)) := by ring
          _ = (1 - X) ^ 2 * (1 - X ^ N) * (X + 1) ^ 2 * ((X ^ (ℓ * j) - 1) * (X ^ (N - ℓ * j) - 1)) := by rw [hQrR]
          _ = -((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - X ^ (N - ℓ * j)) * (X - 1) ^ 2 * (X ^ N - 1)) := by ring
          _ = -((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - X ^ (N - ℓ * j)) * (X - 1) ^ 2 *
                ((X ^ ℓ - 1) * Pr.map (Int.castRingHom ℝ))) := by rw [← hPrR]
          _ = -((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - X ^ (N - ℓ * j)) * (X - 1) * (X ^ ℓ - 1) *
                ((X - 1) * Pr.map (Int.castRingHom ℝ))) := by ring
          _ = -((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - X ^ (N - ℓ * j)) * (X - 1) * (X ^ ℓ - 1) *
                ((X + 1) * T.f)) := by rw [← hf]
          _ = ((X - 1) * (X + 1) * (X ^ ℓ - 1)) *
                ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - X ^ (N - ℓ * j)) * (-T.f)) := by ring
      have ⟨hL, hδ, _, hTh⟩ := generic_A_hemi_pos hN3 ha1 haN
        (T.dual hadm) hTd_adm hodd hd5 hTd11 hTd_uc (Q.comp (-X)) (P.comp (-X))
        (T.dual_p_map_int hadm Q hQ) (T.dual_q_map_int hadm P hP)
        qZ hqZ_mon hqZ_deg hdel_d (Or.inl hqZ_dvd) hpoly_W
      exact transfer_from_dual T hadm hodd P Q hP hQ hL hδ hTh
    | S2 =>
      have hM_odd : Odd (m * ℓ) := hpar
      have hm_odd : Odd m := (Nat.odd_mul.mp hM_odd).1
      have hℓ_odd : Odd ℓ := (Nat.odd_mul.mp hM_odd).2
      obtain ⟨h, hh1, hm1_eq, hj_odd, hmj_odd⟩ := hodd_m_props hm_odd
      have ha_odd : Odd (ℓ * j) := hℓ_odd.mul hj_odd
      have hb_odd : Odd (N - ℓ * j) := by rw [hb_eq]; exact hℓ_odd.mul hmj_odd
      let qZ : ℤ[X] := geomSum ℓ * blockGeomSum (2 * ℓ) h
      have hmG : (geomSum ℓ).Monic := by
        rw [geomSum_eq_blockGeomSum]; exact (blockGeomSum_monic_deg (by omega) hℓ1).1
      have hqZ_mon : qZ.Monic := hmG.mul (blockGeomSum_monic_deg (by omega) hh1).1
      have hqZ_deg : qZ.natDegree + 3 ≤ T.d := by
        have h1 : (geomSum ℓ).natDegree = ℓ - 1 := by
          rw [geomSum_eq_blockGeomSum]; simpa using (blockGeomSum_natDegree_and_monic (by omega : 0 < 1) hℓ1).1
        have h2 : (blockGeomSum (2 * ℓ) h).natDegree = 2 * ℓ * (h - 1) :=
          (blockGeomSum_natDegree_and_monic (by omega) hh1).1
        dsimp only [qZ]
        rw [hmG.natDegree_mul (blockGeomSum_monic_deg (by omega) hh1).1, h1, h2]
        have hTd : T.d = m * ℓ + 2 := by
          dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
        have : m * ℓ = ℓ * (2 * h - 1) := by rw [mul_comm m ℓ]; congr 1; omega
        have : 2 * ℓ * (h - 1) + (ℓ - 1) + 1 = ℓ * (2 * h - 1) := by
          zify [show 1 ≤ ℓ by omega, show 1 ≤ h by omega, show 1 ≤ 2 * h by omega]; ring
        omega
      have hqZ_dvd : (X ^ ℓ + 1 : ℤ[X]) * qZ = geomSum N := by
        have hN2 : N = ℓ * (2 * h) := by dsimp [N]; rw [hm1_eq]
        rw [hN2, geomSum_even_mul]; dsimp [qZ]; ring
      have hPr_neg_fac : Pr.comp (-X) = -((X - 1) * qZ) := by
        have hne : (X ^ ℓ + 1 : ℤ[X]) ≠ 0 := by
          intro h0; have := congrArg (fun p => p.coeff 0) h0; simp [show (0 : ℕ) ≠ ℓ by omega] at this
        apply mul_left_cancel₀ hne
        have h1 := hPr_neg_odd_m hm_odd hℓ_odd
        calc (X ^ ℓ + 1) * Pr.comp (-X) = -(X ^ N - 1) := by linear_combination -h1
          _ = -((X - 1) * geomSum N) := by rw [X_sub_one_mul_geomSum]
          _ = -((X - 1) * ((X ^ ℓ + 1) * qZ)) := by rw [← hqZ_dvd]
          _ = (X ^ ℓ + 1) * (-((X - 1) * qZ)) := by ring
      have hdel : T.delta = -((X - 1) ^ 3 * qZ.map (Int.castRingHom ℝ)) := by
        rw [triple_delta_eq, hreal'.2, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp,
          Polynomial.X_comp, Polynomial.one_comp, map_comp_neg_X, hPr_neg_fac]
        simp only [Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_one]
        ring
      have hpoly_W : ((1 - X) ^ 2 * (1 - X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
          ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j))) * T.delta := by
        rw [triple_delta_eq, hreal'.1, hreal'.2]
        simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
          Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, map_comp_neg_X]
        apply mul_left_cancel₀ hXl_add_ne
        have h1 := map_int_eq_real (hPr_neg_odd_m hm_odd hℓ_odd)
        have h2Z : (X ^ ℓ + 1 : ℤ[X]) * (-(Qr.comp (-X))) = (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j)) := by
          have hc := congrArg (fun p : ℤ[X] => p.comp (-X)) hQr_mul
          simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
            Polynomial.one_comp, neg_X_pow_odd hℓ_odd, neg_X_pow_odd ha_odd, neg_X_pow_odd hb_odd] at hc
          linear_combination hc
        have h2 := map_int_eq_real h2Z
        simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_neg,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] at h1 h2
        linear_combination ((1 - X) ^ 2 * (1 - X ^ N) * (-X - 1) ^ 2) * h2 +
          ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j)) * (-X + 1) ^ 2) * h1
      have ⟨hL, _, hZ, hTh⟩ := generic_A_vert hN3 hj_odd ha1 haN T hadm hodd hd5 hTd11 huc
        P Q hP hQ qZ hqZ_mon hqZ_deg hdel (Or.inr hqZ_dvd) hpoly_W
      exact ⟨hL, hZ, hTh⟩
    | Splus =>
      let qZ : ℤ[X] := Pr
      have hqZ_mon : qZ.Monic := by dsimp only [qZ]; rw [hPr_eq]; exact (blockGeomSum_monic_deg (by omega) (by omega)).1
      have hqZ_deg : qZ.natDegree + 1 ≤ T.d := by
        dsimp only [qZ]
        rw [hPr_eq, (blockGeomSum_natDegree_and_monic (by omega) (by omega)).1]
        have hTd : T.d = m * ℓ + 1 := by
          dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
        simp only [Nat.add_sub_cancel]; rw [mul_comm ℓ m]; omega
      have hqZ_dvd : qZ * geomSum ℓ = geomSum N := by
        dsimp only [qZ]; rw [hPr_eq, mul_comm, ← geomSum_mul_eq]
      have hdel_d : (T.dual hadm).delta = -((X - 1) * qZ.map (Int.castRingHom ℝ)) := by
        rw [hTd_del, hreal'.1]
      have hpoly_W : ((1 - X) ^ 2 * (1 - C (1 : ℝ) * X ^ N) : ℝ[X]) * (-((T.dual hadm).f.comp (-X))) =
          ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - C (1 : ℝ) * X ^ (N - ℓ * j))) * (T.dual hadm).delta := by
        rw [hTd_f, hTd_del]; simp only [map_one, one_mul]
        apply mul_left_cancel₀ (mul_ne_zero hX1_ne hXl_sub_ne)
        have hPrR := map_int_eq_real hPr_mul
        have hQrR := map_int_eq_real hQr_mul
        simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_one] at hPrR hQrR
        have hf := hreal'.1; have hg := hreal'.2
        linear_combination ((1 - X) ^ 2 * (1 - X ^ N) * (X ^ ℓ - 1)) * hg +
          ((1 - X) ^ 2 * (1 - X ^ N) * (X + 1) ^ 2) * hQrR +
          ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - X ^ (N - ℓ * j)) * (X - 1) * (X ^ ℓ - 1)) * hf +
          ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - X ^ (N - ℓ * j)) * (X - 1) ^ 2) * hPrR
      have ⟨hL, hδ, _, hTh⟩ := generic_A_hemi_pos hN3 ha1 haN
        (T.dual hadm) hTd_adm hodd hd5 hTd11 hTd_uc (Q.comp (-X)) (P.comp (-X))
        (T.dual_p_map_int hadm Q hQ) (T.dual_q_map_int hadm P hP)
        qZ hqZ_mon hqZ_deg hdel_d (Or.inr hqZ_dvd) hpoly_W
      exact transfer_from_dual T hadm hodd P Q hP hQ hL hδ hTh
    | Sminus =>
      rcases Nat.even_or_odd ℓ with hℓ_ev | hℓ_odd
      · -- `Even ℓ`: `(-X)^ℓ = X^ℓ`, so `Pr(-X) = Pr`, `Qr(-X) = Qr` (`σ = +1`)!
        have hPr_neg : Pr.comp (-X) = Pr := by
          dsimp only [Pr]; rw [Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp,
            neg_X_pow_even hℓ_ev]
        have hQr_neg : Qr.comp (-X) = Qr := by
          dsimp only [Qr]; rw [Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp,
            neg_X_pow_even hℓ_ev]
        let qZ : ℤ[X] := Pr
        have hqZ_mon : qZ.Monic := by dsimp only [qZ]; rw [hPr_eq]; exact (blockGeomSum_monic_deg (by omega) (by omega)).1
        have hqZ_deg : qZ.natDegree + 1 ≤ T.d := by
          dsimp only [qZ]
          rw [hPr_eq, (blockGeomSum_natDegree_and_monic (by omega) (by omega)).1]
          have hTd : T.d = m * ℓ + 1 := by
            dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
          simp only [Nat.add_sub_cancel]; rw [mul_comm ℓ m]; omega
        have hqZ_dvd : qZ * geomSum ℓ = geomSum N := by dsimp only [qZ]; rw [hPr_eq, mul_comm, ← geomSum_mul_eq]
        have hdel : T.delta = -((X - 1) * qZ.map (Int.castRingHom ℝ)) := by
          rw [triple_delta_eq, hreal'.2, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
            Polynomial.one_comp, map_comp_neg_X, hPr_neg]
          ring
        have hpoly_W : ((1 - X) ^ 2 * (1 - C (1 : ℝ) * X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
            ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - C (1 : ℝ) * X ^ (N - ℓ * j))) * T.delta := by
          simp only [map_one, one_mul]
          apply mul_left_cancel₀ (mul_ne_zero hX1_ne hXl_sub_ne)
          have hPrR := map_int_eq_real hPr_mul
          have hQrR := map_int_eq_real hQr_mul
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_one] at hPrR hQrR
          have hf := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.1
          simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.sub_comp,
            Polynomial.X_comp, Polynomial.one_comp, map_comp_neg_X, hQr_neg] at hf
          have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.2
          simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
            map_comp_neg_X, hPr_neg] at hg
          rw [triple_delta_eq]
          linear_combination ((1 - X) ^ 2 * (1 - X ^ N) * (X ^ ℓ - 1)) * hf +
            ((1 - X) ^ 2 * (1 - X ^ N) * (-X - 1) ^ 2) * hQrR -
            ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - X ^ (N - ℓ * j)) * (X - 1) * (X ^ ℓ - 1)) * hg -
            ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - X ^ (N - ℓ * j)) * (X - 1) * (-X + 1)) * hPrR
        have ⟨hL, _, hZ, hTh⟩ := generic_A_hemi_pos hN3 ha1 haN
          T hadm hodd hd5 hTd11 huc P Q hP hQ qZ hqZ_mon hqZ_deg hdel (Or.inr hqZ_dvd) hpoly_W
        exact ⟨hL, hZ, hTh⟩
      · -- `Odd ℓ` and `Even M` ⇒ `Even m`, `Odd (m + 1)` (`σ = -1`)!
        have hm_ev : Even m := by
          rcases Nat.even_or_odd m with hev | hod
          · exact hev
          · exact (Nat.not_even_iff_odd.mpr (hod.mul hℓ_odd) hpar).elim
        have hm1_odd : Odd (m + 1) := by obtain ⟨r, rfl⟩ := hm_ev; exact ⟨r, by omega⟩
        let qZ : ℤ[X] := blockAltSum ℓ (m + 1)
        have hqZ_mon : qZ.Monic := (blockAltSum_monic_deg (by omega) hm1_odd).1
        have hqZ_deg : qZ.natDegree + 1 ≤ T.d := by
          dsimp only [qZ]
          rw [(blockAltSum_natDegree_and_monic (by omega) hm1_odd).1]
          have hTd : T.d = m * ℓ + 1 := by
            dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
          simp only [Nat.add_sub_cancel]; rw [mul_comm ℓ m]; omega
        have hqZ_dvd : (X ^ ℓ + 1 : ℤ[X]) * qZ = X ^ N + 1 := X_pow_add_one_mul_blockAltSum hm1_odd
        have hPr_neg : Pr.comp (-X) = qZ := by
          have hne : (X ^ ℓ + 1 : ℤ[X]) ≠ 0 := by
            intro h0; have := congrArg (fun p => p.coeff 0) h0; simp [show (0 : ℕ) ≠ ℓ by omega] at this
          apply mul_left_cancel₀ hne
          rw [hPr_neg_even_m hm_ev hℓ_odd, hqZ_dvd]
        have hdel : T.delta = -((X - 1) * qZ.map (Int.castRingHom ℝ)) := by
          rw [triple_delta_eq, hreal'.2, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
            Polynomial.one_comp, map_comp_neg_X, hPr_neg]
          ring
        -- Pick the even one of `{j, m + 1 - j}` as `r`!
        let r : ℕ := if Even j then j else m + 1 - j
        have hr_le : r ≤ m + 1 := by dsimp only [r]; split_ifs <;> omega
        have hr_ev : Even r := by
          dsimp only [r]
          split_ifs with hj
          · exact hj
          · have hj_odd : Odd j := Nat.not_even_iff_odd.mp hj
            obtain ⟨a, ha⟩ := hm1_odd; obtain ⟨b, hb⟩ := hj_odd; exact ⟨a - b, by omega⟩
        have hmr_odd : Odd (m + 1 - r) := by
          obtain ⟨a, ha⟩ := hm1_odd; obtain ⟨b, hb⟩ := hr_ev; exact ⟨a - b, by omega⟩
        have hr_a1 : 1 ≤ ℓ * r := by dsimp only [r]; split_ifs <;> assumption
        have hr_aN : ℓ * r < N := by dsimp only [r]; split_ifs <;> assumption
        have hQr_neg_mul : (X ^ ℓ + 1 : ℤ[X]) * (-(Qr.comp (-X))) =
            (1 - X ^ (ℓ * r)) * (1 + X ^ (N - ℓ * r)) := by
          have hc := congrArg (fun p : ℤ[X] => p.comp (-X)) hQr_mul
          simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
            Polynomial.one_comp, neg_X_pow_odd hℓ_odd] at hc
          by_cases hj_ev : Even j
          · have hr_eq : r = j := if_pos hj_ev
            have ha_ev : Even (ℓ * j) := hj_ev.mul_left ℓ
            have hb_odd : Odd (N - ℓ * j) := by
              rw [hb_eq]; exact hℓ_odd.mul (by rw [← hr_eq]; exact hmr_odd)
            rw [neg_X_pow_even ha_ev, neg_X_pow_odd hb_odd] at hc
            rw [hr_eq]; linear_combination hc
          · have hr_eq : r = m + 1 - j := if_neg hj_ev
            have hj_odd : Odd j := Nat.not_even_iff_odd.mp hj_ev
            have ha_odd : Odd (ℓ * j) := hℓ_odd.mul hj_odd
            have hb_ev : Even (N - ℓ * j) := by
              rw [hb_eq]; exact (hr_eq ▸ hr_ev).mul_left ℓ
            rw [neg_X_pow_odd ha_odd, neg_X_pow_even hb_ev] at hc
            have h1 : ℓ * r = N - ℓ * j := by rw [hr_eq, hb_eq]
            have h2 : N - (N - ℓ * j) = ℓ * j := by omega
            rw [h1, h2]; linear_combination hc
        have hpoly_W : ((1 - X) ^ 2 * (1 - C (-1 : ℝ) * X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
            ((1 + X) ^ 2 * (1 - X ^ (ℓ * r)) * (1 - C (-1 : ℝ) * X ^ (N - ℓ * r))) * T.delta := by
          simp only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
          apply mul_left_cancel₀ (mul_ne_zero hX1_ne hXl_add_ne)
          have h1 := map_int_eq_real (hPr_neg_even_m hm_ev hℓ_odd)
          have h2 := map_int_eq_real hQr_neg_mul
          simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_neg,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] at h1 h2
          have hf := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.1
          simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.sub_comp,
            Polynomial.X_comp, Polynomial.one_comp, map_comp_neg_X] at hf
          have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.2
          simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
            map_comp_neg_X] at hg
          rw [triple_delta_eq]
          linear_combination ((1 - X) ^ 2 * (1 + X ^ N) * (X ^ ℓ + 1)) * hf -
            ((1 - X) ^ 2 * (1 + X ^ N) * (-X - 1) ^ 2) * h2 -
            ((1 + X) ^ 2 * (1 - X ^ (ℓ * r)) * (1 + X ^ (N - ℓ * r)) * (X - 1) * (X ^ ℓ + 1)) * hg -
            ((1 + X) ^ 2 * (1 - X ^ (ℓ * r)) * (1 + X ^ (N - ℓ * r)) * (X - 1) * (-X + 1)) * h1
        have ⟨hL, _, hZ, hTh⟩ := generic_A_hemi_neg hN3 hr_ev hr_a1 hr_aN T hadm hodd hd5 hTd11
          huc P Q hP hQ qZ hqZ_mon hqZ_deg hdel hqZ_dvd hpoly_W
        exact ⟨hL, hZ, hTh⟩
  | true =>
    -- Evaluate `preSignPair` according to parity of `m`:
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · -- `Even m` (`Odd (m + 1)`): NO SWAP! `P₀ = Pr_neg`, `Q₀ = Qr_neg` (with `X^ℓ ↦ -X^ℓ`).
      have hm1_odd : Odd (m + 1) := by obtain ⟨r, rfl⟩ := hm_ev; exact ⟨r, by omega⟩
      have hpre : seedPolyPair (.inl (.A m j)) true =
          ((geomSum (m + 1)).comp (-X), ((X ^ j - 1) * geomSum (m + 1 - j)).comp (-X)) := by
        simp only [seedPolyPair, GenericSeed.rank, GenericSeed.rawPair, preSignPair, if_pos hm_ev,
          map_one, one_mul, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
          geomSum_eval_neg_one_even hm_ev, one_ne_zero, ↓reduceIte]
      let P0 : ℤ[X] := ((geomSum (m + 1)).comp (-X)).comp (X ^ ℓ)
      let Q0 : ℤ[X] := (((X ^ j - 1) * geomSum (m + 1 - j)).comp (-X)).comp (X ^ ℓ)
      have hreal' : SurgeryRel P0 Q0 surg T := by
        simpa only [RealizesOrigin, FiniteCoreOrigin.dilatedPair, hpre] using hreal
      have hP0_eq : P0 = blockAltSum ℓ (m + 1) := by
        have h1 : (X ^ ℓ + 1 : ℤ[X]) * P0 = X ^ N + 1 := by
          have hc := congrArg (fun p : ℤ[X] => (p.comp (-X)).comp (X ^ ℓ)) (X_sub_one_mul_geomSum (m + 1))
          simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
            Polynomial.one_comp, neg_X_pow_odd hm1_odd, Polynomial.neg_comp, ← pow_mul] at hc
          linear_combination -hc
        have hne : (X ^ ℓ + 1 : ℤ[X]) ≠ 0 := by
          intro h0; have := congrArg (fun p => p.coeff 0) h0; simp [show (0 : ℕ) ≠ ℓ by omega] at this
        apply mul_left_cancel₀ hne
        rw [h1, X_pow_add_one_mul_blockAltSum hm1_odd]
      let r : ℕ := if Even j then j else m + 1 - j
      have hr_le : r ≤ m + 1 := by dsimp only [r]; split_ifs <;> omega
      have hr_ev : Even r := by
        dsimp only [r]
        split_ifs with hj
        · exact hj
        · have hj_odd : Odd j := Nat.not_even_iff_odd.mp hj
          obtain ⟨a, ha⟩ := hm1_odd; obtain ⟨b, hb⟩ := hj_odd; exact ⟨a - b, by omega⟩
      have hmr_odd : Odd (m + 1 - r) := by
        obtain ⟨a, ha⟩ := hm1_odd; obtain ⟨b, hb⟩ := hr_ev; exact ⟨a - b, by omega⟩
      have hr_a1 : 1 ≤ ℓ * r := by dsimp only [r]; split_ifs <;> assumption
      have hr_aN : ℓ * r < N := by dsimp only [r]; split_ifs <;> assumption
      have hQ0_mul : (X ^ ℓ + 1 : ℤ[X]) * (-Q0) = (1 - X ^ (ℓ * r)) * (1 + X ^ (N - ℓ * r)) := by
        have hbase : (X - 1 : ℤ[X]) * ((X ^ j - 1) * geomSum (m + 1 - j)) =
            (X ^ j - 1) * (X ^ (m + 1 - j) - 1) := by
          calc (X - 1) * ((X ^ j - 1) * geomSum (m + 1 - j))
              = (X ^ j - 1) * ((X - 1) * geomSum (m + 1 - j)) := by ring
            _ = _ := by rw [X_sub_one_mul_geomSum]
        by_cases hj_ev : Even j
        · have hr_eq : r = j := if_pos hj_ev
          have hmj_odd : Odd (m + 1 - j) := hr_eq ▸ hmr_odd
          have hhc := congrArg (fun p : ℤ[X] => p.comp (X ^ ℓ)) (by
            have h' := congrArg (fun p : ℤ[X] => p.comp (-X)) hbase
            simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
              Polynomial.one_comp, neg_X_pow_even hj_ev, neg_X_pow_odd hmj_odd] at h'
            exact h')
          simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.neg_comp, Polynomial.pow_comp,
            Polynomial.X_comp, Polynomial.one_comp, ← pow_mul] at hhc
          dsimp only [Q0]
          simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
            Polynomial.one_comp, neg_X_pow_even hj_ev, ← pow_mul]
          rw [hr_eq, hb_eq]
          linear_combination hhc
        · have hr_eq : r = m + 1 - j := if_neg hj_ev
          have hj_odd : Odd j := Nat.not_even_iff_odd.mp hj_ev
          have hmj_ev : Even (m + 1 - j) := hr_eq ▸ hr_ev
          have hhc := congrArg (fun p : ℤ[X] => p.comp (X ^ ℓ)) (by
            have h' := congrArg (fun p : ℤ[X] => p.comp (-X)) hbase
            simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
              Polynomial.one_comp, neg_X_pow_odd hj_odd, neg_X_pow_even hmj_ev] at h'
            exact h')
          simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.neg_comp, Polynomial.pow_comp,
            Polynomial.X_comp, Polynomial.one_comp, ← pow_mul] at hhc
          dsimp only [Q0]
          simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
            Polynomial.one_comp, neg_X_pow_odd hj_odd, Polynomial.neg_comp, ← pow_mul]
          have h1 : ℓ * r = ℓ * (m + 1 - j) := by rw [hr_eq]
          have h2 : N - ℓ * r = ℓ * j := by rw [h1, ← hb_eq]; omega
          rw [h2, h1]
          linear_combination hhc
      have hM_ev : Even (m * ℓ) := hm_ev.mul_right ℓ
      cases surg with
      | S0 => exact (Nat.not_even_iff_odd.mpr hpar hM_ev).elim
      | S2 => exact (Nat.not_even_iff_odd.mpr hpar hM_ev).elim
      | Splus =>
        let qZ : ℤ[X] := blockAltSum ℓ (m + 1)
        have hqZ_mon : qZ.Monic := (blockAltSum_monic_deg (by omega) hm1_odd).1
        have hqZ_deg : qZ.natDegree + 1 ≤ T.d := by
          dsimp only [qZ]
          rw [(blockAltSum_natDegree_and_monic (by omega) hm1_odd).1]
          have hTd : T.d = m * ℓ + 1 := by
            dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
          simp only [Nat.add_sub_cancel]; rw [mul_comm ℓ m]; omega
        have hqZ_dvd : (X ^ ℓ + 1 : ℤ[X]) * qZ = X ^ N + 1 := X_pow_add_one_mul_blockAltSum hm1_odd
        have hdel_d : (T.dual hadm).delta = -((X - 1) * qZ.map (Int.castRingHom ℝ)) := by
          rw [hTd_del, hreal'.1, hP0_eq]
        have hpoly_W : ((1 - X) ^ 2 * (1 - C (-1 : ℝ) * X ^ N) : ℝ[X]) * (-((T.dual hadm).f.comp (-X))) =
            ((1 + X) ^ 2 * (1 - X ^ (ℓ * r)) * (1 - C (-1 : ℝ) * X ^ (N - ℓ * r))) * (T.dual hadm).delta := by
          rw [hTd_f, hTd_del]; simp only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
          apply mul_left_cancel₀ (mul_ne_zero hX1_ne hXl_add_ne)
          have h1 := map_int_eq_real (show (X ^ ℓ + 1 : ℤ[X]) * P0 = X ^ N + 1 by rw [hP0_eq]; exact hqZ_dvd)
          have h2 := map_int_eq_real hQ0_mul
          simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_neg,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] at h1 h2
          have hf := hreal'.1; have hg := hreal'.2
          linear_combination ((1 - X) ^ 2 * (1 + X ^ N) * (X ^ ℓ + 1)) * hg -
            ((1 - X) ^ 2 * (1 + X ^ N) * (X + 1) ^ 2) * h2 +
            ((1 + X) ^ 2 * (1 - X ^ (ℓ * r)) * (1 + X ^ (N - ℓ * r)) * (X - 1) * (X ^ ℓ + 1)) * hf +
            ((1 + X) ^ 2 * (1 - X ^ (ℓ * r)) * (1 + X ^ (N - ℓ * r)) * (X - 1) ^ 2) * h1
        have ⟨hL, hδ, _, hTh⟩ := generic_A_hemi_neg hN3 hr_ev hr_a1 hr_aN
          (T.dual hadm) hTd_adm hodd hd5 hTd11 hTd_uc (Q.comp (-X)) (P.comp (-X))
          (T.dual_p_map_int hadm Q hQ) (T.dual_q_map_int hadm P hP)
          qZ hqZ_mon hqZ_deg hdel_d hqZ_dvd hpoly_W
        exact transfer_from_dual T hadm hodd P Q hP hQ hL hδ hTh
      | Sminus =>
        rcases Nat.even_or_odd ℓ with hℓ_ev | hℓ_odd
        · -- `Even ℓ`: `P0(-X) = P0 = blockAltSum`, `Q0(-X) = Q0` (`σ = -1`)!
          have hP0_neg : P0.comp (-X) = P0 := by
            dsimp only [P0]; rw [Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp,
              neg_X_pow_even hℓ_ev]
          have hQ0_neg : Q0.comp (-X) = Q0 := by
            dsimp only [Q0]; rw [Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp,
              neg_X_pow_even hℓ_ev]
          let qZ : ℤ[X] := blockAltSum ℓ (m + 1)
          have hqZ_mon : qZ.Monic := (blockAltSum_monic_deg (by omega) hm1_odd).1
          have hqZ_deg : qZ.natDegree + 1 ≤ T.d := by
            dsimp only [qZ]
            rw [(blockAltSum_natDegree_and_monic (by omega) hm1_odd).1]
            have hTd : T.d = m * ℓ + 1 := by
              dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
            simp only [Nat.add_sub_cancel]; rw [mul_comm ℓ m]; omega
          have hqZ_dvd : (X ^ ℓ + 1 : ℤ[X]) * qZ = X ^ N + 1 := X_pow_add_one_mul_blockAltSum hm1_odd
          have hdel : T.delta = -((X - 1) * qZ.map (Int.castRingHom ℝ)) := by
            rw [triple_delta_eq, hreal'.2, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
              Polynomial.one_comp, map_comp_neg_X, hP0_neg, hP0_eq]
            ring
          have hpoly_W : ((1 - X) ^ 2 * (1 - C (-1 : ℝ) * X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
              ((1 + X) ^ 2 * (1 - X ^ (ℓ * r)) * (1 - C (-1 : ℝ) * X ^ (N - ℓ * r))) * T.delta := by
            simp only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
            apply mul_left_cancel₀ (mul_ne_zero hX1_ne hXl_add_ne)
            have h1 := map_int_eq_real (show (X ^ ℓ + 1 : ℤ[X]) * P0 = X ^ N + 1 by rw [hP0_eq]; exact hqZ_dvd)
            have h2 := map_int_eq_real hQ0_mul
            simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_neg,
              Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] at h1 h2
            have hf := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.1
            simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.sub_comp,
              Polynomial.X_comp, Polynomial.one_comp, map_comp_neg_X, hQ0_neg] at hf
            have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.2
            simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
              map_comp_neg_X, hP0_neg] at hg
            rw [triple_delta_eq]
            linear_combination ((1 - X) ^ 2 * (1 + X ^ N) * (X ^ ℓ + 1)) * hf -
              ((1 - X) ^ 2 * (1 + X ^ N) * (-X - 1) ^ 2) * h2 -
              ((1 + X) ^ 2 * (1 - X ^ (ℓ * r)) * (1 + X ^ (N - ℓ * r)) * (X - 1) * (X ^ ℓ + 1)) * hg -
              ((1 + X) ^ 2 * (1 - X ^ (ℓ * r)) * (1 + X ^ (N - ℓ * r)) * (X - 1) * (-X + 1)) * h1
          have ⟨hL, _, hZ, hTh⟩ := generic_A_hemi_neg hN3 hr_ev hr_a1 hr_aN T hadm hodd hd5 hTd11
            huc P Q hP hQ qZ hqZ_mon hqZ_deg hdel hqZ_dvd hpoly_W
          exact ⟨hL, hZ, hTh⟩
        · -- `Odd ℓ`: `(-(-X)^ℓ) = X^ℓ`, so `P0(-X) = Pr`, `Q0(-X) = Qr` (`σ = +1`)!
          have hP0_neg : P0.comp (-X) = Pr := by
            dsimp only [P0, Pr]
            rw [Polynomial.comp_assoc, Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp,
              neg_X_pow_odd hℓ_odd, Polynomial.neg_comp, Polynomial.X_comp, neg_neg]
          have hQ0_neg : Q0.comp (-X) = Qr := by
            dsimp only [Q0, Qr]
            rw [Polynomial.comp_assoc, Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp,
              neg_X_pow_odd hℓ_odd, Polynomial.neg_comp, Polynomial.X_comp, neg_neg]
          let qZ : ℤ[X] := Pr
          have hqZ_mon : qZ.Monic := by dsimp only [qZ]; rw [hPr_eq]; exact (blockGeomSum_monic_deg (by omega) (by omega)).1
          have hqZ_deg : qZ.natDegree + 1 ≤ T.d := by
            dsimp only [qZ]
            rw [hPr_eq, (blockGeomSum_natDegree_and_monic (by omega) (by omega)).1]
            have hTd : T.d = m * ℓ + 1 := by
              dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
            simp only [Nat.add_sub_cancel]; rw [mul_comm ℓ m]; omega
          have hqZ_dvd : qZ * geomSum ℓ = geomSum N := by dsimp only [qZ]; rw [hPr_eq, mul_comm, ← geomSum_mul_eq]
          have hdel : T.delta = -((X - 1) * qZ.map (Int.castRingHom ℝ)) := by
            rw [triple_delta_eq, hreal'.2, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
              Polynomial.one_comp, map_comp_neg_X, hP0_neg]
            ring
          have hpoly_W : ((1 - X) ^ 2 * (1 - C (1 : ℝ) * X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
              ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - C (1 : ℝ) * X ^ (N - ℓ * j))) * T.delta := by
            simp only [map_one, one_mul]
            apply mul_left_cancel₀ (mul_ne_zero hX1_ne hXl_sub_ne)
            have hPrR := map_int_eq_real hPr_mul
            have hQrR := map_int_eq_real hQr_mul
            simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
              Polynomial.map_one] at hPrR hQrR
            have hf := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.1
            simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.sub_comp,
              Polynomial.X_comp, Polynomial.one_comp, map_comp_neg_X, hQ0_neg] at hf
            have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.2
            simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
              map_comp_neg_X, hP0_neg] at hg
            rw [triple_delta_eq]
            linear_combination ((1 - X) ^ 2 * (1 - X ^ N) * (X ^ ℓ - 1)) * hf +
              ((1 - X) ^ 2 * (1 - X ^ N) * (-X - 1) ^ 2) * hQrR -
              ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - X ^ (N - ℓ * j)) * (X - 1) * (X ^ ℓ - 1)) * hg -
              ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - X ^ (N - ℓ * j)) * (X - 1) * (-X + 1)) * hPrR
          have ⟨hL, _, hZ, hTh⟩ := generic_A_hemi_pos hN3 ha1 haN
            T hadm hodd hd5 hTd11 huc P Q hP hQ qZ hqZ_mon hqZ_deg hdel (Or.inr hqZ_dvd) hpoly_W
          exact ⟨hL, hZ, hTh⟩
    · -- `Odd m`: SWAPPED! `(P₁, Q₁) = (-Q_raw(-X), -P_raw(-X))`.
      obtain ⟨h, hh1, hm1_eq, hj_odd, hmj_odd⟩ := hodd_m_props hm_odd
      have hm1_ev : Even (m + 1) := ⟨h, by omega⟩
      have hpre : seedPolyPair (.inl (.A m j)) true =
          (-(((X ^ j - 1) * geomSum (m + 1 - j)).comp (-X)), -((geomSum (m + 1)).comp (-X))) := by
        have hnev : ¬ Even m := Nat.not_even_iff_odd.mpr hm_odd
        simp only [seedPolyPair, GenericSeed.rank, GenericSeed.rawPair, preSignPair, if_neg hnev,
          map_neg, map_one, neg_one_mul, Polynomial.eval_neg, Polynomial.eval_comp,
          Polynomial.eval_X, geomSum_eval_neg_one_odd hm_odd, neg_zero, ↓reduceIte]
      let P0 : ℤ[X] := (-(((X ^ j - 1) * geomSum (m + 1 - j)).comp (-X))).comp (X ^ ℓ)
      let Q0 : ℤ[X] := (-((geomSum (m + 1)).comp (-X))).comp (X ^ ℓ)
      have hreal' : SurgeryRel P0 Q0 surg T := by
        simpa only [RealizesOrigin, FiniteCoreOrigin.dilatedPair, hpre] using hreal
      have hQ0_mul : (X ^ ℓ + 1 : ℤ[X]) * Q0 = X ^ N - 1 := by
        have hc := congrArg (fun p : ℤ[X] => (p.comp (-X)).comp (X ^ ℓ)) (X_sub_one_mul_geomSum (m + 1))
        simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.one_comp, neg_X_pow_even hm1_ev] at hc
        dsimp only [Q0]
        rw [Polynomial.neg_comp]
        simp only [Polynomial.neg_comp, Polynomial.X_comp, ← pow_mul] at hc
        linear_combination hc
      have hP0_mul : (X ^ ℓ + 1 : ℤ[X]) * P0 = (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j)) := by
        have hbase : (X - 1 : ℤ[X]) * ((X ^ j - 1) * geomSum (m + 1 - j)) =
            (X ^ j - 1) * (X ^ (m + 1 - j) - 1) := by
          calc (X - 1) * ((X ^ j - 1) * geomSum (m + 1 - j))
              = (X ^ j - 1) * ((X - 1) * geomSum (m + 1 - j)) := by ring
            _ = _ := by rw [X_sub_one_mul_geomSum]
        have hc := congrArg (fun p : ℤ[X] => p.comp (X ^ ℓ)) (by
          have h' := congrArg (fun p : ℤ[X] => p.comp (-X)) hbase
          simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
            Polynomial.one_comp, neg_X_pow_odd hj_odd, neg_X_pow_odd hmj_odd] at h'
          exact h')
        simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.neg_comp, Polynomial.pow_comp,
          Polynomial.X_comp, Polynomial.one_comp, ← pow_mul] at hc
        dsimp only [P0]
        simp only [Polynomial.neg_comp, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp,
          Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_odd hj_odd, ← pow_mul]
        rw [hb_eq]
        linear_combination hc
      cases surg with
      | S0 =>
        have hℓ_odd : Odd ℓ := (Nat.odd_mul.mp hpar).2
        have hQ0_neg : Q0.comp (-X) = -Pr := by
          dsimp only [Q0, Pr]
          rw [Polynomial.neg_comp, Polynomial.neg_comp, Polynomial.comp_assoc, Polynomial.comp_assoc,
            Polynomial.pow_comp, Polynomial.X_comp, neg_X_pow_odd hℓ_odd, Polynomial.neg_comp,
            Polynomial.X_comp, neg_neg]
        have hP0_neg : P0.comp (-X) = -Qr := by
          dsimp only [P0, Qr]
          rw [Polynomial.neg_comp, Polynomial.neg_comp, Polynomial.comp_assoc, Polynomial.comp_assoc,
            Polynomial.pow_comp, Polynomial.X_comp, neg_X_pow_odd hℓ_odd, Polynomial.neg_comp,
            Polynomial.X_comp, neg_neg]
        let qZ : ℤ[X] := altSum ℓ * blockGeomSum (2 * ℓ) h
        have hmA : (altSum ℓ).Monic := by
          rw [altSum_eq_blockAltSum]; exact (blockAltSum_monic_deg (by omega) hℓ_odd).1
        have hqZ_mon : qZ.Monic := hmA.mul (blockGeomSum_monic_deg (by omega) hh1).1
        have hqZ_deg : qZ.natDegree + 1 ≤ T.d := by
          have h1 : (altSum ℓ).natDegree = ℓ - 1 := by
            rw [altSum_eq_blockAltSum]; simpa using (blockAltSum_natDegree_and_monic (by omega : 0 < 1) hℓ_odd).1
          have h2 : (blockGeomSum (2 * ℓ) h).natDegree = 2 * ℓ * (h - 1) :=
            (blockGeomSum_natDegree_and_monic (by omega) hh1).1
          dsimp only [qZ]
          rw [hmA.natDegree_mul (blockGeomSum_monic_deg (by omega) hh1).1, h1, h2]
          have hTd : T.d = m * ℓ := by
            dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
          have : m * ℓ = ℓ * (2 * h - 1) := by rw [mul_comm m ℓ]; congr 1; omega
          have : 2 * ℓ * (h - 1) + (ℓ - 1) + 1 = ℓ * (2 * h - 1) := by
            zify [show 1 ≤ ℓ by omega, show 1 ≤ h by omega, show 1 ≤ 2 * h by omega]; ring
          omega
        have hqZ_mul_P : (X + 1 : ℤ[X]) * qZ = Pr := by
          have hne : (X ^ ℓ - 1 : ℤ[X]) ≠ 0 := by
            intro h0; have := congrArg (fun p => p.coeff 0) h0; simp [show (0 : ℕ) ≠ ℓ by omega] at this
          apply mul_left_cancel₀ hne
          rw [hPr_mul]
          have hN2 : N = (2 * ℓ) * h := by dsimp [N]; rw [hm1_eq]; ring
          rw [hN2, ← X_pow_sub_one_mul_blockGeomSum (2 * ℓ) h]
          have hsq : (X ^ ℓ - 1 : ℤ[X]) * (X ^ ℓ + 1) = X ^ (2 * ℓ) - 1 := by
            rw [mul_comm 2 ℓ, pow_mul]; ring
          calc (X ^ ℓ - 1 : ℤ[X]) * ((X + 1) * (altSum ℓ * blockGeomSum (2 * ℓ) h))
              = (X ^ ℓ - 1) * ((X + 1) * altSum ℓ) * blockGeomSum (2 * ℓ) h := by ring
            _ = (X ^ ℓ - 1) * (X ^ ℓ + 1) * blockGeomSum (2 * ℓ) h := by rw [X_add_one_mul_altSum hℓ_odd]
            _ = (X ^ (2 * ℓ) - 1) * blockGeomSum (2 * ℓ) h := by rw [hsq]
        have hqZ_dvd : qZ * (1 + X) * geomSum ℓ = geomSum N := by
          have h1 : qZ * (1 + X) = Pr := by rw [← hqZ_mul_P]; ring
          rw [h1, hPr_eq, mul_comm, ← geomSum_mul_eq]
        have hdel : T.delta = -((X - 1) * qZ.map (Int.castRingHom ℝ)) := by
          apply mul_left_cancel₀ hXm1_ne
          have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.2
          simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp,
            Polynomial.one_comp, map_comp_neg_X, hQ0_neg, Polynomial.map_neg] at hg
          have h2 := map_int_eq_real hqZ_mul_P
          simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one] at h2
          rw [triple_delta_eq]
          linear_combination -hg + (X - 1) * h2
        have hpoly_W : ((1 - X) ^ 2 * (1 - C (1 : ℝ) * X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
            ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - C (1 : ℝ) * X ^ (N - ℓ * j))) * T.delta := by
          simp only [map_one, one_mul]
          apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hX1_ne hXm1_ne) hXl_sub_ne)
          have hPrR := map_int_eq_real hPr_mul
          have hQrR := map_int_eq_real hQr_mul
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_one] at hPrR hQrR
          have hf := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.1
          simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp,
            Polynomial.one_comp, map_comp_neg_X, hP0_neg, Polynomial.map_neg] at hf
          have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.2
          simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp,
            Polynomial.one_comp, map_comp_neg_X, hQ0_neg, Polynomial.map_neg] at hg
          rw [triple_delta_eq]
          linear_combination ((1 - X) ^ 2 * (1 - X ^ N) * (X + 1) * (X ^ ℓ - 1)) * hf +
            ((1 - X) ^ 2 * (1 - X ^ N) * (X + 1) ^ 2) * hQrR +
            ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - X ^ (N - ℓ * j)) * (X - 1) * (X ^ ℓ - 1)) * hg +
            ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - X ^ (N - ℓ * j)) * (X - 1) ^ 2) * hPrR
        have ⟨hL, _, hZ, hTh⟩ := generic_A_hemi_pos hN3 ha1 haN
          T hadm hodd hd5 hTd11 huc P Q hP hQ qZ hqZ_mon hqZ_deg hdel (Or.inl hqZ_dvd) hpoly_W
        exact ⟨hL, hZ, hTh⟩
      | S2 =>
        let qZ : ℤ[X] := geomSum ℓ * blockGeomSum (2 * ℓ) h
        have hmG : (geomSum ℓ).Monic := by
          rw [geomSum_eq_blockGeomSum]; exact (blockGeomSum_monic_deg (by omega) hℓ1).1
        have hqZ_mon : qZ.Monic := hmG.mul (blockGeomSum_monic_deg (by omega) hh1).1
        have hqZ_deg : qZ.natDegree + 3 ≤ T.d := by
          have h1 : (geomSum ℓ).natDegree = ℓ - 1 := by
            rw [geomSum_eq_blockGeomSum]; simpa using (blockGeomSum_natDegree_and_monic (by omega : 0 < 1) hℓ1).1
          have h2 : (blockGeomSum (2 * ℓ) h).natDegree = 2 * ℓ * (h - 1) :=
            (blockGeomSum_natDegree_and_monic (by omega) hh1).1
          dsimp only [qZ]
          rw [hmG.natDegree_mul (blockGeomSum_monic_deg (by omega) hh1).1, h1, h2]
          have hTd : T.d = m * ℓ + 2 := by
            dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
          have : m * ℓ = ℓ * (2 * h - 1) := by rw [mul_comm m ℓ]; congr 1; omega
          have : 2 * ℓ * (h - 1) + (ℓ - 1) + 1 = ℓ * (2 * h - 1) := by
            zify [show 1 ≤ ℓ by omega, show 1 ≤ h by omega, show 1 ≤ 2 * h by omega]; ring
          omega
        have hqZ_dvd : (X ^ ℓ + 1 : ℤ[X]) * qZ = geomSum N := by
          have hN2 : N = ℓ * (2 * h) := by dsimp [N]; rw [hm1_eq]
          rw [hN2, geomSum_even_mul]; dsimp [qZ]; ring
        have hQ0_fac : Q0 = (X - 1) * qZ := by
          have hne : (X ^ ℓ + 1 : ℤ[X]) ≠ 0 := by
            intro h0; have := congrArg (fun p => p.coeff 0) h0; simp [show (0 : ℕ) ≠ ℓ by omega] at this
          apply mul_left_cancel₀ hne
          rw [hQ0_mul, ← X_sub_one_mul_geomSum, ← hqZ_dvd]; ring
        have hdel_d : (T.dual hadm).delta = -((X - 1) ^ 3 * qZ.map (Int.castRingHom ℝ)) := by
          rw [hTd_del, hreal'.1, hQ0_fac]
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
          ring
        have hpoly_W : ((1 - X) ^ 2 * (1 - X ^ N) : ℝ[X]) * (-((T.dual hadm).f.comp (-X))) =
            ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j))) * (T.dual hadm).delta := by
          rw [hTd_f, hTd_del, hreal'.1, hreal'.2]
          apply mul_left_cancel₀ hXl_add_ne
          have h1 := map_int_eq_real hQ0_mul
          have h2 := map_int_eq_real hP0_mul
          simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_one] at h1 h2
          linear_combination ((1 - X) ^ 2 * (1 - X ^ N) * (X + 1) ^ 2) * h2 +
            ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j)) * (X - 1) ^ 2) * h1
        have ⟨hL, hδ, _, hTh⟩ := generic_A_vert hN3 hj_odd ha1 haN
          (T.dual hadm) hTd_adm hodd hd5 hTd11 hTd_uc (Q.comp (-X)) (P.comp (-X))
          (T.dual_p_map_int hadm Q hQ) (T.dual_q_map_int hadm P hP)
          qZ hqZ_mon hqZ_deg hdel_d (Or.inr hqZ_dvd) hpoly_W
        exact transfer_from_dual T hadm hodd P Q hP hQ hL hδ hTh
      | Splus =>
        have hℓ_ev : Even ℓ := by
          rcases Nat.even_or_odd ℓ with hev | hod
          · exact hev
          · exact (Nat.not_even_iff_odd.mpr (hm_odd.mul hod) hpar).elim
        obtain ⟨t, ht⟩ := hℓ_ev
        have hℓ2 : ℓ = 2 * t := by omega
        have ht1 : 1 ≤ t := by omega
        have hQ0_neg : Q0.comp (-X) = Q0 := by
          dsimp only [Q0]; rw [Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp,
            neg_X_pow_even ⟨t, ht⟩]
        have hP0_neg : P0.comp (-X) = P0 := by
          dsimp only [P0]; rw [Polynomial.comp_assoc, Polynomial.pow_comp, Polynomial.X_comp,
            neg_X_pow_even ⟨t, ht⟩]
        let qZ : ℤ[X] := blockGeomSum 2 t * blockGeomSum (2 * ℓ) h
        have hqZ_mon : qZ.Monic :=
          (blockGeomSum_monic_deg (by omega) ht1).1.mul (blockGeomSum_monic_deg (by omega) hh1).1
        have hqZ_deg : qZ.natDegree + 3 ≤ T.d := by
          dsimp only [qZ]
          rw [(blockGeomSum_monic_deg (by omega) ht1).1.natDegree_mul
            (blockGeomSum_monic_deg (by omega) hh1).1,
            (blockGeomSum_natDegree_and_monic (by omega) ht1).1,
            (blockGeomSum_natDegree_and_monic (by omega) hh1).1]
          have hTd : T.d = m * ℓ + 1 := by
            dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
          have : m * ℓ = ℓ * (2 * h - 1) := by rw [mul_comm m ℓ]; congr 1; omega
          have : 2 * (t - 1) + 2 * ℓ * (h - 1) + 3 = ℓ * (2 * h - 1) + 1 := by
            zify [show 1 ≤ t by omega, show 1 ≤ h by omega, show 1 ≤ 2 * h by omega,
              show 1 ≤ ℓ by omega]
            have : (ℓ : ℤ) = 2 * (t : ℤ) := by exact_mod_cast hℓ2
            nlinarith
          omega
        have hqZ_dvd : (X + 1 : ℤ[X]) * (X ^ ℓ + 1) * qZ = geomSum N := by
          have hN2 : N = ℓ * (2 * h) := by dsimp [N]; rw [hm1_eq]
          rw [hN2, geomSum_even_mul]
          dsimp only [qZ]
          have h1 : (X + 1 : ℤ[X]) * blockGeomSum 2 t = geomSum ℓ := by
            rw [hℓ2]; exact X_add_one_mul_blockGeomSum_two t
          calc (X + 1) * (X ^ ℓ + 1) * (blockGeomSum 2 t * blockGeomSum (2 * ℓ) h)
              = (X ^ ℓ + 1) * ((X + 1) * blockGeomSum 2 t) * blockGeomSum (2 * ℓ) h := by ring
            _ = _ := by rw [h1]
        have hQ0_fac : Q0 = (X - 1) * (X + 1) * qZ := by
          have hne : (X ^ ℓ + 1 : ℤ[X]) ≠ 0 := by
            intro h0; have := congrArg (fun p => p.coeff 0) h0; simp [show (0 : ℕ) ≠ ℓ by omega] at this
          apply mul_left_cancel₀ hne
          rw [hQ0_mul, ← X_sub_one_mul_geomSum, ← hqZ_dvd]; ring
        have hdel : T.delta = -((X - 1) ^ 3 * qZ.map (Int.castRingHom ℝ)) := by
          apply mul_left_cancel₀ hXm1_ne
          have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.2
          simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.add_comp,
            Polynomial.X_comp, Polynomial.one_comp, map_comp_neg_X, hQ0_neg] at hg
          rw [hQ0_fac] at hg
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
            Polynomial.map_one] at hg
          rw [triple_delta_eq]
          linear_combination -hg
        have hpoly_W : ((1 - X) ^ 2 * (1 - X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
            ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j))) * T.delta := by
          apply mul_left_cancel₀ (mul_ne_zero hXm1_ne hXl_add_ne)
          have h1 := map_int_eq_real hQ0_mul
          have h2 := map_int_eq_real hP0_mul
          simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_one] at h1 h2
          have hf := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.1
          simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
            map_comp_neg_X, hP0_neg] at hf
          have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.2
          simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.add_comp,
            Polynomial.X_comp, Polynomial.one_comp, map_comp_neg_X, hQ0_neg] at hg
          rw [triple_delta_eq]
          linear_combination -((1 - X) ^ 2 * (1 - X ^ N) * (X + 1) * (X ^ ℓ + 1)) * hf +
            ((1 - X) ^ 2 * (1 - X ^ N) * (X + 1) ^ 2) * h2 +
            ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j)) * (X ^ ℓ + 1)) * hg +
            ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j)) * (-X + 1) ^ 2) * h1
        have ⟨hL, _, hZ, hTh⟩ := generic_A_vert hN3 hj_odd ha1 haN T hadm hodd hd5 hTd11 huc
          P Q hP hQ qZ hqZ_mon hqZ_deg hdel (Or.inl hqZ_dvd) hpoly_W
        exact ⟨hL, hZ, hTh⟩
      | Sminus =>
        have hℓ_ev : Even ℓ := by
          rcases Nat.even_or_odd ℓ with hev | hod
          · exact hev
          · exact (Nat.not_even_iff_odd.mpr (hm_odd.mul hod) hpar).elim
        obtain ⟨t, ht⟩ := hℓ_ev
        have hℓ2 : ℓ = 2 * t := by omega
        have ht1 : 1 ≤ t := by omega
        let qZ : ℤ[X] := blockGeomSum 2 t * blockGeomSum (2 * ℓ) h
        have hqZ_mon : qZ.Monic :=
          (blockGeomSum_monic_deg (by omega) ht1).1.mul (blockGeomSum_monic_deg (by omega) hh1).1
        have hqZ_deg : qZ.natDegree + 3 ≤ T.d := by
          dsimp only [qZ]
          rw [(blockGeomSum_monic_deg (by omega) ht1).1.natDegree_mul
            (blockGeomSum_monic_deg (by omega) hh1).1,
            (blockGeomSum_natDegree_and_monic (by omega) ht1).1,
            (blockGeomSum_natDegree_and_monic (by omega) hh1).1]
          have hTd : T.d = m * ℓ + 1 := by
            dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
          have : m * ℓ = ℓ * (2 * h - 1) := by rw [mul_comm m ℓ]; congr 1; omega
          have : 2 * (t - 1) + 2 * ℓ * (h - 1) + 3 = ℓ * (2 * h - 1) + 1 := by
            zify [show 1 ≤ t by omega, show 1 ≤ h by omega, show 1 ≤ 2 * h by omega,
              show 1 ≤ ℓ by omega]
            have : (ℓ : ℤ) = 2 * (t : ℤ) := by exact_mod_cast hℓ2
            nlinarith
          omega
        have hqZ_dvd : (X + 1 : ℤ[X]) * (X ^ ℓ + 1) * qZ = geomSum N := by
          have hN2 : N = ℓ * (2 * h) := by dsimp [N]; rw [hm1_eq]
          rw [hN2, geomSum_even_mul]
          dsimp only [qZ]
          have h1 : (X + 1 : ℤ[X]) * blockGeomSum 2 t = geomSum ℓ := by
            rw [hℓ2]; exact X_add_one_mul_blockGeomSum_two t
          calc (X + 1) * (X ^ ℓ + 1) * (blockGeomSum 2 t * blockGeomSum (2 * ℓ) h)
              = (X ^ ℓ + 1) * ((X + 1) * blockGeomSum 2 t) * blockGeomSum (2 * ℓ) h := by ring
            _ = _ := by rw [h1]
        have hQ0_fac : Q0 = (X - 1) * (X + 1) * qZ := by
          have hne : (X ^ ℓ + 1 : ℤ[X]) ≠ 0 := by
            intro h0; have := congrArg (fun p => p.coeff 0) h0; simp [show (0 : ℕ) ≠ ℓ by omega] at this
          apply mul_left_cancel₀ hne
          rw [hQ0_mul, ← X_sub_one_mul_geomSum, ← hqZ_dvd]; ring
        have hdel_d : (T.dual hadm).delta = -((X - 1) ^ 3 * qZ.map (Int.castRingHom ℝ)) := by
          apply mul_left_cancel₀ hXm1_ne
          have hf := hreal'.1
          rw [hTd_del, hQ0_fac] at *
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
            Polynomial.map_one] at hf
          linear_combination -hf
        have hpoly_W : ((1 - X) ^ 2 * (1 - X ^ N) : ℝ[X]) * (-((T.dual hadm).f.comp (-X))) =
            ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j))) * (T.dual hadm).delta := by
          rw [hTd_f, hTd_del]
          apply mul_left_cancel₀ (mul_ne_zero hXm1_ne hXl_add_ne)
          have h1 := map_int_eq_real hQ0_mul
          have h2 := map_int_eq_real hP0_mul
          simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_one] at h1 h2
          have hf := hreal'.1; have hg := hreal'.2
          linear_combination ((1 - X) ^ 2 * (1 - X ^ N) * (X + 1) * (X ^ ℓ + 1)) * hg +
            ((1 - X) ^ 2 * (1 - X ^ N) * (X + 1) ^ 2) * h2 +
            ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j)) * (X ^ ℓ + 1)) * hf +
            ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j)) * (X - 1) ^ 2) * h1
        have ⟨hL, hδ, _, hTh⟩ := generic_A_vert hN3 hj_odd ha1 haN
          (T.dual hadm) hTd_adm hodd hd5 hTd11 hTd_uc (Q.comp (-X)) (P.comp (-X))
          (T.dual_p_map_int hadm Q hQ) (T.dual_q_map_int hadm P hP)
          qZ hqZ_mon hqZ_deg hdel_d (Or.inl hqZ_dvd) hpoly_W
        exact transfer_from_dual T hadm hodd P Q hP hQ hL hδ hTh

/-! ### 4. Generic seed family `D(m, j)` (all signs, dilations, surgeries, `n ≥ 11`) -/

private theorem generic_D_hemi_neg {N a : ℕ} (hN : 3 ≤ N) (ha1 : 1 ≤ a) (haN : a < N)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d) (hd11 : 11 ≤ T.d)
    (huc : T.UnitCircle) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly) (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (qZ : ℤ[X]) (hqZ_mon : qZ.Monic) (hqZ_deg : qZ.natDegree + 1 ≤ T.d)
    (hdel : T.delta = -((X - 1) * qZ.map (Int.castRingHom ℝ)))
    (hqZ_dvd : (1 + X) * qZ = X ^ N + 1 ∨ qZ = X ^ N + 1)
    (hpoly_W : ((1 - X) ^ 2 * (1 - C (-1 : ℝ) * X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
      ((1 + X) ^ 2 * (1 - X ^ a) * (1 - C (-1 : ℝ) * X ^ (N - a))) * T.delta) :
    T.Lorentzian ∧ 2 < |T.traceDifference| ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  have hqR_ne : qZ.map (Int.castRingHom ℝ) ≠ 0 := (hqZ_mon.map (Int.castRingHom ℝ)).ne_zero
  have hqR_deg : (qZ.map (Int.castRingHom ℝ)).natDegree + 1 ≤ T.d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; exact hqZ_deg
  have hqz : Polynomial.aeval (signedCycleR (by omega : 1 ≤ N) (-1) (Or.inr rfl)).toLinearMap
      (qZ.map (Int.castRingHom ℝ)) (hemisphereCenter hN (-1) (Or.inr rfl) a) = 0 := by
    rcases hqZ_dvd with h1 | h2
    · apply hemisphere_ann_of_dvd_neg hN a (qZ.map (Int.castRingHom ℝ))
        ((geomSum a).map (Int.castRingHom ℝ))
      have hZ : qZ * ((1 + X) * geomSum a) = (X ^ N + 1) * geomSum a := by
        rw [← h1]; ring
      simpa [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow] using map_int_eq_real hZ
    · apply hemisphere_ann_of_dvd_neg hN a (qZ.map (Int.castRingHom ℝ))
        (((1 + X) * geomSum a).map (Int.castRingHom ℝ))
      have hZ : qZ * ((1 + X) * geomSum a) = (X ^ N + 1) * ((1 + X) * geomSum a) := by
        rw [h2]
      simpa [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow] using map_int_eq_real hZ
  obtain ⟨⟨hL, hδ, hZ⟩, hTh⟩ := hemisphere_model_results hN (-1) (Or.inr rfl) a ha1 haN T
    hadm hodd hd5 huc P Q hP hQ (qZ.map (Int.castRingHom ℝ)) hqR_ne hqR_deg (Or.inl hdel) hqz hpoly_W
  exact ⟨hL, hδ, hZ, hTh hd11⟩

private theorem generic_D_vert {N a : ℕ} (hN : 3 ≤ N) (ha1 : 1 ≤ a) (haN : a < N)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d) (hd11 : 11 ≤ T.d)
    (huc : T.UnitCircle) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly) (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (qZ : ℤ[X]) (hqZ_mon : qZ.Monic) (hqZ_deg : qZ.natDegree + 3 ≤ T.d)
    (hdel : T.delta = -((X - 1) ^ 3 * qZ.map (Int.castRingHom ℝ)))
    (hqZ_dvd : (1 + X) * qZ = geomSum N ∨ qZ = geomSum N)
    (hpoly_W : ((1 - X) ^ 2 * (1 - X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
      ((1 + X) ^ 2 * (1 + X ^ a) * (1 + X ^ (N - a))) * T.delta) :
    T.Lorentzian ∧ 2 < |T.traceDifference| ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  have hqR_ne : qZ.map (Int.castRingHom ℝ) ≠ 0 := (hqZ_mon.map (Int.castRingHom ℝ)).ne_zero
  have hqR_deg : (qZ.map (Int.castRingHom ℝ)).natDegree + 3 ≤ T.d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; exact hqZ_deg
  have hqβ : Polynomial.aeval (signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)).toLinearMap
      (qZ.map (Int.castRingHom ℝ)) (verticalBetaPrime hN a) = 0 := by
    rcases hqZ_dvd with h1 | h2
    · apply vertical_ann_of_dvd hN a (qZ.map (Int.castRingHom ℝ)) (1 + X ^ a)
      have hZ : qZ * ((1 + X) * (1 + X ^ a)) = (1 + X ^ a) * geomSum N := by
        rw [← h1]; ring
      simpa [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow] using map_int_eq_real hZ
    · apply vertical_ann_of_dvd hN a (qZ.map (Int.castRingHom ℝ)) ((1 + X) * (1 + X ^ a))
      have hZ : qZ * ((1 + X) * (1 + X ^ a)) = ((1 + X) * (1 + X ^ a)) * geomSum N := by
        rw [h2]; ring
      simpa [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow] using map_int_eq_real hZ
  obtain ⟨⟨hL, hδ, hZ⟩, hTh⟩ := vertical_model_results hN a ha1 haN T
    hadm hodd hd5 huc P Q hP hQ (qZ.map (Int.castRingHom ℝ)) hqR_ne hqR_deg (Or.inl hdel) hqβ hpoly_W
  exact ⟨hL, hδ, hZ, hTh hd11⟩

private theorem generic_D_false_thin (m j : ℕ) (ℓ : ℕ) (surg : EndpointSurgery)
    (ho : (⟨.inl (.D m j), false, ℓ, surg⟩ : FiniteCoreOrigin).Admissible)
    (hd11 : 11 ≤ (⟨.inl (.D m j), false, ℓ, surg⟩ : FiniteCoreOrigin).degree)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d) (huc : T.UnitCircle)
    (P Q : ℤ[X]) (hreal : RealizesOrigin ⟨.inl (.D m j), false, ℓ, surg⟩ T)
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly) (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  have ho_deg : (⟨.inl (.D m j), false, ℓ, surg⟩ : FiniteCoreOrigin).degree = T.d :=
    realizesOrigin_degree _ ho T hreal
  have hTd11 : 11 ≤ T.d := by omega
  obtain ⟨⟨hm3, hj1, hjm, hcop⟩, hℓ1, hpar, _⟩ := ho
  change 1 ≤ ℓ at hℓ1
  have hj_odd : Odd j := by
    rcases Nat.even_or_odd j with hev | hod
    · exfalso
      have h2 : 2 ∣ Nat.gcd j (2 * m) := Nat.dvd_gcd (even_iff_two_dvd.mp hev) ⟨m, by omega⟩
      rw [hcop.gcd_eq_one] at h2; omega
    · exact hod
  set N := m * ℓ
  have hN3 : 3 ≤ N := by dsimp [N]; nlinarith
  have ha1 : 1 ≤ ℓ * j := Nat.mul_pos (by omega) hj1
  have haN : ℓ * j < N := by dsimp [N]; rw [mul_comm m ℓ]; exact Nat.mul_lt_mul_of_pos_left hjm (by omega)
  have hb_eq : N - ℓ * j = ℓ * (m - j) := by dsimp [N]; rw [mul_comm m ℓ, ← Nat.mul_sub_left_distrib]
  have hb1 : 1 ≤ N - ℓ * j := by omega
  have hbN : N - ℓ * j < N := by omega
  have hP0_eq : (X ^ m + 1 : ℤ[X]).comp (X ^ ℓ) = X ^ N + 1 := by
    simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
      ← pow_mul, mul_comm ℓ m]; rfl
  have hQ0_eq : ((X ^ j - 1) * (X ^ (m - j) + 1) : ℤ[X]).comp (X ^ ℓ) =
      (X ^ (ℓ * j) - 1) * (X ^ (N - ℓ * j) + 1) := by
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.one_comp, ← pow_mul, hb_eq]
  have hreal' : SurgeryRel (X ^ N + 1) ((X ^ (ℓ * j) - 1) * (X ^ (N - ℓ * j) + 1)) surg T := by
    simpa only [RealizesOrigin, FiniteCoreOrigin.dilatedPair, seedPolyPair, GenericSeed.rawPair,
      hP0_eq, hQ0_eq] using hreal
  have hX1_ne : (X - 1 : ℝ[X]) ≠ 0 := (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero
  have hXm1_ne : (X + 1 : ℝ[X]) ≠ 0 := (Polynomial.monic_X_add_C (1 : ℝ)).ne_zero
  have hTd_adm := T.dual_admissible hadm
  have hTd_uc := dual_unitCircle T hadm huc
  have ⟨hTd_f, hTd_del⟩ := dual_neg_f_comp_neg_and_delta T hadm hodd
  cases surg with
  | S0 =>
    have hN_odd : Odd N := hpar
    let qZ : ℤ[X] := altSum N
    have hqZ_mon : qZ.Monic := by
      dsimp only [qZ]; rw [altSum_eq_blockAltSum]; exact (blockAltSum_monic_deg (by omega) hN_odd).1
    have hqZ_deg : qZ.natDegree + 1 ≤ T.d := by
      dsimp only [qZ]
      rw [altSum_eq_blockAltSum, (blockAltSum_natDegree_and_monic (by omega : 0 < 1) hN_odd).1]
      have hTd : T.d = N := by
        dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
      omega
    have hqZ_dvd : (1 + X : ℤ[X]) * qZ = X ^ N + 1 := by
      rw [add_comm (1 : ℤ[X]) X]; exact X_add_one_mul_altSum hN_odd
    have hdel_d : (T.dual hadm).delta = -((X - 1) * qZ.map (Int.castRingHom ℝ)) := by
      apply mul_left_cancel₀ hXm1_ne
      have hf := hreal'.1
      have h1 := map_int_eq_real hqZ_dvd
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one] at h1
      rw [hTd_del]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] at hf
      linear_combination -hf + (X - 1) * h1
    have hpoly_W : ((1 - X) ^ 2 * (1 - C (-1 : ℝ) * X ^ N) : ℝ[X]) * (-((T.dual hadm).f.comp (-X))) =
        ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - C (-1 : ℝ) * X ^ (N - ℓ * j))) * (T.dual hadm).delta := by
      rw [hTd_f, hTd_del]; simp only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
      apply mul_left_cancel₀ (mul_ne_zero hX1_ne hXm1_ne)
      have hf := hreal'.1; have hg := hreal'.2
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one] at hf hg
      linear_combination ((1 - X) ^ 2 * (1 + X ^ N) * (X + 1)) * hg +
        ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j)) * (X - 1)) * hf
    have ⟨hL, hδ, _, hTh⟩ := generic_D_hemi_neg hN3 ha1 haN
      (T.dual hadm) hTd_adm hodd hd5 hTd11 hTd_uc (Q.comp (-X)) (P.comp (-X))
      (T.dual_p_map_int hadm Q hQ) (T.dual_q_map_int hadm P hP)
      qZ hqZ_mon hqZ_deg hdel_d (Or.inl hqZ_dvd) hpoly_W
    exact transfer_from_dual T hadm hodd P Q hP hQ hL hδ hTh
  | S2 =>
    have hN_odd : Odd N := hpar
    have hℓ_odd : Odd ℓ := (Nat.odd_mul.mp hN_odd).2
    have ha_odd : Odd (ℓ * j) := hℓ_odd.mul hj_odd
    have hb_ev : Even (N - ℓ * j) := by
      obtain ⟨r, hr⟩ := hN_odd; obtain ⟨s, hs⟩ := ha_odd; exact ⟨r - s, by omega⟩
    let qZ : ℤ[X] := geomSum N
    have hqZ_mon : qZ.Monic := by
      dsimp only [qZ]; rw [geomSum_eq_blockGeomSum]; exact (blockGeomSum_monic_deg (by omega) (by omega)).1
    have hqZ_deg : qZ.natDegree + 3 ≤ T.d := by
      dsimp only [qZ]
      rw [geomSum_eq_blockGeomSum, (blockGeomSum_natDegree_and_monic (by omega : 0 < 1) (by omega)).1]
      have hTd : T.d = N + 2 := by
        dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
      omega
    have hdel : T.delta = -((X - 1) ^ 3 * qZ.map (Int.castRingHom ℝ)) := by
      rw [triple_delta_eq, hreal'.2]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.one_comp]
      have hpow : (-X : ℝ[X]) ^ N = -(X ^ N) := by rw [neg_pow, hN_odd.neg_one_pow]; ring
      have h1 := map_int_eq_real (X_sub_one_mul_geomSum N)
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one] at h1
      dsimp only [qZ]
      rw [hpow]; linear_combination ((-X + 1) ^ 2) * h1
    have hpoly_W : ((1 - X) ^ 2 * (1 - X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
        ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j))) * T.delta := by
      rw [triple_delta_eq, hreal'.1, hreal'.2]
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
      have hN_p : (-X : ℝ[X]) ^ N = -(X ^ N) := by rw [neg_pow, hN_odd.neg_one_pow]; ring
      have ha_p : (-X : ℝ[X]) ^ (ℓ * j) = -(X ^ (ℓ * j)) := by rw [neg_pow, ha_odd.neg_one_pow]; ring
      have hb_p : (-X : ℝ[X]) ^ (N - ℓ * j) = X ^ (N - ℓ * j) := by rw [neg_pow, hb_ev.neg_one_pow, one_mul]
      rw [hN_p, ha_p, hb_p]; ring
    have ⟨hL, _, hZ, hTh⟩ := generic_D_vert hN3 ha1 haN T hadm hodd hd5 hTd11 huc
      P Q hP hQ qZ hqZ_mon hqZ_deg hdel (Or.inr rfl) hpoly_W
    exact ⟨hL, hZ, hTh⟩
  | Splus =>
    let qZ : ℤ[X] := X ^ N + 1
    have hqZ_mon : qZ.Monic := Polynomial.monic_X_pow_add_C 1 (by omega)
    have hqZ_deg : qZ.natDegree + 1 ≤ T.d := by
      have hTd : T.d = N + 1 := by
        dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
      have : qZ.natDegree = N := by
        dsimp only [qZ]; rw [show (1 : ℤ[X]) = C 1 by simp, Polynomial.natDegree_X_pow_add_C]
      omega
    have hdel_d : (T.dual hadm).delta = -((X - 1) * qZ.map (Int.castRingHom ℝ)) := by
      rw [hTd_del, hreal'.1]
    have hpoly_W : ((1 - X) ^ 2 * (1 - C (-1 : ℝ) * X ^ N) : ℝ[X]) * (-((T.dual hadm).f.comp (-X))) =
        ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - C (-1 : ℝ) * X ^ (N - ℓ * j))) * (T.dual hadm).delta := by
      rw [hTd_f, hTd_del]; simp only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
      apply mul_left_cancel₀ hX1_ne
      have hf := hreal'.1; have hg := hreal'.2
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one] at hf hg
      linear_combination ((1 - X) ^ 2 * (1 + X ^ N)) * hg +
        ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j)) * (X - 1)) * hf
    have ⟨hL, hδ, _, hTh⟩ := generic_D_hemi_neg hN3 ha1 haN
      (T.dual hadm) hTd_adm hodd hd5 hTd11 hTd_uc (Q.comp (-X)) (P.comp (-X))
      (T.dual_p_map_int hadm Q hQ) (T.dual_q_map_int hadm P hP)
      qZ hqZ_mon hqZ_deg hdel_d (Or.inr rfl) hpoly_W
    exact transfer_from_dual T hadm hodd P Q hP hQ hL hδ hTh
  | Sminus =>
    have hN_ev : Even N := hpar
    let qZ : ℤ[X] := X ^ N + 1
    have hqZ_mon : qZ.Monic := Polynomial.monic_X_pow_add_C 1 (by omega)
    have hqZ_deg : qZ.natDegree + 1 ≤ T.d := by
      have hTd : T.d = N + 1 := by
        dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
      have : qZ.natDegree = N := by
        dsimp only [qZ]; rw [show (1 : ℤ[X]) = C 1 by simp, Polynomial.natDegree_X_pow_add_C]
      omega
    have hdel : T.delta = -((X - 1) * qZ.map (Int.castRingHom ℝ)) := by
      rw [triple_delta_eq, hreal'.2]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.one_comp]
      have hN_p : (-X : ℝ[X]) ^ N = X ^ N := by rw [neg_pow, hN_ev.neg_one_pow, one_mul]
      dsimp only [qZ]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      rw [hN_p]; ring
    rcases Nat.even_or_odd ℓ with hℓ_ev | hℓ_odd
    · have ha_ev : Even (ℓ * j) := hℓ_ev.mul_right j
      have hb_ev : Even (N - ℓ * j) := by rw [hb_eq]; exact hℓ_ev.mul_right (m - j)
      have hpoly_W : ((1 - X) ^ 2 * (1 - C (-1 : ℝ) * X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
          ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - C (-1 : ℝ) * X ^ (N - ℓ * j))) * T.delta := by
        simp only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
        apply mul_left_cancel₀ hX1_ne
        have hf := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.1
        have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.2
        simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one, Polynomial.mul_comp, Polynomial.pow_comp,
          Polynomial.add_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp] at hf hg
        have hN_p : (-X : ℝ[X]) ^ N = X ^ N := by rw [neg_pow, hN_ev.neg_one_pow, one_mul]
        have ha_p : (-X : ℝ[X]) ^ (ℓ * j) = X ^ (ℓ * j) := by rw [neg_pow, ha_ev.neg_one_pow, one_mul]
        have hb_p : (-X : ℝ[X]) ^ (N - ℓ * j) = X ^ (N - ℓ * j) := by rw [neg_pow, hb_ev.neg_one_pow, one_mul]
        rw [ha_p, hb_p] at hf; rw [hN_p] at hg
        rw [triple_delta_eq]
        linear_combination ((1 - X) ^ 2 * (1 + X ^ N)) * hf -
          ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j)) * (X - 1)) * hg
      have ⟨hL, _, hZ, hTh⟩ := generic_D_hemi_neg hN3 ha1 haN T hadm hodd hd5 hTd11 huc
        P Q hP hQ qZ hqZ_mon hqZ_deg hdel (Or.inr rfl) hpoly_W
      exact ⟨hL, hZ, hTh⟩
    · have ha_odd : Odd (ℓ * j) := hℓ_odd.mul hj_odd
      have hb_odd : Odd (N - ℓ * j) := by
        obtain ⟨r, hr⟩ := hN_ev; obtain ⟨s, hs⟩ := ha_odd; exact ⟨r - s - 1, by omega⟩
      have hpoly_W : ((1 - X) ^ 2 * (1 - C (-1 : ℝ) * X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
          ((1 + X) ^ 2 * (1 - X ^ (N - ℓ * j)) * (1 - C (-1 : ℝ) * X ^ (N - (N - ℓ * j)))) * T.delta := by
        rw [show N - (N - ℓ * j) = ℓ * j by omega]
        simp only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
        apply mul_left_cancel₀ hX1_ne
        have hf := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.1
        have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.2
        simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one, Polynomial.mul_comp, Polynomial.pow_comp,
          Polynomial.add_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp] at hf hg
        have hN_p : (-X : ℝ[X]) ^ N = X ^ N := by rw [neg_pow, hN_ev.neg_one_pow, one_mul]
        have ha_p : (-X : ℝ[X]) ^ (ℓ * j) = -(X ^ (ℓ * j)) := by rw [neg_pow, ha_odd.neg_one_pow]; ring
        have hb_p : (-X : ℝ[X]) ^ (N - ℓ * j) = -(X ^ (N - ℓ * j)) := by rw [neg_pow, hb_odd.neg_one_pow]; ring
        rw [ha_p, hb_p] at hf; rw [hN_p] at hg
        rw [triple_delta_eq]
        linear_combination ((1 - X) ^ 2 * (1 + X ^ N)) * hf -
          ((1 + X) ^ 2 * (1 - X ^ (N - ℓ * j)) * (1 + X ^ (ℓ * j)) * (X - 1)) * hg
      have ⟨hL, _, hZ, hTh⟩ := generic_D_hemi_neg hN3 hb1 hbN T hadm hodd hd5 hTd11 huc
        P Q hP hQ qZ hqZ_mon hqZ_deg hdel (Or.inr rfl) hpoly_W
      exact ⟨hL, hZ, hTh⟩

set_option maxHeartbeats 600000 in
/-- **Generic `D(m, j)` universal high-rank theorem**: every admissible `D(m, j)` origin of odd
degree `n ≥ 11` is Lorentzian, Zariski dense, and thin. -/
theorem generic_D_thin (m j : ℕ) (negSign : Bool) (ℓ : ℕ) (surg : EndpointSurgery)
    (ho : (⟨.inl (.D m j), negSign, ℓ, surg⟩ : FiniteCoreOrigin).Admissible)
    (hd11 : 11 ≤ (⟨.inl (.D m j), negSign, ℓ, surg⟩ : FiniteCoreOrigin).degree)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d) (huc : T.UnitCircle)
    (P Q : ℤ[X]) (hreal : RealizesOrigin ⟨.inl (.D m j), negSign, ℓ, surg⟩ T)
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly) (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  cases negSign with
  | false => exact generic_D_false_thin m j ℓ surg ho hd11 T hadm hodd hd5 huc P Q hreal hP hQ
  | true =>
    have ho_deg : (⟨.inl (.D m j), true, ℓ, surg⟩ : FiniteCoreOrigin).degree = T.d :=
      realizesOrigin_degree _ ho T hreal
    have hTd11 : 11 ≤ T.d := by omega
    obtain ⟨⟨hm3, hj1, hjm, hcop⟩, hℓ1, hpar, hdeg5⟩ := ho
    change 1 ≤ ℓ at hℓ1
    have hj_odd : Odd j := by
      rcases Nat.even_or_odd j with hev | hod
      · exfalso
        have h2 : 2 ∣ Nat.gcd j (2 * m) := Nat.dvd_gcd (even_iff_two_dvd.mp hev) ⟨m, by omega⟩
        rw [hcop.gcd_eq_one] at h2; omega
      · exact hod
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · -- `Even m`: `seedPolyPair (.inl (.D m j)) true = seedPolyPair (.inl (.D m (m - j))) false`!
      have hmj_odd : Odd (m - j) := by
        obtain ⟨r, hr⟩ := hm_ev; obtain ⟨s, hs⟩ := hj_odd; exact ⟨r - s - 1, by omega⟩
      have hcop' : Nat.Coprime (m - j) (2 * m) := by
        have h1 : Nat.gcd (m - j) (2 * m) ∣ 2 * (m - j) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
        have h2 : Nat.gcd (m - j) (2 * m) ∣ 2 * m := Nat.gcd_dvd_right _ _
        have h3 : 2 * j + 2 * (m - j) = 2 * m := by omega
        have h4 : Nat.gcd (m - j) (2 * m) ∣ 2 * j :=
          (Nat.dvd_add_left h1).mp (by rwa [h3])
        have hodd_g : Odd (Nat.gcd (m - j) (2 * m)) := by
          rcases Nat.even_or_odd (Nat.gcd (m - j) (2 * m)) with hev | hod
          · exact (Nat.not_even_iff_odd.mpr hmj_odd (even_iff_two_dvd.mpr
              (dvd_trans (even_iff_two_dvd.mp hev) (Nat.gcd_dvd_left _ _)))).elim
          · exact hod
        have h5 : Nat.gcd (m - j) (2 * m) ∣ j :=
          (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by
            intro h2d; exact Nat.not_even_iff_odd.mpr hodd_g (even_iff_two_dvd.mpr h2d)))).dvd_of_dvd_mul_left h4
        exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h5 h2)
      have hpair_eq : seedPolyPair (.inl (.D m j)) true = seedPolyPair (.inl (.D m (m - j))) false := by
        simp only [seedPolyPair, GenericSeed.rank, GenericSeed.rawPair, preSignPair, if_pos hm_ev,
          map_one, one_mul, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.one_comp, neg_X_pow_even hm_ev, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, one_pow, show (1 : ℤ) + 1 ≠ 0 by omega, ↓reduceIte,
          Polynomial.mul_comp, Polynomial.sub_comp, neg_X_pow_odd hj_odd, neg_X_pow_odd hmj_odd,
          show m - (m - j) = j by omega]
        refine Prod.ext rfl ?_; ring
      have hreal' : RealizesOrigin ⟨.inl (.D m (m - j)), false, ℓ, surg⟩ T := by
        dsimp only [RealizesOrigin, FiniteCoreOrigin.dilatedPair] at hreal ⊢
        rwa [← hpair_eq]
      have ho' : (⟨.inl (.D m (m - j)), false, ℓ, surg⟩ : FiniteCoreOrigin).Admissible :=
        ⟨⟨hm3, by omega, by omega, hcop'⟩, hℓ1, hpar, hdeg5⟩
      exact generic_D_false_thin m (m - j) ℓ surg ho' hd11 T hadm hodd hd5 huc P Q hreal' hP hQ
    · -- `Odd m`: SWAPPED! `(P₁, Q₁) = ((X^j + 1)(X^(m-j) + 1), X^m - 1)`.
      have hmj_ev : Even (m - j) := by
        obtain ⟨r, hr⟩ := hm_odd; obtain ⟨s, hs⟩ := hj_odd; exact ⟨r - s, by omega⟩
      set N := m * ℓ
      have hN3 : 3 ≤ N := by dsimp [N]; nlinarith
      have ha1 : 1 ≤ ℓ * j := Nat.mul_pos (by omega) hj1
      have haN : ℓ * j < N := by dsimp [N]; rw [mul_comm m ℓ]; exact Nat.mul_lt_mul_of_pos_left hjm (by omega)
      have hb_eq : N - ℓ * j = ℓ * (m - j) := by dsimp [N]; rw [mul_comm m ℓ, ← Nat.mul_sub_left_distrib]
      have hpre : seedPolyPair (.inl (.D m j)) true =
          ((X ^ j + 1) * (X ^ (m - j) + 1), X ^ m - 1) := by
        have hnev : ¬ Even m := Nat.not_even_iff_odd.mpr hm_odd
        simp only [seedPolyPair, GenericSeed.rank, GenericSeed.rawPair, preSignPair, if_neg hnev,
          map_neg, map_one, neg_one_mul, Polynomial.add_comp, Polynomial.sub_comp,
          Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
          neg_X_pow_odd hm_odd, neg_X_pow_odd hj_odd, neg_X_pow_even hmj_ev,
          Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, one_pow, neg_add_cancel, neg_zero, ↓reduceIte]
        refine Prod.ext (by ring) (by ring)
      have hP0_eq : ((X ^ j + 1) * (X ^ (m - j) + 1) : ℤ[X]).comp (X ^ ℓ) =
          (X ^ (ℓ * j) + 1) * (X ^ (N - ℓ * j) + 1) := by
        simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.one_comp, ← pow_mul, hb_eq]
      have hQ0_eq : (X ^ m - 1 : ℤ[X]).comp (X ^ ℓ) = X ^ N - 1 := by
        simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
          ← pow_mul, mul_comm ℓ m]; rfl
      have hreal' : SurgeryRel ((X ^ (ℓ * j) + 1) * (X ^ (N - ℓ * j) + 1)) (X ^ N - 1) surg T := by
        simpa only [RealizesOrigin, FiniteCoreOrigin.dilatedPair, hpre, hP0_eq, hQ0_eq] using hreal
      have hX1_ne : (X - 1 : ℝ[X]) ≠ 0 := (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero
      have hXm1_ne : (X + 1 : ℝ[X]) ≠ 0 := (Polynomial.monic_X_add_C (1 : ℝ)).ne_zero
      have hTd_adm := T.dual_admissible hadm
      have hTd_uc := dual_unitCircle T hadm huc
      have ⟨hTd_f, hTd_del⟩ := dual_neg_f_comp_neg_and_delta T hadm hodd
      cases surg with
      | S0 =>
        have hN_odd : Odd N := hpar
        have hℓ_odd : Odd ℓ := (Nat.odd_mul.mp hN_odd).2
        have ha_odd : Odd (ℓ * j) := hℓ_odd.mul hj_odd
        have hb_ev : Even (N - ℓ * j) := by rw [hb_eq]; exact hmj_ev.mul_left ℓ
        let qZ : ℤ[X] := altSum N
        have hqZ_mon : qZ.Monic := by
          dsimp only [qZ]; rw [altSum_eq_blockAltSum]; exact (blockAltSum_monic_deg (by omega) hN_odd).1
        have hqZ_deg : qZ.natDegree + 1 ≤ T.d := by
          dsimp only [qZ]
          rw [altSum_eq_blockAltSum, (blockAltSum_natDegree_and_monic (by omega : 0 < 1) hN_odd).1]
          have hTd : T.d = N := by
            dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
          omega
        have hqZ_dvd : (1 + X : ℤ[X]) * qZ = X ^ N + 1 := by
          rw [add_comm (1 : ℤ[X]) X]; exact X_add_one_mul_altSum hN_odd
        have hdel : T.delta = -((X - 1) * qZ.map (Int.castRingHom ℝ)) := by
          apply mul_left_cancel₀ hXm1_ne
          have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.2
          simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
            Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.pow_comp,
            Polynomial.X_comp, Polynomial.one_comp] at hg
          have hN_p : (-X : ℝ[X]) ^ N = -(X ^ N) := by rw [neg_pow, hN_odd.neg_one_pow]; ring
          rw [hN_p] at hg
          have h1 := map_int_eq_real hqZ_dvd
          simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_one] at h1
          rw [triple_delta_eq]
          linear_combination -hg + (X - 1) * h1
        have hpoly_W : ((1 - X) ^ 2 * (1 - C (-1 : ℝ) * X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
            ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 - C (-1 : ℝ) * X ^ (N - ℓ * j))) * T.delta := by
          simp only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
          apply mul_left_cancel₀ (mul_ne_zero hX1_ne hXm1_ne)
          have hf := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.1
          have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.2
          simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_one, Polynomial.mul_comp, Polynomial.sub_comp,
            Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp] at hf hg
          have hN_p : (-X : ℝ[X]) ^ N = -(X ^ N) := by rw [neg_pow, hN_odd.neg_one_pow]; ring
          have ha_p : (-X : ℝ[X]) ^ (ℓ * j) = -(X ^ (ℓ * j)) := by rw [neg_pow, ha_odd.neg_one_pow]; ring
          have hb_p : (-X : ℝ[X]) ^ (N - ℓ * j) = X ^ (N - ℓ * j) := by rw [neg_pow, hb_ev.neg_one_pow, one_mul]
          rw [ha_p, hb_p] at hf; rw [hN_p] at hg
          rw [triple_delta_eq]
          linear_combination ((1 - X) ^ 2 * (1 + X ^ N) * (X + 1)) * hf +
            ((1 + X) ^ 2 * (1 - X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j)) * (X - 1)) * hg
        have ⟨hL, _, hZ, hTh⟩ := generic_D_hemi_neg hN3 ha1 haN T hadm hodd hd5 hTd11 huc
          P Q hP hQ qZ hqZ_mon hqZ_deg hdel (Or.inl hqZ_dvd) hpoly_W
        exact ⟨hL, hZ, hTh⟩
      | S2 =>
        let qZ : ℤ[X] := geomSum N
        have hqZ_mon : qZ.Monic := by
          dsimp only [qZ]; rw [geomSum_eq_blockGeomSum]; exact (blockGeomSum_monic_deg (by omega) (by omega)).1
        have hqZ_deg : qZ.natDegree + 3 ≤ T.d := by
          dsimp only [qZ]
          rw [geomSum_eq_blockGeomSum, (blockGeomSum_natDegree_and_monic (by omega : 0 < 1) (by omega)).1]
          have hTd : T.d = N + 2 := by
            dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
          omega
        have hdel_d : (T.dual hadm).delta = -((X - 1) ^ 3 * qZ.map (Int.castRingHom ℝ)) := by
          rw [hTd_del, hreal'.1]
          have h1 := map_int_eq_real (X_sub_one_mul_geomSum N)
          dsimp only [qZ]
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_one] at h1 ⊢
          linear_combination ((X - 1) ^ 2) * h1
        have hpoly_W : ((1 - X) ^ 2 * (1 - X ^ N) : ℝ[X]) * (-((T.dual hadm).f.comp (-X))) =
            ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j))) * (T.dual hadm).delta := by
          rw [hTd_f, hTd_del, hreal'.1, hreal'.2]
          simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_one]
          ring
        have ⟨hL, hδ, _, hTh⟩ := generic_D_vert hN3 ha1 haN
          (T.dual hadm) hTd_adm hodd hd5 hTd11 hTd_uc (Q.comp (-X)) (P.comp (-X))
          (T.dual_p_map_int hadm Q hQ) (T.dual_q_map_int hadm P hP)
          qZ hqZ_mon hqZ_deg hdel_d (Or.inr rfl) hpoly_W
        exact transfer_from_dual T hadm hodd P Q hP hQ hL hδ hTh
      | Splus =>
        have hN_ev : Even N := hpar
        obtain ⟨t, ht⟩ := hN_ev
        have hN_ev' : Even N := ⟨t, ht⟩
        have hN2 : N = 2 * t := by omega
        have ht1 : 1 ≤ t := by omega
        have hℓ_ev : Even ℓ := by
          rcases Nat.even_or_odd ℓ with hev | hod
          · exact hev
          · exact (Nat.not_even_iff_odd.mpr (hm_odd.mul hod) hpar).elim
        have ha_ev : Even (ℓ * j) := hℓ_ev.mul_right j
        have hb_ev : Even (N - ℓ * j) := by rw [hb_eq]; exact hℓ_ev.mul_right (m - j)
        let qZ : ℤ[X] := blockGeomSum 2 t
        have hqZ_mon : qZ.Monic := (blockGeomSum_monic_deg (by omega) ht1).1
        have hqZ_deg : qZ.natDegree + 3 ≤ T.d := by
          dsimp only [qZ]
          rw [(blockGeomSum_natDegree_and_monic (by omega) ht1).1]
          have hTd : T.d = N + 1 := by
            dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
          omega
        have hqZ_dvd : (1 + X : ℤ[X]) * qZ = geomSum N := by
          rw [add_comm (1 : ℤ[X]) X, hN2]; exact X_add_one_mul_blockGeomSum_two t
        have hdel : T.delta = -((X - 1) ^ 3 * qZ.map (Int.castRingHom ℝ)) := by
          apply mul_left_cancel₀ hXm1_ne
          have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.2
          simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
            Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.add_comp,
            Polynomial.X_comp, Polynomial.one_comp] at hg
          have hN_p : (-X : ℝ[X]) ^ N = X ^ N := by rw [neg_pow, hN_ev'.neg_one_pow, one_mul]
          rw [hN_p] at hg
          have h1 := map_int_eq_real (show (X - 1 : ℤ[X]) * ((1 + X) * qZ) = X ^ N - 1 by
            rw [hqZ_dvd]; exact X_sub_one_mul_geomSum N)
          simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_one] at h1
          rw [triple_delta_eq]
          linear_combination -hg + ((-X + 1) ^ 2) * h1
        have hpoly_W : ((1 - X) ^ 2 * (1 - X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
            ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j))) * T.delta := by
          apply mul_left_cancel₀ hXm1_ne
          have hf := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.1
          have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.2
          simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_one, Polynomial.mul_comp, Polynomial.pow_comp,
            Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp] at hf hg
          have hN_p : (-X : ℝ[X]) ^ N = X ^ N := by rw [neg_pow, hN_ev'.neg_one_pow, one_mul]
          have ha_p : (-X : ℝ[X]) ^ (ℓ * j) = X ^ (ℓ * j) := by rw [neg_pow, ha_ev.neg_one_pow, one_mul]
          have hb_p : (-X : ℝ[X]) ^ (N - ℓ * j) = X ^ (N - ℓ * j) := by rw [neg_pow, hb_ev.neg_one_pow, one_mul]
          rw [ha_p, hb_p] at hf; rw [hN_p] at hg
          rw [triple_delta_eq]
          linear_combination -((1 - X) ^ 2 * (1 - X ^ N) * (X + 1)) * hf +
            ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j))) * hg
        have ⟨hL, _, hZ, hTh⟩ := generic_D_vert hN3 ha1 haN T hadm hodd hd5 hTd11 huc
          P Q hP hQ qZ hqZ_mon hqZ_deg hdel (Or.inl hqZ_dvd) hpoly_W
        exact ⟨hL, hZ, hTh⟩
      | Sminus =>
        have hN_ev : Even N := hpar
        obtain ⟨t, ht⟩ := hN_ev
        have hN2 : N = 2 * t := by omega
        have ht1 : 1 ≤ t := by omega
        let qZ : ℤ[X] := blockGeomSum 2 t
        have hqZ_mon : qZ.Monic := (blockGeomSum_monic_deg (by omega) ht1).1
        have hqZ_deg : qZ.natDegree + 3 ≤ T.d := by
          dsimp only [qZ]
          rw [(blockGeomSum_natDegree_and_monic (by omega) ht1).1]
          have hTd : T.d = N + 1 := by
            dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank, GenericSeed.rank] at ho_deg; omega
          omega
        have hqZ_dvd : (1 + X : ℤ[X]) * qZ = geomSum N := by
          rw [add_comm (1 : ℤ[X]) X, hN2]; exact X_add_one_mul_blockGeomSum_two t
        have hdel_d : (T.dual hadm).delta = -((X - 1) ^ 3 * qZ.map (Int.castRingHom ℝ)) := by
          apply mul_left_cancel₀ hXm1_ne
          have hf := hreal'.1
          rw [hTd_del]
          have h1 := map_int_eq_real (show (X - 1 : ℤ[X]) * ((1 + X) * qZ) = X ^ N - 1 by
            rw [hqZ_dvd]; exact X_sub_one_mul_geomSum N)
          simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_one] at hf h1
          linear_combination -hf + ((X - 1) ^ 2) * h1
        have hpoly_W : ((1 - X) ^ 2 * (1 - X ^ N) : ℝ[X]) * (-((T.dual hadm).f.comp (-X))) =
            ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j))) * (T.dual hadm).delta := by
          rw [hTd_f, hTd_del]
          apply mul_left_cancel₀ hXm1_ne
          have hf := hreal'.1; have hg := hreal'.2
          simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_one] at hf hg
          linear_combination ((1 - X) ^ 2 * (1 - X ^ N) * (X + 1)) * hg +
            ((1 + X) ^ 2 * (1 + X ^ (ℓ * j)) * (1 + X ^ (N - ℓ * j))) * hf
        have ⟨hL, hδ, _, hTh⟩ := generic_D_vert hN3 ha1 haN
          (T.dual hadm) hTd_adm hodd hd5 hTd11 hTd_uc (Q.comp (-X)) (P.comp (-X))
          (T.dual_p_map_int hadm Q hQ) (T.dual_q_map_int hadm P hP)
          qZ hqZ_mon hqZ_deg hdel_d (Or.inl hqZ_dvd) hpoly_W
        exact transfer_from_dual T hadm hodd P Q hP hQ hL hδ hTh

/-- **Master Generic-Seed High-Rank Theorem**: every admissible generic `FiniteCoreOrigin`
of odd degree `n ≥ 11` is Lorentzian, Zariski dense, and thin. -/
theorem generic_origin_thin (g : GenericSeed) (negSign : Bool) (ℓ : ℕ) (surg : EndpointSurgery)
    (ho : (⟨.inl g, negSign, ℓ, surg⟩ : FiniteCoreOrigin).Admissible)
    (hd11 : 11 ≤ (⟨.inl g, negSign, ℓ, surg⟩ : FiniteCoreOrigin).degree)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d) (huc : T.UnitCircle)
    (P Q : ℤ[X]) (hreal : RealizesOrigin ⟨.inl g, negSign, ℓ, surg⟩ T)
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly) (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  cases g with
  | A m j => exact generic_A_thin m j negSign ℓ surg ho hd11 T hadm hodd hd5 huc P Q hreal hP hQ
  | D m j => exact generic_D_thin m j negSign ℓ surg ho hd11 T hadm hodd hd5 huc P Q hreal hP hQ

end HGM.Lorentzian.UniformGenericEngine
