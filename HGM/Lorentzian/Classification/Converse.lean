import HGM.Lorentzian.Main
import HGM.Lorentzian.Normalization.IntegralCompanion

/-! # Converse and biconditional of Theorem 7.5(a) (`thm:classification`)

Proves unconditionally that every admissible finite-core origin `o : FiniteCoreOrigin`
realizing a spectral triple `T` forces `Odd T.d`, `5 ≤ T.d`, `T.Admissible`,
`T.UnitCircle`, integral core polynomials `P, Q : ℤ[X]`, and `T.Lorentzian`, yielding the
exact biconditional `T.Lorentzian ↔ ∃ o : FiniteCoreOrigin, o.Admissible ∧ RealizesOrigin o T`
(both at the normalized `HGM.Triple` level and at the raw endpoint-oriented polynomial level).
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.ClassificationConverse

open HGM.Lorentzian
open HGM.Lorentzian.CyclotomicTable
open HGM.Lorentzian.Classification
open HGM.Lorentzian.ClassificationBridge
open HGM.Lorentzian.UniformGenericEngine

/-! ### 1. Exact integer division and unit-circle root propagation -/

private theorem int_poly_of_monic_dvd_real {M A : ℤ[X]} (hM : M.Monic) {R : ℝ[X]}
    (heq : M.map (Int.castRingHom ℝ) * R = A.map (Int.castRingHom ℝ)) :
    ∃ B : ℤ[X], B.map (Int.castRingHom ℝ) = R := by
  have hMr : (M.map (Int.castRingHom ℝ)).Monic := hM.map _
  have hdiv : A %ₘ M + M * (A /ₘ M) = A := Polynomial.modByMonic_add_div A hM
  have hremR : (A %ₘ M).map (Int.castRingHom ℝ) =
      M.map (Int.castRingHom ℝ) * (R - (A /ₘ M).map (Int.castRingHom ℝ)) := by
    have hm := congrArg (Polynomial.map (Int.castRingHom ℝ)) hdiv
    rw [Polynomial.map_add, Polynomial.map_mul, ← heq] at hm
    linear_combination hm
  have hmod : A %ₘ M = 0 := by
    by_contra hne
    have hneR : (A %ₘ M).map (Int.castRingHom ℝ) ≠ 0 := by
      intro h0
      apply hne
      exact Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by simpa using h0)
    have hdvd : M.map (Int.castRingHom ℝ) ∣ (A %ₘ M).map (Int.castRingHom ℝ) :=
      ⟨R - (A /ₘ M).map (Int.castRingHom ℝ), hremR⟩
    have hle := Polynomial.degree_le_of_dvd hdvd hneR
    have hlt := Polynomial.degree_modByMonic_lt A hM
    rw [Polynomial.degree_map_eq_of_injective Int.cast_injective,
      Polynomial.degree_map_eq_of_injective Int.cast_injective] at hle
    exact not_lt_of_ge hle hlt
  rw [hmod, zero_add] at hdiv
  refine ⟨A /ₘ M, ?_⟩
  have heq' : M.map (Int.castRingHom ℝ) * R =
      M.map (Int.castRingHom ℝ) * (A /ₘ M).map (Int.castRingHom ℝ) := by
    rw [← Polynomial.map_mul, hdiv, heq]
  exact (mul_left_cancel₀ hMr.ne_zero heq').symm

private theorem unitCircle_of_pow_eq_one {z : ℂ} {k : ℕ} (hk : 1 ≤ k) (hz : z ^ k = 1) :
    ‖z‖ = 1 := by
  have hnorm : ‖z‖ ^ k = 1 := by rw [← norm_pow, hz, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp hnorm

private theorem unitCircle_of_pow_eq_neg_one {z : ℂ} {k : ℕ} (hk : 1 ≤ k) (hz : z ^ k = -1) :
    ‖z‖ = 1 := by
  have hnorm : ‖z‖ ^ k = 1 := by rw [← norm_pow, hz, norm_neg, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp hnorm

private theorem unitCircleRoots_geomSum {k : ℕ} (hk : 1 ≤ k) :
    HGM.UnitCircle.UnitCircleRoots ((geomSum k).map (Int.castRingHom ℝ)) := by
  intro z hz
  have hmul := congrArg (Polynomial.aeval z)
    (congrArg (Polynomial.map (Int.castRingHom ℝ)) (X_sub_one_mul_geomSum k))
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, map_mul, hz, mul_zero, map_sub, map_pow, Polynomial.aeval_X,
    map_one] at hmul
  exact unitCircle_of_pow_eq_one hk (sub_eq_zero.mp hmul.symm)

private theorem unitCircleRoots_X_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    HGM.UnitCircle.UnitCircleRoots (((X ^ k - 1 : ℤ[X])).map (Int.castRingHom ℝ)) := by
  intro z hz
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    map_sub, map_pow, Polynomial.aeval_X, map_one] at hz
  exact unitCircle_of_pow_eq_one hk (sub_eq_zero.mp hz)

private theorem unitCircleRoots_X_pow_add_one {k : ℕ} (hk : 1 ≤ k) :
    HGM.UnitCircle.UnitCircleRoots (((X ^ k + 1 : ℤ[X])).map (Int.castRingHom ℝ)) := by
  intro z hz
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    map_add, map_pow, Polynomial.aeval_X, map_one] at hz
  exact unitCircle_of_pow_eq_neg_one hk (add_eq_zero_iff_eq_neg.mp hz)

private theorem unitCircleRoots_mul {A B : ℝ[X]}
    (hA : HGM.UnitCircle.UnitCircleRoots A) (hB : HGM.UnitCircle.UnitCircleRoots B) :
    HGM.UnitCircle.UnitCircleRoots (A * B) := by
  intro z hz
  rw [map_mul, mul_eq_zero] at hz
  rcases hz with h | h
  · exact hA z h
  · exact hB z h

private theorem unitCircleRoots_dvd {A B : ℝ[X]} (hdvd : A ∣ B)
    (hB : HGM.UnitCircle.UnitCircleRoots B) :
    HGM.UnitCircle.UnitCircleRoots A := by
  obtain ⟨C, rfl⟩ := hdvd
  intro z hz
  exact hB z (by rw [map_mul, hz, zero_mul])

private theorem unitCircleRoots_comp_neg_X {P : ℤ[X]}
    (hP : HGM.UnitCircle.UnitCircleRoots (P.map (Int.castRingHom ℝ))) :
    HGM.UnitCircle.UnitCircleRoots ((P.comp (-X)).map (Int.castRingHom ℝ)) := by
  intro z hz
  have hz' : Polynomial.aeval (-z) (P.map (Int.castRingHom ℝ)) = 0 := by
    have hcomp : ((P.comp (-X)).map (Int.castRingHom ℝ)) =
        (P.map (Int.castRingHom ℝ)).comp (-X) := by
      rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    rw [hcomp, Polynomial.aeval_comp] at hz
    simpa using hz
  simpa using hP (-z) hz'

private theorem unitCircleRoots_C_mul {c : ℤ} (hc : c ≠ 0) {P : ℤ[X]}
    (hP : HGM.UnitCircle.UnitCircleRoots (P.map (Int.castRingHom ℝ))) :
    HGM.UnitCircle.UnitCircleRoots ((C c * P).map (Int.castRingHom ℝ)) := by
  intro z hz
  rw [Polynomial.map_mul, Polynomial.map_C, map_mul, mul_eq_zero] at hz
  rcases hz with h | h
  · exfalso
    have hc0 : ((c : ℤ) : ℂ) = 0 := by simpa using h
    exact hc (by exact_mod_cast hc0)
  · exact hP z h

private theorem unitCircleRoots_comp_X_pow {P : ℤ[X]} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hP : HGM.UnitCircle.UnitCircleRoots (P.map (Int.castRingHom ℝ))) :
    HGM.UnitCircle.UnitCircleRoots ((P.comp (X ^ ℓ)).map (Int.castRingHom ℝ)) := by
  intro z hz
  have hz' : Polynomial.aeval (z ^ ℓ) (P.map (Int.castRingHom ℝ)) = 0 := by
    have hcomp : ((P.comp (X ^ ℓ)).map (Int.castRingHom ℝ)) =
        (P.map (Int.castRingHom ℝ)).comp (X ^ ℓ) := by
      rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
    rw [hcomp, Polynomial.aeval_comp] at hz
    simpa using hz
  have hnorm : ‖z‖ ^ ℓ = 1 := by
    simpa only [norm_pow] using hP (z ^ ℓ) hz'
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp hnorm

private theorem unitCircleRoots_cyclotomic_table {m : ℕ} (hm : isTableOrder m = true) :
    HGM.UnitCircle.UnitCircleRoots ((Polynomial.cyclotomic m ℤ).map (Int.castRingHom ℝ)) := by
  have hm1 : 1 ≤ m := by
    rcases m with _ | m
    · simp [isTableOrder] at hm
    · omega
  exact unitCircleRoots_dvd
    (Polynomial.map_dvd (Int.castRingHom ℝ) (Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ))
    (unitCircleRoots_X_pow_sub_one hm1)

private theorem unitCircleRoots_cycProdZ (ms : List ℕ) (hms : ∀ m ∈ ms, isTableOrder m = true) :
    HGM.UnitCircle.UnitCircleRoots ((OrbitBridge.cycProdZ ms).map (Int.castRingHom ℝ)) := by
  induction ms with
  | nil =>
    intro z hz
    simp [OrbitBridge.cycProdZ] at hz
  | cons m ms ih =>
    have hm : isTableOrder m = true := hms m (by simp)
    have hms' : ∀ k ∈ ms, isTableOrder k = true := fun k hk => hms k (by simp [hk])
    simpa only [OrbitBridge.cycProdZ, List.map_cons, List.prod_cons, Polynomial.map_mul] using
      unitCircleRoots_mul (unitCircleRoots_cyclotomic_table hm) (ih hms')

private theorem sporadicSeed_orders_table (sp : SporadicSeed) (neg : Bool) :
    (sp.orders neg).1.all isTableOrder = true ∧ (sp.orders neg).2.all isTableOrder = true := by
  cases sp <;> cases neg <;> decide

private theorem unitCircleRoots_preSignPair (m : ℕ) {P Q : ℤ[X]}
    (hP : HGM.UnitCircle.UnitCircleRoots (P.map (Int.castRingHom ℝ)))
    (hQ : HGM.UnitCircle.UnitCircleRoots (Q.map (Int.castRingHom ℝ))) :
    HGM.UnitCircle.UnitCircleRoots (((preSignPair m P Q).1).map (Int.castRingHom ℝ)) ∧
    HGM.UnitCircle.UnitCircleRoots (((preSignPair m P Q).2).map (Int.castRingHom ℝ)) := by
  have h1 : (1 : ℤ) ≠ 0 := by decide
  have hm1 : (-1 : ℤ) ≠ 0 := by decide
  have hPn := unitCircleRoots_comp_neg_X hP
  have hQn := unitCircleRoots_comp_neg_X hQ
  dsimp only [preSignPair]
  by_cases hm : Even m
  · rw [if_pos hm]
    split_ifs
    · exact ⟨unitCircleRoots_C_mul h1 hQn, unitCircleRoots_C_mul h1 hPn⟩
    · exact ⟨unitCircleRoots_C_mul h1 hPn, unitCircleRoots_C_mul h1 hQn⟩
  · rw [if_neg hm]
    split_ifs
    · exact ⟨unitCircleRoots_C_mul hm1 hQn, unitCircleRoots_C_mul hm1 hPn⟩
    · exact ⟨unitCircleRoots_C_mul hm1 hPn, unitCircleRoots_C_mul hm1 hQn⟩

private theorem unitCircleRoots_seedPolyPair (s : GenericSeed ⊕ SporadicSeed) (negSign : Bool)
    (hs : match s with | .inl g => g.Admissible | .inr _ => True) :
    HGM.UnitCircle.UnitCircleRoots (((seedPolyPair s negSign).1).map (Int.castRingHom ℝ)) ∧
    HGM.UnitCircle.UnitCircleRoots (((seedPolyPair s negSign).2).map (Int.castRingHom ℝ)) := by
  cases s with
  | inl g =>
    have hraw :
        HGM.UnitCircle.UnitCircleRoots ((g.rawPair.1).map (Int.castRingHom ℝ)) ∧
        HGM.UnitCircle.UnitCircleRoots ((g.rawPair.2).map (Int.castRingHom ℝ)) := by
      cases g with
      | A m j =>
        obtain ⟨hm1, hj1, h2j, _⟩ := hs
        refine ⟨unitCircleRoots_geomSum (by omega), ?_⟩
        simpa only [GenericSeed.rawPair, Polynomial.map_mul] using
          unitCircleRoots_mul (unitCircleRoots_X_pow_sub_one hj1) (unitCircleRoots_geomSum (by omega))
      | D m j =>
        obtain ⟨hm3, hj1, hjm, _⟩ := hs
        refine ⟨unitCircleRoots_X_pow_add_one (by omega), ?_⟩
        simpa only [GenericSeed.rawPair, Polynomial.map_mul] using
          unitCircleRoots_mul (unitCircleRoots_X_pow_sub_one hj1)
            (unitCircleRoots_X_pow_add_one (by omega))
    cases negSign
    · exact hraw
    · exact unitCircleRoots_preSignPair g.rank hraw.1 hraw.2
  | inr sp =>
    have htab := sporadicSeed_orders_table sp negSign
    have h1 : ∀ m ∈ (sp.orders negSign).1, isTableOrder m = true :=
      List.all_eq_true.mp htab.1
    have h2 : ∀ m ∈ (sp.orders negSign).2, isTableOrder m = true :=
      List.all_eq_true.mp htab.2
    refine ⟨?_, ?_⟩
    · dsimp only [seedPolyPair]
      rw [← cycProdZ_eq_polyOfList _ h1]
      exact unitCircleRoots_cycProdZ _ h1
    · dsimp only [seedPolyPair]
      rw [← cycProdZ_eq_polyOfList _ h2]
      exact unitCircleRoots_cycProdZ _ h2

private theorem unitCircleRoots_dilatedPair (o : FiniteCoreOrigin) (ho : o.Admissible) :
    HGM.UnitCircle.UnitCircleRoots ((o.dilatedPair.1).map (Int.castRingHom ℝ)) ∧
    HGM.UnitCircle.UnitCircleRoots ((o.dilatedPair.2).map (Int.castRingHom ℝ)) := by
  have hs : match o.seed with | .inl g => g.Admissible | .inr _ => True := ho.1
  have hℓ : 1 ≤ o.dilation := ho.2.1
  have hraw := unitCircleRoots_seedPolyPair o.seed o.negSign hs
  exact ⟨unitCircleRoots_comp_X_pow hℓ hraw.1, unitCircleRoots_comp_X_pow hℓ hraw.2⟩

/-! ### 2. Structural consequences of `RealizesOrigin o T` -/

/-- Every admissible finite-core origin has odd realized degree `≥ 5`. -/
theorem degree_odd_and_ge_five_of_admissible (o : FiniteCoreOrigin) (ho : o.Admissible) :
    Odd o.degree ∧ 5 ≤ o.degree := by
  rcases o with ⟨seed, negSign, dilation, surg⟩
  rcases ho with ⟨_, _, hpar, hd5⟩
  refine ⟨?_, hd5⟩
  cases surg <;> dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank] at hpar hd5 ⊢
  · exact hpar
  · obtain ⟨k, hk⟩ := hpar
    exact ⟨k + 1, by omega⟩
  · obtain ⟨k, hk⟩ := hpar
    exact ⟨k, by omega⟩
  · obtain ⟨k, hk⟩ := hpar
    exact ⟨k, by omega⟩

/-- Every triple `T` realizing an admissible `FiniteCoreOrigin` has `Odd T.d`, `5 ≤ T.d`,
`T.Admissible`, `T.UnitCircle`, and integral core polynomials `P, Q : ℤ[X]`. -/
theorem realizesOrigin_triple_props (o : FiniteCoreOrigin) (ho : o.Admissible)
    (T : HGM.Triple) (hreal : RealizesOrigin o T) :
    Odd T.d ∧ 5 ≤ T.d ∧ T.Admissible ∧ T.UnitCircle ∧
    ∃ P Q : ℤ[X], P.map (Int.castRingHom ℝ) = T.p.poly ∧
      Q.map (Int.castRingHom ℝ) = T.q.poly := by
  have hdeg : o.degree = T.d := realizesOrigin_degree o ho T hreal
  have ⟨hodd_deg, hd5_deg⟩ := degree_odd_and_ge_five_of_admissible o ho
  have hodd : Odd T.d := hdeg ▸ hodd_deg
  have hd5 : 5 ≤ T.d := hdeg ▸ hd5_deg
  have hadm : T.Admissible := T.admissible_of_odd_dimension hodd
  have ⟨hP0_uc, hQ0_uc⟩ := unitCircleRoots_dilatedPair o ho
  have hx1_uc : HGM.UnitCircle.UnitCircleRoots (X - 1 : ℝ[X]) := by
    simpa using unitCircleRoots_X_pow_sub_one (by omega : 1 ≤ 1)
  have hxp1_uc : HGM.UnitCircle.UnitCircleRoots (X + 1 : ℝ[X]) := by
    simpa using unitCircleRoots_X_pow_add_one (by omega : 1 ≤ 1)
  let P0 := o.dilatedPair.1
  let Q0 := o.dilatedPair.2
  have hfg_uc : HGM.UnitCircle.UnitCircleRoots T.f ∧ HGM.UnitCircle.UnitCircleRoots T.g := by
    cases hs : o.surgery <;> simp only [RealizesOrigin, hs] at hreal
    · refine ⟨unitCircleRoots_dvd ⟨X + 1, by rw [mul_comm T.f, hreal.1]⟩
          (unitCircleRoots_mul hx1_uc hP0_uc),
        unitCircleRoots_dvd ⟨X - 1, by rw [mul_comm T.g, hreal.2]⟩
          (unitCircleRoots_mul hxp1_uc hQ0_uc)⟩
    · refine ⟨by rw [hreal.1, sq]; exact unitCircleRoots_mul (unitCircleRoots_mul hx1_uc hx1_uc) hQ0_uc,
        by rw [hreal.2, sq]; exact unitCircleRoots_mul (unitCircleRoots_mul hxp1_uc hxp1_uc) hP0_uc⟩
    · refine ⟨by rw [hreal.1]; exact unitCircleRoots_mul hx1_uc hP0_uc,
        unitCircleRoots_dvd ⟨X - 1, by rw [mul_comm T.g, hreal.2]⟩
          (by rw [sq]; exact unitCircleRoots_mul (unitCircleRoots_mul hxp1_uc hxp1_uc) hQ0_uc)⟩
    · refine ⟨unitCircleRoots_dvd ⟨X + 1, by rw [mul_comm T.f, hreal.1]⟩
          (by rw [sq]; exact unitCircleRoots_mul (unitCircleRoots_mul hx1_uc hx1_uc) hQ0_uc),
        by rw [hreal.2]; exact unitCircleRoots_mul hxp1_uc hP0_uc⟩
  have huc : T.UnitCircle := by
    refine ⟨unitCircleRoots_dvd ⟨(X - 1) ^ T.kappa1, by rw [mul_comm]; exact (rfl : T.f = (X - 1) ^ T.kappa1 * T.p.poly)⟩ hfg_uc.1,
      unitCircleRoots_dvd ⟨(X + 1) ^ T.kappa2, by rw [mul_comm]; exact (rfl : T.g = (X + 1) ^ T.kappa2 * T.q.poly)⟩ hfg_uc.2⟩
  have hmx1 : (X - 1 : ℤ[X]).Monic := by simpa using Polynomial.monic_X_sub_C (1 : ℤ)
  have hmxp1 : (X + 1 : ℤ[X]).Monic := by simpa using Polynomial.monic_X_add_C (1 : ℤ)
  have hFG : ∃ F G : ℤ[X], F.map (Int.castRingHom ℝ) = T.f ∧ G.map (Int.castRingHom ℝ) = T.g := by
    cases hs : o.surgery <;> simp only [RealizesOrigin, hs] at hreal
    · obtain ⟨F, hF⟩ := int_poly_of_monic_dvd_real hmxp1 (R := T.f) (A := (X - 1) * P0) (by
        rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
          Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
        exact hreal.1)
      obtain ⟨G, hG⟩ := int_poly_of_monic_dvd_real hmx1 (R := T.g) (A := (X + 1) * Q0) (by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
          Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
        exact hreal.2)
      exact ⟨F, G, hF, hG⟩
    · refine ⟨(X - 1) ^ 2 * Q0, (X + 1) ^ 2 * P0, ?_, ?_⟩
      · rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
        exact hreal.1.symm
      · rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
        exact hreal.2.symm
    · obtain ⟨G, hG⟩ := int_poly_of_monic_dvd_real hmx1 (R := T.g) (A := (X + 1) ^ 2 * Q0) (by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
          Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
        exact hreal.2)
      refine ⟨(X - 1) * P0, G, ?_, hG⟩
      rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
      exact hreal.1.symm
    · obtain ⟨F, hF⟩ := int_poly_of_monic_dvd_real hmxp1 (R := T.f) (A := (X - 1) ^ 2 * Q0) (by
        rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
          Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
        exact hreal.1)
      refine ⟨F, (X + 1) * P0, hF, ?_⟩
      rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
      exact hreal.2.symm
  obtain ⟨F, G, hF, hG⟩ := hFG
  obtain ⟨P, hP⟩ := int_poly_of_monic_dvd_real (hmx1.pow T.kappa1) (R := T.p.poly) (A := F) (by
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, hF]
    rfl)
  obtain ⟨Q, hQ⟩ := int_poly_of_monic_dvd_real (hmxp1.pow T.kappa2) (R := T.q.poly) (A := G) (by
    rw [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, hG]
    rfl)
  exact ⟨hodd, hd5, hadm, huc, P, Q, hP, hQ⟩

/-! ### 3. Unconditional Converse and Biconditional of Theorem 7.5(a) -/

/-- **Unconditional Converse of Theorem 7.5(a)**:
Every admissible `o : FiniteCoreOrigin` realizing a spectral triple `T` makes `T` Lorentzian,
Zariski dense in `O(Q)`, and thin (with integral core polynomials `P, Q : ℤ[X]`). -/
theorem classify_lorentzian_converse (o : FiniteCoreOrigin) (ho : o.Admissible)
    (T : HGM.Triple) (hreal : RealizesOrigin o T) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    ∃ (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
      (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly),
      HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  obtain ⟨hodd, hd5, hadm, huc, P, Q, hP, hQ⟩ := realizesOrigin_triple_props o ho T hreal
  by_cases hthr : 19 ≤ o.degree ∨ (o.isPureAD = true ∧ 11 ≤ o.degree)
  · obtain ⟨hL, hZ, hTh⟩ := UniformADEEngine.uniform_ade_universal o ho hthr T hadm hodd hd5 huc P Q hreal hP hQ
    exact ⟨hL, hZ, P, Q, hP, hQ, hTh⟩
  · obtain ⟨hL, hZ, hTh⟩ := InventoryDispatch.residual_origin_thin
      (fun h => HGM.Lorentzian.theorem_D_seven_families h) o ho hthr T hadm hodd P Q hreal hP hQ
    exact ⟨hL, hZ, P, Q, hP, hQ, hTh⟩

/-- **Exact Biconditional Characterization (`thm:classification`)**:
An integral spectral triple `T` of odd degree `d ≥ 5` with unit-circle roots is Lorentzian
if and only if `T` arises by endpoint surgery and cyclotomic dilation from an admissible
finite-core McKee–Smyth origin `o : FiniteCoreOrigin`. -/
theorem classify_lorentzian_iff (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (huc : T.UnitCircle) (hd5 : 5 ≤ T.d) :
    T.Lorentzian ↔ ∃ o : FiniteCoreOrigin, o.Admissible ∧ RealizesOrigin o T := by
  constructor
  · intro hLor
    exact classify_lorentzian T P Q hLor huc hd5 hP hQ
  · rintro ⟨o, ho, hreal⟩
    exact (classify_lorentzian_converse o ho T hreal).1

/-- **Raw Companion / Oriented Endpoint Converse**:
For any oriented monic integer polynomial pair `(F, G)` realizing an admissible `o : FiniteCoreOrigin`
whose roots on the unit circle give a normalized triple `T`, `T` is Lorentzian, Zariski dense, and
the integer companion group `Γ_d(P, Q)` is thin. -/
theorem raw_companion_realizesOrigin_thin (o : FiniteCoreOrigin) (ho : o.Admissible)
    (F G : ℤ[X]) (T : HGM.Triple)
    (hTf : T.f = F.map (Int.castRingHom ℝ)) (hTg : T.g = G.map (Int.castRingHom ℝ))
    (hsurj : RealizesOrigin o T) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    ∃ (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
      (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly),
      HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  have _ := hTf
  have _ := hTg
  exact classify_lorentzian_converse o ho T hsurj

end HGM.Lorentzian.ClassificationConverse
