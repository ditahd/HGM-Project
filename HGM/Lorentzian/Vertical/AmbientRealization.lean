import HGM.Lorentzian.Vertical.AmbientRealizationDefs
import HGM.Core.Model.FiniteOrder

/-!
# The marked companion realization on the two-sided ambient orbit

The forward moments determine the real Gram matrix. The first n shift
vectors also form a basis over the rationals in the rational state space.
Their images therefore exhaust the rational span of the two-sided orbit.
-/

noncomputable section

open Polynomial HGM.Core.CompanionEichlerRank

namespace HGM.Lorentzian.VerticalRealization.Data

variable {N : ℕ} (D : Data N) (T : HGM.Triple)

private theorem ambient_paper_realization (F : T.ModelSpace ≃ₗ[ℝ] D.orbitSpan)
    (hB : ∀ u v, D.orbitB (F u) (F v) = T.orthogonalForm u v) (he : F T.e = D.orbitE)
    (hX : ∀ v, F (T.system.X v) = D.orbitX (F v))
    (hU : ∀ v, F (T.system.U v) = -D.orbitJ (F v))
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) : D.AmbientPaperRealization T P Q hP hQ := by
  let hP' := (Triple.intPolynomial_map_rat_real P).trans hP
  let hQ' := (Triple.intPolynomial_map_rat_real Q).trans hQ
  let L : T.rationalStates →ₗ[ℚ] HatR N :=
    ((D.orbitSpan.subtype.comp F.toLinearMap).restrictScalars ℚ).comp T.rationalStates.subtype
  have hr (k : ℤ) : (T.system.X ^ k) T.e ∈ T.rationalStates := by
    intro i
    change ∃ r : ℚ, (r : ℝ) = (Sequence.shift T.d T.delta.coeff ^ k) T.e i
    simpa only [Sequence.shift_zpow_apply] using T.e_rational _ _ hP' hQ' (i + k)
  have hc : linearAutConj F T.system.X = D.orbitX := by
    apply LinearEquiv.ext
    intro v
    rw [linearAutConj_apply, hX, F.apply_symm_apply]
  have horb (k : ℤ) : L ⟨(T.system.X ^ k) T.e, hr k⟩ =
      (XHatR D.R D.hR D.β ^ k) (eHatR N) := by
    change (F ((T.system.X ^ k) T.e)).val = _
    rw [show F ((T.system.X ^ k) T.e) = (D.orbitX ^ k) D.orbitE by
      rw [← he, ← hc, ← map_zpow, linearAutConj_apply, F.symm_apply_apply], orbitX_zpow_val]
    rfl
  have hinj : Function.Injective L := fun _ _ h => Subtype.ext (F.injective (Subtype.ext h))
  have him : L.range = D.orbitSpanQ := by
    apply le_antisymm
    · let b (i : Fin T.d) : T.rationalStates :=
        ⟨orbitBasis T i, by simpa only [orbitBasis_apply, zpow_natCast] using hr i.val⟩
      have hli : LinearIndependent ℚ b := by
        apply LinearIndependent.of_comp T.rationalStates.subtype
        exact (orbitBasis T).linearIndependent.restrict_scalars' ℚ
      have hspan : Submodule.span ℚ (Set.range b) = ⊤ :=
        hli.span_eq_top_of_card_eq_finrank' (by rw [T.rationalStates_finrank _ hQ', Fintype.card_fin])
      have hle : ⊤ ≤ D.orbitSpanQ.comap L := by
        rw [← hspan, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hb : b i = ⟨(T.system.X ^ (i.val : ℤ)) T.e, hr i.val⟩ :=
          Subtype.ext (orbitBasis_apply T i)
        change L (b i) ∈ D.orbitSpanQ
        rw [hb, horb]
        exact Submodule.subset_span ⟨i.val, rfl⟩
      rintro _ ⟨u, rfl⟩
      exact hle (Submodule.mem_top : u ∈ ⊤)
    · apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact ⟨_, horb k⟩
  let G := (LinearEquiv.ofInjective L hinj).trans (LinearEquiv.ofEq _ _ him)
  let C := CompanionCoordinates.rationalCoordinates T _ hQ'
  let s := paperG1 T Q
  have hs : s ≠ 0 := paperG1_ne_zero T Q hQ
  let E := (LinearEquiv.smulOfNeZero ℚ (CompanionCoordinates.RationalCoordinates T)
    (-s) (neg_ne_zero.mpr hs)).trans (C.symm.trans G)
  have hE (v) : (E v).val = (F (C.symm (-s • v)).val).val := rfl
  have hseed : (E (C (paperSeed T P Q hP hQ))).val = eHatR N := by
    rw [hE, ← map_smul, paperSeed, smul_smul, neg_mul_neg, mul_inv_cancel₀ hs, one_smul,
      C.symm_apply_apply]
    exact congrArg Subtype.val he
  have hpair (u v) : Q2R N (E u).val (E v).val =
      (paperForm T P Q hP hQ (C.symm u) (C.symm v) : ℝ) := by
    rw [hE, hE]
    change D.orbitB (F _) (F _) = _
    rw [hB, ← Triple.integralOrthogonalForm_cast T P Q hP hQ]
    apply congrArg (fun x : ℚ => (x : ℝ))
    simp only [paperForm, map_smul, LinearMap.smul_apply, smul_eq_mul]
    dsimp only [s]
    ring
  refine ⟨E, hseed, hpair, ?_, ?_, ?_⟩
  · intro v
    rw [hE, hE, ← map_smul, CompanionCoordinates.rationalA, linearAutConj_apply, C.symm_apply_apply]
    change (F (T.system.A _)).val = _
    rw [RankOneSystem.A_apply, map_neg, hU, hX, neg_neg]
    rfl
  · intro v
    rw [hE, hE, ← map_smul, CompanionCoordinates.rationalB, linearAutConj_apply, C.symm_apply_apply]
    change (F (T.system.B _)).val = _
    rw [RankOneSystem.B_apply, map_neg, hX]
    rfl
  · intro v
    rw [← hseed, hpair, C.symm_apply_apply, paperForm_seed, Rat.cast_mul, paperG1_cast T Q hQ]

/-- Realize the normalized companion pair on the actual orbit V. The dimension
bound can be supplied by either the vertical space or the hemisphere graph. -/
theorem ambient_realization (ho : Odd T.d) (hm : D.Moments T)
    (hd : Module.finrank ℝ D.orbitSpan ≤ T.d) : D.AmbientRealization T := by
  have hsymm : D.orbitB.IsSymm := ⟨fun u v => (Q2R_isSymm N).eq u.val v.val⟩
  have hisom (u v : D.orbitSpan) : D.orbitB (D.orbitX u) (D.orbitX v) = D.orbitB u v :=
    XHatR_isom D.R D.hR D.β u.val v.val
  have hJ (v : D.orbitSpan) : D.orbitJ v = D.orbitB v D.orbitE • D.orbitE - v :=
    Subtype.ext (JHatR_eq_refl v.val)
  have hm' (k : ℕ) : D.orbitB D.orbitE ((D.orbitX ^ k) D.orbitE) =
      PowerSeries.coeff k (1 + T.functionSeries) := by
    change Q2R N (eHatR N) ((D.orbitX ^ k) D.orbitE).val = _
    rw [orbitX_pow_val]
    exact hm k
  obtain ⟨F, hB, he, hX, hU⟩ :=
    marked_isometry_of_moments T ho D.orbitB hsymm D.orbitX hisom D.orbitE hm' D.orbitJ hJ hd
  refine ⟨hm, ?_, ?_, ?_, ⟨F, hB, he, hX, hU⟩,
    D.ambient_paper_realization T F hB he hX hU⟩
  · rw [← orthogonalForm_e_X_e T ho, ← hB, hX, he]
    change Q2R N (eHatR N) (XHatR D.R D.hR D.β (eHatR N)) = _
    simpa [betaPowR] using Q2R_eHatR_XHatR_pow D.R D.hR D.β 1
  · rw [← F.finrank_eq, T.model_finrank]
  · have hx' : (F.conjAlgEquiv ℝ) T.system.X.toLinearMap = D.orbitX.toLinearMap := by
      apply LinearMap.ext
      intro v
      change F (T.system.X (F.symm v)) = D.orbitX v
      rw [hX, F.apply_symm_apply]
    have hν : T.nu = -1 := ho.neg_one_pow
    rw [← hx', minpoly.algEquiv_eq, T.model_X_minpoly, HGM.Triple.shiftPolynomial,
      hν, C_neg, C_1, neg_one_mul]
    rfl

/-- On the ambient marked vector the polynomial relations are precisely
the multiples of the shift polynomial. -/
theorem AmbientRealization.basepoint_aeval {D : Data N} {T : HGM.Triple}
    (h : D.AmbientRealization T) (p : ℝ[X]) :
    aeval (XHatR D.R D.hR D.β).toLinearMap p (eHatR N) = 0 ↔ charpolyX T ∣ p := by
  have hr : (aeval D.orbitX.toLinearMap p D.orbitE).val =
      aeval (XHatR D.R D.hR D.β).toLinearMap p (eHatR N) := by
    change D.orbitSpan.subtype (aeval D.orbitX.toLinearMap p D.orbitE) = _
    simp only [aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree), LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      linearEquiv_toLinearMap_pow_apply, Submodule.subtype_apply, orbitX_pow_val]
    rfl
  rw [← hr, ← h.polynomial, minpoly.dvd_iff]
  constructor
  · intro hz
    obtain ⟨F, _, he, hX, _⟩ := h.isometry
    have hf (i : ℕ) : F ((T.system.X ^ i) T.e) = (D.orbitX ^ i) D.orbitE := by
      induction i with
      | zero => exact he
      | succ i ih =>
        rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, hX, ih]
    apply ((orbitBasis T).map F).ext
    intro i
    rw [Module.Basis.map_apply, orbitBasis_apply, hf, LinearMap.zero_apply]
    have hp : aeval D.orbitX.toLinearMap p D.orbitE = 0 := Subtype.ext hz
    let Y := D.orbitX.toLinearMap
    have hc : aeval Y p * Y ^ i.val = Y ^ i.val * aeval Y p := by
      rw [show Y ^ i.val = aeval Y (Polynomial.X ^ i.val : ℝ[X]) by simp,
        ← map_mul, mul_comm, map_mul]
    rw [← linearEquiv_toLinearMap_pow_apply, ← Module.End.mul_apply, hc,
      Module.End.mul_apply, hp, map_zero]
  · intro hz
    rw [hz]
    rfl

end HGM.Lorentzian.VerticalRealization.Data
