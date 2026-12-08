import HGM.Lorentzian.Vertical.Quotient
import HGM.Lorentzian.Vertical.Pullback

/-!
# Companion thinness from the vertical reflection quotient

The vertical isometries preserve the rational structure determined by the
orbit. After transport, the companion generators belong to the central sign
extension of the vertical group. Commensurability of lattice stabilizers
transfers the resulting infinite index to the standard companion lattice.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.VerticalRealization.Data

variable {N : ℕ} (D : Data N) (T : HGM.Triple)

/-- A full vertical realization has nonzero displacement at the basepoint. -/
theorem abs_delta_gt_two (hodd : Odd T.d) (hmom : D.Moments T)
    (hdim : Module.finrank ℝ D.S + 2 ≤ T.d) : 2 < |T.traceDifference| := by
  have hβ : D.β ≠ 0 := by
    intro h
    have hx : D.X D.e = D.e := by
      apply Subtype.ext
      change XHatR D.R D.hR D.β (eHatR N) = eHatR N
      simp [XHatR, eHatR, h]
    have hr : D.r = 0 := by
      apply D.orbit_separates T hodd hmom hdim
      intro i
      rw [← zpow_natCast, VerticalOrbitLattice.fixed_zpow _ _ hx, r_eq, map_sub,
        LinearMap.sub_apply, LinearMap.BilinForm.smul_left, B_ee, B_ce]
      norm_num
    have hn := D.B_rr
    rw [hr, map_zero] at hn
    norm_num at hn
  obtain ⟨F, hB, he, hX, _⟩ := D.realization T hodd hmom hdim
  have h1 : T.traceDifference = 2 + inner ℝ D.β D.β / 2 := by
    rw [← orthogonalForm_e_X_e T hodd, ← hB, hX, he]
    change Q2R N (eHatR N) (XHatR D.R D.hR D.β (eHatR N)) = _
    simpa [betaPowR] using Q2R_eHatR_XHatR_pow D.R D.hR D.β 1
  have hpos := real_inner_self_pos.mpr hβ
  rw [h1, abs_of_pos (by linarith)]
  linarith

/-- Conjugation sends U and B to −J and −X, respectively. -/
private theorem map_model_le (F : T.ModelSpace ≃ₗ[ℝ] D.V)
    (hX : ∀ u, F (T.system.X u) = D.X (F u))
    (hU : ∀ u, F (T.system.U u) = -D.J (F u)) :
    T.modelGeneratedGroup.map (HGM.linearAutConj F).toMonoidHom ≤
      Subgroup.closure {D.X, D.J} ⊔ Subgroup.zpowers (LinearEquiv.neg ℝ) := by
  let z : D.V ≃ₗ[ℝ] D.V := LinearEquiv.neg ℝ
  let G := Subgroup.closure {D.X, D.J} ⊔ Subgroup.zpowers z
  have hz : z ∈ G := Subgroup.mem_sup_right (Subgroup.mem_zpowers z)
  have hu : HGM.linearAutConj F T.system.U = z * D.J := by
    apply LinearEquiv.ext
    intro x
    change F (T.system.U (F.symm x)) = -D.J x
    rw [hU, F.apply_symm_apply]
  have hb : HGM.linearAutConj F T.system.B = z * D.X := by
    apply LinearEquiv.ext
    intro x
    change F (-(T.system.X (F.symm x))) = -D.X x
    rw [map_neg, hX, F.apply_symm_apply]
  rw [Subgroup.map_le_iff_le_comap, T.modelGeneratedGroup_eq_sup_U_B, sup_le_iff,
    Subgroup.zpowers_le, Subgroup.zpowers_le]
  change HGM.linearAutConj F T.system.U ∈ G ∧ HGM.linearAutConj F T.system.B ∈ G
  rw [hu, hb]
  exact ⟨G.mul_mem hz (Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))),
    G.mul_mem hz (Subgroup.mem_sup_left (Subgroup.subset_closure (by simp)))⟩

/-- Every sheet-preserving lattice isometry acts rationally on the model. -/
private theorem rational_action (F : T.ModelSpace ≃ₗ[ℝ] D.V) (L : Submodule ℤ D.V)
    (hfull : Submodule.span ℚ (D.pullback T F L : Set T.rationalStates) = ⊤)
    (hrat : ∀ u, F u ∈ L → u ∈ T.rationalStates) :
    ∃ ρ : D.orthPlus L →* (T.rationalStates ≃ₗ[ℚ] T.rationalStates),
      ∀ g a, F ((ρ g a).val) = g.val (F a.val) := by
  let A (g : D.orthPlus L) := ((HGM.linearAutConj F).symm g.val).restrictScalars ℚ
  have hm (g : D.orthPlus L) (a : T.rationalStates) : A g a.val ∈ T.rationalStates := by
    have hh : Submodule.span ℚ (D.pullback T F L : Set T.rationalStates) ≤
        T.rationalStates.comap ((A g).toLinearMap.comp T.rationalStates.subtype) := by
      apply Submodule.span_le.mpr
      intro x hx
      apply hrat
      change F (F.symm (g.val (F x.val))) ∈ L
      rw [F.apply_symm_apply]
      exact (g.property.2.1 _).mpr hx
    rw [hfull] at hh
    exact hh (Submodule.mem_top : a ∈ ⊤)
  let R (g : D.orthPlus L) : T.rationalStates ≃ₗ[ℚ] T.rationalStates :=
    { toFun a := ⟨A g a.val, hm g a⟩
      invFun a := ⟨A g⁻¹ a.val, hm g⁻¹ a⟩
      left_inv a := Subtype.ext ((A g).symm_apply_apply a.val)
      right_inv a := Subtype.ext ((A g).apply_symm_apply a.val)
      map_add' a b := Subtype.ext (map_add (A g) _ _)
      map_smul' r a := Subtype.ext (map_smul (A g) r _) }
  have hR (g : D.orthPlus L) (a : T.rationalStates) : F (R g a).val = g.val (F a.val) :=
    F.apply_symm_apply _
  let ρ : D.orthPlus L →* (T.rationalStates ≃ₗ[ℚ] T.rationalStates) :=
    { toFun := R
      map_one' := by
        apply LinearEquiv.ext
        intro a
        exact Subtype.ext (F.injective (hR 1 a))
      map_mul' g h := by
        apply LinearEquiv.ext
        intro a
        apply Subtype.ext
        apply F.injective
        rw [LinearEquiv.mul_apply, hR, hR, hR]
        rfl }
  exact ⟨ρ, hR⟩

variable (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)

private theorem transfer_index (F : T.ModelSpace ≃ₗ[ℝ] D.V)
    (hB : ∀ u v, D.B (F u) (F v) = T.orthogonalForm u v)
    (hX : ∀ u, F (T.system.X u) = D.X (F u))
    (hU : ∀ u, F (T.system.U u) = -D.J (F u))
    (L : Submodule ℤ D.V) (hfg : (D.pullback T F L).FG)
    (hfull : Submodule.span ℚ (D.pullback T F L : Set T.rationalStates) = ⊤)
    (hrat : ∀ u, F u ∈ L → u ∈ T.rationalStates)
    (hi : (Subgroup.closure {D.X, D.J}).relIndex (D.orthPlus L) = 0) :
    (T.rationalModelHom _ _ ((HGM.Triple.intPolynomial_map_rat_real P).trans hP)
      ((HGM.Triple.intPolynomial_map_rat_real Q).trans hQ)).range.relIndex
      (HGM.integralFormGroup (T.integralOrthogonalForm P Q hP hQ) T.integralStates) = 0 := by
  let Λ := D.pullback T F L
  let B₀ := T.integralOrthogonalForm P Q hP hQ
  let hP' := (HGM.Triple.intPolynomial_map_rat_real P).trans hP
  let hQ' := (HGM.Triple.intPolynomial_map_rat_real Q).trans hQ
  let R := (T.rationalModelHom _ _ hP' hQ').range
  let G := D.orthPlus L
  let H := Subgroup.closure {D.X, D.J}
  let E := H ⊔ Subgroup.zpowers (LinearEquiv.neg ℝ)
  -- The group including both signs still has infinite relative index.
  have hE : E.relIndex G = 0 := by
    by_contra hn
    have hf : H.relIndex E ≠ 0 :=
      HGM.SignedExtension.relIndex_adjoin_central_involution_ne_zero _ _
        HGM.RankOneSystem.neg_scalar_square HGM.RankOneSystem.neg_scalar_commutes
    exact (Subgroup.relIndex_ne_zero_trans hf hn) hi
  obtain ⟨ρ, hρ⟩ := D.rational_action T F L hfull hrat
  -- Two actions agreeing on rational states agree on all real states.
  have hpre : R.comap ρ ≤ E.subgroupOf G := by
    rintro g ⟨a, ha⟩
    have heq : F.toLinearMap.comp a.val.toLinearMap = g.val.toLinearMap.comp F.toLinearMap := by
      apply LinearMap.ext_on (T.rationalStates_span_real _ _ hP' hQ')
      rintro _ ⟨x, rfl⟩
      change F ((T.rationalModelHom _ _ hP' hQ' a x).val) = g.val (F x.val)
      rw [ha, hρ]
    have heq' : HGM.linearAutConj F a.val = g.val := by
      apply LinearEquiv.ext
      intro x
      have h := LinearMap.congr_fun heq (F.symm x)
      change F (a.val (F.symm x)) = g.val (F (F.symm x)) at h
      rwa [F.apply_symm_apply] at h
    exact D.map_model_le T F hX hU ⟨a.val, a.property, heq'⟩
  have hzero : R.relIndex ρ.range = 0 := by
    rw [MonoidHom.range_eq_map, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
    change (E.subgroupOf G).index = 0 at hE
    rw [← Subgroup.relIndex_mul_index hpre, hE, mul_zero]
  have hrange : ρ.range ≤ HGM.integralFormGroup B₀ Λ := by
    rintro _ ⟨g, rfl⟩
    refine ⟨fun u v => ?_, fun x => ?_⟩
    · apply Rat.cast_injective (α := ℝ)
      simp only [B₀, T.integralOrthogonalForm_cast, ← hB, hρ, g.property.1]
    · change F (ρ g x).val ∈ L ↔ F x.val ∈ L
      rw [hρ, g.property.2.1]
  have hidx := Subgroup.relIndex_eq_zero_of_le_right hrange hzero
  -- Intersect the commensurable lattice stabilizers with the same rational form group.
  let O := HGM.integralFormGroup B₀ ⊤
  have hO (M : Submodule ℤ T.rationalStates) :
      HGM.integralFormGroup B₀ M = HGM.Core.Lattice.latticeStabilizer M ⊓ O := by
    ext g
    rw [Subgroup.mem_inf, HGM.Core.Lattice.mem_latticeStabilizer]
    exact ⟨fun h => ⟨h.2, h.1, fun _ => Iff.rfl⟩, fun h => ⟨h.2.1, h.1⟩⟩
  have hcomm := HGM.Core.Lattice.latticeStabilizer_commensurable Λ T.integralStates
    hfg hfull (T.integralStates_fg Q hQ) (T.integralStates_span Q hQ)
  rw [hO Λ] at hidx
  change R.relIndex (HGM.integralFormGroup B₀ T.integralStates) = 0
  rw [hO]
  exact (HGM.Core.LatticeIndex.relIndex_inf_eq_zero_iff_of_commensurable hcomm O).mp hidx

/-- Lemma 10.1(b). A non-virtually-abelian reflection quotient of the
vertical lattice implies thinness on the standard companion lattice. -/
theorem thin_of_reflectionQuotient (hodd : Odd T.d) (hmom : D.Moments T)
    (hdim : Module.finrank ℝ D.S + 2 ≤ T.d)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (L : Submodule ℤ D.V) (hL : VerticalOrbitLattice.CuspLattice D.B D.X D.J D.σ D.Z L)
    (he : D.e ∈ L) (hr : D.r ∈ L)
    (hn : ¬ CuspReflection.IsVirtuallyAbelian (⊤ : Subgroup (D.orthPlus L ⧸ D.reflections L))) :
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  obtain ⟨F, hB, he', hX, hU⟩ := D.realization T hodd hmom hdim
  have hfg := D.pullback_fg T P Q hP hQ F hB he' hX L hL he
  have hfull := D.pullback_full T P Q hP hQ F he' hX L hL he
  have hrat (u : T.ModelSpace) (hu : F u ∈ L) : u ∈ T.rationalStates :=
    D.pullback_rational T P Q hP hQ F hB he' hX L hL he hu
  have hi := D.reflectionQuotient_relIndex_eq_zero L hL he hr hn
  have hdense := zariski_dense_of_abs_delta_gt_two T hodd (D.abs_delta_gt_two T hodd hmom hdim)
  rw [HGM.CompanionCoordinates.thin_iff_modelThin, T.modelThin_iff_relativeIndex,
    T.modelClosureIntegralGroup_eq_integralFormGroup P Q hP hQ
      (hdense.trans (orthogonalGroup_neg_complexOmega_eq T)),
    ← T.integralOrthogonalFormGroup_eq]
  exact D.transfer_index T P Q hP hQ F hB hX hU L hfg hfull hrat hi

end HGM.Lorentzian.VerticalRealization.Data
