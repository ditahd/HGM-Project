import HGM.Core.Model.Lorentz

/-!
# Odd degree from an actual symmetric invariant form

A nonidentity rank-one isometry of a nondegenerate symmetric real form is
a reflection.  This elementary statement is proved directly from the
bilinear isometry equation.  Applied to the actual canonical operators of
a spectral triple, it proves odd degree from symmetric-form invariance,
without an odd-degree or normalized-Lorentzian premise.
-/

noncomputable section

namespace HGM.Lorentzian

/-- The seed of a nontrivial rank-one orthogonal isometry is nonisotropic,
the correction coefficient is `-2`, and the correction functional is the
expected reflection covector. -/
theorem rankOne_isometry_seed_data
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : LinearMap.BilinForm ℝ V) (hQs : Q.IsSymm) (hQn : Q.Nondegenerate)
    (e : V) (phi : Module.Dual ℝ V) (he : e ≠ 0) (hphi : phi ≠ 0)
    (U : V → V) (hU : ∀ v, U v = v + phi v • e)
    (hIso : ∀ v w, Q (U v) (U w) = Q v w) :
    Q e e ≠ 0 ∧ phi e = -2 ∧ ∀ v, 2 * Q e v = -(phi v * Q e e) := by
  have hex : ∃ v : V, phi v ≠ 0 := by
    by_contra h
    push_neg at h
    apply hphi
    ext v
    exact h v
  obtain ⟨v, hv⟩ := hex
  let w : V := (phi v)⁻¹ • v
  have hw : phi w = 1 := by
    change phi ((phi v)⁻¹ • v) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  have hcross (z : V) : Q e z + phi z * (Q w e + Q e e) = 0 := by
    have h := hIso w z
    rw [hU w, hU z, hw, one_smul] at h
    simp only [map_add, map_smul, LinearMap.add_apply, smul_eq_mul] at h
    linarith
  have hnorm : 2 * Q w e + Q e e = 0 := by
    have h := hcross w
    rw [hw, one_mul, hQs.eq e w] at h
    linarith
  have hfun (z : V) : 2 * Q e z + phi z * Q e e = 0 := by
    have hmul := congrArg (fun r : ℝ => phi z * r) hnorm
    nlinarith [hcross z]
  have hee : Q e e ≠ 0 := by
    intro hzero
    apply he
    apply hQn.1 e
    intro z
    have h := hfun z
    rw [hzero, mul_zero, add_zero] at h
    linarith
  have hphie : phi e = -2 := by
    have hprod : (phi e + 2) * Q e e = 0 := by nlinarith [hfun e]
    have hsum := (mul_eq_zero.mp hprod).resolve_right hee
    linarith
  exact ⟨hee, hphie, fun z => by linarith [hfun z]⟩

/-- Invariance under the actual generators `A,B` entails invariance under
the actual rank-one correction `U`. -/
theorem model_U_preserves_of_A_B (T : HGM.Triple)
    (Q : LinearMap.BilinForm ℝ T.ModelSpace)
    (hA : ∀ v w, Q (T.system.A v) (T.system.A w) = Q v w)
    (hB : ∀ v w, Q (T.system.B v) (T.system.B w) = Q v w) :
    ∀ v w, Q (T.system.U v) (T.system.U w) = Q v w := by
  have hX (v w : T.ModelSpace) : Q (T.system.X v) (T.system.X w) = Q v w := by
    simpa only [HGM.RankOneSystem.B_apply, map_neg, LinearMap.neg_apply, neg_neg] using hB v w
  have hXinv (v w : T.ModelSpace) :
      Q (T.system.X.symm v) (T.system.X.symm w) = Q v w := by
    have h := hX (T.system.X.symm v) (T.system.X.symm w)
    simpa only [LinearEquiv.apply_symm_apply] using h.symm
  intro v w
  have h := hA (T.system.X.symm v) (T.system.X.symm w)
  simpa only [HGM.RankOneSystem.A_apply, LinearEquiv.apply_symm_apply,
    map_neg, LinearMap.neg_apply, neg_neg] using h.trans (hXinv v w)

/-- A spectral triple whose actual generators preserve any nondegenerate
symmetric real form has odd degree.  This does not assume Lorentzian
signature, unit-circle roots, or integrality. -/
theorem odd_of_symmetric_invariant_form (T : HGM.Triple)
    (Q : LinearMap.BilinForm ℝ T.ModelSpace) (hQs : Q.IsSymm) (hQn : Q.Nondegenerate)
    (hA : ∀ v w, Q (T.system.A v) (T.system.A w) = Q v w)
    (hB : ∀ v w, Q (T.system.B v) (T.system.B w) = Q v w) : Odd T.d := by
  have hphi : T.system.φ ≠ 0 := T.system.φ_ne_zero_of_A_ne_B
    (T.system.A_ne_B_of_coprime_charpoly T.model_charpoly_coprime)
  have hdata := rankOne_isometry_seed_data Q hQs hQn T.system.e T.system.φ
    T.system.e_ne_zero hphi T.system.U T.system.U_apply (model_U_preserves_of_A_B T Q hA hB)
  have hsign : T.system.ν = -1 := by
    have h := T.system.φ_e
    linarith [hdata.2.1]
  rcases Nat.even_or_odd T.d with heven | hodd
  · have h := T.system_sign_even heven
    linarith
  · exact hodd

end HGM.Lorentzian
