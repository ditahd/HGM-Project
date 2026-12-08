import HGM.Lorentzian.Classification.RankOneParity

/-!
# Normalizing an independently given invariant Lorentz form

The input form in this file is not the canonical form.  Its invariance,
nondegeneracy, symmetry, and Lorentz coordinates are genuine ordinary
linear-algebra hypotheses.  The conclusions prove the canonical form's
scalar normalization, odd degree, and the exact `T.Lorentzian` proposition
used by the existing universal theorem.
-/

noncomputable section

namespace HGM.Lorentzian

private theorem bilinear_eq_of_cyclic_seed
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X : V ≃ₗ[ℝ] V) (e : V) (hcyc : HGM.Companion.Cyclic X.toLinearMap e)
    (B C : LinearMap.BilinForm ℝ V)
    (hB : ∀ u v, B (X u) (X v) = B u v)
    (hC : ∀ u v, C (X u) (X v) = C u v)
    (he : ∀ v, B e v = C e v) : B = C := by
  have hpow : ∀ n : ℕ, ∀ v, B ((X.toLinearMap ^ n) e) v = C ((X.toLinearMap ^ n) e) v := by
    intro n
    induction n with
    | zero => intro v; simpa using he v
    | succ n ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply]
      calc
        B (X ((X.toLinearMap ^ n) e)) v = B ((X.toLinearMap ^ n) e) (X.symm v) := by
          simpa only [LinearEquiv.apply_symm_apply] using hB ((X.toLinearMap ^ n) e) (X.symm v)
        _ = C ((X.toLinearMap ^ n) e) (X.symm v) := ih _
        _ = C (X ((X.toLinearMap ^ n) e)) v := by
          simpa only [LinearEquiv.apply_symm_apply] using (hC ((X.toLinearMap ^ n) e) (X.symm v)).symm
  ext u v
  have hu : u ∈ HGM.Companion.cyclicSpan X.toLinearMap e := by rw [hcyc]; trivial
  change u ∈ Submodule.span ℝ (Set.range fun n : ℕ => (X.toLinearMap ^ n) e) at hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨n, rfl⟩
    exact hpow n v
  · simp
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro a x _ hx
    simp [hx]

/-- Every symmetric nondegenerate form invariant under the actual two
generators is a nonzero scalar multiple of the canonical form.  Its
scalar is exactly half the square of the fixed canonical seed. -/
theorem invariant_form_eq_seed_scalar (T : HGM.Triple)
    (Q : LinearMap.BilinForm ℝ T.ModelSpace) (hQs : Q.IsSymm) (hQn : Q.Nondegenerate)
    (hA : ∀ v w, Q (T.system.A v) (T.system.A w) = Q v w)
    (hB : ∀ v w, Q (T.system.B v) (T.system.B w) = Q v w) :
    Q T.e T.e ≠ 0 ∧ Q = (Q T.e T.e / 2) • T.orthogonalForm := by
  have hphi : T.system.φ ≠ 0 := T.system.φ_ne_zero_of_A_ne_B
    (T.system.A_ne_B_of_coprime_charpoly T.model_charpoly_coprime)
  have hdata := rankOne_isometry_seed_data Q hQs hQn T.system.e T.system.φ
    T.system.e_ne_zero hphi T.system.U T.system.U_apply (model_U_preserves_of_A_B T Q hA hB)
  refine ⟨hdata.1, ?_⟩
  apply bilinear_eq_of_cyclic_seed T.system.X T.e T.model_cyclic_X
  · intro v w
    simpa only [HGM.RankOneSystem.B_apply, map_neg, LinearMap.neg_apply, neg_neg] using hB v w
  · intro v w
    change Q T.e T.e / 2 * T.orthogonalForm (T.system.X v) (T.system.X w) =
      Q T.e T.e / 2 * T.orthogonalForm v w
    rw [T.orthogonalForm_X]
  · intro v
    change Q T.e v = Q T.e T.e / 2 * T.orthogonalForm T.e v
    rw [T.orthogonalForm_e_left]
    have h := hdata.2.2 v
    change 2 * Q T.e v = -(-T.system.μ v * Q T.e T.e) at h
    nlinarith

/-- Scaling an independently given Lorentz form by a nonzero real number
gives one of the two Lorentz signature orientations of the canonical form.
The coordinate equivalences are constructed using an actual square root. -/
theorem has_lorentz_signature_of_scalar_form (T : HGM.Triple)
    (Q : LinearMap.BilinForm ℝ T.ModelSpace) (a : ℝ) (ha : a ≠ 0)
    (hQ : Q = a • T.orthogonalForm)
    (F : T.ModelSpace ≃ₗ[ℝ] (ℝ × T.LorentzSpatial))
    (hF : ∀ v w, Q v w = HGM.Lorentz.pairing (F v) (F w)) :
    T.HasLorentzSignature 1 ∨ T.HasLorentzSignature (-1) := by
  have make (s : ℝ) (hs : s = 1 ∨ s = -1) (hsa : 0 < s / a) : T.HasLorentzSignature s := by
    let r : ℝ := Real.sqrt (s / a)
    have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsa)
    have hrs : r ^ 2 = s / a := Real.sq_sqrt hsa.le
    let G := F.trans (LinearEquiv.smulOfNeZero ℝ (ℝ × T.LorentzSpatial) r hr)
    have hpair (v w : T.ModelSpace) :
        HGM.Lorentz.pairing (G v) (G w) = r ^ 2 * HGM.Lorentz.pairing (F v) (F w) := by
      change HGM.Lorentz.pairing (r • F v) (r • F w) = _
      simp only [HGM.Lorentz.pairing, Prod.smul_fst, Prod.smul_snd,
        real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
      ring
    have hcoef : s * r ^ 2 * a = 1 := by
      rw [hrs]
      calc
        s * (s / a) * a = s * s := by field_simp [ha]
        _ = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine ⟨G, ?_⟩
    intro v w
    rw [hpair, ← hF, hQ]
    change T.orthogonalForm v w = s * (r ^ 2 * (a * T.orthogonalForm v w))
    calc
      _ = (s * r ^ 2 * a) * T.orthogonalForm v w := by rw [hcoef, one_mul]
      _ = _ := by ring
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · exact Or.inr (make (-1) (Or.inr rfl) (div_pos_of_neg_of_neg (by norm_num) hneg))
  · exact Or.inl (make 1 (Or.inl rfl) (div_pos (by norm_num) hpos))

/-- The exact Lorentzian hypothesis used by the universal theorem follows
from an independently supplied invariant Lorentz form on the actual model.
Neither odd degree nor the canonical form's signature is assumed. -/
theorem lorentzian_of_invariant_lorentz_form (T : HGM.Triple)
    (ha : T.Admissible) (huc : T.UnitCircle) (hd3 : 3 ≤ T.d)
    (Q : LinearMap.BilinForm ℝ T.ModelSpace) (hQs : Q.IsSymm) (hQn : Q.Nondegenerate)
    (hA : ∀ v w, Q (T.system.A v) (T.system.A w) = Q v w)
    (hB : ∀ v w, Q (T.system.B v) (T.system.B w) = Q v w)
    (F : T.ModelSpace ≃ₗ[ℝ] (ℝ × T.LorentzSpatial))
    (hF : ∀ v w, Q v w = HGM.Lorentz.pairing (F v) (F w)) : T.Lorentzian := by
  have ho := odd_of_symmetric_invariant_form T Q hQs hQn hA hB
  obtain ⟨hee, heq⟩ := invariant_form_eq_seed_scalar T Q hQs hQn hA hB
  have hcoeff : Q T.e T.e / 2 ≠ 0 := div_ne_zero hee (by norm_num)
  have hsig := has_lorentz_signature_of_scalar_form T Q (Q T.e T.e / 2) hcoeff heq F hF
  obtain ⟨C, _⟩ := T.lorentz_normalized_data ho huc hsig
  exact ⟨ha, ho, ⟨C.coords, by simpa using C.form⟩, hd3⟩

end HGM.Lorentzian
