import HGM.Lorentzian.RationalCore.Defs
import HGM.Core.Companion.Unipotent

/-! Reflection, rigidity and rescaling for a normalized rational companion pair. -/

noncomputable section

namespace HGM.Lorentzian.RationalCore

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {A B : V ≃ₗ[ℚ] V} {a : V} {G H : LinearMap.BilinForm ℚ V}

/-- The covector of the normalized seed is fixed by the difference of the operators.
Evaluate the isometry equation first on a preimage of the seed, then against an
arbitrary vector. -/
theorem Normalized.seed_covector (hG : Normalized A B a G)
    (he : ∃ x, x - B (A.symm x) = a) {ℓ : Module.Dual ℚ V}
    (hAB : ∀ x, A x - B x = ℓ x • a) (x : V) : G a x = ℓ (A.symm x) := by
  obtain ⟨w, hw⟩ := he
  have hC (v z : V) : G (B (A.symm v)) (B (A.symm z)) = G v z := by
    rw [hG.inv₁, ← hG.inv₀ (A.symm v) (A.symm z), A.apply_symm_apply, A.apply_symm_apply]
  have hw' : B (A.symm w) = w - a := by rw [← hw, sub_sub_cancel]
  have hw1 : G w a = 1 := by
    have h := hC w w
    rw [hw'] at h
    simp only [map_sub, LinearMap.sub_apply, hG.norm, hG.symm.eq a w] at h
    linarith
  have hx : B (A.symm x) = x - ℓ (A.symm x) • a := by
    rw [← hAB, A.apply_symm_apply, sub_sub_cancel]
  have h := hC w x
  rw [hw', hx] at h
  simp only [map_sub, map_smul, LinearMap.sub_apply, smul_eq_mul, hG.norm, hw1] at h
  linarith

/-- The relative operator is reflection in the normalized seed. -/
theorem Normalized.reflection (hG : Normalized A B a G)
    (he : ∃ x, x - B (A.symm x) = a)
    (hab : ∃ ℓ : Module.Dual ℚ V, ∀ x, A x - B x = ℓ x • a) (x : V) :
    B (A.symm x) = x - G a x • a := by
  obtain ⟨ℓ, hℓ⟩ := hab
  rw [hG.seed_covector he hℓ, ← hℓ, A.apply_symm_apply, sub_sub_cancel]

/-- Dilation by a nonzero rational is an isometry to the rescaled pairing. -/
theorem scale_isometry (G : LinearMap.BilinForm ℚ V) (s : ℚ) (hs : s ≠ 0) (x y : V) :
    ((s ^ 2)⁻¹ • G) (LinearEquiv.smulOfNeZero ℚ V s hs x)
      (LinearEquiv.smulOfNeZero ℚ V s hs y) = G x y := by
  simp only [LinearEquiv.smulOfNeZero_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  field_simp

/-- Normalization after changing the scale of the exceptional vector. -/
theorem Normalized.scale (hG : Normalized A B a G) (s : ℚ) (hs : s ≠ 0) :
    Normalized A B (s • a) ((s ^ 2)⁻¹ • G) where
  symm := ⟨fun x y => by
    simp only [LinearMap.smul_apply, hG.symm.eq x y]⟩
  pos x hx := mul_pos (inv_pos.mpr (sq_pos_of_ne_zero hs)) (hG.pos x hx)
  inv₀ x y := by simp only [LinearMap.smul_apply, hG.inv₀]
  inv₁ x y := by simp only [LinearMap.smul_apply, hG.inv₁]
  norm := (scale_isometry G s hs a a).trans hG.norm

variable [FiniteDimensional ℚ V]

/-- The seed generates both the ordinary and the signed forward orbit basis. -/
theorem cyclic_pair (hab : ∃ ℓ : Module.Dual ℚ V, ∀ x, A x - B x = ℓ x • a)
    (hcop : IsCoprime A.toLinearMap.charpoly B.toLinearMap.charpoly) :
    Companion.Cyclic A.toLinearMap a ∧ Companion.Cyclic (-A.toLinearMap) a := by
  obtain ⟨ℓ, hℓ⟩ := hab
  have h := (Companion.cyclic_and_irreducible_of_coprime_charpoly
    A.toLinearMap B.toLinearMap a ℓ hℓ hcop).1
  exact ⟨h, HGM.Extras.Examples.cyclic_neg _ _ h⟩

/-- The subspace on which the two pairings agree contains the seed and is
invariant under the first operator, so it is the entire space. -/
theorem Normalized.unique (hG : Normalized A B a G) (hH : Normalized A B a H)
    (he : ∃ x, x - B (A.symm x) = a)
    (hab : ∃ ℓ : Module.Dual ℚ V, ∀ x, A x - B x = ℓ x • a)
    (hcop : IsCoprime A.toLinearMap.charpoly B.toLinearMap.charpoly) : G = H := by
  have hcyc := (cyclic_pair hab hcop).1
  obtain ⟨ℓ, hℓ⟩ := hab
  have htop : LinearMap.eqLocus G H = ⊤ := by
    apply Companion.eq_top_of_cyclic hcyc
    · intro x hx
      change G x = H x at hx
      change G (A x) = H (A x)
      ext y
      obtain ⟨z, rfl⟩ := A.surjective y
      rw [hG.inv₀, hH.inv₀, hx]
    · change G a = H a
      ext x
      rw [hG.seed_covector he hℓ, hH.seed_covector he hℓ]
  exact LinearMap.eqLocus_eq_top.mp htop

open Polynomial

variable {P Q : ℤ[X]} (D : McKeeSmyth.InterlacingData P Q) (b : Bool)

/-- Strict interlacing gives coprimality over the rational companion field. -/
theorem S_coprime :
    IsCoprime (S D b).toLinearMap.charpoly (S D (!b)).toLinearMap.charpoly := by
  have hpq : IsCoprime (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)) := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).2
    intro z
    have hc : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
      Subsingleton.elim _ _
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map, hc]
    exact not_and_or.mp (D.no_common_root_C z)
  rw [S_charpoly, S_charpoly]
  cases b
  · exact hpq.symm
  · exact hpq

/-- Every nonzero vector on the exceptional line factors the companion difference. -/
theorem core_difference (a : E D) (ha : a ≠ 0)
    (he : ∃ x, x - S D (!b) ((S D b).symm x) = a) :
    ∃ ℓ : Module.Dual ℚ (E D), ∀ x, S D b x - S D (!b) x = ℓ x • a := by
  obtain ⟨w, hw⟩ := he
  let L : Module.Dual ℚ (E D) := LinearMap.proj (Fin.last (D.m - 1))
  let t := L ((S D b).symm w)
  have hta : t • seed D b = a := by
    have h := S_sub D b ((S D b).symm w)
    rw [LinearEquiv.apply_symm_apply, hw] at h
    exact h.symm
  have ht : t ≠ 0 := fun h => ha (by rw [← hta, h, zero_smul])
  refine ⟨t⁻¹ • L, fun x => ?_⟩
  rw [S_sub, ← hta, smul_smul]
  change L x • seed D b = (t⁻¹ * L x * t) • seed D b
  rw [mul_right_comm, inv_mul_cancel₀ ht, one_mul]

/-- In either ordering the first `D.m` powers of the companion or its
negative give a basis via `Companion.cyclicBasis`. -/
theorem core_cyclic (a : E D) (ha : a ≠ 0)
    (he : ∃ x, x - S D (!b) ((S D b).symm x) = a) :
    Companion.Cyclic (S D b).toLinearMap a ∧ Companion.Cyclic (-(S D b).toLinearMap) a :=
  cyclic_pair (core_difference D b a ha he) (S_coprime D b)

/-- The relative companion is the reflection in any normalized exceptional vector. -/
theorem core_reflection (a : E D) (ha : a ≠ 0)
    (he : ∃ x, x - S D (!b) ((S D b).symm x) = a)
    {G : LinearMap.BilinForm ℚ (E D)} (hG : Normalized (S D b) (S D (!b)) a G)
    (x : E D) : S D (!b) ((S D b).symm x) = x - G a x • a :=
  hG.reflection he (core_difference D b a ha he) x

end HGM.Lorentzian.RationalCore
