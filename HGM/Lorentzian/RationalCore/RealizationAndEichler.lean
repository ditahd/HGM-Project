import HGM.Lorentzian.Main
import HGM.Lorentzian.Vertical.OrbitBridge
import HGM.Core.FreeGroups.PingPongOddLinear

/-!
# Rational Realization, Invariant Form Uniqueness, and Integral Eichler Escape

Self-contained Part II foundational modules:

1. **Proposition 7.1 (`orthogonalForm_unique_of_A_U`):** Uniqueness of the normalized symmetric
   invariant bilinear form under `(A, U)`-invariance and `B e e = 2` in odd dimension.
2. **Lemma 7.2 (`rationalOrbitBasis`, `rationalRealizationMap`, `rationalRealizationEquiv`):**
   Purely rational (`ℚ`) isometric realization and equivalence between `T.rationalStates` and any
   rational quadratic space `(W, Q', X', e')` matching the companion annihilator and moments,
   intertwining `(e, X, U, A, B)` and the normalized invariant bilinear form.
3. **Remark 9.2 & Proposition 9.5(i) (`oddPeriod_linearAmalgam`, `ManuscriptLorentzian`,
   `manuscriptLorentzian_dual_iff`):** Re-export of the odd-period central amalgam isomorphism and
   explicit spectral-duality invariance of `ManuscriptLorentzian` (`Lorentzian ∧ 3 ≤ d`).
4. **Lemma 10.3 (`subgroup_index_eq_zero_of_finite_quotient`,
   `subgroup_index_eq_zero_of_commuting_finite_quotient`, `root_norm_neg_two_of_pairing_three`):**
   Pure group-theoretic finite-quotient / commuting finite-order index propagation modulo a normal
   infinite-index reflection subgroup, plus norm-`-2` reflection from pairing `±3`.
5. **Lemma 11.1 (`eichlerTransv`, `eichlerTransvIntOrth`, `index_eq_zero_of_eichler_escape`):**
   Integral Eichler transvection `eichlerTransv G y₀ u` over `ℤ`, exact bilinear preservation and
   inverse, closed-form quadratic iterate formula, lift into `IntOrthGroup G`, and infinite-index
   pigeonhole escape beyond any linear sign barrier.
-/

noncomputable section

namespace HGM.Lorentzian.RationalRealizationAndEichler

open HGM HGM.Lorentzian HGM.Core.HoroballCusp

section Prop7_1

/-- **Proposition 7.1 (`A`-invariance bridge):** In odd dimension, any symmetric bilinear form
`B : LinearMap.BilinForm ℝ T.ModelSpace` that is invariant under `T.system.A` and `T.system.U`
and normalized by `B T.e T.e = 2` coincides with `T.orthogonalForm`. -/
theorem orthogonalForm_unique_of_A_U (T : HGM.Triple) (hodd : Odd T.d)
    (B : LinearMap.BilinForm ℝ T.ModelSpace)
    (hsym : B.IsSymm)
    (hA : ∀ u v : T.ModelSpace, B (T.system.A u) (T.system.A v) = B u v)
    (hU : ∀ u v : T.ModelSpace, B (T.system.U u) (T.system.U v) = B u v)
    (hee : B T.e T.e = 2) :
    B = T.orthogonalForm := by
  have hν : T.system.ν = -1 := T.system_sign_odd hodd
  have hX : ∀ u v : T.ModelSpace, B (T.system.X u) (T.system.X v) = B u v := by
    intro u v
    have hUX : ∀ w : T.ModelSpace, -T.system.U (T.system.A w) = T.system.X w := by
      intro w
      rw [HGM.RankOneSystem.A_apply, map_neg, T.system.U_involutive_of_odd hν (T.system.X w),
        neg_neg]
    rw [← hUX u, ← hUX v, LinearMap.map_neg₂, map_neg, neg_neg]
    exact (hU (T.system.A u) (T.system.A v)).trans (hA u v)
  have hUe : T.system.U T.e = -T.e := by
    have href := T.system.U_reflection T.modelLaurentCyclic hν T.e
    have hee' : T.system.orthogonalForm T.modelLaurentCyclic T.e T.system.e = 2 := by
      rw [← T.system_e]
      exact T.system.orthogonalForm_e_e T.modelLaurentCyclic hν
    rw [hee', two_smul, T.system_e] at href
    rw [href]
    abel
  have hU_refl : ∀ z : T.ModelSpace, T.system.U z = z - T.system.μ z • T.e := by
    intro z
    have h1 := T.system.U_reflection T.modelLaurentCyclic hν z
    have h2 : T.system.orthogonalForm T.modelLaurentCyclic z T.system.e = T.system.μ z := by
      rw [(T.system.orthogonalForm_symmetric T.modelLaurentCyclic hν).eq]
      exact T.system.orthogonalForm_e_left T.modelLaurentCyclic z
    rw [h2, T.system_e] at h1
    exact h1
  have hBe : ∀ z : T.ModelSpace, B T.e z = T.system.μ z := by
    intro z
    have h1 : B (T.system.U z) (T.system.U T.e) = B z T.e := hU z T.e
    rw [hUe, hU_refl z, map_neg, LinearMap.map_sub₂, LinearMap.map_smul₂,
      smul_eq_mul, hee] at h1
    have hBz : B z T.e = T.system.μ z := by linarith
    rw [hsym.eq, hBz]
  exact orthogonalForm_unique T B hX hBe

end Prop7_1

section Lem7_2

open Polynomial

/-- Rational seed vector `T.e` inside `T.rationalStates`. -/
def rationalSeedQ (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) : T.rationalStates :=
  ⟨T.e, T.e_rational P Q hP hQ⟩

@[simp] theorem rationalSeedQ_coe (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (rationalSeedQ T P Q hP hQ : T.ModelSpace) = T.e := rfl

/-- Restriction of `T.system.B` to `T.rationalStates`. -/
def rationalB (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) : T.rationalStates ≃ₗ[ℚ] T.rationalStates :=
  T.rationalModelHom P Q hP hQ ⟨T.system.B, Subgroup.subset_closure (by simp)⟩

/-- Restriction of `T.system.A` to `T.rationalStates`. -/
def rationalA (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) : T.rationalStates ≃ₗ[ℚ] T.rationalStates :=
  T.rationalModelHom P Q hP hQ ⟨T.system.A, Subgroup.subset_closure (by simp)⟩

/-- Restriction of `T.system.U` to `T.rationalStates` (`U = A * B⁻¹`). -/
def rationalU (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) : T.rationalStates ≃ₗ[ℚ] T.rationalStates :=
  T.rationalModelHom P Q hP hQ ⟨T.system.U, by
    have hA_mem : T.system.A ∈ T.modelGeneratedGroup := Subgroup.subset_closure (by simp)
    have hB_mem : T.system.B ∈ T.modelGeneratedGroup := Subgroup.subset_closure (by simp)
    have hUeq : T.system.U = T.system.A * T.system.B⁻¹ := by
      rw [HGM.PingPong.A_eq_U_mul_B]; group
    rw [hUeq]; exact T.modelGeneratedGroup.mul_mem hA_mem (T.modelGeneratedGroup.inv_mem hB_mem)⟩

/-- Restriction of `T.system.X = -T.system.B` to `T.rationalStates`. -/
def rationalX (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) : T.rationalStates ≃ₗ[ℚ] T.rationalStates where
  toFun a := -rationalB T P Q hP hQ a
  invFun a := -((rationalB T P Q hP hQ).symm a)
  left_inv a := by
    simp only [map_neg, LinearEquiv.symm_apply_apply, neg_neg]
  right_inv a := by
    simp only [map_neg, LinearEquiv.apply_symm_apply, neg_neg]
  map_add' a b := by
    simp only [map_add, neg_add]
  map_smul' c a := by
    simp only [map_smul, RingHom.id_apply, smul_neg]

@[simp] theorem rationalB_coe (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a : T.rationalStates) :
    (rationalB T P Q hP hQ a : T.ModelSpace) = T.system.B (a : T.ModelSpace) := rfl

@[simp] theorem rationalA_coe (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a : T.rationalStates) :
    (rationalA T P Q hP hQ a : T.ModelSpace) = T.system.A (a : T.ModelSpace) := rfl

@[simp] theorem rationalU_coe (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a : T.rationalStates) :
    (rationalU T P Q hP hQ a : T.ModelSpace) = T.system.U (a : T.ModelSpace) := rfl

@[simp] theorem rationalX_coe (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a : T.rationalStates) :
    (rationalX T P Q hP hQ a : T.ModelSpace) = T.system.X (a : T.ModelSpace) := by
  change (-(rationalB T P Q hP hQ a) : T.rationalStates).val = T.system.X (a : T.ModelSpace)
  rw [Submodule.coe_neg, rationalB_coe, HGM.RankOneSystem.B_apply, neg_neg]

theorem rationalX_pow_coe (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (k : ℕ) (a : T.rationalStates) :
    (((rationalX T P Q hP hQ) ^ k) a : T.ModelSpace) = (T.system.X ^ k) (a : T.ModelSpace) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, rationalX_coe, ih]

/-- Rational companion `X`-orbit polynomial `((X + 1)^κ₂ * Q)(-X)` in `ℚ[X]`. -/
def deltaQ (T : HGM.Triple) (Q : ℚ[X]) : ℚ[X] :=
  ((Polynomial.X + 1) ^ T.kappa2 * Q).comp (-Polynomial.X)

/-- Rational annihilator polynomial `charpolyXQ T Q = -deltaQ T Q` in `ℚ[X]`. -/
def charpolyXQ (T : HGM.Triple) (Q : ℚ[X]) : ℚ[X] :=
  -deltaQ T Q

theorem deltaQ_map_real (T : HGM.Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (deltaQ T Q).map (Rat.castHom ℝ) = T.delta := by
  unfold deltaQ Triple.delta Triple.g
  rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_neg, Polynomial.map_X, hQ]

theorem charpolyXQ_map_real (T : HGM.Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (charpolyXQ T Q).map (Rat.castHom ℝ) = charpolyX T := by
  rw [charpolyXQ, charpolyX, Polynomial.map_neg, deltaQ_map_real T Q hQ]

private theorem deltaQ_natDegree (T : HGM.Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (deltaQ T Q).natDegree = T.d := by
  have hinj : Function.Injective (Rat.castHom ℝ) := Rat.cast_injective
  rw [← Polynomial.natDegree_map_eq_of_injective hinj (deltaQ T Q),
    deltaQ_map_real T Q hQ, T.delta_natDegree]

private theorem deltaQ_coeff_cast (T : HGM.Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (k : ℕ) :
    (((deltaQ T Q).coeff k : ℚ) : ℝ) = T.delta.coeff k := by
  rw [← deltaQ_map_real T Q hQ, Polynomial.coeff_map]
  rfl

private theorem deltaQ_coeff_top (T : HGM.Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (deltaQ T Q).coeff T.d = (-1 : ℚ) ^ T.d := by
  apply Rat.cast_injective (α := ℝ)
  rw [deltaQ_coeff_cast T Q hQ, T.delta_coeff_top, Triple.nu]
  push_cast
  rfl

private theorem X_pow_d_eq_sum_rat {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : HGM.Triple) (Q : ℚ[X]) (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (X' : W ≃ₗ[ℚ] W) (e' : W)
    (hann : Polynomial.aeval X'.toLinearMap (charpolyXQ T Q) e' = 0) :
    (X' ^ T.d) e' =
      -((-1 : ℚ) ^ T.d • ∑ i : Fin T.d, (deltaQ T Q).coeff i.val • (X' ^ i.val) e') := by
  have hdel : Polynomial.aeval X'.toLinearMap (deltaQ T Q) e' = 0 := by
    rw [charpolyXQ, map_neg, LinearMap.neg_apply, neg_eq_zero] at hann
    exact hann
  rw [Polynomial.aeval_eq_sum_range' (lt_of_eq_of_lt (deltaQ_natDegree T Q hQ) (Nat.lt_succ_self T.d)),
    LinearMap.coe_sum, Finset.sum_apply, Finset.sum_range_succ] at hdel
  simp only [LinearMap.smul_apply, linearEquiv_toLinearMap_pow_apply,
    deltaQ_coeff_top T Q hQ] at hdel
  have hsum : ∑ x ∈ Finset.range T.d, (deltaQ T Q).coeff x • (X' ^ x) e' =
      ∑ i : Fin T.d, (deltaQ T Q).coeff i.val • (X' ^ i.val) e' := by
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hsum] at hdel
  have hneg : ((-1 : ℚ) ^ T.d) • (X' ^ T.d) e' =
      -(∑ i : Fin T.d, (deltaQ T Q).coeff i.val • (X' ^ i.val) e') :=
    eq_neg_of_add_eq_zero_right hdel
  have hsq : ((-1 : ℚ) ^ T.d) * ((-1 : ℚ) ^ T.d) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    (X' ^ T.d) e' = (1 : ℚ) • (X' ^ T.d) e' := (one_smul _ _).symm
    _ = ((-1 : ℚ) ^ T.d * (-1 : ℚ) ^ T.d) • (X' ^ T.d) e' := by rw [hsq]
    _ = (-1 : ℚ) ^ T.d • ((-1 : ℚ) ^ T.d • (X' ^ T.d) e') := by rw [mul_smul]
    _ = -((-1 : ℚ) ^ T.d • ∑ i : Fin T.d, (deltaQ T Q).coeff i.val • (X' ^ i.val) e') := by
          rw [hneg, smul_neg]

/-- Canonical `ℚ`-orbit basis `((rationalX)^k)(rationalSeedQ)` (`k : Fin T.d`) of `T.rationalStates`. -/
def rationalOrbitBasis (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    Module.Basis (Fin T.d) ℚ T.rationalStates :=
  let v : Fin T.d → T.rationalStates := fun k =>
    ((rationalX T P Q hP hQ) ^ k.val) (rationalSeedQ T P Q hP hQ)
  have hv_coe : ∀ k : Fin T.d, (v k : T.ModelSpace) = orbitBasis T k := fun k => by
    rw [orbitBasis_apply]
    simpa [v] using rationalX_pow_coe T P Q hP hQ k.val (rationalSeedQ T P Q hP hQ)
  have hli : LinearIndependent ℚ v := by
    apply LinearIndependent.of_comp T.rationalStates.subtype
    have hcomp : T.rationalStates.subtype ∘ v = orbitBasis T := funext hv_coe
    change LinearIndependent ℚ (T.rationalStates.subtype ∘ v)
    rw [hcomp]
    exact (orbitBasis T).linearIndependent.restrict_scalars' ℚ
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range v) :=
    (hli.span_eq_top_of_card_eq_finrank'
      (by rw [T.rationalStates_finrank Q hQ, Fintype.card_fin])).ge
  Module.Basis.mk hli hspan

@[simp] theorem rationalOrbitBasis_apply (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (k : Fin T.d) :
    rationalOrbitBasis T P Q hP hQ k =
      ((rationalX T P Q hP hQ) ^ k.val) (rationalSeedQ T P Q hP hQ) := by
  simp [rationalOrbitBasis]

private theorem rationalX_aeval_coe (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (p : ℚ[X]) (a : T.rationalStates) :
    ((Polynomial.aeval (rationalX T P Q hP hQ).toLinearMap p a : T.rationalStates) : T.ModelSpace) =
      Polynomial.aeval T.system.X.toLinearMap (p.map (Rat.castHom ℝ)) (a : T.ModelSpace) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, Submodule.coe_add, ih₁, ih₂]
  | monomial n c =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, LinearMap.smul_apply,
      Module.End.one_apply, linearEquiv_toLinearMap_pow_apply, Submodule.coe_smul_of_tower,
      rationalX_pow_coe]
    rfl

private theorem rationalX_aeval_charpolyXQ (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    Polynomial.aeval (rationalX T P Q hP hQ).toLinearMap (charpolyXQ T Q)
      (rationalSeedQ T P Q hP hQ) = 0 := by
  apply Subtype.ext
  rw [rationalX_aeval_coe, charpolyXQ_map_real T Q hQ, rationalSeedQ_coe, aeval_charpolyX_eq_zero]
  rfl

/-- **Lemma 7.2 (`rationalRealizationMap`):** Any rational quadratic space `(W, Q')` equipped with
an isometry `X'` annihilated by `charpolyXQ T Q` and seed `e' : W` admits a `ℚ`-linear map from
`T.rationalStates` sending `rationalX^k rationalSeedQ ↦ (X')^k e'`. -/
def rationalRealizationMap {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (X' : W ≃ₗ[ℚ] W) (e' : W) : T.rationalStates →ₗ[ℚ] W :=
  (rationalOrbitBasis T P Q hP hQ).constr ℚ (fun k : Fin T.d => (X' ^ k.val) e')

theorem rationalRealizationMap_e {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (X' : W ≃ₗ[ℚ] W) (e' : W) :
    rationalRealizationMap T P Q hP hQ X' e' (rationalSeedQ T P Q hP hQ) = e' := by
  have h := (rationalOrbitBasis T P Q hP hQ).constr_basis ℚ
    (fun k : Fin T.d => (X' ^ k.val) e') ⟨0, T.dimension_pos⟩
  simpa [rationalRealizationMap] using h

theorem rationalRealizationMap_X_pow_e {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (X' : W ≃ₗ[ℚ] W) (e' : W)
    (hann : Polynomial.aeval X'.toLinearMap (charpolyXQ T Q) e' = 0) (k : ℕ) :
    rationalRealizationMap T P Q hP hQ X' e'
        (((rationalX T P Q hP hQ) ^ k) (rationalSeedQ T P Q hP hQ)) =
      (X' ^ k) e' := by
  have hEq : (rationalRealizationMap T P Q hP hQ X' e').comp (rationalX T P Q hP hQ).toLinearMap =
      X'.toLinearMap.comp (rationalRealizationMap T P Q hP hQ X' e') := by
    apply (rationalOrbitBasis T P Q hP hQ).ext
    intro j
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, rationalOrbitBasis_apply]
    have hR : rationalRealizationMap T P Q hP hQ X' e'
        (((rationalX T P Q hP hQ) ^ j.val) (rationalSeedQ T P Q hP hQ)) = (X' ^ j.val) e' := by
      simpa [rationalRealizationMap] using
        (rationalOrbitBasis T P Q hP hQ).constr_basis ℚ (fun m : Fin T.d => (X' ^ m.val) e') j
    rw [hR, show X' ((X' ^ j.val) e') = (X' ^ (j.val + 1)) e' by
      rw [pow_succ', LinearEquiv.mul_apply]]
    rw [← LinearEquiv.mul_apply, ← pow_succ']
    by_cases hj : j.val + 1 < T.d
    · let j1 : Fin T.d := ⟨j.val + 1, hj⟩
      simpa [rationalRealizationMap, j1] using
        (rationalOrbitBasis T P Q hP hQ).constr_basis ℚ (fun m : Fin T.d => (X' ^ m.val) e') j1
    · have hjd : j.val + 1 = T.d := by omega
      rw [hjd, X_pow_d_eq_sum_rat T Q hQ (rationalX T P Q hP hQ) (rationalSeedQ T P Q hP hQ)
          (rationalX_aeval_charpolyXQ T P Q hP hQ),
        X_pow_d_eq_sum_rat T Q hQ X' e' hann]
      simp only [map_neg, map_smul, map_sum]
      congr 2
      apply Finset.sum_congr rfl; intro i _
      congr 1
      simpa [rationalRealizationMap] using
        (rationalOrbitBasis T P Q hP hQ).constr_basis ℚ (fun m : Fin T.d => (X' ^ m.val) e') i
  induction k with
  | zero => simpa using rationalRealizationMap_e T P Q hP hQ X' e'
  | succ k ih =>
    have hstep := congrArg (fun f : T.rationalStates →ₗ[ℚ] W =>
      f (((rationalX T P Q hP hQ) ^ k) (rationalSeedQ T P Q hP hQ))) hEq
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hstep
    rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, hstep, ih]

theorem rationalRealizationMap_X {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (X' : W ≃ₗ[ℚ] W) (e' : W)
    (hann : Polynomial.aeval X'.toLinearMap (charpolyXQ T Q) e' = 0)
    (v : T.rationalStates) :
    rationalRealizationMap T P Q hP hQ X' e' (rationalX T P Q hP hQ v) =
      X' (rationalRealizationMap T P Q hP hQ X' e' v) := by
  have hEq : (rationalRealizationMap T P Q hP hQ X' e').comp (rationalX T P Q hP hQ).toLinearMap =
      X'.toLinearMap.comp (rationalRealizationMap T P Q hP hQ X' e') := by
    apply (rationalOrbitBasis T P Q hP hQ).ext
    intro j
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, rationalOrbitBasis_apply]
    rw [← LinearEquiv.mul_apply, ← pow_succ',
      rationalRealizationMap_X_pow_e T P Q hP hQ X' e' hann (j.val + 1),
      rationalRealizationMap_X_pow_e T P Q hP hQ X' e' hann j.val,
      pow_succ', LinearEquiv.mul_apply]
  exact congrArg (fun f : T.rationalStates →ₗ[ℚ] W => f v) hEq

theorem rationalRealizationMap_isometry {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (hodd : Odd T.d) (Q' : LinearMap.BilinForm ℚ W) (hQ' : Q'.IsSymm)
    (X' : W ≃ₗ[ℚ] W) (hX' : ∀ u v : W, Q' (X' u) (X' v) = Q' u v)
    (e' : W) (hann : Polynomial.aeval X'.toLinearMap (charpolyXQ T Q) e' = 0)
    (hmom : ∀ k : ℕ, (Q' e' ((X' ^ k) e') : ℝ) = PowerSeries.coeff k (1 + T.functionSeries))
    (u v : T.rationalStates) :
    Q' (rationalRealizationMap T P Q hP hQ X' e' u)
        (rationalRealizationMap T P Q hP hQ X' e' v) =
      T.rationalOrthogonalForm P Q hP hQ u v := by
  have hX'pow : ∀ (m : ℕ) (a b : W), Q' ((X' ^ m) a) ((X' ^ m) b) = Q' a b := by
    intro m; induction m with
    | zero => intro a b; simp
    | succ m ih =>
      intro a b; rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, hX', ih]
  have hbasis : ∀ i j : Fin T.d,
      Q' (rationalRealizationMap T P Q hP hQ X' e' (rationalOrbitBasis T P Q hP hQ i))
         (rationalRealizationMap T P Q hP hQ X' e' (rationalOrbitBasis T P Q hP hQ j)) =
        T.rationalOrthogonalForm P Q hP hQ
          (rationalOrbitBasis T P Q hP hQ i) (rationalOrbitBasis T P Q hP hQ j) := by
    intro i j
    rw [rationalOrbitBasis_apply, rationalOrbitBasis_apply,
      rationalRealizationMap_X_pow_e T P Q hP hQ X' e' hann i.val,
      rationalRealizationMap_X_pow_e T P Q hP hQ X' e' hann j.val]
    apply Rat.cast_injective (α := ℝ)
    rw [T.rationalOrthogonalForm_cast, rationalX_pow_coe, rationalX_pow_coe, rationalSeedQ_coe]
    rcases le_or_gt i.val j.val with hij | hji
    · have hsub : j.val = i.val + (j.val - i.val) := (Nat.add_sub_of_le hij).symm
      rw [hsub, pow_add, LinearEquiv.mul_apply, pow_add, LinearEquiv.mul_apply,
        hX'pow, orthogonalForm_X_pow, hmom, orthogonalForm_e_X_pow T hodd]
    · have hsub : i.val = j.val + (i.val - j.val) := (Nat.add_sub_of_le hji.le).symm
      rw [hQ'.eq, orthogonalForm_symm T hodd, hsub, pow_add, LinearEquiv.mul_apply,
        pow_add, LinearEquiv.mul_apply, hX'pow, orthogonalForm_X_pow, hmom,
        orthogonalForm_e_X_pow T hodd]
  let Φ₁ : LinearMap.BilinForm ℚ T.rationalStates :=
    Q'.comp (rationalRealizationMap T P Q hP hQ X' e') (rationalRealizationMap T P Q hP hQ X' e')
  have hΦ : Φ₁ = T.rationalOrthogonalForm P Q hP hQ := by
    apply LinearMap.BilinForm.ext_basis (rationalOrbitBasis T P Q hP hQ)
    intro i j
    exact hbasis i j
  exact congrArg (fun B : LinearMap.BilinForm ℚ T.rationalStates => B u v) hΦ

theorem rationalOrthogonalForm_nondegenerate (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (T.rationalOrthogonalForm P Q hP hQ).Nondegenerate := by
  have hnd := T.rationalOmegaForm_nondegenerate P Q hP hQ
  constructor
  · intro u hu
    apply hnd.1 u
    intro v
    have h := hu v
    change -(T.rationalOmegaForm P Q hP hQ u v) = 0 at h
    linarith
  · intro v hv
    apply hnd.2 v
    intro u
    have h := hv u
    change -(T.rationalOmegaForm P Q hP hQ u v) = 0 at h
    linarith

theorem rationalRealizationMap_injective {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (hodd : Odd T.d) (Q' : LinearMap.BilinForm ℚ W) (hQ' : Q'.IsSymm)
    (X' : W ≃ₗ[ℚ] W) (hX' : ∀ u v : W, Q' (X' u) (X' v) = Q' u v)
    (e' : W) (hann : Polynomial.aeval X'.toLinearMap (charpolyXQ T Q) e' = 0)
    (hmom : ∀ k : ℕ, (Q' e' ((X' ^ k) e') : ℝ) = PowerSeries.coeff k (1 + T.functionSeries)) :
    Function.Injective (rationalRealizationMap T P Q hP hQ X' e') := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  apply (rationalOrthogonalForm_nondegenerate T P Q hP hQ).1 u
  intro v
  rw [← rationalRealizationMap_isometry T P Q hP hQ hodd Q' hQ' X' hX' e' hann hmom u v, hu,
    map_zero, LinearMap.zero_apply]

theorem rationalRealizationMap_U {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (hodd : Odd T.d) (Q' : LinearMap.BilinForm ℚ W) (hQ' : Q'.IsSymm)
    (X' : W ≃ₗ[ℚ] W) (hX' : ∀ u v : W, Q' (X' u) (X' v) = Q' u v)
    (e' : W) (hann : Polynomial.aeval X'.toLinearMap (charpolyXQ T Q) e' = 0)
    (hmom : ∀ k : ℕ, (Q' e' ((X' ^ k) e') : ℝ) = PowerSeries.coeff k (1 + T.functionSeries))
    (v : T.rationalStates) :
    rationalRealizationMap T P Q hP hQ X' e' (rationalU T P Q hP hQ v) =
      rationalRealizationMap T P Q hP hQ X' e' v -
        Q' (rationalRealizationMap T P Q hP hQ X' e' v) e' • e' := by
  have hUQ : rationalU T P Q hP hQ v =
      v - (T.rationalOrthogonalForm P Q hP hQ v (rationalSeedQ T P Q hP hQ)) •
        rationalSeedQ T P Q hP hQ := by
    apply Subtype.ext
    change (T.system.U (v : T.ModelSpace)) =
      (v : T.ModelSpace) -
        ((T.rationalOrthogonalForm P Q hP hQ v (rationalSeedQ T P Q hP hQ) : ℚ) : ℝ) • T.e
    rw [T.rationalOrthogonalForm_cast]
    exact T.system.U_reflection T.modelLaurentCyclic (T.system_sign_odd hodd) (v : T.ModelSpace)
  rw [hUQ, map_sub, map_smul, rationalRealizationMap_e,
    ← rationalRealizationMap_isometry T P Q hP hQ hodd Q' hQ' X' hX' e' hann hmom v
      (rationalSeedQ T P Q hP hQ),
    rationalRealizationMap_e]

theorem rationalRealizationMap_B {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (X' : W ≃ₗ[ℚ] W) (e' : W)
    (hann : Polynomial.aeval X'.toLinearMap (charpolyXQ T Q) e' = 0)
    (v : T.rationalStates) :
    rationalRealizationMap T P Q hP hQ X' e' (rationalB T P Q hP hQ v) =
      -(X' (rationalRealizationMap T P Q hP hQ X' e' v)) := by
  have hBQ : rationalB T P Q hP hQ v = -(rationalX T P Q hP hQ v) := by
    apply Subtype.ext
    rw [Submodule.coe_neg, rationalX_coe, rationalB_coe, HGM.RankOneSystem.B_apply]
  rw [hBQ, map_neg, rationalRealizationMap_X T P Q hP hQ X' e' hann v]

theorem rationalRealizationMap_A {W : Type*} [AddCommGroup W] [Module ℚ W]
    (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (hodd : Odd T.d) (Q' : LinearMap.BilinForm ℚ W) (hQ' : Q'.IsSymm)
    (X' : W ≃ₗ[ℚ] W) (hX' : ∀ u v : W, Q' (X' u) (X' v) = Q' u v)
    (e' : W) (hann : Polynomial.aeval X'.toLinearMap (charpolyXQ T Q) e' = 0)
    (hmom : ∀ k : ℕ, (Q' e' ((X' ^ k) e') : ℝ) = PowerSeries.coeff k (1 + T.functionSeries))
    (v : T.rationalStates) :
    rationalRealizationMap T P Q hP hQ X' e' (rationalA T P Q hP hQ v) =
      -(X' (rationalRealizationMap T P Q hP hQ X' e' v)) -
        Q' (-(X' (rationalRealizationMap T P Q hP hQ X' e' v))) e' • e' := by
  have hAQ : rationalA T P Q hP hQ v = rationalU T P Q hP hQ (rationalB T P Q hP hQ v) := by
    apply Subtype.ext
    change T.system.A (v : T.ModelSpace) = T.system.U (T.system.B (v : T.ModelSpace))
    rw [HGM.RankOneSystem.A_apply, ← map_neg, ← HGM.RankOneSystem.B_apply]
  rw [hAQ, rationalRealizationMap_U T P Q hP hQ hodd Q' hQ' X' hX' e' hann hmom,
    rationalRealizationMap_B T P Q hP hQ X' e' hann v]

/-- **Lemma 7.2 (`rationalRealizationEquiv`):** When `Module.finrank ℚ W = T.d`,
`rationalRealizationMap` upgrades to a `ℚ`-linear isometric equivalence intertwining
`e`, `X`, `U`, `B`, `A`, and `Q'`. -/
def rationalRealizationEquiv {W : Type*} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W]
    (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (hodd : Odd T.d) (hdim : Module.finrank ℚ W = T.d)
    (Q' : LinearMap.BilinForm ℚ W) (hQ' : Q'.IsSymm)
    (X' : W ≃ₗ[ℚ] W) (hX' : ∀ u v : W, Q' (X' u) (X' v) = Q' u v)
    (e' : W) (hann : Polynomial.aeval X'.toLinearMap (charpolyXQ T Q) e' = 0)
    (hmom : ∀ k : ℕ, (Q' e' ((X' ^ k) e') : ℝ) = PowerSeries.coeff k (1 + T.functionSeries)) :
    T.rationalStates ≃ₗ[ℚ] W :=
  let φ := rationalRealizationMap T P Q hP hQ X' e'
  have hinj : Function.Injective φ :=
    rationalRealizationMap_injective T P Q hP hQ hodd Q' hQ' X' hX' e' hann hmom
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [T.rationalStates_finrank Q hQ, hdim])).mp hinj
  LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩

end Lem7_2

section Rem9_2_Prop9_5

/-- Manuscript Lorentzian condition (`d ≥ 3` odd and signature `(1, d - 1)`). -/
def ManuscriptLorentzian (T : HGM.Triple) : Prop :=
  T.Lorentzian ∧ 3 ≤ T.d

/-- **Proposition 9.5(i) spectral-duality transport:** A triple is manuscript-Lorentzian
(`d ≥ 3` odd, signature `(1, d - 1)`) if and only if its spectral dual is. -/
theorem manuscriptLorentzian_dual_iff (T : HGM.Triple) (ha : T.Admissible) (hodd : Odd T.d) :
    ManuscriptLorentzian (T.dual ha) ↔ ManuscriptLorentzian T := by
  simp only [ManuscriptLorentzian, dual_lorentzian_iff T ha hodd]
  rfl

/-- **Remark 9.2:** Re-export the canonical central amalgam isomorphism
`(ℤ/2 × ℤ/2) *_{ℤ/2} ℤ/(2m)` (`HGM.PingPong.OrthAmalgam m`) from a separated odd-period certificate. -/
def oddPeriod_linearAmalgam (T : HGM.Triple) {m : ℕ}
    (C : HGM.ConeSystems.OddFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.d m)
    (hsep : C.Separated) (hm : Odd m) :
    HGM.PingPong.OrthAmalgam m ≃*
      ↥(Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B) :=
  HGM.Triple.oddFiniteOrder_odd_period_linear_group T C hsep hm

theorem oddPeriod_linearAmalgam_central (T : HGM.Triple) {m : ℕ}
    (C : HGM.ConeSystems.OddFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.d m)
    (hsep : C.Separated) (hm : Odd m) :
    ((oddPeriod_linearAmalgam T C hsep hm
      (_root_.Monoid.PushoutI.base (HGM.PingPong.oddAmalgamMaps m)
        (Multiplicative.ofAdd (1 : ZMod 2)))) :
      (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)) = LinearEquiv.neg ℝ :=
  HGM.Triple.oddPhased_odd_period_linear_group_scalar T C hsep hm

end Rem9_2_Prop9_5

section Lem10_3

/-- Pure group-theoretic index propagation (**Lemma 10.3 finite-quotient / commuting branch**):
if `N` is a normal subgroup of `G` with `N.index = 0` (`[G : N] = ∞`) and `H ≤ G` has finite
image in `G ⧸ N`, then `H.index = 0` (`[G : H] = ∞`). -/
theorem subgroup_index_eq_zero_of_finite_quotient {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (hN : N.index = 0)
    (H : Subgroup G)
    (hfin : Finite (H.map (QuotientGroup.mk' N))) :
    H.index = 0 := by
  by_contra hne
  have hHN_ne : (H ⊔ N).index ≠ 0 := by
    intro h0
    have hdvd : (H ⊔ N).index ∣ H.index := Subgroup.index_dvd_of_le (le_sup_left : H ≤ H ⊔ N)
    rw [h0, zero_dvd_iff] at hdvd
    exact hne hdvd
  let ψ : ↥(H ⊔ N) →* ↥(H.map (QuotientGroup.mk' N)) :=
    { toFun := fun ⟨x, hx⟩ => ⟨QuotientGroup.mk' N x, by
        have hx' : x ∈ N ⊔ H := (sup_comm (a := H) (b := N)) ▸ hx
        obtain ⟨b, hb, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx'
        refine ⟨a, ha, ?_⟩
        have hb1 : QuotientGroup.mk' N b = 1 := (QuotientGroup.eq_one_iff b).mpr hb
        rw [map_mul, hb1, one_mul]⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun ⟨x, hx⟩ ⟨y, hy⟩ => by apply Subtype.ext; simp }
  have hker_eq : ψ.ker = N.subgroupOf (H ⊔ N) := by
    ext ⟨x, hx⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff x
  have hfin_ker : Finite (↥(H ⊔ N) ⧸ N.subgroupOf (H ⊔ N)) := by
    rw [← hker_eq]
    exact Finite.of_injective _ (QuotientGroup.kerLift_injective ψ)
  have hrel_ne : N.relIndex (H ⊔ N) ≠ 0 := by
    change (N.subgroupOf (H ⊔ N)).index ≠ 0
    exact Subgroup.index_ne_zero_of_finite
  have hmul := Subgroup.relIndex_mul_index (le_sup_right : N ≤ H ⊔ N)
  rw [hN] at hmul
  exact (mul_ne_zero hrel_ne hHN_ne) hmul

/-- Two elements `u, x` generating a subgroup whose images modulo `N` have finite order and
commute generate a finite subgroup in `G ⧸ N`, hence have `index = 0` whenever `N.index = 0`. -/
theorem subgroup_index_eq_zero_of_commuting_finite_quotient {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (hN : N.index = 0)
    (u x : G)
    (hu : IsOfFinOrder (QuotientGroup.mk' N u))
    (hx : IsOfFinOrder (QuotientGroup.mk' N x))
    (hcomm : Commute (QuotientGroup.mk' N u) (QuotientGroup.mk' N x)) :
    (Subgroup.closure {u, x}).index = 0 := by
  classical
  apply subgroup_index_eq_zero_of_finite_quotient N hN (Subgroup.closure {u, x})
  let π := QuotientGroup.mk' N
  let Q := (Subgroup.closure {u, x}).map π
  have hQ_eq : Q = Subgroup.closure ({π u, π x} : Set (G ⧸ N)) := by
    dsimp [Q]
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton]
  have hsub : ∀ z ∈ Q, ∃ a < orderOf (π u), ∃ b < orderOf (π x), z = (π u) ^ a * (π x) ^ b := by
    intro z hz
    rw [hQ_eq] at hz
    induction hz using Subgroup.closure_induction with
    | mem w hw =>
      rcases hw with rfl | rfl
      · by_cases hou : orderOf (π u) = 1
        · refine ⟨0, orderOf_pos_iff.mpr hu, 0, orderOf_pos_iff.mpr hx, ?_⟩
          have hu1 : π u = 1 := orderOf_eq_one_iff.mp hou
          simp [hu1]
        · have hu_gt : 1 < orderOf (π u) := lt_of_le_of_ne (Nat.succ_le_of_lt (orderOf_pos_iff.mpr hu)) (Ne.symm hou)
          exact ⟨1, hu_gt, 0, orderOf_pos_iff.mpr hx, by simp⟩
      · by_cases hox : orderOf (π x) = 1
        · refine ⟨0, orderOf_pos_iff.mpr hu, 0, orderOf_pos_iff.mpr hx, ?_⟩
          have hx1 : π x = 1 := orderOf_eq_one_iff.mp hox
          simp [hx1]
        · have hx_gt : 1 < orderOf (π x) := lt_of_le_of_ne (Nat.succ_le_of_lt (orderOf_pos_iff.mpr hx)) (Ne.symm hox)
          exact ⟨0, orderOf_pos_iff.mpr hu, 1, hx_gt, by simp⟩
    | one => exact ⟨0, orderOf_pos_iff.mpr hu, 0, orderOf_pos_iff.mpr hx, by simp⟩
    | mul w₁ w₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
      rcases ih₂ with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
      let m := orderOf (π u)
      let n := orderOf (π x)
      refine ⟨(a₁ + a₂) % m, Nat.mod_lt _ (orderOf_pos_iff.mpr hu),
        (b₁ + b₂) % n, Nat.mod_lt _ (orderOf_pos_iff.mpr hx), ?_⟩
      have hcomm1 : (π x) ^ b₁ * (π u) ^ a₂ = (π u) ^ a₂ * (π x) ^ b₁ :=
        (hcomm.pow_pow a₂ b₁).eq.symm
      have hpu : (π u) ^ (a₁ + a₂) = (π u) ^ ((a₁ + a₂) % m) := by
        conv_lhs => rw [← Nat.div_add_mod (a₁ + a₂) m, pow_add, pow_mul, pow_orderOf_eq_one,
          one_pow, one_mul]
      have hpx : (π x) ^ (b₁ + b₂) = (π x) ^ ((b₁ + b₂) % n) := by
        conv_lhs => rw [← Nat.div_add_mod (b₁ + b₂) n, pow_add, pow_mul, pow_orderOf_eq_one,
          one_pow, one_mul]
      calc
        ((π u) ^ a₁ * (π x) ^ b₁) * ((π u) ^ a₂ * (π x) ^ b₂)
          = (π u) ^ a₁ * ((π x) ^ b₁ * (π u) ^ a₂) * (π x) ^ b₂ := by group
        _ = (π u) ^ a₁ * ((π u) ^ a₂ * (π x) ^ b₁) * (π x) ^ b₂ := by rw [hcomm1]
        _ = (π u) ^ (a₁ + a₂) * (π x) ^ (b₁ + b₂) := by
          rw [pow_add, pow_add]; group
        _ = (π u) ^ ((a₁ + a₂) % m) * (π x) ^ ((b₁ + b₂) % n) := by rw [hpu, hpx]
    | inv w _ ih =>
      rcases ih with ⟨a, ha, b, hb, rfl⟩
      let m := orderOf (π u)
      let n := orderOf (π x)
      refine ⟨(m - a) % m, Nat.mod_lt _ (orderOf_pos_iff.mpr hu),
        (n - b) % n, Nat.mod_lt _ (orderOf_pos_iff.mpr hx), ?_⟩
      have hprod : ((π u) ^ a * (π x) ^ b) * ((π u) ^ ((m - a) % m) * (π x) ^ ((n - b) % n)) = 1 := by
        have hcu : (π x) ^ b * (π u) ^ ((m - a) % m) = (π u) ^ ((m - a) % m) * (π x) ^ b :=
          (hcomm.pow_pow _ b).eq.symm
        have hpu : (π u) ^ (a + (m - a) % m) = 1 := by
          have ha_le : a ≤ m := ha.le
          by_cases ha0 : a = 0
          · subst ha0; simp [m]
          · have hlt : m - a < m := Nat.sub_lt (orderOf_pos_iff.mpr hu) (Nat.pos_of_ne_zero ha0)
            rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le ha_le, pow_orderOf_eq_one]
        have hpx : (π x) ^ (b + (n - b) % n) = 1 := by
          have hb_le : b ≤ n := hb.le
          by_cases hb0 : b = 0
          · subst hb0; simp [n]
          · have hlt : n - b < n := Nat.sub_lt (orderOf_pos_iff.mpr hx) (Nat.pos_of_ne_zero hb0)
            rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le hb_le, pow_orderOf_eq_one]
        calc
          ((π u) ^ a * (π x) ^ b) * ((π u) ^ ((m - a) % m) * (π x) ^ ((n - b) % n))
            = (π u) ^ a * ((π x) ^ b * (π u) ^ ((m - a) % m)) * (π x) ^ ((n - b) % n) := by group
          _ = (π u) ^ a * ((π u) ^ ((m - a) % m) * (π x) ^ b) * (π x) ^ ((n - b) % n) := by rw [hcu]
          _ = (π u) ^ (a + (m - a) % m) * (π x) ^ (b + (n - b) % n) := by
            rw [pow_add, pow_add]; group
          _ = 1 := by rw [hpu, hpx, mul_one]
      exact (eq_inv_of_mul_eq_one_right hprod).symm
  let F : Finset (G ⧸ N) :=
    (Finset.range (orderOf (π u)) ×ˢ Finset.range (orderOf (π x))).image
      (fun ab => (π u) ^ ab.1 * (π x) ^ ab.2)
  have hQ_sub : (Q : Set (G ⧸ N)) ⊆ (F : Set (G ⧸ N)) := by
    intro z hz
    rcases hsub z hz with ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩, rfl⟩)
  exact Set.Finite.to_subtype (F.finite_toSet.subset hQ_sub)

private theorem matBilin_rat_castVec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) :
    matBilin ℚ G (castVec ℚ x) (castVec ℚ y) = (matBilin ℤ G x y : ℚ) := by
  simp [matBilin_apply, castVec]

private theorem castVec_add_rat {n : ℕ} (x y : Fin n → ℤ) :
    castVec ℚ (x + y) = castVec ℚ x + castVec ℚ y := by
  ext i; simp [castVec]

private theorem castVec_smul_rat {n : ℕ} (c : ℤ) (x : Fin n → ℤ) :
    castVec ℚ (c • x) = (c : ℚ) • castVec ℚ x := by
  ext i; simp [castVec]

/-- Pairing `±3` between two vectors `e, v` with `B(e, e) = B(v, v) = 2` yields a `(-2)`-root
whose reflection (`intRootRefl hG (v - e) hnorm`) carries `e` to `v` (**Lemma 10.3** root-reflection bridge). -/
theorem root_norm_neg_two_of_pairing_three {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (hG : G.transpose = G) (e v : Fin n → ℤ)
    (he : matBilin ℤ G e e = 2) (hv : matBilin ℤ G v v = 2)
    (hpair : matBilin ℤ G e v = 3) :
    ∃ hnorm : matBilin ℤ G (v - e) (v - e) = -2,
      (∀ x : Fin n → ℤ,
        (intRootRefl hG (v - e) hnorm).val (castVec ℚ x) =
          castVec ℚ (x + matBilin ℤ G x (v - e) • (v - e))) ∧
      (intRootRefl hG (v - e) hnorm).val (castVec ℚ e) = castVec ℚ v := by
  have hve : matBilin ℤ G v e = 3 := by
    rw [(matBilin_isSymm ℤ hG).eq, hpair]
  have hnorm : matBilin ℤ G (v - e) (v - e) = -2 := by
    simp only [map_sub, LinearMap.sub_apply, hv, he, hpair, hve]
    norm_num
  have hrefl : ∀ x : Fin n → ℤ,
      (intRootRefl hG (v - e) hnorm).val (castVec ℚ x) =
        castVec ℚ (x + matBilin ℤ G x (v - e) • (v - e)) := by
    intro x
    change castVec ℚ x + matBilin ℚ G (castVec ℚ x) (castVec ℚ (v - e)) • castVec ℚ (v - e) = _
    rw [matBilin_rat_castVec, castVec_add_rat, castVec_smul_rat]
  refine ⟨hnorm, hrefl, ?_⟩
  rw [hrefl e]
  have he_ve : matBilin ℤ G e (v - e) = 1 := by
    rw [map_sub, hpair, he]
    norm_num
  rw [he_ve, one_smul]
  congr 1; ext i; simp

end Lem10_3

section Lem11_1

/-- Integral Eichler transvection `E_{y₀, 2u}(x) = x - 2 B(x, y₀) u + (2 B(x, u) - 2 B(u, u) B(x, y₀)) y₀`
for an isotropic vector `y₀` and orthogonal integral vector `u`. Because the coefficient `2` clears
the denominator `1/2`, `eichlerTransv G y₀ u` is always a `ℤ`-linear isometry of `matBilin ℤ G`. -/
def eichlerTransv {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (y₀ u : Fin n → ℤ) :
    (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) where
  toFun x := x - (2 * matBilin ℤ G x y₀) • u +
    (2 * matBilin ℤ G x u - 2 * matBilin ℤ G u u * matBilin ℤ G x y₀) • y₀
  map_add' x₁ x₂ := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply]
    ring
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, RingHom.id_apply,
      map_smul, LinearMap.smul_apply]
    ring

theorem eichlerTransv_bilin {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (hG : G.transpose = G)
    (y₀ u : Fin n → ℤ) (hy₀ : matBilin ℤ G y₀ y₀ = 0) (hyu : matBilin ℤ G y₀ u = 0)
    (x₁ x₂ : Fin n → ℤ) :
    matBilin ℤ G (eichlerTransv G y₀ u x₁) (eichlerTransv G y₀ u x₂) = matBilin ℤ G x₁ x₂ := by
  have hsym := matBilin_isSymm ℤ hG
  have huy : matBilin ℤ G u y₀ = 0 := by rw [hsym.eq, hyu]
  have hu2 : matBilin ℤ G u x₂ = matBilin ℤ G x₂ u := hsym.eq u x₂
  have hy2 : matBilin ℤ G y₀ x₂ = matBilin ℤ G x₂ y₀ := hsym.eq y₀ x₂
  dsimp [eichlerTransv]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hy₀, hyu, huy, hu2, hy2]
  ring

theorem eichlerTransv_comp_neg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (hG : G.transpose = G)
    (y₀ u : Fin n → ℤ) (hy₀ : matBilin ℤ G y₀ y₀ = 0) (hyu : matBilin ℤ G y₀ u = 0)
    (x : Fin n → ℤ) :
    eichlerTransv G y₀ u (eichlerTransv G y₀ (-u) x) = x := by
  have huy : matBilin ℤ G u y₀ = 0 := by rw [(matBilin_isSymm ℤ hG).eq, hyu]
  have hneg_y : matBilin ℤ G (-u) y₀ = 0 := by simp [map_neg, LinearMap.neg_apply, huy]
  let y := eichlerTransv G y₀ (-u) x
  have h1 : matBilin ℤ G y y₀ = matBilin ℤ G x y₀ := by
    dsimp [y, eichlerTransv]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hy₀, hneg_y]
    ring
  have h2 : matBilin ℤ G y u = matBilin ℤ G x u + 2 * matBilin ℤ G u u * matBilin ℤ G x y₀ := by
    dsimp [y, eichlerTransv]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hyu, map_neg, LinearMap.neg_apply]
    ring
  change eichlerTransv G y₀ u y = x
  dsimp only [eichlerTransv, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1, h2]
  dsimp only [y, eichlerTransv, LinearMap.coe_mk, AddHom.coe_mk]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, map_neg,
    LinearMap.neg_apply]
  ring

/-- Closed-form iterate `(eichlerTransv G y₀ u ^ k) p` for all `k : ℕ`, showing quadratic
growth along `y₀` when `B(u, u) ≠ 0` and `B(p, y₀) ≠ 0`. -/
theorem eichlerTransv_iterate {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (hG : G.transpose = G)
    (y₀ u p : Fin n → ℤ) (hy₀ : matBilin ℤ G y₀ y₀ = 0) (hyu : matBilin ℤ G y₀ u = 0) :
    ∀ k : ℕ, ((eichlerTransv G y₀ u) ^ k) p =
      p - (2 * (k : ℤ) * matBilin ℤ G p y₀) • u +
        (2 * (k : ℤ) * matBilin ℤ G p u - 2 * (k : ℤ) ^ 2 * matBilin ℤ G u u * matBilin ℤ G p y₀) • y₀ := by
  have huy : matBilin ℤ G u y₀ = 0 := by rw [(matBilin_isSymm ℤ hG).eq, hyu]
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    let q := p - (2 * (k : ℤ) * matBilin ℤ G p y₀) • u +
      (2 * (k : ℤ) * matBilin ℤ G p u - 2 * (k : ℤ) ^ 2 * matBilin ℤ G u u * matBilin ℤ G p y₀) • y₀
    have hqy : matBilin ℤ G q y₀ = matBilin ℤ G p y₀ := by
      dsimp [q]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, huy, hy₀]
      ring
    have hqu : matBilin ℤ G q u = matBilin ℤ G p u - 2 * (k : ℤ) * matBilin ℤ G p y₀ * matBilin ℤ G u u := by
      dsimp [q]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hyu]
      ring
    change eichlerTransv G y₀ u q = _
    dsimp [eichlerTransv]
    rw [hqy, hqu]
    dsimp [q]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Explicit quadratic pairing `matBilin ℤ G ((eichlerTransv G y₀ u ^ k) p) v`. -/
theorem eichlerTransv_iterate_bilin {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (hG : G.transpose = G)
    (y₀ u p v : Fin n → ℤ) (hy₀ : matBilin ℤ G y₀ y₀ = 0) (hyu : matBilin ℤ G y₀ u = 0) (k : ℕ) :
    matBilin ℤ G (((eichlerTransv G y₀ u) ^ k) p) v =
      matBilin ℤ G p v +
        (k : ℤ) * (-2 * matBilin ℤ G p y₀ * matBilin ℤ G u v + 2 * matBilin ℤ G p u * matBilin ℤ G y₀ v) +
        (k : ℤ) ^ 2 * (-2 * matBilin ℤ G u u * matBilin ℤ G p y₀ * matBilin ℤ G y₀ v) := by
  rw [eichlerTransv_iterate G hG y₀ u p hy₀ hyu k]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Tail quadratic escape (`∀ k ≥ N₀`): whenever `-2 * B(u,u) * B(p,y₀) * B(y₀,v) > 0`,
there exists `N₀ ≥ 1` such that `0 < matBilin ℤ G ((eichlerTransv G y₀ u ^ k) p) v` for all `k ≥ N₀`. -/
theorem forall_eichlerTransv_iterate_bilin_pos {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (hG : G.transpose = G) (y₀ u p v : Fin n → ℤ)
    (hy₀ : matBilin ℤ G y₀ y₀ = 0) (hyu : matBilin ℤ G y₀ u = 0)
    (hlead : 0 < -2 * matBilin ℤ G u u * matBilin ℤ G p y₀ * matBilin ℤ G y₀ v) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ k : ℕ, N₀ ≤ k → 0 < matBilin ℤ G (((eichlerTransv G y₀ u) ^ k) p) v := by
  let c0 := matBilin ℤ G p v
  let c1 := -2 * matBilin ℤ G p y₀ * matBilin ℤ G u v + 2 * matBilin ℤ G p u * matBilin ℤ G y₀ v
  let c2 := -2 * matBilin ℤ G u u * matBilin ℤ G p y₀ * matBilin ℤ G y₀ v
  have hc2 : 1 ≤ c2 := hlead
  let N₀ := Int.natAbs c0 + Int.natAbs c1 + 2
  refine ⟨N₀, by omega, fun k hk => ?_⟩
  rw [eichlerTransv_iterate_bilin G hG y₀ u p v hy₀ hyu k]
  change 0 < c0 + (k : ℤ) * c1 + (k : ℤ) ^ 2 * c2
  have h0 : -(Int.natAbs c0 : ℤ) ≤ c0 := by
    rw [Int.natCast_natAbs]
    exact neg_abs_le c0
  have h1 : -(Int.natAbs c1 : ℤ) ≤ c1 := by
    rw [Int.natCast_natAbs]
    exact neg_abs_le c1
  have hk_ge : (Int.natAbs c0 : ℤ) + (Int.natAbs c1 : ℤ) + 2 ≤ (k : ℤ) := by
    exact_mod_cast hk
  nlinarith

/-- Existential quadratic escape (`∃ k, ...`) specialized from `forall_eichlerTransv_iterate_bilin_pos`. -/
theorem exists_eichlerTransv_iterate_bilin_pos {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (hG : G.transpose = G) (y₀ u p v : Fin n → ℤ)
    (hy₀ : matBilin ℤ G y₀ y₀ = 0) (hyu : matBilin ℤ G y₀ u = 0)
    (hlead : 0 < -2 * matBilin ℤ G u u * matBilin ℤ G p y₀ * matBilin ℤ G y₀ v) :
    ∃ k : ℕ, 0 < matBilin ℤ G (((eichlerTransv G y₀ u) ^ k) p) v := by
  obtain ⟨N₀, _, hfor⟩ := forall_eichlerTransv_iterate_bilin_pos G hG y₀ u p v hy₀ hyu hlead
  exact ⟨N₀, hfor N₀ le_rfl⟩

private def eichlerTransvRat {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (y₀ u : Fin n → ℤ) :
    (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun x := x - (2 * matBilin ℚ G x (castVec ℚ y₀)) • castVec ℚ u +
    (2 * matBilin ℚ G x (castVec ℚ u) -
      2 * (matBilin ℤ G u u : ℚ) * matBilin ℚ G x (castVec ℚ y₀)) • castVec ℚ y₀
  map_add' x₁ x₂ := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add, LinearMap.add_apply]
    ring
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, RingHom.id_apply,
      map_smul, LinearMap.smul_apply]
    ring

private theorem eichlerTransvRat_castVec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (y₀ u z : Fin n → ℤ) :
    eichlerTransvRat G y₀ u (castVec ℚ z) = castVec ℚ (eichlerTransv G y₀ u z) := by
  ext i
  simp only [eichlerTransvRat, eichlerTransv, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, matBilin_rat_castVec, castVec]
  push_cast
  ring

private theorem eichlerTransvRat_comp_neg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (hG : G.transpose = G)
    (y₀ u : Fin n → ℤ) (hy₀ : matBilin ℤ G y₀ y₀ = 0) (hyu : matBilin ℤ G y₀ u = 0)
    (x : Fin n → ℚ) :
    eichlerTransvRat G y₀ u (eichlerTransvRat G y₀ (-u) x) = x := by
  have hsym := matBilin_isSymm ℚ hG
  have hy₀Q : matBilin ℚ G (castVec ℚ y₀) (castVec ℚ y₀) = 0 := by
    rw [matBilin_rat_castVec, hy₀, Int.cast_zero]
  have hyuQ : matBilin ℚ G (castVec ℚ y₀) (castVec ℚ u) = 0 := by
    rw [matBilin_rat_castVec, hyu, Int.cast_zero]
  have huyQ : matBilin ℚ G (castVec ℚ u) (castVec ℚ y₀) = 0 := by
    rw [hsym.eq, hyuQ]
  have hcast_neg : castVec ℚ (-u) = -castVec ℚ u := by ext i; simp [castVec]
  have huu_neg : matBilin ℤ G (-u) (-u) = matBilin ℤ G u u := by
    simp [map_neg, LinearMap.neg_apply]
  let y := eichlerTransvRat G y₀ (-u) x
  have h1 : matBilin ℚ G y (castVec ℚ y₀) = matBilin ℚ G x (castVec ℚ y₀) := by
    dsimp [y, eichlerTransvRat]
    rw [hcast_neg]
    simp only [map_add, map_sub, map_smul, map_neg, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul, huyQ, hy₀Q]
    ring
  have h2 : matBilin ℚ G y (castVec ℚ u) =
      matBilin ℚ G x (castVec ℚ u) +
        2 * (matBilin ℤ G u u : ℚ) * matBilin ℚ G x (castVec ℚ y₀) := by
    dsimp [y, eichlerTransvRat]
    rw [hcast_neg, huu_neg]
    simp only [map_add, map_sub, map_smul, map_neg, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul, hyuQ, ← matBilin_rat_castVec G u u]
    ring
  change eichlerTransvRat G y₀ u y = x
  dsimp only [eichlerTransvRat, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1, h2]
  dsimp only [y, eichlerTransvRat, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hcast_neg, huu_neg]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, map_neg]
  ring

/-- Lift of `eichlerTransv G y₀ u` into the integral orthogonal group `IntOrthGroup G`. -/
def eichlerTransvIntOrth {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (hG : G.transpose = G)
    (y₀ u : Fin n → ℤ) (hy₀ : matBilin ℤ G y₀ y₀ = 0) (hyu : matBilin ℤ G y₀ u = 0) :
    IntOrthGroup G := by
  have hy_neg : matBilin ℤ G y₀ (-u) = 0 := by simp [map_neg, hyu]
  let e : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) :=
    LinearEquiv.ofLinear (eichlerTransvRat G y₀ u) (eichlerTransvRat G y₀ (-u))
      (LinearMap.ext fun x => eichlerTransvRat_comp_neg G hG y₀ u hy₀ hyu x)
      (LinearMap.ext fun x => by
        simpa [neg_neg] using eichlerTransvRat_comp_neg G hG y₀ (-u) hy₀ hy_neg x)
  have hisom : ∀ x₁ x₂ : Fin n → ℚ, matBilin ℚ G (e x₁) (e x₂) = matBilin ℚ G x₁ x₂ := by
    intro x₁ x₂
    have hsym := matBilin_isSymm ℚ hG
    have hy₀Q : matBilin ℚ G (castVec ℚ y₀) (castVec ℚ y₀) = 0 := by
      rw [matBilin_rat_castVec, hy₀, Int.cast_zero]
    have hyuQ : matBilin ℚ G (castVec ℚ y₀) (castVec ℚ u) = 0 := by
      rw [matBilin_rat_castVec, hyu, Int.cast_zero]
    have huyQ : matBilin ℚ G (castVec ℚ u) (castVec ℚ y₀) = 0 := by
      rw [hsym.eq, hyuQ]
    have hu2 : matBilin ℚ G (castVec ℚ u) x₂ = matBilin ℚ G x₂ (castVec ℚ u) :=
      hsym.eq (castVec ℚ u) x₂
    have hy2 : matBilin ℚ G (castVec ℚ y₀) x₂ = matBilin ℚ G x₂ (castVec ℚ y₀) :=
      hsym.eq (castVec ℚ y₀) x₂
    change matBilin ℚ G (eichlerTransvRat G y₀ u x₁) (eichlerTransvRat G y₀ u x₂) = _
    dsimp [eichlerTransvRat]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hy₀Q, hyuQ, huyQ, hu2, hy2, ← matBilin_rat_castVec G u u]
    ring
  have hlat_step : ∀ (w : Fin n → ℤ) (hw0 : matBilin ℤ G y₀ w = 0) (x : Fin n → ℚ),
      x ∈ stdIntLattice n → eichlerTransvRat G y₀ w x ∈ stdIntLattice n := by
    intro w _ x hx
    choose z hz using hx
    have hx_eq : x = castVec ℚ z := funext fun i => (hz i).symm
    rw [hx_eq, eichlerTransvRat_castVec]
    exact fun i => ⟨eichlerTransv G y₀ w z i, rfl⟩
  refine ⟨e, hisom, fun x => ⟨fun hx => ?_, fun hx => hlat_step u hyu x hx⟩⟩
  have hback := hlat_step (-u) hy_neg (e x) hx
  change eichlerTransvRat G y₀ (-u) (eichlerTransvRat G y₀ u x) ∈ stdIntLattice n at hback
  rwa [show eichlerTransvRat G y₀ (-u) (eichlerTransvRat G y₀ u x) = x by
    simpa [neg_neg] using eichlerTransvRat_comp_neg G hG y₀ (-u) hy₀ hy_neg x] at hback

theorem eichlerTransvIntOrth_iterate_castVec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (hG : G.transpose = G) (y₀ u p : Fin n → ℤ)
    (hy₀ : matBilin ℤ G y₀ y₀ = 0) (hyu : matBilin ℤ G y₀ u = 0) (k : ℕ) :
    ((eichlerTransvIntOrth G hG y₀ u hy₀ hyu ^ k).val (castVec ℚ p)) =
      castVec ℚ (((eichlerTransv G y₀ u) ^ k) p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Subgroup.coe_mul, LinearEquiv.mul_apply, ih,
      Module.End.mul_apply]
    change eichlerTransvRat G y₀ u (castVec ℚ (((eichlerTransv G y₀ u) ^ k) p)) = _
    exact eichlerTransvRat_castVec G y₀ u (((eichlerTransv G y₀ u) ^ k) p)

/-- **Lemma 11.1 (Rational-isotropic Eichler escape):** If `Γ ≤ IntOrthGroup G` preserves
the sign barrier `matBilin ℚ G (g.val p) v ≤ 0` while `eichlerTransv G y₀ u` has strictly
positive quadratic leading coefficient `-2 * B(u,u) * B(p,y₀) * B(y₀,v) > 0`, then
`Γ.index = 0` (`[O(ℤ^n, G) : Γ] = ∞`). -/
theorem index_eq_zero_of_eichler_escape {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (hG : G.transpose = G) (Γ : Subgroup (IntOrthGroup G))
    (y₀ u p v : Fin n → ℤ)
    (hy₀ : matBilin ℤ G y₀ y₀ = 0) (hyu : matBilin ℤ G y₀ u = 0)
    (hlead : 0 < -2 * matBilin ℤ G u u * matBilin ℤ G p y₀ * matBilin ℤ G y₀ v)
    (hbarrier : ∀ g ∈ Γ, matBilin ℚ G (g.val (castVec ℚ p)) (castVec ℚ v) ≤ 0) :
    Γ.index = 0 := by
  obtain ⟨N₀, hN₀, hfor⟩ := forall_eichlerTransv_iterate_bilin_pos G hG y₀ u p v hy₀ hyu hlead
  let h : IntOrthGroup G := eichlerTransvIntOrth G hG y₀ u hy₀ hyu
  apply HGM.Lorentzian.OrbitBridge.index_eq_zero_of_tail_escape Γ h N₀ hN₀
  intro k hk hmem
  have hle : matBilin ℚ G ((h ^ k).val (castVec ℚ p)) (castVec ℚ v) ≤ 0 := hbarrier (h ^ k) hmem
  rw [eichlerTransvIntOrth_iterate_castVec G hG y₀ u p hy₀ hyu k, matBilin_rat_castVec] at hle
  have hpos : (0 : ℤ) < matBilin ℤ G (((eichlerTransv G y₀ u) ^ k) p) v := hfor k hk
  have hleZ : matBilin ℤ G (((eichlerTransv G y₀ u) ^ k) p) v ≤ 0 := by exact_mod_cast hle
  omega

end Lem11_1

end HGM.Lorentzian.RationalRealizationAndEichler
