import HGM.Core.Model.Basic
import HGM.Core.Model.Response
import HGM.Core.Model.Form
import HGM.Core.Model.Lorentz
import HGM.Core.Model.OddDensity
import HGM.Core.Model.Lattice
import HGM.Core.Model.Thinness
import HGM.Core.Model.CompanionThinness
import HGM.Core.Model.NoZTwo
import HGM.Core.Model.NonLorentzianThinness
import HGM.Core.Meyer.Basic
import HGM.Core.Lattices.Index
import HGM.Core.Reversible.DualThinness
import HGM.Core.Hyperbolic.CollarThinness
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Part II, Section 7: Polynomial model, transfer function, realization, density, and thinness

This module formalizes the polynomial model, transfer function, rational realization, Zariski
density, and lattice-transfer thinness bridges of Part II (*Lorentzian hypergeometric monodromy
groups in dimension at least five are thin*), connecting directly to `HGM.Core`:

- **Proposition 2.1 (`prop:polynomial-form`)**: cyclicity of `e` for `A` and `X`, canonical
  nondegenerate symmetric invariant form `Q` with `Q(e, e) = 2`, moment expansion
  `1 + W(t) = ∑_{k ≥ 0} Q(e, X^k e) t^k`, and `δ = Q(e, X e)`.
- **Lemma 2.2 (`lem:rational-realization`)**: real and rational isometric realization from
  an ambient quadratic space `(W, Q', e', X')` with matching characteristic polynomial
  `F_X(X') e' = 0` and moment series `Q'(e', (X')^k e') = [t^k](1 + W(t))`, plus automatic
  Lorentzian signature `(1, n - 1)` when `(W, Q')` is Lorentzian (`hasLorentzSignature_of_embedding`).
- **Proposition 2.3 (`prop:density`)**: Zariski density in `O(Q)` from `|δ| > 2`.
- **Lemma 2.4 (`lem:free-product-thin`)**: free-product thinness for odd `n ≥ 5` integral
  triples with `|δ| > 2` and projective free-product image (`IsFreePair` on `PGL`).
- **Lattice-transfer thinness bridge (`thin_of_rational_isometry_index_eq_zero`)**: if a rational
  isometry transfers `Γ` into a full finitely generated lattice `Λ'` with
  `[O(Q')(Λ') : Γ'] = ∞`, then `CompanionCoordinates.Thin` holds.
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian

/-! ### 1. Proposition 2.1: Moment expansion, `F_X`, and `δ = Q(e, X e)` -/

/-- Characteristic polynomial `F_X(x) = -g(-x)` of `X = -B` in odd dimension `T.d`. -/
def charpolyX (T : HGM.Triple) : ℝ[X] := -T.delta

theorem charpolyX_eq (T : HGM.Triple) : charpolyX T = -T.g.comp (-X) := rfl

theorem charpolyX_monic (T : HGM.Triple) (hodd : Odd T.d) : (charpolyX T).Monic := by
  have hnu : T.nu = -1 := hodd.neg_one_pow
  rw [Polynomial.Monic, Polynomial.leadingCoeff, charpolyX, Polynomial.natDegree_neg,
    T.delta_natDegree, Polynomial.coeff_neg, T.delta_coeff_top, hnu, neg_neg]

theorem charpolyX_natDegree (T : HGM.Triple) : (charpolyX T).natDegree = T.d := by
  rw [charpolyX, Polynomial.natDegree_neg, T.delta_natDegree]

/-- `T.delta(X) = 0` on `T.ModelSpace` (since `B = -X` and `g(B) = 0`). -/
theorem aeval_delta_X_eq_zero (T : HGM.Triple) :
    Polynomial.aeval T.system.X.toLinearMap T.delta = 0 := by
  have hB : Polynomial.aeval T.system.B.toLinearMap T.g = 0 := by
    rw [← T.model_B_charpoly]
    exact LinearMap.aeval_self_charpoly T.system.B.toLinearMap
  have hX : T.system.B.toLinearMap = -T.system.X.toLinearMap :=
    LinearMap.ext fun w => T.system.B_apply w
  change Polynomial.aeval T.system.X.toLinearMap (T.g.comp (-X)) = 0
  rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, ← hX, hB]

/-- `F_X(X) v = 0` on `T.ModelSpace` for every vector `v`. -/
theorem aeval_charpolyX_eq_zero (T : HGM.Triple) (v : T.ModelSpace) :
    Polynomial.aeval T.system.X.toLinearMap (charpolyX T) v = 0 := by
  rw [charpolyX, map_neg, aeval_delta_X_eq_zero, neg_zero, LinearMap.zero_apply]

/-- Helper: `(L.toLinearMap ^ k) v = (L ^ k) v` for any `LinearEquiv`. -/
theorem linearEquiv_toLinearMap_pow_apply {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (L : V ≃ₗ[R] V) (k : ℕ) (v : V) :
    (L.toLinearMap ^ k) v = (L ^ k) v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ih]; rfl

/-- `X`-invariance of `T.orthogonalForm` for all natural powers `X^k`. -/
theorem orthogonalForm_X_pow (T : HGM.Triple) (k : ℕ) (u v : T.ModelSpace) :
    T.orthogonalForm ((T.system.X ^ k) u) ((T.system.X ^ k) v) = T.orthogonalForm u v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, T.orthogonalForm_X, ih]

/-- `X`-invariance of `T.orthogonalForm` for all integer powers `X^m`. -/
theorem orthogonalForm_X_zpow (T : HGM.Triple) (m : ℤ) (u v : T.ModelSpace) :
    T.orthogonalForm ((T.system.X ^ m) u) ((T.system.X ^ m) v) = T.orthogonalForm u v := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast]; exact orthogonalForm_X_pow T k u v
  · rw [zpow_neg, zpow_natCast]
    have h1 := orthogonalForm_X_pow T k ((T.system.X ^ k)⁻¹ u) ((T.system.X ^ k)⁻¹ v)
    simpa only [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq] using h1.symm

/-- Symmetry of `T.orthogonalForm` in odd dimension. -/
theorem orthogonalForm_symm (T : HGM.Triple) (hodd : Odd T.d) (u v : T.ModelSpace) :
    T.orthogonalForm u v = T.orthogonalForm v u :=
  (T.system.orthogonalForm_symmetric T.modelLaurentCyclic (T.system_sign_odd hodd)).eq u v

/-- Nondegeneracy of `T.orthogonalForm`. -/
theorem orthogonalForm_nondegenerate (T : HGM.Triple) : T.orthogonalForm.Nondegenerate := by
  refine ⟨fun u hu => T.omegaForm_nondegenerate.1 u fun v => ?_,
    fun v hv => T.omegaForm_nondegenerate.2 v fun u => ?_⟩
  · have := hu v; change -T.omegaForm u v = 0 at this; linarith
  · have := hv u; change -T.omegaForm u v = 0 at this; linarith

/-- **Proposition 2.1 (moment expansion, Eq. 2.4)**: for odd `T.d`,
`Q(e, X^k e) = [t^k](1 + W(t))` for every `k : ℕ`. -/
theorem orthogonalForm_e_X_pow (T : HGM.Triple) (hodd : Odd T.d) (k : ℕ) :
    T.orthogonalForm T.e ((T.system.X ^ k) T.e) =
      PowerSeries.coeff k (1 + T.functionSeries) := by
  cases k with
  | zero =>
    rw [pow_zero, LinearEquiv.coe_one, id_eq, T.orthogonalForm_e_e hodd]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_one, T.functionSeries_constantCoeff]
    norm_num
  | succ k =>
    rw [T.orthogonalForm_e_left, HGM.RankOneSystem.μ_apply, HGM.RankOneSystem.h_apply]
    have hprev : T.system.X.symm ((T.system.X ^ (k + 1)) T.e) = (T.system.X ^ k) T.e := by
      rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.symm_apply_apply]
    rw [hprev]
    have hc : ∀ m : ℕ, T.system.c ((T.system.X ^ m) T.e) = PowerSeries.coeff m T.responseSeries := by
      intro m
      have h := congrArg (PowerSeries.coeff m) T.system_response
      rw [HGM.RankOneSystem.coeff_response] at h
      simpa only [T.system_e] using h
    rw [hc (k + 1), hc k]
    rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k), zero_add]
    rw [← T.one_add_X_mul_responseSeries, add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul]

/-- **Eq. (2.5)**: `Q(e, X e) = δ = T.traceDifference` in odd dimension. -/
theorem orthogonalForm_e_X_e (T : HGM.Triple) (hodd : Odd T.d) :
    T.orthogonalForm T.e (T.system.X T.e) = T.traceDifference := by
  have h := orthogonalForm_e_X_pow T hodd 1
  rw [pow_one, map_add, PowerSeries.coeff_one, if_neg one_ne_zero, zero_add,
    T.functionSeries_coeff_one] at h
  exact h

/-- Palindromic symmetry `Q(e, X^{-k} e) = Q(e, X^k e)` in odd dimension. -/
theorem orthogonalForm_e_X_zpow_neg (T : HGM.Triple) (hodd : Odd T.d) (k : ℤ) :
    T.orthogonalForm T.e ((T.system.X ^ (-k)) T.e) =
      T.orthogonalForm T.e ((T.system.X ^ k) T.e) := by
  rw [← orthogonalForm_X_zpow T k, ← LinearEquiv.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
    LinearEquiv.coe_one, id_eq, orthogonalForm_symm T hodd]

/-! ### 2. Cyclic `X`-orbit basis and Lemma 2.2 (Real & Rational Realization) -/

/-- Exact degree-`d` recurrence relation satisfied by `(X^d) v` from `T.delta(X) = 0`. -/
theorem X_pow_d_eq_sum {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : HGM.Triple) (X' : W ≃ₗ[ℝ] W) (e' : W)
    (hann : Polynomial.aeval X'.toLinearMap (charpolyX T) e' = 0) :
    (X' ^ T.d) e' = -(T.nu • ∑ i : Fin T.d, T.delta.coeff i.val • (X' ^ i.val) e') := by
  have hdel : Polynomial.aeval X'.toLinearMap T.delta e' = 0 := by
    rw [charpolyX, map_neg, LinearMap.neg_apply, neg_eq_zero] at hann
    exact hann
  rw [Polynomial.aeval_eq_sum_range' (lt_of_eq_of_lt T.delta_natDegree (Nat.lt_succ_self T.d)),
    LinearMap.coe_sum, Finset.sum_apply, Finset.sum_range_succ] at hdel
  simp only [LinearMap.smul_apply, linearEquiv_toLinearMap_pow_apply, T.delta_coeff_top] at hdel
  have hsum : ∑ x ∈ Finset.range T.d, T.delta.coeff x • (X' ^ x) e' =
      ∑ i : Fin T.d, T.delta.coeff i.val • (X' ^ i.val) e' := by
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hsum] at hdel
  have h1 : T.nu • (X' ^ T.d) e' = -(∑ i : Fin T.d, T.delta.coeff i.val • (X' ^ i.val) e') :=
    eq_neg_of_add_eq_zero_right hdel
  have h2 := congrArg (T.nu • ·) h1
  dsimp only at h2
  rw [smul_smul, ← sq, T.nu_sq, one_smul, smul_neg] at h2
  exact h2

/-- The `X`-orbit `{X^k e : k < d}` spans `T.ModelSpace`. -/
theorem span_X_orbit_eq_top (T : HGM.Triple) :
    Submodule.span ℝ (Set.range fun k : Fin T.d => (T.system.X ^ k.val) T.e) = ⊤ := by
  have hBcyc : Submodule.span ℝ (Set.range fun k : ℕ => (T.system.B.toLinearMap ^ k) T.e) = ⊤ :=
    T.model_cyclic_A_B.2
  have hXcyc : Submodule.span ℝ (Set.range fun k : ℕ => (T.system.X ^ k) T.e) = ⊤ := by
    rw [eq_top_iff, ← hBcyc, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hBk : (T.system.B.toLinearMap ^ k) T.e = (-1 : ℝ) ^ k • (T.system.X ^ k) T.e := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, pow_succ' T.system.X, LinearEquiv.mul_apply,
          pow_succ', mul_smul]
        change (-1 : ℝ) ^ k • (-T.system.X _) = (-1 : ℝ) • ((-1 : ℝ) ^ k • T.system.X _)
        rw [neg_one_smul, smul_neg]
    dsimp only; rw [hBk]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let S := Submodule.span ℝ (Set.range fun k : Fin T.d => (T.system.X ^ k.val) T.e)
  have hX_stable : ∀ v ∈ S, T.system.X v ∈ S := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨k, rfl⟩
      have hpow : T.system.X ((T.system.X ^ k.val) T.e) = (T.system.X ^ (k.val + 1)) T.e := by
        rw [pow_succ', LinearEquiv.mul_apply]
      rw [hpow]
      by_cases hlt : k.val + 1 < T.d
      · exact Submodule.subset_span ⟨⟨k.val + 1, hlt⟩, rfl⟩
      · have hkd : k.val + 1 = T.d := by omega
        rw [hkd, X_pow_d_eq_sum T T.system.X T.e (aeval_charpolyX_eq_zero T T.e)]
        exact S.neg_mem (S.smul_mem _ (S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)))
    · rw [map_zero]; exact S.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact S.add_mem hx hy
    · intro a x _ hx; rw [map_smul]; exact S.smul_mem a hx
  rw [eq_top_iff, ← hXcyc, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  dsimp only
  induction k with
  | zero => exact Submodule.subset_span ⟨⟨0, T.dimension_pos⟩, by simp⟩
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply]
    exact hX_stable _ ih

/-- The canonical cyclic `X`-orbit basis `{X^k e : k < d}` of `T.ModelSpace`. -/
def orbitBasis (T : HGM.Triple) : Module.Basis (Fin T.d) ℝ T.ModelSpace :=
  basisOfTopLeSpanOfCardEqFinrank (fun k : Fin T.d => (T.system.X ^ k.val) T.e)
    (by rw [span_X_orbit_eq_top])
    (by rw [Fintype.card_fin, T.model_finrank])

@[simp] theorem orbitBasis_apply (T : HGM.Triple) (k : Fin T.d) :
    orbitBasis T k = (T.system.X ^ k.val) T.e := by
  simp [orbitBasis]

/-- **Proposition 2.1 (uniqueness of `Q`)**: any `X`-invariant bilinear form on `T.ModelSpace`
satisfying `B e z = μ(z)` for all `z` equals `T.orthogonalForm`. -/
theorem orthogonalForm_unique (T : HGM.Triple) (B : LinearMap.BilinForm ℝ T.ModelSpace)
    (hX : ∀ u v, B (T.system.X u) (T.system.X v) = B u v)
    (he : ∀ z, B T.e z = T.system.μ z) :
    B = T.orthogonalForm := by
  ext u v
  have hu : u ∈ Submodule.span ℝ (Set.range fun k : Fin T.d => (T.system.X ^ k.val) T.e) := by
    rw [span_X_orbit_eq_top]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨k, rfl⟩
    have hpow : ∀ m : ℕ, ∀ w : T.ModelSpace,
        B ((T.system.X ^ m) T.e) w = T.orthogonalForm ((T.system.X ^ m) T.e) w := by
      intro m
      induction m with
      | zero =>
        intro w
        rw [pow_zero, LinearEquiv.coe_one, id_eq, he, T.orthogonalForm_e_left]
      | succ m ih =>
        intro w
        rw [pow_succ', LinearEquiv.mul_apply]
        calc B (T.system.X ((T.system.X ^ m) T.e)) w
            = B (T.system.X ((T.system.X ^ m) T.e)) (T.system.X (T.system.X.symm w)) := by
              rw [LinearEquiv.apply_symm_apply]
          _ = B ((T.system.X ^ m) T.e) (T.system.X.symm w) := hX _ _
          _ = T.orthogonalForm ((T.system.X ^ m) T.e) (T.system.X.symm w) := ih _
          _ = T.orthogonalForm (T.system.X ((T.system.X ^ m) T.e)) (T.system.X (T.system.X.symm w)) :=
              (T.orthogonalForm_X _ _).symm
          _ = T.orthogonalForm (T.system.X ((T.system.X ^ m) T.e)) w := by
              rw [LinearEquiv.apply_symm_apply]
    exact hpow k.val v
  · simp
  · intro x y _ _ hx hy; simp [hx, hy]
  · intro a x _ hx; simp [hx]

/-- **Lemma 2.2 (Real realization)**: Any real quadratic space `(W, Q')` with symmetric `X'`-invariant
bilinear form `Q'`, vector `e'` annihilated by `F_X(X')`, and moment series matching `1 + W(t)`
admits an injective isometric embedding `realizationMap : T.ModelSpace →ₗ[ℝ] W` sending `X^k e ↦ (X')^k e'`
and intertwining `(X, U, J, A, B)` with `(X', U', J', A', B')`! -/
def realizationMap {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : HGM.Triple) (X' : W ≃ₗ[ℝ] W) (e' : W) : T.ModelSpace →ₗ[ℝ] W :=
  (orbitBasis T).constr ℝ (fun k : Fin T.d => (X' ^ k.val) e')

theorem realizationMap_e {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : HGM.Triple) (X' : W ≃ₗ[ℝ] W) (e' : W) :
    realizationMap T X' e' T.e = e' := by
  have h := (orbitBasis T).constr_basis ℝ (fun k : Fin T.d => (X' ^ k.val) e') ⟨0, T.dimension_pos⟩
  simpa [realizationMap] using h

theorem realizationMap_X_pow_e {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : HGM.Triple) (X' : W ≃ₗ[ℝ] W) (e' : W)
    (hann : Polynomial.aeval X'.toLinearMap (charpolyX T) e' = 0) (k : ℕ) :
    realizationMap T X' e' ((T.system.X ^ k) T.e) = (X' ^ k) e' := by
  have hX_comm : ∀ v : T.ModelSpace,
      realizationMap T X' e' (T.system.X v) = X' (realizationMap T X' e' v) := by
    have hEq : (realizationMap T X' e').comp T.system.X.toLinearMap =
        X'.toLinearMap.comp (realizationMap T X' e') := by
      apply (orbitBasis T).ext
      intro j
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, orbitBasis_apply]
      have hL : T.system.X ((T.system.X ^ j.val) T.e) = (T.system.X ^ (j.val + 1)) T.e := by
        rw [pow_succ', LinearEquiv.mul_apply]
      have hR : realizationMap T X' e' ((T.system.X ^ j.val) T.e) = (X' ^ j.val) e' := by
        simpa [realizationMap] using
          (orbitBasis T).constr_basis ℝ (fun i : Fin T.d => (X' ^ i.val) e') j
      rw [hL, hR, ← LinearEquiv.mul_apply, ← pow_succ']
      by_cases hlt : j.val + 1 < T.d
      · simpa [realizationMap] using
          (orbitBasis T).constr_basis ℝ (fun i : Fin T.d => (X' ^ i.val) e') ⟨j.val + 1, hlt⟩
      · have hjd : j.val + 1 = T.d := by omega
        rw [hjd, X_pow_d_eq_sum T T.system.X T.e (aeval_charpolyX_eq_zero T T.e),
          X_pow_d_eq_sum T X' e' hann]
        simp only [map_neg, map_smul, map_sum]
        congr 2
        apply Finset.sum_congr rfl; intro i _
        congr 1
        simpa [realizationMap] using
          (orbitBasis T).constr_basis ℝ (fun m : Fin T.d => (X' ^ m.val) e') i
    intro v
    exact congrArg (fun L : T.ModelSpace →ₗ[ℝ] W => L v) hEq
  induction k with
  | zero => simpa using realizationMap_e T X' e'
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply, hX_comm, ih, ← LinearEquiv.mul_apply, ← pow_succ']

theorem realizationMap_X {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : HGM.Triple) (X' : W ≃ₗ[ℝ] W) (e' : W)
    (hann : Polynomial.aeval X'.toLinearMap (charpolyX T) e' = 0) (v : T.ModelSpace) :
    realizationMap T X' e' (T.system.X v) = X' (realizationMap T X' e' v) := by
  have hEq : (realizationMap T X' e').comp T.system.X.toLinearMap =
      X'.toLinearMap.comp (realizationMap T X' e') := by
    apply (orbitBasis T).ext
    intro j
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, orbitBasis_apply]
    rw [← LinearEquiv.mul_apply, ← pow_succ', realizationMap_X_pow_e T X' e' hann (j.val + 1),
      realizationMap_X_pow_e T X' e' hann j.val, pow_succ', LinearEquiv.mul_apply]
  exact congrArg (fun L : T.ModelSpace →ₗ[ℝ] W => L v) hEq

theorem realizationMap_isometry {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : HGM.Triple) (hodd : Odd T.d) (Q' : LinearMap.BilinForm ℝ W) (hQ' : Q'.IsSymm)
    (X' : W ≃ₗ[ℝ] W) (hX' : ∀ u v, Q' (X' u) (X' v) = Q' u v) (e' : W)
    (hann : Polynomial.aeval X'.toLinearMap (charpolyX T) e' = 0)
    (hmom : ∀ k : ℕ, Q' e' ((X' ^ k) e') = PowerSeries.coeff k (1 + T.functionSeries))
    (u v : T.ModelSpace) :
    Q' (realizationMap T X' e' u) (realizationMap T X' e' v) = T.orthogonalForm u v := by
  have hX'pow : ∀ (m : ℕ) (a b : W), Q' ((X' ^ m) a) ((X' ^ m) b) = Q' a b := by
    intro m; induction m with
    | zero => intro a b; simp
    | succ m ih => intro a b; rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, hX', ih]
  have hbasis : ∀ i j : Fin T.d,
      Q' (realizationMap T X' e' (orbitBasis T i)) (realizationMap T X' e' (orbitBasis T j)) =
        T.orthogonalForm (orbitBasis T i) (orbitBasis T j) := by
    intro i j
    rw [orbitBasis_apply, orbitBasis_apply, realizationMap_X_pow_e T X' e' hann i.val,
      realizationMap_X_pow_e T X' e' hann j.val]
    rcases le_total i.val j.val with hij | hji
    · have hsub : j.val = i.val + (j.val - i.val) := (Nat.add_sub_of_le hij).symm
      rw [hsub, pow_add, LinearEquiv.mul_apply, pow_add, LinearEquiv.mul_apply,
        hX'pow, orthogonalForm_X_pow, hmom, orthogonalForm_e_X_pow T hodd]
    · have hsub : i.val = j.val + (i.val - j.val) := (Nat.add_sub_of_le hji).symm
      rw [hQ'.eq, orthogonalForm_symm T hodd, hsub, pow_add, LinearEquiv.mul_apply,
        pow_add, LinearEquiv.mul_apply, hX'pow, orthogonalForm_X_pow, hmom,
        orthogonalForm_e_X_pow T hodd]
  -- Extend from `orbitBasis T` by bilinearity!
  let Φ₁ : LinearMap.BilinForm ℝ T.ModelSpace :=
    Q'.comp (realizationMap T X' e') (realizationMap T X' e')
  have hEq : Φ₁ = T.orthogonalForm := by
    apply LinearMap.ext; intro a
    apply LinearMap.ext; intro b
    rw [← (orbitBasis T).sum_repr a, ← (orbitBasis T).sum_repr b]
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _
    congr 1
    apply Finset.sum_congr rfl; intro j _
    congr 1
    exact hbasis j i
  exact congrArg (fun B : LinearMap.BilinForm ℝ T.ModelSpace => B u v) hEq

theorem realizationMap_injective {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : HGM.Triple) (hodd : Odd T.d) (Q' : LinearMap.BilinForm ℝ W) (hQ' : Q'.IsSymm)
    (X' : W ≃ₗ[ℝ] W) (hX' : ∀ u v, Q' (X' u) (X' v) = Q' u v) (e' : W)
    (hann : Polynomial.aeval X'.toLinearMap (charpolyX T) e' = 0)
    (hmom : ∀ k : ℕ, Q' e' ((X' ^ k) e') = PowerSeries.coeff k (1 + T.functionSeries)) :
    Function.Injective (realizationMap T X' e') := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  apply (orthogonalForm_nondegenerate T).1 u
  intro v
  rw [← realizationMap_isometry T hodd Q' hQ' X' hX' e' hann hmom u v, hu, map_zero,
    LinearMap.zero_apply]

theorem realizationMap_U {W : Type*} [AddCommGroup W] [Module ℝ W]
    (T : HGM.Triple) (hodd : Odd T.d) (Q' : LinearMap.BilinForm ℝ W) (hQ' : Q'.IsSymm)
    (X' : W ≃ₗ[ℝ] W) (hX' : ∀ u v, Q' (X' u) (X' v) = Q' u v) (e' : W)
    (hann : Polynomial.aeval X'.toLinearMap (charpolyX T) e' = 0)
    (hmom : ∀ k : ℕ, Q' e' ((X' ^ k) e') = PowerSeries.coeff k (1 + T.functionSeries))
    (v : T.ModelSpace) :
    realizationMap T X' e' (T.system.U v) =
      realizationMap T X' e' v - Q' (realizationMap T X' e' v) e' • e' := by
  have hU : T.system.U v = v - (T.orthogonalForm v T.e) • T.e :=
    T.system.U_reflection T.modelLaurentCyclic (T.system_sign_odd hodd) v
  rw [hU, map_sub, map_smul, realizationMap_e,
    ← realizationMap_isometry T hodd Q' hQ' X' hX' e' hann hmom v T.e, realizationMap_e]

/-! ### 3. Automatic Lorentzian signature from any ambient Lorentz embedding -/

/-- Fresh type wrapper to equip a negative-definite subspace with `-Q` as an inner product
without conflicting with any ambient `NormedAddCommGroup` instance. -/
private structure NegInnerWrap (V : Type*) where
  val : V

/-- If `T.ModelSpace` embeds isometrically into a standard Lorentz space `(ℝ × EuclideanSpace ℝ (Fin M))`,
then `T.HasLorentzSignature 1` (signature `(1, T.d - 1)`)! -/
theorem hasLorentzSignature_of_lorentz_embedding {M : ℕ}
    (T : HGM.Triple) (hodd : Odd T.d)
    (ι : T.ModelSpace →ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin M)))
    (hisom : ∀ u v, HGM.Lorentz.pairing (ι u) (ι v) = T.orthogonalForm u v) :
    T.HasLorentzSignature 1 := by
  -- Let `H = {v : T.ModelSpace | Q(e, v) = 0}`. Since `Q(e, e) = 2 > 0`, `H` is negative definite!
  have hee : T.orthogonalForm T.e T.e = 2 := T.orthogonalForm_e_e hodd
  have hH_neg : ∀ v : T.ModelSpace, T.orthogonalForm T.e v = 0 → v ≠ 0 →
      T.orthogonalForm v v < 0 := by
    intro v hv hne
    have hιe_sq : (ι T.e).1 ^ 2 - ‖(ι T.e).2‖ ^ 2 = 2 := by
      have h := hisom T.e T.e
      rw [hee] at h
      simpa [HGM.Lorentz.pairing, real_inner_self_eq_norm_sq, sq] using h
    have hιe1_ne : (ι T.e).1 ≠ 0 := fun h0 => by nlinarith [sq_nonneg ‖(ι T.e).2‖]
    have hι_inj : Function.Injective ι := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      apply (orthogonalForm_nondegenerate T).1 u; intro w
      rw [← hisom u w, hu]; simp [HGM.Lorentz.pairing]
    have hιv_ne : ι v ≠ 0 := fun h0 => hne (hι_inj (by rw [h0, map_zero]))
    have horth : (ι T.e).1 * (ι v).1 = inner ℝ (ι T.e).2 (ι v).2 := by
      have h := hisom T.e v
      rw [hv] at h
      dsimp only [HGM.Lorentz.pairing] at h
      linarith
    have hcs := abs_real_inner_le_norm (ι T.e).2 (ι v).2
    have hsq_le : ((ι T.e).1 * (ι v).1) ^ 2 ≤ (‖(ι T.e).2‖ * ‖(ι v).2‖) ^ 2 := by
      rw [horth, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hιv_sq : T.orthogonalForm v v = (ι v).1 ^ 2 - ‖(ι v).2‖ ^ 2 := by
      rw [← hisom v v]
      simp [HGM.Lorentz.pairing, sq]
    rw [hιv_sq]
    have h2v : ‖(ι v).2‖ ≠ 0 := by
      intro h0
      have hv2 : (ι v).2 = 0 := norm_eq_zero.mp h0
      have hv1 : (ι v).1 = 0 := by
        rw [hv2, inner_zero_right] at horth
        exact (mul_eq_zero.mp horth).resolve_left hιe1_ne
      exact hιv_ne (Prod.ext hv1 hv2)
    have hnorm_pos : 0 < ‖(ι v).2‖ ^ 2 := sq_pos_of_ne_zero h2v
    -- `(e1^2) * (v1^2 - ‖v2‖^2) ≤ (‖e2‖^2 - e1^2) * ‖v2‖^2 = -2 ‖v2‖^2 < 0`!
    have hmul_neg : (ι T.e).1 ^ 2 * ((ι v).1 ^ 2 - ‖(ι v).2‖ ^ 2) < 0 := by nlinarith
    nlinarith [sq_pos_of_ne_zero hιe1_ne]
  -- Define the `(T.d - 1)`-dimensional subspace `H = ker (Q(e, ·))` with positive-definite inner product `-Q`!
  let H : Submodule ℝ T.ModelSpace := LinearMap.ker (T.orthogonalForm T.e)
  have hdimH : Module.finrank ℝ H = T.d - 1 := by
    have hr := LinearMap.finrank_range_add_finrank_ker (T.orthogonalForm T.e)
    have hne : LinearMap.range (T.orthogonalForm T.e) = ⊤ := by
      rw [eq_top_iff]
      intro r _
      exact ⟨(r / 2) • T.e, by rw [map_smul, smul_eq_mul, hee]; ring⟩
    rw [hne, finrank_top, Module.finrank_self, T.model_finrank] at hr
    change 1 + Module.finrank ℝ H = T.d at hr
    have := T.dimension_pos; omega
  -- Wrap `H` in a fresh type without preexisting norm so `InnerProductSpace.ofCore` has no diamond!
  let HW := NegInnerWrap H
  letI : AddCommGroup HW :=
    { add := fun a b => ⟨a.val + b.val⟩
      zero := ⟨0⟩
      neg := fun a => ⟨-a.val⟩
      sub := fun a b => ⟨a.val - b.val⟩
      sub_eq_add_neg := fun a b => congrArg NegInnerWrap.mk (sub_eq_add_neg _ _)
      add_assoc := fun a b c => congrArg NegInnerWrap.mk (add_assoc _ _ _)
      zero_add := fun a => congrArg NegInnerWrap.mk (zero_add _)
      add_zero := fun a => congrArg NegInnerWrap.mk (add_zero _)
      nsmul := fun n a => ⟨n • a.val⟩
      nsmul_zero := fun a => congrArg NegInnerWrap.mk (zero_nsmul _)
      nsmul_succ := fun n a => congrArg NegInnerWrap.mk (succ_nsmul _ _)
      zsmul := fun n a => ⟨n • a.val⟩
      zsmul_zero' := fun a => congrArg NegInnerWrap.mk (zero_zsmul _)
      zsmul_succ' := fun n a => congrArg NegInnerWrap.mk (SubNegMonoid.zsmul_succ' n a.val)
      zsmul_neg' := fun n a => congrArg NegInnerWrap.mk (SubNegMonoid.zsmul_neg' n a.val)
      neg_add_cancel := fun a => congrArg NegInnerWrap.mk (neg_add_cancel _)
      add_comm := fun a b => congrArg NegInnerWrap.mk (add_comm _ _) }
  letI : Module ℝ HW :=
    { smul := fun r a => ⟨r • a.val⟩
      one_smul := fun a => congrArg NegInnerWrap.mk (one_smul ℝ _)
      mul_smul := fun r s a => congrArg NegInnerWrap.mk (mul_smul r s _)
      smul_zero := fun r => congrArg NegInnerWrap.mk (smul_zero r)
      smul_add := fun r a b => congrArg NegInnerWrap.mk (smul_add r _ _)
      add_smul := fun r s a => congrArg NegInnerWrap.mk (add_smul r s _)
      zero_smul := fun a => congrArg NegInnerWrap.mk (zero_smul ℝ _) }
  let eHW : H ≃ₗ[ℝ] HW :=
    { toFun := NegInnerWrap.mk, invFun := NegInnerWrap.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hdimHW : Module.finrank ℝ HW = T.d - 1 := (eHW.symm.finrank_eq).trans hdimH
  haveI : FiniteDimensional ℝ HW := eHW.finiteDimensional
  let coreH : InnerProductSpace.Core ℝ HW :=
    { inner := fun x y => -T.orthogonalForm x.val.val y.val.val
      conj_inner_symm := fun x y => by
        simp only [RCLike.conj_to_real]
        exact congrArg Neg.neg (orthogonalForm_symm T hodd y.val.val x.val.val)
      re_inner_nonneg := fun x => by
        simp only [RCLike.re_to_real]
        by_cases hx : x.val.val = 0
        · simp [hx]
        · linarith [hH_neg x.val.val x.val.property hx]
      add_left := fun x y z => by
        change -T.orthogonalForm (x.val.val + y.val.val) z.val.val = _
        simp [map_add]; ring
      smul_left := fun x y r => by
        change -T.orthogonalForm (r • x.val.val) y.val.val = _
        simp [map_smul]
      definite := fun x hx => by
        rcases x with ⟨⟨xv, xp⟩⟩
        congr 1; apply Subtype.ext
        by_contra hne
        have := hH_neg xv xp hne
        linarith }
  letI : NormedAddCommGroup HW := coreH.toNormedAddCommGroup
  letI : InnerProductSpace ℝ HW := InnerProductSpace.ofCore coreH.toCore
  let bH : OrthonormalBasis (Fin (T.d - 1)) ℝ HW := stdOrthonormalBasis ℝ HW |>.reindex (finCongr hdimHW)
  -- Assemble the Lorentz equivalence `F : T.ModelSpace ≃ₗ[ℝ] (ℝ × T.LorentzSpatial)`!
  let timeCoord : T.ModelSpace →ₗ[ℝ] ℝ := (1 / Real.sqrt 2) • T.orthogonalForm T.e
  let projH : T.ModelSpace →ₗ[ℝ] H :=
    { toFun := fun v => ⟨v - (T.orthogonalForm T.e v / 2) • T.e, by
        change T.orthogonalForm T.e (v - (T.orthogonalForm T.e v / 2) • T.e) = 0
        rw [map_sub, map_smul, smul_eq_mul, hee]; ring⟩
      map_add' := fun u v => by
        apply Subtype.ext; simp only [Submodule.coe_add, map_add, add_div, add_smul]; abel
      map_smul' := fun r v => by
        apply Subtype.ext
        simp only [SetLike.val_smul, map_smul, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub,
          RingHom.id_apply] }
  let F_lin : T.ModelSpace →ₗ[ℝ] (ℝ × T.LorentzSpatial) :=
    LinearMap.prod timeCoord (bH.repr.toLinearMap.comp (eHW.toLinearMap.comp projH))
  have hF_isom : ∀ u v : T.ModelSpace,
      T.orthogonalForm u v = 1 * HGM.Lorentz.pairing (F_lin u) (F_lin v) := by
    intro u v
    rw [one_mul]
    have hdecomp : ∀ w : T.ModelSpace,
        w = (T.orthogonalForm T.e w / 2) • T.e + (projH w).val := fun w => by
      change w = (T.orthogonalForm T.e w / 2) • T.e + (w - (T.orthogonalForm T.e w / 2) • T.e)
      abel
    have hQ_split : T.orthogonalForm u v =
        T.orthogonalForm T.e u * T.orthogonalForm T.e v / 2 +
          T.orthogonalForm (projH u).val (projH v).val := by
      have h1 : T.orthogonalForm T.e (projH v).val = 0 := (projH v).property
      have h2 : T.orthogonalForm (projH u).val T.e = 0 := by
        rw [orthogonalForm_symm T hodd]; exact (projH u).property
      conv_lhs => rw [hdecomp u, hdecomp v]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hee, h1, h2]
      ring
    have hinner : inner ℝ (F_lin u).2 (F_lin v).2 = -T.orthogonalForm (projH u).val (projH v).val := by
      change inner ℝ (bH.repr (eHW (projH u))) (bH.repr (eHW (projH v))) = _
      rw [bH.repr.inner_map_map]; rfl
    rw [hQ_split]
    dsimp only [HGM.Lorentz.pairing]
    rw [hinner]
    change T.orthogonalForm T.e u * T.orthogonalForm T.e v / 2 + T.orthogonalForm (projH u).val (projH v).val =
      (1 / Real.sqrt 2 * T.orthogonalForm T.e u) * (1 / Real.sqrt 2 * T.orthogonalForm T.e v) -
        (-T.orthogonalForm (projH u).val (projH v).val)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    rw [hsq2]; ring
  have hF_inj : Function.Injective F_lin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply (orthogonalForm_nondegenerate T).1 u; intro v
    rw [hF_isom u v, hu]; simp [HGM.Lorentz.pairing]
  have hdim_eq : Module.finrank ℝ T.ModelSpace = Module.finrank ℝ (ℝ × T.LorentzSpatial) := by
    rw [T.model_finrank, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin]
    have := T.dimension_pos; omega
  let F : T.ModelSpace ≃ₗ[ℝ] (ℝ × T.LorentzSpatial) :=
    LinearEquiv.ofInjective F_lin hF_inj |>.trans
      (LinearEquiv.ofTop _ (Submodule.eq_top_of_finrank_eq
        ((LinearMap.finrank_range_of_inj hF_inj).trans hdim_eq)))
  exact ⟨F, fun u v => hF_isom u v⟩

/-! ### 4. Proposition 2.3 (Zariski density) and Lemma 2.4 (Free-product thinness) -/

/-- The symplectic and orthogonal complex isometry groups of `±T.complexOmega` coincide as sets
of complex linear automorphisms. -/
theorem orthogonalGroup_neg_complexOmega_eq (T : HGM.Triple) :
    HGM.OrthogonalGeneration.orthogonalGroup (-T.complexOmega) =
      HGM.SymplecticGeneration.symplecticGroup T.complexOmega := by
  ext g
  change (∀ u v, (-T.complexOmega) (g u) (g v) = (-T.complexOmega) u v) ↔
    (∀ u v, T.complexOmega (g u) (g v) = T.complexOmega u v)
  simp only [LinearMap.neg_apply, neg_inj]

/-- **Proposition 2.3 (`prop:density`)**: for odd `T.d` with `|δ| > 2`, the monodromy group
`Γ(f, g)` is Zariski dense in `O(Q)`. -/
theorem zariski_dense_of_abs_delta_gt_two (T : HGM.Triple) (hodd : Odd T.d)
    (hδ : 2 < |T.traceDifference|) :
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ :=
  T.model_density_odd_Q hodd hδ

/-- **Indefiniteness of `integralOrthogonalForm` from `|δ| > 2`**: `e` has norm `2 > 0`, while
`2 • (X e) - δ • e` has norm `8 - 2 δ^2 < 0`! -/
theorem integralOrthogonalForm_indefinite_of_abs_delta_gt_two
    (T : HGM.Triple) (hodd : Odd T.d) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hδ : 2 < |T.traceDifference|) :
    (∃ x : T.rationalStates, 0 < T.integralOrthogonalForm P Q hP hQ x x) ∧
    (∃ y : T.rationalStates, T.integralOrthogonalForm P Q hP hQ y y < 0) := by
  let Pq := P.map (Int.castRingHom ℚ)
  let Qq := Q.map (Int.castRingHom ℚ)
  have hPq : Pq.map (Rat.castHom ℝ) = T.p.poly := (HGM.Triple.intPolynomial_map_rat_real P).trans hP
  have hQq : Qq.map (Rat.castHom ℝ) = T.q.poly := (HGM.Triple.intPolynomial_map_rat_real Q).trans hQ
  let e_rat : T.rationalStates := T.rationalSeed P Q hP hQ
  have he_pos : 0 < T.integralOrthogonalForm P Q hP hQ e_rat e_rat := by
    have hR : (T.integralOrthogonalForm P Q hP hQ e_rat e_rat : ℝ) = 2 := by
      rw [T.integralOrthogonalForm_cast, T.rationalSeed_coe, T.orthogonalForm_e_e hodd]
    exact_mod_cast (show (0 : ℝ) < (T.integralOrthogonalForm P Q hP hQ e_rat e_rat : ℝ) by linarith)
  -- `X e = -B e` is rational!
  have hBe_rat : T.system.B T.e ∈ T.rationalStates := by
    have hBmem : T.system.B ∈ T.modelGeneratedGroup := Subgroup.subset_closure (by simp)
    exact T.modelGroup_preserves_rational Pq Qq hPq hQq T.system.B hBmem e_rat.property
  let Xe_rat : T.rationalStates := ⟨T.system.X T.e, by
    have hneg : T.system.X T.e = -(T.system.B T.e) := by
      change T.system.X T.e = -(-T.system.X T.e); simp
    rw [hneg]; exact T.rationalStates.neg_mem hBe_rat⟩
  let dQ : ℚ := T.integralOrthogonalForm P Q hP hQ e_rat Xe_rat
  have hdQ_cast : (dQ : ℝ) = T.traceDifference := by
    rw [T.integralOrthogonalForm_cast]
    exact orthogonalForm_e_X_e T hodd
  let y_rat : T.rationalStates := (2 : ℚ) • Xe_rat - dQ • e_rat
  have hy_neg : T.integralOrthogonalForm P Q hP hQ y_rat y_rat < 0 := by
    have hR : (T.integralOrthogonalForm P Q hP hQ y_rat y_rat : ℝ) =
        8 - 2 * T.traceDifference ^ 2 := by
      rw [T.integralOrthogonalForm_cast]
      have hy_coe : (y_rat : T.ModelSpace) = (2 : ℝ) • T.system.X T.e - T.traceDifference • T.e := by
        change ((2 : ℚ) : ℝ) • T.system.X T.e - (dQ : ℝ) • T.e = _
        rw [hdQ_cast]; norm_num
      have h1 : T.orthogonalForm (T.system.X T.e) (T.system.X T.e) = 2 := by
        rw [T.orthogonalForm_X, T.orthogonalForm_e_e hodd]
      have h2 : T.orthogonalForm T.e (T.system.X T.e) = T.traceDifference :=
        orthogonalForm_e_X_e T hodd
      have h3 : T.orthogonalForm (T.system.X T.e) T.e = T.traceDifference := by
        rw [orthogonalForm_symm T hodd]; exact h2
      have h4 : T.orthogonalForm T.e T.e = 2 := T.orthogonalForm_e_e hodd
      simp only [hy_coe, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, h1, h2, h3, h4]
      ring
    have hsq : 4 < T.traceDifference ^ 2 := by
      have h1 := pow_lt_pow_left₀ hδ (by norm_num) (by norm_num : 2 ≠ 0)
      rw [sq_abs] at h1; linarith
    exact_mod_cast (show (T.integralOrthogonalForm P Q hP hQ y_rat y_rat : ℝ) < 0 by linarith)
  exact ⟨⟨e_rat, he_pos⟩, ⟨y_rat, hy_neg⟩⟩

/-- **Lemma 2.4 (`lem:free-product-thin`)**: for every odd `n = T.d ≥ 5` integral triple with
`|δ| > 2` and projective free-product generators `IsFreePair (projectiveAction U) (projectiveAction B)`,
the companion monodromy group is Zariski dense in `O(Q)` and **thin**! -/
theorem thin_of_projective_free_product
    (T : HGM.Triple) (hodd : Odd T.d) (hd5 : 5 ≤ T.d)
    (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hδ : 2 < |T.traceDifference|)
    (hfree : HGM.PingPong.IsFreePair (HGM.PingPong.projectiveAction T.system.U)
      (HGM.PingPong.projectiveAction T.system.B)) :
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  have hdense := zariski_dense_of_abs_delta_gt_two T hodd hδ
  refine ⟨hdense, ?_⟩
  let Pq := P.map (Int.castRingHom ℚ)
  let Qq := Q.map (Int.castRingHom ℚ)
  have hPq : Pq.map (Rat.castHom ℝ) = T.p.poly := (HGM.Triple.intPolynomial_map_rat_real P).trans hP
  have hQq : Qq.map (Rat.castHom ℝ) = T.q.poly := (HGM.Triple.intPolynomial_map_rat_real Q).trans hQ
  -- Step 1: Meyer's theorem gives a nonzero rational isotropic vector `u`!
  have hsymm : (T.integralOrthogonalForm P Q hP hQ).IsSymm := by
    constructor; intro a b
    have h1 := (T.rationalOmegaForm_symmetric Pq Qq hPq hQq hodd).eq a b
    change -T.integralOmegaForm P Q hP hQ a b = -T.integralOmegaForm P Q hP hQ b a
    exact congrArg Neg.neg h1
  have hnd : (T.integralOrthogonalForm P Q hP hQ).Nondegenerate := by
    have hndO := T.rationalOmegaForm_nondegenerate Pq Qq hPq hQq
    refine ⟨fun a ha => hndO.1 a fun b => ?_, fun b hb => hndO.2 b fun a => ?_⟩
    · have := ha b; change -(T.rationalOmegaForm Pq Qq hPq hQq a b) = 0 at this; linarith
    · have := hb a; change -(T.rationalOmegaForm Pq Qq hPq hQq a b) = 0 at this; linarith
  have hdim5 : 5 ≤ Module.finrank ℚ T.rationalStates := by
    rw [T.rationalStates_finrank Qq hQq]; exact hd5
  obtain ⟨hpos, hneg⟩ := integralOrthogonalForm_indefinite_of_abs_delta_gt_two T hodd P Q hP hQ hδ
  obtain ⟨u, hu, hisoQ⟩ := HGM.Core.Meyer.meyer_isotropic
    (T.integralOrthogonalForm P Q hP hQ) hsymm hnd hdim5 hpos hneg
  have hisoO : T.integralOmegaForm P Q hP hQ u u = 0 := by
    change -T.integralOmegaForm P Q hP hQ u u = 0 at hisoQ; linarith
  -- Step 2: Projective free product rules out `ℤ²` in `T.modelGeneratedGroup`!
  have hno := T.model_no_zTwo_of_projective_isFreePair hfree
  -- Step 3: Conclude infinite index and `CompanionCoordinates.Thin`!
  have hidx := T.model_orthogonal_integral_index_eq_zero_of_isotropic P Q hP hQ hodd (by omega)
    u hu hisoO hno
  have hdenseS : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.SymplecticGeneration.symplecticGroup T.complexOmega :=
    hdense.trans (orthogonalGroup_neg_complexOmega_eq T)
  exact (HGM.CompanionCoordinates.thin_iff_modelThin T P Q hP hQ).mpr
    ((T.modelThin_iff_integral_index_eq_zero P Q hP hQ hdenseS).mpr hidx)

/-! ### 5. Lattice-transfer thinness bridge for Coxeter escape (§3) and Vinberg cusps (§5) -/

/-- **Rational lattice-transfer thinness bridge**: if `Φ : T.rationalStates ≃ₗ[ℚ] V_Q` is a rational
isometry to `(V_Q, Q_Q)`, `Λ'` is any full finitely generated `ℤ`-lattice in `V_Q`, and the
conjugated monodromy group `Γ'` lies in `HGM.integralFormGroup Q_Q Λ'` with infinite index
(`Γ'.index = 0`), then `HGM.CompanionCoordinates.Thin T P Q hP hQ`! -/
theorem thin_of_rational_isometry_index_eq_zero
    {V_Q : Type*} [AddCommGroup V_Q] [Module ℚ V_Q]
    (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hdense : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ)
    (Q_Q : LinearMap.BilinForm ℚ V_Q)
    (Φ : T.rationalStates ≃ₗ[ℚ] V_Q)
    (hΦ : ∀ u v : T.rationalStates, Q_Q (Φ u) (Φ v) = T.integralOrthogonalForm P Q hP hQ u v)
    (Λ' : Submodule ℤ V_Q) (hfg' : Λ'.FG) (hspan' : Submodule.span ℚ (Λ' : Set V_Q) = ⊤)
    (hstab : ∀ g : T.modelGeneratedGroup,
      (HGM.linearAutConj Φ) (T.rationalModelHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
        ((HGM.Triple.intPolynomial_map_rat_real P).trans hP)
        ((HGM.Triple.intPolynomial_map_rat_real Q).trans hQ) g) ∈ HGM.integralFormGroup Q_Q Λ')
    (hidx : (MonoidHom.range
      { toFun := fun g : T.modelGeneratedGroup =>
          ⟨(HGM.linearAutConj Φ) (T.rationalModelHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
            ((HGM.Triple.intPolynomial_map_rat_real P).trans hP)
            ((HGM.Triple.intPolynomial_map_rat_real Q).trans hQ) g), hstab g⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun g h => Subtype.ext (by simp) }).index = 0) :
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  let Pq := P.map (Int.castRingHom ℚ)
  let Qq := Q.map (Int.castRingHom ℚ)
  have hPq : Pq.map (Rat.castHom ℝ) = T.p.poly := (HGM.Triple.intPolynomial_map_rat_real P).trans hP
  have hQq : Qq.map (Rat.castHom ℝ) = T.q.poly := (HGM.Triple.intPolynomial_map_rat_real Q).trans hQ
  -- Pull `Λ'` back along `Φ` to a full finitely generated lattice `Λ₀` in `T.rationalStates`!
  let ΦZ : T.rationalStates ≃ₗ[ℤ] V_Q := Φ.restrictScalars ℤ
  let Λ₀ : Submodule ℤ T.rationalStates := Λ'.comap ΦZ.toLinearMap
  have hΛ₀_eq : Λ₀ = Λ'.map ΦZ.symm.toLinearMap := by
    ext x; simp [Λ₀, ΦZ]
  have hfg₀ : Λ₀.FG := hΛ₀_eq ▸ hfg'.map ΦZ.symm.toLinearMap
  have hspan₀ : Submodule.span ℚ (Λ₀ : Set T.rationalStates) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hmem : Φ x ∈ Submodule.span ℚ (Λ' : Set V_Q) := by rw [hspan']; trivial
    have himg : Φ.symm (Φ x) ∈ (Submodule.span ℚ (Λ' : Set V_Q)).map Φ.symm.toLinearMap :=
      Submodule.mem_map_of_mem hmem
    rw [LinearEquiv.symm_apply_apply, Submodule.map_span] at himg
    have hsub : Φ.symm.toLinearMap '' (Λ' : Set V_Q) ⊆ (Λ₀ : Set T.rationalStates) := by
      rintro _ ⟨y, hy, rfl⟩; change Φ (Φ.symm y) ∈ Λ'; rwa [LinearEquiv.apply_symm_apply]
    exact Submodule.span_mono hsub himg
  -- Conjugate `HGM.integralFormGroup Q_Q Λ'` back to `HGM.integralFormGroup (T.integralOrthogonalForm ...) Λ₀`!
  let E := HGM.linearAutConj Φ
  let Q₀ := T.integralOrthogonalForm P Q hP hQ
  have hconj_grp : (HGM.integralFormGroup Q_Q Λ').comap E.toMonoidHom =
      HGM.integralFormGroup Q₀ Λ₀ := by
    ext g
    change ((∀ u v, Q_Q (E g u) (E g v) = Q_Q u v) ∧ ∀ a, E g a ∈ Λ' ↔ a ∈ Λ') ↔
      ((∀ u v, Q₀ (g u) (g v) = Q₀ u v) ∧ ∀ a, g a ∈ Λ₀ ↔ a ∈ Λ₀)
    constructor
    · rintro ⟨hisom, hlat⟩
      refine ⟨fun u v => ?_, fun a => ?_⟩
      · rw [← hΦ, ← hΦ]
        simpa [E, HGM.linearAutConj_apply] using hisom (Φ u) (Φ v)
      · change Φ (g a) ∈ Λ' ↔ Φ a ∈ Λ'
        simpa [E, HGM.linearAutConj_apply] using hlat (Φ a)
    · rintro ⟨hisom, hlat⟩
      refine ⟨fun u v => ?_, fun a => ?_⟩
      · have := hisom (Φ.symm u) (Φ.symm v)
        rw [← hΦ, ← hΦ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
        simpa [E, HGM.linearAutConj_apply] using this
      · have := hlat (Φ.symm a)
        change Φ (g (Φ.symm a)) ∈ Λ' ↔ Φ (Φ.symm a) ∈ Λ' at this
        simpa [E, HGM.linearAutConj_apply] using this
  -- Relate `hidx` to `R.relIndex (HGM.integralFormGroup Q₀ Λ₀) = 0` where `R = (T.rationalModelHom ...).range`!
  let R := (T.rationalModelHom Pq Qq hPq hQq).range
  have hrel_Λ₀ : R.relIndex (HGM.integralFormGroup Q₀ Λ₀) = 0 := by
    let φ' : T.modelGeneratedGroup →* HGM.integralFormGroup Q_Q Λ' :=
      { toFun := fun g => ⟨E (T.rationalModelHom Pq Qq hPq hQq g), hstab g⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun g h => Subtype.ext (by simp) }
    have hrange : φ'.range = (R.map E.toMonoidHom).subgroupOf (HGM.integralFormGroup Q_Q Λ') := by
      ext ⟨x, hx⟩
      simp only [MonoidHom.mem_range, Subgroup.mem_subgroupOf, Subgroup.mem_map,
        MulEquiv.coe_toMonoidHom, φ', R]
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨T.rationalModelHom Pq Qq hPq hQq g, ⟨g, rfl⟩, congrArg Subtype.val hg⟩
      · rintro ⟨y, ⟨g, rfl⟩, hxy⟩
        exact ⟨g, Subtype.ext hxy⟩
    have h0 : (R.map E.toMonoidHom).relIndex (HGM.integralFormGroup Q_Q Λ') = 0 := by
      change ((R.map E.toMonoidHom).subgroupOf (HGM.integralFormGroup Q_Q Λ')).index = 0
      rw [← hrange]; exact hidx
    rw [← hconj_grp]
    have hmap_comap : R = (R.map E.toMonoidHom).comap E.toMonoidHom :=
      (Subgroup.comap_map_eq_self_of_injective E.injective R).symm
    rw [hmap_comap]
    have heq : ((R.map E.toMonoidHom).comap E.toMonoidHom).relIndex
        ((HGM.integralFormGroup Q_Q Λ').comap E.toMonoidHom) =
        (R.map E.toMonoidHom).relIndex (HGM.integralFormGroup Q_Q Λ') := by
      -- `E` is a `MulEquiv`, so comap along `E` preserves `relIndex`!
      change (((R.map E.toMonoidHom).comap E.toMonoidHom).subgroupOf
          ((HGM.integralFormGroup Q_Q Λ').comap E.toMonoidHom)).index =
        ((R.map E.toMonoidHom).subgroupOf (HGM.integralFormGroup Q_Q Λ')).index
      let eSub : ↥((HGM.integralFormGroup Q_Q Λ').comap E.toMonoidHom) ≃*
          ↥(HGM.integralFormGroup Q_Q Λ') :=
        { toFun := fun x => ⟨E x.val, x.property⟩
          invFun := fun y => ⟨E.symm y.val, by
            change E (E.symm y.val) ∈ HGM.integralFormGroup Q_Q Λ'
            simp [y.property]⟩
          left_inv := fun x => Subtype.ext (E.symm_apply_apply x.val)
          right_inv := fun y => Subtype.ext (E.apply_symm_apply y.val)
          map_mul' := fun x y => Subtype.ext (E.map_mul x.val y.val) }
      have hmapSub : (((R.map E.toMonoidHom).comap E.toMonoidHom).subgroupOf
          ((HGM.integralFormGroup Q_Q Λ').comap E.toMonoidHom)).map eSub.toMonoidHom =
          (R.map E.toMonoidHom).subgroupOf (HGM.integralFormGroup Q_Q Λ') := by
        ext ⟨y, hy⟩
        simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.mem_comap,
          MulEquiv.coe_toMonoidHom, eSub]
        constructor
        · rintro ⟨⟨x, hx⟩, hRx, hxy⟩
          cases Subtype.ext_iff.mp hxy; exact hRx
        · intro hRy
          refine ⟨⟨E.symm y, ?_⟩, ?_, Subtype.ext (E.apply_symm_apply y)⟩
          · change E (E.symm y) ∈ HGM.integralFormGroup Q_Q Λ'; simpa using hy
          · change E (E.symm y) ∈ R.map E.toMonoidHom; simpa using hRy
      rw [← hmapSub]
      exact (Subgroup.index_map_equiv _ eSub).symm
    rw [heq]; exact h0
  -- Transfer from `Λ₀` to `T.integralStates` using commensurability of full lattices!
  have hcomm := HGM.Core.Lattice.latticeStabilizer_commensurable Λ₀ T.integralStates
    hfg₀ hspan₀ (T.integralStates_fg Q hQ) (T.integralStates_span Q hQ)
  let O_Q₀ : Subgroup (T.rationalStates ≃ₗ[ℚ] T.rationalStates) :=
    { carrier := {g | ∀ u v, Q₀ (g u) (g v) = Q₀ u v}
      one_mem' := fun u v => rfl
      mul_mem' := fun hg hh u v => (hg _ _).trans (hh u v)
      inv_mem' := fun {g} hg u v => by
        have := hg (g⁻¹ u) (g⁻¹ v)
        simpa only [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq] using this.symm }
  have hgrp_eq : ∀ Λ : Submodule ℤ T.rationalStates,
      HGM.integralFormGroup Q₀ Λ = HGM.Core.Lattice.latticeStabilizer Λ ⊓ O_Q₀ := by
    intro Λ; ext g
    rw [Subgroup.mem_inf, HGM.Core.Lattice.mem_latticeStabilizer]
    exact and_comm
  rw [hgrp_eq Λ₀] at hrel_Λ₀
  have hrel_int : R.relIndex (HGM.integralFormGroup Q₀ T.integralStates) = 0 := by
    rw [hgrp_eq T.integralStates]
    exact (HGM.Core.LatticeIndex.relIndex_inf_eq_zero_iff_of_commensurable hcomm O_Q₀).mp hrel_Λ₀
  have hidx_int : (T.integralModelHom P Q hP hQ).range.index = 0 := by
    have hgrp_sign : HGM.integralFormGroup Q₀ T.integralStates =
        HGM.integralFormGroup (T.integralOmegaForm P Q hP hQ) T.integralStates :=
      T.integralOrthogonalFormGroup_eq P Q hP hQ
    rw [hgrp_sign] at hrel_int
    have hrange_eq : (T.integralModelHom P Q hP hQ).range =
        R.subgroupOf (HGM.integralFormGroup (T.integralOmegaForm P Q hP hQ) T.integralStates) := by
      ext ⟨x, hx⟩
      simp only [MonoidHom.mem_range, Subgroup.mem_subgroupOf, R]
      constructor
      · rintro ⟨g, hg⟩; exact ⟨g, congrArg Subtype.val hg⟩
      · rintro ⟨g, hgx⟩; exact ⟨g, Subtype.ext hgx⟩
    rw [hrange_eq]; exact hrel_int
  have hdenseS : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.SymplecticGeneration.symplecticGroup T.complexOmega :=
    hdense.trans (orthogonalGroup_neg_complexOmega_eq T)
  exact (HGM.CompanionCoordinates.thin_iff_modelThin T P Q hP hQ).mpr
    ((T.modelThin_iff_integral_index_eq_zero P Q hP hQ hdenseS).mpr hidx_int)

end HGM.Lorentzian
