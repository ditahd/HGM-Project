import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import HGM.Core.Zariski.Density
import HGM.Core.Zariski.Transport
import HGM.Core.Meyer.Basic
import HGM.Core.Lattices.Arithmetic
import HGM.Core.FreeGroups.FreeProductCyclic
import HGM.Core.FreeGroups.ProjectiveKernel
import HGM.Core.LinearAlgebra.Lorentz
import HGM.Core.Zariski.ModelDensity

/-!
# General Subgroup Obstructions: Proposition 7.3(b) and Lemma 7.4

Formalizes the arbitrary-subgroup statements of Part II §7:

1. **Proposition 7.3(b) (`lor:prop:density`)**:
   - `lorentz_reverse_cauchy_schwarz`: in any real Lorentzian space `(V, Q)` of signature
     `(1, n - 1)`, any two linearly independent timelike vectors `u, v` satisfy
     `Q(u, u) Q(v, v) < Q(u, v)²`.
   - `zariski_dense_of_spanning_timelike_reflections`: for any finite-dimensional real Lorentzian
     space `(V, Q)` of signature `(1, n - 1)` (`n ≥ 1`), any spanning family of `n` timelike
     vectors `v : Fin n → V`, and any subgroup `Γ ≤ O(Q_ℂ)` containing the `n` reflections
     `ρ_{v_i}` (`reflectionEquiv Q_ℂ (1 ⊗ₜ v_i)`), the Zariski closure of `Γ` equals all of
     `O(Q_ℂ)`.

2. **Lemma 7.4 (`lem:free-product-thin`)**:
   - `free_product_thinness_obstruction`: for any finite-dimensional `ℚ`-vector space `V` of
     dimension `n ≥ 5`, any nondegenerate indefinite (in particular Lorentzian) rational symmetric
     bilinear form `Q`, any full finitely generated `ℤ`-lattice `Λ ⊂ V`, and any subgroup
     `Γ ≤ O(Q)(Λ)` whose real projective image is isomorphic (`≃*`) to a free product of two
     cyclic groups `H * K` (in particular `ℤ/2ℤ * ℤ` or `ℤ/2ℤ * ℤ/Mℤ`), we have
     `[O(Q)(Λ) : Γ] = ∞` (`Γ.index = 0`).
   - `lorentzian_free_product_thinness_obstruction`: specialization starting directly from a
     Lorentzian signature `(1, n - 1)` witness on `ℝ ⊗_ℚ V`.
-/

noncomputable section

namespace HGM.Lorentzian.GeneralObstructions

open LinearMap (BilinForm)
open scoped TensorProduct BigOperators

/-! ### Part 1: Proposition 7.3(b) — Zariski density from spanning timelike reflections -/

section Prop7_3_b

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Reverse Cauchy–Schwarz inequality in Lorentzian signature `(1, d)`:
for linearly independent timelike vectors `u, w` (`Q u u > 0`, `Q w w > 0`),
`Q u u * Q w w < (Q u w)²`. -/
theorem lorentz_reverse_cauchy_schwarz {d : ℕ}
    (Q : BilinForm ℝ V) (hQ : Q.IsSymm)
    (F : V ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)))
    (hF : ∀ x y, Q x y = HGM.Lorentz.pairing (F x) (F y))
    {u w : V} (_hu : 0 < Q u u) (hw : 0 < Q w w)
    (hli : ∀ a b : ℝ, a • u + b • w = 0 → a = 0 ∧ b = 0) :
    Q u u * Q w w < (Q u w) ^ 2 := by
  have ht2 : (F w).1 ≠ 0 := by
    intro h0
    have hww := hF w w
    rw [HGM.Lorentz.pairing, h0, zero_mul, zero_sub] at hww
    have hnn : 0 ≤ inner ℝ (F w).2 (F w).2 := real_inner_self_nonneg
    linarith
  let lam : ℝ := -(F u).1 / (F w).1
  let z : V := u + lam • w
  have hz_ne : z ≠ 0 := by
    intro h0
    have h1 := hli 1 lam (by simpa [z] using h0)
    norm_num at h1
  have hFz_ne : F z ≠ 0 := fun h0 => hz_ne (F.injective (h0.trans (map_zero F).symm))
  have hFz1 : (F z).1 = 0 := by
    dsimp [z, lam]
    rw [map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp [ht2]; ring
  have hFz2_ne : (F z).2 ≠ 0 := by
    intro h2
    apply hFz_ne
    exact Prod.ext hFz1 h2
  have hQzz : Q z z < 0 := by
    rw [hF z z, HGM.Lorentz.pairing, hFz1, zero_mul, zero_sub]
    have hpos : 0 < inner ℝ (F z).2 (F z).2 := real_inner_self_pos.mpr hFz2_ne
    linarith
  have hexp : Q z z = Q u u + 2 * lam * Q u w + lam ^ 2 * Q w w := by
    dsimp [z]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hQ.eq w u]
    ring
  have hmul_neg : Q w w * Q z z < 0 := mul_neg_of_pos_of_neg hw hQzz
  rw [hexp] at hmul_neg
  have hsq_nn : 0 ≤ (Q w w * lam + Q u w) ^ 2 := sq_nonneg _
  nlinarith

/-- Rescaling an anisotropic vector does not change its reflection. -/
theorem reflectionEquiv_smul {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]
    (B : BilinForm K W) (u : W) (hu : B u u ≠ 0) (c : K) (hc : c ≠ 0) :
    HGM.OrthogonalGeneration.reflectionEquiv B (c • u)
      (by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_ne_zero hc (mul_ne_zero hc hu)) =
      HGM.OrthogonalGeneration.reflectionEquiv B u hu := by
  apply LinearEquiv.ext; intro x
  simp only [HGM.OrthogonalGeneration.reflectionEquiv_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_smul]
  congr 2
  field_simp [hc, hu]

/-- When `B u u = 2`, `reflectionEquiv B u` equals `normTwoReflection B u`. -/
theorem reflectionEquiv_eq_normTwoReflection {K W : Type*} [Field K] [CharZero K]
    [AddCommGroup W] [Module K W]
    (B : BilinForm K W) (u : W) (hu : B u u = 2) :
    HGM.OrthogonalGeneration.reflectionEquiv B u (by rw [hu]; norm_num) =
      HGM.Core.ZariskiPlane.normTwoReflection B u hu := by
  apply LinearEquiv.ext; intro x
  simp [HGM.OrthogonalGeneration.reflectionEquiv_apply,
    HGM.Core.ZariskiPlane.normTwoReflection_apply, hu]

/-- Complexified bilinear form `Q_ℂ = Q.baseChange ℂ` on `ℂ ⊗[ℝ] V`. -/
def complexForm (Q : BilinForm ℝ V) : BilinForm ℂ (ℂ ⊗[ℝ] V) :=
  LinearMap.BilinForm.baseChange ℂ Q

theorem complexForm_isSymm (Q : BilinForm ℝ V) (hQ : Q.IsSymm) :
    (complexForm Q).IsSymm :=
  LinearMap.BilinForm.isSymm_iff.mpr
    (LinearMap.BilinForm.IsSymm.baseChange ℂ (LinearMap.BilinForm.isSymm_iff.mp hQ))

theorem complexForm_tmul (Q : BilinForm ℝ V) (a b : ℂ) (x y : V) :
    complexForm Q (a ⊗ₜ[ℝ] x) (b ⊗ₜ[ℝ] y) = (Q x y : ℂ) * (a * b) := by
  change (Q x y : ℝ) • (a * b) = _
  rw [Complex.real_smul]

theorem complexForm_nondegenerate [FiniteDimensional ℝ V] (Q : BilinForm ℝ V) (hQ : Q.IsSymm)
    (hnd : Q.Nondegenerate) : (complexForm Q).Nondegenerate := by
  let b := Module.finBasis ℝ V
  let bC := b.baseChange ℂ
  have hleft : ∀ x : ℂ ⊗[ℝ] V, (∀ y, complexForm Q x y = 0) → x = 0 := by
    intro x hx
    -- Write `x = ∑ i, (r_i + I s_i) • (1 ⊗ₜ b i) = 1 ⊗ₜ x_re + I ⊗ₜ x_im`
    let xRe : V := ∑ i, (bC.repr x i).re • b i
    let xIm : V := ∑ i, (bC.repr x i).im • b i
    have hx_decomp : x = (1 : ℂ) ⊗ₜ[ℝ] xRe + Complex.I ⊗ₜ[ℝ] xIm := by
      conv_lhs => rw [← bC.sum_repr x]
      simp only [xRe, xIm, TensorProduct.tmul_sum, TensorProduct.tmul_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hbCi : bC i = (1 : ℂ) ⊗ₜ[ℝ] b i := by simp [bC]
      rw [hbCi]
      have h1 : (bC.repr x i).re • ((1 : ℂ) ⊗ₜ[ℝ] b i) = ((bC.repr x i).re : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] b i) := by
        rw [Complex.coe_smul]
      have h2 : (bC.repr x i).im • (Complex.I ⊗ₜ[ℝ] b i) = (((bC.repr x i).im : ℂ) * Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] b i) := by
        rw [← Complex.coe_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        simp [smul_eq_mul]
      rw [h1, h2, ← add_smul, Complex.re_add_im]
    have hxRe0 : xRe = 0 := by
      apply hnd.1 xRe; intro y
      have hy := hx ((1 : ℂ) ⊗ₜ[ℝ] y)
      rw [hx_decomp, map_add, LinearMap.add_apply, complexForm_tmul, complexForm_tmul] at hy
      have hre := congrArg Complex.re hy
      simp at hre; exact hre
    have hxIm0 : xIm = 0 := by
      apply hnd.1 xIm; intro y
      have hy := hx ((1 : ℂ) ⊗ₜ[ℝ] y)
      rw [hx_decomp, map_add, LinearMap.add_apply, complexForm_tmul, complexForm_tmul] at hy
      have him := congrArg Complex.im hy
      simp at him; exact him
    rw [hx_decomp, hxRe0, hxIm0, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  exact ⟨hleft, fun y hy => hleft y fun x => by rw [(complexForm_isSymm Q hQ).eq]; exact hy x⟩

/-- **Proposition 7.3(b) (`lor:prop:density`)**:
Let `(V, Q)` be a finite-dimensional real Lorentzian space of signature `(1, n - 1)` (`n ≥ 1`),
let `v : Fin n → V` be a spanning family of `n` timelike vectors (`Q(v_i, v_i) > 0`), and let
`Γ ≤ O(Q_ℂ)` contain all `n` reflections `ρ_{v_i}`. Then `Γ` is Zariski dense in `O(Q_ℂ)`! -/
theorem zariski_dense_of_spanning_timelike_reflections [FiniteDimensional ℝ V]
    {n : ℕ} (hn : 1 ≤ n) (hdim : Module.finrank ℝ V = n)
    (Q : BilinForm ℝ V) (hQ : Q.IsSymm)
    (F : V ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (hF : ∀ x y, Q x y = HGM.Lorentz.pairing (F x) (F y))
    (v : Fin n → V) (hv_time : ∀ i, 0 < Q (v i) (v i))
    (hv_span : Submodule.span ℝ (Set.range v) = ⊤)
    (Γ : Subgroup ((ℂ ⊗[ℝ] V) ≃ₗ[ℂ] (ℂ ⊗[ℝ] V)))
    (hΓ_orth : Γ ≤ HGM.OrthogonalGeneration.orthogonalGroup (complexForm Q))
    (hΓ_refls : ∀ i : Fin n,
      HGM.OrthogonalGeneration.reflectionEquiv (complexForm Q) ((1 : ℂ) ⊗ₜ[ℝ] v i)
        (by rw [complexForm_tmul, mul_one, mul_one]; exact_mod_cast (hv_time i).ne') ∈ Γ) :
    ∀ (b : Module.Basis (Fin n) ℂ (ℂ ⊗[ℝ] V)),
      HGM.Zariski.linearClosure b Γ = HGM.OrthogonalGeneration.orthogonalGroup (complexForm Q) := by
  have hQ_nd : Q.Nondegenerate := by
    have hleft : ∀ x : V, (∀ y, Q x y = 0) → x = 0 := by
      intro x hx
      apply F.injective
      rw [map_zero]
      have h1 : (F x).1 = 0 := by
        have h := hx (F.symm (1, 0))
        rw [hF, F.apply_symm_apply, HGM.Lorentz.pairing] at h
        simpa using h
      have h2 : (F x).2 = 0 := by
        have h := hx (F.symm (0, (F x).2))
        rw [hF, F.apply_symm_apply, HGM.Lorentz.pairing, mul_zero, zero_sub, neg_eq_zero] at h
        exact inner_self_eq_zero.mp h
      exact Prod.ext h1 h2
    exact ⟨hleft, fun y hy => hleft y fun x => by rw [hQ.eq]; exact hy x⟩
  have hQC_symm : (complexForm Q).IsSymm := complexForm_isSymm Q hQ
  have hQC_nd : (complexForm Q).Nondegenerate := complexForm_nondegenerate Q hQ hQ_nd
  -- `v` is a basis of `V` over `ℝ`.
  let bv : Module.Basis (Fin n) ℝ V :=
    basisOfTopLeSpanOfCardEqFinrank v (by rw [hv_span]) (by rw [Fintype.card_fin, hdim])
  have hbv_apply : ∀ i, bv i = v i := fun i => by simp [bv]
  -- Rescale to norm-2 basis `u i = √(2 / Q(v_i, v_i)) • v_i`.
  let scale : Fin n → ℝ := fun i => Real.sqrt (2 / Q (v i) (v i))
  have hscale_pos : ∀ i, 0 < scale i := fun i =>
    Real.sqrt_pos.mpr (div_pos (by norm_num) (hv_time i))
  let bu : Module.Basis (Fin n) ℝ V :=
    bv.unitsSMul fun i => Units.mk0 (scale i) (hscale_pos i).ne'
  have hbu_apply : ∀ i, bu i = scale i • v i := fun i => by
    simp [bu, Module.Basis.unitsSMul_apply, bv]
  have hbu_norm : ∀ i, Q (bu i) (bu i) = 2 := by
    intro i
    simp only [hbu_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hsq : scale i * scale i = 2 / Q (v i) (v i) :=
      Real.mul_self_sqrt (div_nonneg (by norm_num) (hv_time i).le)
    have hvne : Q (v i) (v i) ≠ 0 := (hv_time i).ne'
    calc scale i * (scale i * Q (v i) (v i)) = (scale i * scale i) * Q (v i) (v i) := by ring
      _ = (2 / Q (v i) (v i)) * Q (v i) (v i) := by rw [hsq]
      _ = 2 := div_mul_cancel₀ _ hvne
  -- Complexified norm-2 basis `bC i = 1 ⊗ₜ bu i`.
  let bC : Module.Basis (Fin n) ℂ (ℂ ⊗[ℝ] V) := bu.baseChange ℂ
  have hbC_apply : ∀ i, bC i = (1 : ℂ) ⊗ₜ[ℝ] bu i := fun i => by
    simp [bC]
  have hbC_norm : ∀ i, complexForm Q (bC i) (bC i) = 2 := by
    intro i
    rw [hbC_apply, complexForm_tmul, hbu_norm i]; norm_num
  have hbC_refl : ∀ i, HGM.Core.ZariskiPlane.normTwoReflection (complexForm Q) (bC i) (hbC_norm i) ∈ Γ := by
    intro i
    rw [← reflectionEquiv_eq_normTwoReflection (complexForm Q) (bC i) (hbC_norm i)]
    have hsmul : bC i = (scale i : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] v i) := by
      rw [hbC_apply, hbu_apply, TensorProduct.tmul_smul, Complex.coe_smul]
    have hne : (scale i : ℂ) ≠ 0 := by exact_mod_cast (hscale_pos i).ne'
    have hreq : HGM.OrthogonalGeneration.reflectionEquiv (complexForm Q) (bC i) (by rw [hbC_norm i]; norm_num) =
        HGM.OrthogonalGeneration.reflectionEquiv (complexForm Q) ((1 : ℂ) ⊗ₜ[ℝ] v i)
          (by rw [complexForm_tmul, mul_one, mul_one]; exact_mod_cast (hv_time i).ne') := by
      convert reflectionEquiv_smul (complexForm Q) ((1 : ℂ) ⊗ₜ[ℝ] v i)
        (by rw [complexForm_tmul, mul_one, mul_one]; exact_mod_cast (hv_time i).ne')
        (scale i : ℂ) hne
    rw [hreq]
    exact hΓ_refls i
  -- Every pair `i ≠ j` satisfies `|Q(bu i, bu j)| > 2` by reverse Cauchy–Schwarz!
  have hpair_gt : ∀ i j : Fin n, i ≠ j → 2 < |Q (bu i) (bu j)| := by
    intro i j hij
    have hli : ∀ a b : ℝ, a • bu i + b • bu j = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have h1 := congrArg (fun w => bu.repr w i) hab
      have h2 := congrArg (fun w => bu.repr w j) hab
      simp [hij, hij.symm] at h1 h2
      exact ⟨h1, h2⟩
    have hrcs := lorentz_reverse_cauchy_schwarz Q hQ F hF
      (by rw [hbu_norm i]; norm_num) (by rw [hbu_norm j]; norm_num) hli
    rw [hbu_norm i, hbu_norm j] at hrcs
    have hsq : (2 : ℝ) ^ 2 < |Q (bu i) (bu j)| ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (Q (bu i) (bu j))]
  -- Hence every wedge `bC i ∧ bC j` lies in `linearVanishingLie bC Γ`!
  have hwedges : ∀ i j : Fin n, HGM.Density.wedge (complexForm Q) (bC i) (bC j) ∈
      HGM.Core.ZariskiPlane.linearVanishingLie bC Γ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hzero : HGM.Density.wedge (complexForm Q) (bC i) (bC i) = 0 := by
        apply LinearMap.ext; intro x; simp
      rw [hzero]
      exact (HGM.Core.ZariskiPlane.linearVanishingLie bC Γ).zero_mem
    · exact HGM.Core.ZariskiPlane.consecutive_wedge_mem_linearVanishingLie bC Γ
        (complexForm Q) hQC_symm (bC i) (bC j) (hbC_norm i) (hbC_norm j)
        (Q (bu i) (bu j)) (hpair_gt i j hij)
        (by rw [hbC_apply, hbC_apply, complexForm_tmul, mul_one, mul_one])
        (hbC_refl i) (hbC_refl j)
  -- Therefore `linearClosure bC Γ = orthogonalGroup (complexForm Q)`!
  have hmain : HGM.Zariski.linearClosure bC Γ = HGM.OrthogonalGeneration.orthogonalGroup (complexForm Q) := by
    apply le_antisymm
    · intro g hg
      exact HGM.Zariski.linearClosure_preserves_bilinear bC Γ (complexForm Q) (fun h hh => hΓ_orth hh) hg
    · exact HGM.Core.OrthogonalTori.orthogonalGroup_le_of_nullTori_normTwoReflection
        (complexForm Q) hQC_symm hQC_nd (HGM.Zariski.linearClosure bC Γ)
        (fun a c haa hcc hac t => by
          apply HGM.Core.ZariskiPlane.SplitPlane.scale_mem_linearClosure_of_generator
          rw [HGM.Core.ZariskiPlane.nullPlane_generator_eq_wedge]
          apply (HGM.Core.ZariskiPlane.linearVanishingLie bC Γ).smul_mem
          exact HGM.Density.skew_mem_of_wedges (complexForm Q) hQC_symm hQC_nd bC
            (HGM.Core.ZariskiPlane.linearVanishingLie bC Γ) (by norm_num) hwedges
            (HGM.Density.wedge (complexForm Q) a c)
            (HGM.Density.wedge_skew (complexForm Q) hQC_symm a c))
        (bC ⟨0, by omega⟩) (hbC_norm ⟨0, by omega⟩)
        (HGM.Zariski.le_linearClosure bC Γ (hbC_refl ⟨0, by omega⟩))
  intro b
  rw [HGM.Zariski.linearClosure_basis_independent b bC]
  exact hmain

end Prop7_3_b

/-! ### Part 2: Lemma 7.4 — General Free-Product Thinness Obstruction -/

section Lem7_4

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- Realification map sending a rational linear equivalence on `V` to `ℝ ⊗[ℚ] V`. -/
def realifyEquiv (g : V ≃ₗ[ℚ] V) : (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] (ℝ ⊗[ℚ] V) :=
  g.baseChange ℚ ℝ V V

/-- Base-change homomorphism `(V ≃ₗ[ℚ] V) →* ((ℝ ⊗[ℚ] V) ≃ₗ[ℝ] (ℝ ⊗[ℚ] V))`. -/
def realifyHom : (V ≃ₗ[ℚ] V) →* ((ℝ ⊗[ℚ] V) ≃ₗ[ℝ] (ℝ ⊗[ℚ] V)) where
  toFun := realifyEquiv
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    apply TensorProduct.AlgebraTensorModule.ext
    intro r v; rfl
  map_mul' g h := by
    apply LinearEquiv.toLinearMap_injective
    apply TensorProduct.AlgebraTensorModule.ext
    intro r v; rfl

theorem realifyHom_injective : Function.Injective (realifyHom (V := V)) := by
  intro g h hgh
  let b := Module.finBasis ℚ V
  let bR := b.baseChange ℝ
  apply LinearEquiv.toLinearMap_injective
  apply b.ext
  intro i
  have h1 := LinearEquiv.congr_fun hgh ((1 : ℝ) ⊗ₜ[ℚ] b i)
  change (1 : ℝ) ⊗ₜ[ℚ] g (b i) = (1 : ℝ) ⊗ₜ[ℚ] h (b i) at h1
  apply b.ext_elem; intro j
  apply Rat.cast_injective (α := ℝ)
  have hcoord := congrArg (fun z => bR.repr z j) h1
  have hrepr : ∀ w : V, bR.repr ((1 : ℝ) ⊗ₜ[ℚ] w) j = ((b.repr w j : ℚ) : ℝ) := by
    intro w
    conv_lhs => rw [← b.sum_repr w, TensorProduct.tmul_sum]
    rw [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [TensorProduct.tmul_smul, ← show bR j = (1 : ℝ) ⊗ₜ[ℚ] b j from by simp [bR]]
      have hsm : ((b.repr w j : ℚ) • bR j) = ((b.repr w j : ℚ) : ℝ) • bR j := by
        rw [Rat.cast_smul_eq_qsmul]
      rw [hsm, map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro k _ hkj
      rw [TensorProduct.tmul_smul, ← show bR k = (1 : ℝ) ⊗ₜ[ℚ] b k from by simp [bR]]
      have hsm : ((b.repr w k : ℚ) • bR k) = ((b.repr w k : ℚ) : ℝ) • bR k := by
        rw [Rat.cast_smul_eq_qsmul]
      rw [hsm, map_smul, Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.single_eq_of_ne (Ne.symm hkj), smul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  dsimp only at hcoord
  rw [hrepr (g (b i)), hrepr (h (b i))] at hcoord
  exact hcoord

/-- Realified bilinear form `Q_ℝ = Q.baseChange ℝ` on `ℝ ⊗[ℚ] V`. -/
def realForm (Q : BilinForm ℚ V) : BilinForm ℝ (ℝ ⊗[ℚ] V) :=
  LinearMap.BilinForm.baseChange ℝ Q

omit [FiniteDimensional ℚ V] in
theorem realForm_tmul (Q : BilinForm ℚ V) (a b : ℝ) (x y : V) :
    realForm Q (a ⊗ₜ[ℚ] x) (b ⊗ₜ[ℚ] y) = (Q x y : ℝ) * (a * b) := by
  change (Q x y : ℚ) • (a * b) = _
  rw [Rat.smul_def]

omit [FiniteDimensional ℚ V] in
theorem realForm_realify (Q : BilinForm ℚ V) (g : V ≃ₗ[ℚ] V)
    (hg : ∀ x y, Q (g x) (g y) = Q x y) (u v : ℝ ⊗[ℚ] V) :
    realForm Q (realifyHom g u) (realifyHom g v) = realForm Q u v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul b y =>
      change realForm Q (a ⊗ₜ[ℚ] g x) (b ⊗ₜ[ℚ] g y) = realForm Q (a ⊗ₜ[ℚ] x) (b ⊗ₜ[ℚ] y)
      rw [realForm_tmul, realForm_tmul, hg x y]
    | add v₁ v₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- Realification embeds `Γ ≤ O(Q)(Λ)` as a subgroup of `GL(ℝ ⊗_ℚ V)` preserving `Q_ℝ`. -/
def realSubgroup (Q : BilinForm ℚ V) (Λ : Submodule ℤ V)
    (Γ : Subgroup (HGM.integralFormGroup Q Λ)) :
    Subgroup ((ℝ ⊗[ℚ] V) ≃ₗ[ℝ] (ℝ ⊗[ℚ] V)) :=
  Γ.map (realifyHom.comp (HGM.integralFormGroup Q Λ).subtype)

/-- **Lemma 7.4 (`lem:free-product-thin`, general arbitrary-subgroup form)**:
Let `dim_ℚ V ≥ 5`, let `Q` be a nondegenerate indefinite (in particular Lorentzian) rational
symmetric bilinear form on `V`, let `Λ ⊂ V` be any full finitely generated `ℤ`-lattice, and let
`Γ ≤ O(Q)(Λ)` be ANY subgroup whose projective image in `PGL(ℝ ⊗_ℚ V)` is isomorphic to a free
product `H * K` of two cyclic groups (covering both `ℤ/2ℤ * ℤ` and `ℤ/2ℤ * ℤ/Mℤ`).
Then `[O(Q)(Λ) : Γ] = ∞` (`Γ.index = 0`). -/
theorem free_product_thinness_obstruction
    (Q : BilinForm ℚ V) (hQ : Q.IsSymm) (hnd : Q.Nondegenerate)
    (hdim5 : 5 ≤ Module.finrank ℚ V)
    (hpos : ∃ x : V, 0 < Q x x) (hneg : ∃ y : V, Q y y < 0)
    (Λ : Submodule ℤ V) (hfg : Λ.FG) (hspan : Submodule.span ℚ (Λ : Set V) = ⊤)
    (Γ : Subgroup (HGM.integralFormGroup Q Λ))
    {H K : Type u} [Group H] [Group K] [IsCyclic H] [IsCyclic K]
    (hproj : Nonempty
      ((HGM.PingPong.projectiveAction.comp (realSubgroup Q Λ Γ).subtype).range ≃*
        Monoid.CoprodI (HGM.PingPong.Factors H K))) :
    Γ.index = 0 := by
  obtain ⟨u, hu, hiso⟩ := HGM.Core.Meyer.meyer_isotropic Q hQ hnd hdim5 hpos hneg
  by_contra hfin
  obtain ⟨f, hf⟩ := HGM.orthogonal_finiteIndex_contains_zTwo Q hQ hnd (by omega)
    Λ hfg hspan u hu hiso Γ hfin
  -- Transport `f : ℤ² ↪ Γ` to `realSubgroup Q Λ Γ`!
  let ι : Γ →* realSubgroup Q Λ Γ :=
    (realifyHom.comp (HGM.integralFormGroup Q Λ).subtype).subgroupMap Γ
  have hι_inj : Function.Injective ι := by
    intro a b hab
    apply Subtype.ext; apply Subtype.ext
    exact realifyHom_injective (congrArg Subtype.val hab)
  have hQR_ne : realForm Q ≠ 0 := by
    intro hz
    obtain ⟨x, hx⟩ := hpos
    have h0 : realForm Q ((1 : ℝ) ⊗ₜ[ℚ] x) ((1 : ℝ) ⊗ₜ[ℚ] x) = 0 := by rw [hz]; rfl
    rw [realForm_tmul, mul_one, mul_one] at h0
    have : Q x x = 0 := by exact_mod_cast h0
    linarith
  have hQR_inv : ∀ g ∈ realSubgroup Q Λ Γ, ∀ a b, realForm Q (g a) (g b) = realForm Q a b := by
    rintro _ ⟨g, _, rfl⟩ a b
    exact realForm_realify Q g.val g.property.1 a b
  obtain ⟨e⟩ := hproj
  have hno_proj : ∀ φ : Multiplicative (ℤ × ℤ) →*
      (HGM.PingPong.projectiveAction.comp (realSubgroup Q Λ Γ).subtype).range,
      ¬ Function.Injective φ := fun φ hφ =>
    HGM.Core.FreeProduct.not_injective_zTwo_to_factors (e.toMonoidHom.comp φ)
      (e.injective.comp hφ)
  exact HGM.Core.ProjectiveKernel.no_zTwo_of_projective_image
    (realForm Q) hQR_ne (realSubgroup Q Λ Γ) hQR_inv hno_proj
    (ι.comp f) (hι_inj.comp hf)

/-- Indefiniteness of a rational form `Q` follows automatically from a real Lorentzian signature
`(1, n - 1)` witness (`n ≥ 2`). -/
theorem indefinite_of_real_lorentzian
    (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    {d : ℕ} (hd : 1 ≤ d)
    (F : (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)))
    (hF : ∀ x y, realForm Q x y = HGM.Lorentz.pairing (F x) (F y)) :
    (∃ x : V, 0 < Q x x) ∧ (∃ y : V, Q y y < 0) := by
  -- Use density of `ℚ` in `ℝ` along a basis of `V`!
  let b := Module.finBasis ℚ V
  let bR := b.baseChange ℝ
  let m := Module.finrank ℚ V
  have happrox : ∀ (w : ℝ ⊗[ℚ] V) (c : ℝ), (0 < c → c < realForm Q w w → ∃ x : V, 0 < Q x x) ∧
      (c < 0 → realForm Q w w < c → ∃ y : V, Q y y < 0) := by
    intro w _
    -- Continuous function `q(t) = realForm Q (∑ i, t_i • bR i) (∑ i, t_i • bR i)` on `Fin m → ℝ`!
    let evalQ : (Fin m → ℝ) → ℝ := fun t =>
      realForm Q (∑ i, t i • bR i) (∑ i, t i • bR i)
    have hcont : Continuous evalQ := by
      have hsum : evalQ = fun t => ∑ i : Fin m, ∑ j : Fin m, t i * t j * (Q (b i) (b j) : ℝ) := by
        ext t
        simp only [evalQ, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hbi : bR i = (1 : ℝ) ⊗ₜ[ℚ] b i := by simp [bR]
        have hbj : bR j = (1 : ℝ) ⊗ₜ[ℚ] b j := by simp [bR]
        rw [hbi, hbj, realForm_tmul, mul_one, mul_one, hQ.eq (b j) (b i)]; ring
      rw [hsum]
      exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        ((continuous_apply i).mul (continuous_apply j)).mul continuous_const
    have heval_rat : ∀ q : Fin m → ℚ, evalQ (fun i => (q i : ℝ)) = (Q (∑ i, q i • b i) (∑ i, q i • b i) : ℝ) := by
      intro q
      have hvec : (∑ i : Fin m, (q i : ℝ) • bR i) = (1 : ℝ) ⊗ₜ[ℚ] (∑ i : Fin m, q i • b i) := by
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.tmul_smul, show bR i = (1 : ℝ) ⊗ₜ[ℚ] b i from by simp [bR],
          Rat.cast_smul_eq_qsmul]
      simp only [evalQ, hvec, realForm_tmul, mul_one, mul_one]
    have hexists_rat : ∀ (U : Set (Fin m → ℝ)), IsOpen U → (fun i => bR.repr w i) ∈ U →
        ∃ q : Fin m → ℚ, (fun i => (q i : ℝ)) ∈ U := by
      intro U hU hmem
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hmem
      have hpick : ∀ i : Fin m, ∃ qi : ℚ, |(qi : ℝ) - bR.repr w i| < ε := fun i => by
        obtain ⟨qi, hlt1, hlt2⟩ := exists_rat_btwn (sub_lt_self (bR.repr w i) hε)
        refine ⟨qi, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose q hq using hpick
      refine ⟨q, hball ?_⟩
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      simpa [Real.dist_eq] using hq i
    have hw_eq : evalQ (fun i => bR.repr w i) = realForm Q w w := by
      dsimp only [evalQ]
      have hsumw : (∑ i : Fin m, bR.repr w i • bR i) = w := bR.sum_repr w
      rw [hsumw]
    constructor
    · intro hc hgt
      have hopen : IsOpen (evalQ ⁻¹' Set.Ioi 0) := isOpen_Ioi.preimage hcont
      have hmem : (fun i => bR.repr w i) ∈ evalQ ⁻¹' Set.Ioi 0 := by
        change 0 < evalQ _; rw [hw_eq]; linarith
      obtain ⟨q, hq⟩ := hexists_rat _ hopen hmem
      refine ⟨∑ i, q i • b i, ?_⟩
      have hposR : 0 < (Q (∑ i, q i • b i) (∑ i, q i • b i) : ℝ) := by
        rw [← heval_rat q]; exact hq
      exact_mod_cast hposR
    · intro hc hlt
      have hopen : IsOpen (evalQ ⁻¹' Set.Iio 0) := isOpen_Iio.preimage hcont
      have hmem : (fun i => bR.repr w i) ∈ evalQ ⁻¹' Set.Iio 0 := by
        change evalQ _ < 0; rw [hw_eq]; linarith
      obtain ⟨q, hq⟩ := hexists_rat _ hopen hmem
      refine ⟨∑ i, q i • b i, ?_⟩
      have hnegR : (Q (∑ i, q i • b i) (∑ i, q i • b i) : ℝ) < 0 := by
        rw [← heval_rat q]; exact hq
      exact_mod_cast hnegR
  constructor
  · let w₁ := F.symm (1, 0)
    have hw₁ : realForm Q w₁ w₁ = 1 := by
      rw [hF, F.apply_symm_apply, HGM.Lorentz.pairing]; simp
    exact (happrox w₁ (1 / 2)).1 (by norm_num) (by linarith)
  · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let w₂ := F.symm (0, e₀)
    have hw₂ : realForm Q w₂ w₂ = -1 := by
      rw [hF, F.apply_symm_apply, HGM.Lorentz.pairing]
      simp [e₀]
    exact (happrox w₂ (-1 / 2)).2 (by norm_num) (by linarith)

/-- **Lemma 7.4 (`lem:free-product-thin`, explicit `ℤ/2ℤ * ℤ` and `ℤ/2ℤ * ℤ/Mℤ` Lorentzian form)**:
For any rational Lorentzian space `(V, Q)` of dimension `n ≥ 5` with full lattice `Λ ⊂ V`, any
subgroup `Γ ≤ O(Q)(Λ)` whose projective image is `ℤ/2ℤ * ℤ` or `ℤ/2ℤ * ℤ/Mℤ` (`M ≥ 3`) has
infinite index `[O(Q)(Λ) : Γ] = ∞`. -/
theorem lorentzian_free_product_thinness_obstruction
    (Q : BilinForm ℚ V) (hQ : Q.IsSymm) (hnd : Q.Nondegenerate)
    (hdim5 : 5 ≤ Module.finrank ℚ V)
    (F : (ℝ ⊗[ℚ] V) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℚ V - 1))))
    (hF : ∀ x y, realForm Q x y = HGM.Lorentz.pairing (F x) (F y))
    (Λ : Submodule ℤ V) (hfg : Λ.FG) (hspan : Submodule.span ℚ (Λ : Set V) = ⊤)
    (Γ : Subgroup (HGM.integralFormGroup Q Λ))
    (hproj :
      Nonempty ((HGM.PingPong.projectiveAction.comp (realSubgroup Q Λ Γ).subtype).range ≃*
        Monoid.CoprodI (HGM.PingPong.Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ))) ∨
      ∃ M : ℕ, 3 ≤ M ∧
        Nonempty ((HGM.PingPong.projectiveAction.comp (realSubgroup Q Λ Γ).subtype).range ≃*
          Monoid.CoprodI (HGM.PingPong.Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod M))))) :
    Γ.index = 0 := by
  obtain ⟨hpos, hneg⟩ := indefinite_of_real_lorentzian Q hQ (by omega) F hF
  rcases hproj with hinf | ⟨M, _, hfin⟩
  · exact free_product_thinness_obstruction Q hQ hnd hdim5 hpos hneg Λ hfg hspan Γ
      (H := Multiplicative (ZMod 2)) (K := Multiplicative ℤ) hinf
  · exact free_product_thinness_obstruction Q hQ hnd hdim5 hpos hneg Λ hfg hspan Γ
      (H := Multiplicative (ZMod 2)) (K := Multiplicative (ZMod M)) hfin

end Lem7_4

end HGM.Lorentzian.GeneralObstructions
