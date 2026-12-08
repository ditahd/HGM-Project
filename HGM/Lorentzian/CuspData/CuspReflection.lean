import HGM.Lorentzian.Vertical.OrbitBridge
import HGM.Lorentzian.Classification.CyclotomicTable
import HGM.Lorentzian.Separators.SeparatorCert
import HGM.Lorentzian.CuspData.LowRankWalls

/-!
# Part II, §10: Cusp Quotients, Full-Group Cartan Paths, and Reflection-Quotient Certificates

This module formalizes the reflection-quotient and cusp-quotient theory of Part II, §10:

1. **Signature `(1, n - 1)` & negative-definite ball finiteness** (`HasSigOneNeg`,
   `hasSigOneNeg_of_upperTriangular`, `negDef_int_ball_finite`), reusing
   `HGM.Core.HoroballCusp.intRootRefl` and `HGM.Core.HoroballCusp.reflSubgroup`.
2. **Lemma 10.1 (`lem:cusp-quotient`)** (unconditional): proves that the stabilizer
   `CuspStab G c` of any nonzero isotropic vector `c ∈ ℤ^n` in an integral Lorentzian lattice of
   signature `(1, n - 1)` is **virtually abelian** (`cuspStab_isVirtuallyAbelian`), and
   proves that an `X`-fixed cusp `c = e - r_0` with `Z = J s_{r_0}` fixing `c` forces
   `⟨J, X⟩ ≤ CuspStab G c ⊔ reflSubgroup hG` (`closure_le_cusp_sup_refl`).
3. **Lemma 10.3 (`lem:cartan-path`)** (unconditional): proves that the stabilizer
   `LineStab G e` of any positive-norm vector `e ∈ ℤ^n` is **finite**
   (`lineStab_finite`), and proves that any `(-2)`-reflection product `s ∈ R_{-2}(L)`
   with `s(e) = X e` forces `⟨U, X⟩ ≤ LineStab G e ⊔ reflSubgroup hG` and yields infinite index
   whenever `[O(L) : R_{-2}(L)] = ∞` (`index_eq_zero_of_cartan_path`).
4. **Proposition 10.4 (`prop:named-nonreflective`)** (unconditional): re-exports all 30
   named low-rank nonreflective cases from `HGM.Lorentzian.LowRankWalls` (discharged directly
   via `HGM.Core.HoroballCusp`, with zero external classification dependence).
5. **Unconditional kernel certificate bridges (`cusp_cert`, `cartan_path_cert`)** and **Table 6
   (`table_6_isometry_cert`)**: decidable kernel certificate bridges to
   `T.Lorentzian ∧ ZariskiDense T ∧ Thin T` (handling both orbit lattices `L_0` and overlattices
   `L^+` such as `A1.1.1.5_B2.3.12`), routing directly through `HGM.Core.HoroballCusp` with
   zero dependence on Nikulin's tables or `[BM23]`.
-/

noncomputable section

open Polynomial Matrix
open HGM.Core.HoroballCusp
open HGM.Lorentzian.OrbitBridge
open HGM.Lorentzian.CyclotomicTable
open HGM.Lorentzian.SeparatorCert
open scoped BigOperators Matrix

namespace HGM.Lorentzian.CuspReflection

/-! ### 1. Signature `(1, n - 1)`, negative-definite ball finiteness, and `reflSubgroup` -/

/-- Exact Lorentzian signature `(1, n - 1)` on `(ℝ^n, G)`: there exists a positive-norm vector `e`
and an `(n - 1)`-dimensional `G`-orthogonal complement `W` on which `G` is strictly negative definite. -/
def HasSigOneNeg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  let GR : Matrix (Fin n) (Fin n) ℝ := G.map (Int.castRingHom ℝ)
  ∃ (e : Fin n → ℝ) (W : Submodule ℝ (Fin n → ℝ)),
    0 < dotProduct e (GR.mulVec e) ∧
    Module.finrank ℝ W = n - 1 ∧
    (∀ w ∈ W, dotProduct e (GR.mulVec w) = 0) ∧
    (∀ w ∈ W, w ≠ 0 → dotProduct w (GR.mulVec w) < 0)

/-- Certify `HasSigOneNeg G` directly from an upper-triangular integer Sylvester congruence
`Sᵀ G S = diag(d)` with `d 0 > 0` and `d j < 0` (`j ≥ 1`). -/
theorem hasSigOneNeg_of_upperTriangular {m : ℕ} (G S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hup : ∀ i j : Fin (m + 1), j < i → S i j = 0)
    (hdiag : ∀ i : Fin (m + 1), S i i ≠ 0)
    (d : Fin (m + 1) → ℤ) (hd_pos : 0 < d 0) (hd_neg : ∀ j : Fin m, d j.succ < 0)
    (hSyl : ∀ i j : Fin (m + 1),
      intMatMul (intMatMul S.transpose G) S i j = if i = j then d i else 0) :
    HasSigOneNeg G := by
  let GR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := G.map (Int.castRingHom ℝ)
  let SR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := S.map (Int.castRingHom ℝ)
  have hSR_tri : SR.BlockTriangular id := fun i j hji => by
    simp only [SR, Matrix.map_apply, Int.coe_castRingHom, hup i j hji, Int.cast_zero]
  have hSR_det : SR.det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular hSR_tri, Finset.prod_ne_zero_iff]
    intro i _
    simp only [SR, Matrix.map_apply, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr (hdiag i)
  have hSylR : SR.transpose * GR * SR = Matrix.diagonal (fun i => (d i : ℝ)) := by
    have hZ : S.transpose * G * S = Matrix.diagonal d := by
      ext i j; have h := hSyl i j
      rw [intMatMul_eq_mul, intMatMul_eq_mul] at h
      simpa [Matrix.diagonal_apply] using h
    dsimp only [SR, GR]
    rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hZ]
    ext i j; simp [Matrix.diagonal_apply]
  have hbil : ∀ u v : Fin (m + 1) → ℝ,
      dotProduct (SR.mulVec u) (GR.mulVec (SR.mulVec v)) =
        ∑ i : Fin (m + 1), (d i : ℝ) * (u i * v i) := fun u v => by
    have h1 : (SR.mulVec u) ⬝ᵥ (GR.mulVec (SR.mulVec v)) =
        u ⬝ᵥ ((SR.transpose * GR * SR).mulVec v) := by
      calc (SR.mulVec u) ⬝ᵥ (GR.mulVec (SR.mulVec v))
          = (Matrix.vecMul u SR.transpose) ⬝ᵥ ((GR * SR).mulVec v) := by
            rw [← Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
        _ = u ⬝ᵥ ((SR.transpose * GR * SR).mulVec v) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec,
              Matrix.mul_assoc]
    rw [h1, hSylR]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  let b : Fin (m + 1) → (Fin (m + 1) → ℝ) := fun j => SR.mulVec (Pi.single j 1)
  have hb_li : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : SR.mulVec c = 0 := by
      have hlin : SR.mulVec c = ∑ j : Fin (m + 1), c j • b j := by
        have hc_eq : c = ∑ j : Fin (m + 1), c j • Pi.single j (1 : ℝ) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hc_eq]
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]; rfl
      rw [hlin, hc]
    have hc0 : c = (SR⁻¹ * SR).mulVec c := by
      rw [Matrix.nonsing_inv_mul SR (isUnit_iff_ne_zero.mpr hSR_det), Matrix.one_mulVec]
    rw [hc0, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
    intro i; rfl
  let W : Submodule ℝ (Fin (m + 1) → ℝ) := Submodule.span ℝ (Set.range fun j : Fin m => b j.succ)
  have hb_sub_li : LinearIndependent ℝ (fun j : Fin m => b j.succ) :=
    hb_li.comp Fin.succ (Fin.succ_injective m)
  refine ⟨b 0, W, ?_, ?_, ?_, ?_⟩
  · dsimp only [b]; rw [hbil, Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [Pi.single_eq_same, mul_one]; exact Int.cast_pos.mpr hd_pos
    · intro k _ hk0; simp [Pi.single_eq_of_ne hk0]
    · intro h; exact absurd (Finset.mem_univ 0) h
  · rw [finrank_span_eq_card hb_sub_li, Fintype.card_fin]; omega
  · intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by rw [Matrix.mulVec_add, dotProduct_add, hx, hy, add_zero])
      (fun c x _ hx => by rw [Matrix.mulVec_smul, dotProduct_smul, hx, smul_zero]) hw
    rintro _ ⟨j, rfl⟩
    dsimp only [b]; rw [hbil]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp [Pi.single_eq_of_ne hk0]
  · intro w hw hw_ne
    have hmem : w ∈ Submodule.span ℝ (Set.range fun j : Fin m => b j.succ) := hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, rfl⟩ := hmem
    let cFull : Fin (m + 1) → ℝ := Fin.cons 0 c
    have hsum_eq : (∑ j : Fin m, c j • b j.succ) = SR.mulVec cFull := by
      have hcF : cFull = ∑ j : Fin m, c j • Pi.single j.succ (1 : ℝ) := by
        ext i; refine Fin.cases ?_ (fun k => ?_) i
        · simp [cFull, Finset.sum_apply, (Fin.succ_ne_zero _).symm]
        · simp only [cFull, Fin.cons_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk.symm]
          · intro h; exact absurd (Finset.mem_univ k) h
      conv_rhs => rw [hcF]
      simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]; rfl
    rw [hsum_eq, hbil, Fin.sum_univ_succ]
    simp only [cFull, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
    have hc_ne : ∃ j : Fin m, c j ≠ 0 := by
      by_contra! hall; apply hw_ne
      exact Finset.sum_eq_zero fun j _ => by rw [hall j, zero_smul]
    obtain ⟨j₀, hj₀⟩ := hc_ne
    have hneg_all : ∀ j : Fin m, (d j.succ : ℝ) * (c j * c j) ≤ 0 := fun j =>
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (hd_neg j).le) (mul_self_nonneg _)
    have hneg_j₀ : (d j₀.succ : ℝ) * (c j₀ * c j₀) < 0 :=
      mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr (hd_neg j₀)) (mul_self_pos.mpr hj₀)
    have hsum_neg : ∑ j : Fin m, -((d j.succ : ℝ) * (c j * c j)) > 0 :=
      Finset.sum_pos' (fun j _ => neg_nonneg.mpr (hneg_all j))
        ⟨j₀, Finset.mem_univ _, neg_pos.mpr hneg_j₀⟩
    rw [Finset.sum_neg_distrib] at hsum_neg; linarith

/-- Key compactness lemma: on any subspace `W ⊆ ℝ^n` where a real matrix `GR` is strictly
negative definite, the integer vectors `v ∈ ℤ^n ∩ W` of bounded `-vᵀ GR v ≤ M` form a FINITE set. -/
theorem negDef_int_ball_finite {n : ℕ} (GR : Matrix (Fin n) (Fin n) ℝ)
    (W : Submodule ℝ (Fin n → ℝ))
    (hneg : ∀ w ∈ W, w ≠ 0 → dotProduct w (GR.mulVec w) < 0) (M : ℝ) :
    {v : Fin n → ℤ | (fun i => (v i : ℝ)) ∈ W ∧ -(dotProduct (fun i => (v i : ℝ))
      (GR.mulVec fun i => (v i : ℝ))) ≤ M}.Finite := by
  let q : (Fin n → ℝ) → ℝ := fun w => -(dotProduct w (GR.mulVec w))
  have hq_cont : Continuous q := by
    unfold q
    refine Continuous.neg ?_
    simp only [dotProduct, Matrix.mulVec]
    refine continuous_finset_sum _ fun i _ => ?_
    refine (continuous_apply i).mul ?_
    refine continuous_finset_sum _ fun j _ => ?_
    exact continuous_const.mul (continuous_apply j)
  let K : Set (Fin n → ℝ) := (W : Set (Fin n → ℝ)) ∩ Metric.sphere (0 : Fin n → ℝ) 1
  by_cases hK_ne : K.Nonempty
  · have hK_compact : IsCompact K :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).inter_left (Submodule.closed_of_finiteDimensional W)
    obtain ⟨w₀, hw₀K, hw₀_min⟩ := hK_compact.exists_isMinOn hK_ne hq_cont.continuousOn
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      have h1 : ‖w₀‖ = 1 := by simpa using hw₀K.2
      rw [h0, norm_zero] at h1; norm_num at h1
    have hε_pos : 0 < q w₀ := neg_pos.mpr (hneg w₀ hw₀K.1 hw₀_ne)
    let B : ℤ := Int.ceil (Real.sqrt (max M 0 / q w₀)) + 1
    have hsub : {v : Fin n → ℤ | (fun i => (v i : ℝ)) ∈ W ∧ q (fun i => (v i : ℝ)) ≤ M} ⊆
        {v : Fin n → ℤ | ∀ i : Fin n, v i ∈ Set.Icc (-B) B} := by
      intro v ⟨hvW, hvM⟩ i
      let vR : Fin n → ℝ := fun k => (v k : ℝ)
      by_cases hv0 : vR = 0
      · have hvi0 : v i = 0 := Int.cast_eq_zero.mp (congrFun hv0 i)
        have hBpos : (0 : ℤ) ≤ B := by
          have : (0 : ℝ) ≤ Real.sqrt (max M 0 / q w₀) := Real.sqrt_nonneg _
          have h1 : (0 : ℤ) ≤ Int.ceil (Real.sqrt (max M 0 / q w₀)) := Int.ceil_nonneg this
          omega
        rw [hvi0]; exact ⟨by omega, hBpos⟩
      · have hnorm_pos : 0 < ‖vR‖ := norm_pos_iff.mpr hv0
        let u : Fin n → ℝ := ‖vR‖⁻¹ • vR
        have huK : u ∈ K := by
          refine ⟨W.smul_mem _ hvW, ?_⟩
          simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hqu : q w₀ ≤ q u := hw₀_min huK
        have hq_scale : q u = q vR / ‖vR‖ ^ 2 := by
          simp only [q, u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          field_simp [hnorm_pos.ne']
        rw [hq_scale, le_div_iff₀ (sq_pos_of_pos hnorm_pos)] at hqu
        have hsq_le : ‖vR‖ ^ 2 ≤ max M 0 / q w₀ := by
          rw [le_div_iff₀ hε_pos]
          have : q vR ≤ max M 0 := le_trans hvM (le_max_left M 0)
          linarith
        have hnorm_le : ‖vR‖ ≤ Real.sqrt (max M 0 / q w₀) := by
          rw [← Real.sqrt_sq hnorm_pos.le]
          exact Real.sqrt_le_sqrt hsq_le
        have habs_le : |(v i : ℝ)| ≤ Real.sqrt (max M 0 / q w₀) :=
          le_trans (norm_le_pi_norm vR i) hnorm_le
        have hleB : |(v i : ℝ)| ≤ (B : ℝ) := by
          have hceil := Int.le_ceil (Real.sqrt (max M 0 / q w₀))
          have hBcast : (B : ℝ) = (Int.ceil (Real.sqrt (max M 0 / q w₀)) : ℝ) + 1 := by
            simp [B]
          linarith
        have hleBZ : |v i| ≤ B := by
          have hcast : ((|v i| : ℤ) : ℝ) ≤ (B : ℝ) := by rw [Int.cast_abs]; exact hleB
          exact_mod_cast hcast
        exact abs_le.mp hleBZ
    have hbox_fin : {v : Fin n → ℤ | ∀ i : Fin n, v i ∈ Set.Icc (-B) B}.Finite := by
      have h1 : (Set.univ.pi fun _ : Fin n => Set.Icc (-B) B).Finite :=
        Set.Finite.pi fun _ => Set.finite_Icc (-B) B
      exact h1.subset fun v hv i _ => hv i
    exact hbox_fin.subset hsub
  · have hsub : {v : Fin n → ℤ | (fun i => (v i : ℝ)) ∈ W ∧ q (fun i => (v i : ℝ)) ≤ M} ⊆ {0} := by
      intro v ⟨hvW, _⟩
      rw [Set.mem_singleton_iff]
      by_contra hv0
      have hvR_ne : (fun i => (v i : ℝ)) ≠ 0 :=
        fun h => hv0 (funext fun i => Int.cast_eq_zero.mp (congrFun h i))
      have hnorm_pos : 0 < ‖(fun i => (v i : ℝ))‖ := norm_pos_iff.mpr hvR_ne
      apply hK_ne
      refine ⟨‖(fun i => (v i : ℝ))‖⁻¹ • (fun i => (v i : ℝ)), W.smul_mem _ hvW, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    exact (Set.finite_singleton 0).subset hsub

theorem matBilin_eq_dotProduct_mulVec {n : ℕ} (R : Type*) [CommRing R]
    (G : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → R) :
    matBilin R G x y = dotProduct x ((G.map (Int.castRingHom R)).mulVec y) := by
  simp only [matBilin, Matrix.toBilin'_apply']

theorem matBilin_int_eq_dotProduct {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) :
    matBilin ℤ G x y = dotProduct x (G.mulVec y) := by
  rw [matBilin_eq_dotProduct_mulVec]; simp

theorem matBilin_castVec {n : ℕ} (R : Type*) [CommRing R]
    (G : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) :
    matBilin R G (castVec R x) (castVec R y) = ((dotProduct x (G.mulVec y) : ℤ) : R) := by
  rw [matBilin_apply, dotProduct]
  simp only [Matrix.mulVec, dotProduct, castVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring

theorem intRootRefl_apply {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.transpose = G)
    (r : Fin n → ℤ) (hr : matBilin ℤ G r r = -2) (x : Fin n → ℚ) :
    (intRootRefl hG r hr).val x = x + matBilin ℚ G x (castVec ℚ r) • castVec ℚ r := rfl

theorem intRootRefl_sq {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.transpose = G)
    (r : Fin n → ℤ) (hr : matBilin ℤ G r r = -2) :
    intRootRefl hG r hr * intRootRefl hG r hr = 1 := by
  have hrQ : matBilin ℚ G (castVec ℚ r) (castVec ℚ r) = -2 := by
    rw [matBilin_castVec, ← matBilin_int_eq_dotProduct, hr]; norm_num
  apply Subtype.ext; apply LinearEquiv.ext; intro x
  change (intRootRefl hG r hr).val ((intRootRefl hG r hr).val x) = x
  rw [intRootRefl_apply, intRootRefl_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hrQ]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem reflSubgroup_normal {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.transpose = G) :
    (reflSubgroup hG).Normal := by
  constructor
  intro s hs g
  induction hs using Subgroup.closure_induction with
  | mem _ hmem =>
    obtain ⟨r, hr, rfl⟩ := hmem
    have hgr_int : g.val (castVec ℚ r) ∈ stdIntLattice n :=
      (g.2.2 (castVec ℚ r)).mpr fun j => ⟨r j, rfl⟩
    choose r' hr' using hgr_int
    have hr'_vec : g.val (castVec ℚ r) = castVec ℚ r' := funext fun j => (hr' j).symm
    have hr'_norm : matBilin ℤ G r' r' = -2 := by
      have h1 : matBilin ℚ G (castVec ℚ r') (castVec ℚ r') =
          matBilin ℚ G (castVec ℚ r) (castVec ℚ r) := by
        rw [← hr'_vec]; exact g.2.1 _ _
      rw [matBilin_castVec, matBilin_castVec, ← matBilin_int_eq_dotProduct,
        ← matBilin_int_eq_dotProduct, hr] at h1
      exact_mod_cast h1
    have hconj : g * intRootRefl hG r hr * g⁻¹ = intRootRefl hG r' hr'_norm := by
      apply Subtype.ext; apply LinearEquiv.ext; intro x
      change g.val ((intRootRefl hG r hr).val (g.val.symm x)) =
        (intRootRefl hG r' hr'_norm).val x
      rw [intRootRefl_apply, intRootRefl_apply, map_add, map_smul, g.val.apply_symm_apply, hr'_vec]
      have hip : matBilin ℚ G (g.val.symm x) (castVec ℚ r) = matBilin ℚ G x (castVec ℚ r') := by
        have h := g.2.1 (g.val.symm x) (castVec ℚ r)
        rw [g.val.apply_symm_apply, hr'_vec] at h; exact h.symm
      rw [hip]
    rw [hconj]
    exact Subgroup.subset_closure ⟨r', hr'_norm, rfl⟩
  | one => simp
  | mul a b _ _ ha hb =>
    have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
    rw [this]; exact (reflSubgroup hG).mul_mem ha hb
  | inv a _ ha =>
    have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
    rw [this]; exact (reflSubgroup hG).inv_mem ha

/-! ### 2. Lemma 5.1 (`lem:cusp-quotient`): Virtual abelianity of isotropic cusp stabilizers -/

/-- A subgroup `H ≤ G` is virtually abelian if it contains a finite-index abelian subgroup `A ≤ H`. -/
def IsVirtuallyAbelian {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ A : Subgroup G, A ≤ H ∧ (A.subgroupOf H).index ≠ 0 ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a

/-- Isotropic cusp stabilizer `Stab_{O(L)}(c) = {g ∈ IntOrthGroup G | g c = c}`. -/
def CuspStab {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) :
    Subgroup (IntOrthGroup G) where
  carrier := {g | g.val (castVec ℚ c) = castVec ℚ c}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change a.val (b.val _) = _; rw [hb, ha]
  inv_mem' {a} ha := by
    change a.val.symm (castVec ℚ c) = castVec ℚ c
    have := congrArg a.val.symm ha
    simpa using this.symm

/-- **Lemma 10.1(b) (`lem:cusp-quotient`)** (unconditional):
For ANY symmetric integral matrix `G` of Lorentzian signature `(1, n - 1)` and ANY nonzero
isotropic vector `c ∈ ℤ^n` (`cᵀ G c = 0`), the cusp stabilizer `CuspStab G c` is virtually abelian. -/
theorem cuspStab_isVirtuallyAbelian {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (hG : G.transpose = G) (hsig : HasSigOneNeg G)
    (c : Fin n → ℤ) (hc_ne : c ≠ 0) (hc_iso : dotProduct c (G.mulVec c) = 0) :
    IsVirtuallyAbelian (CuspStab G c) := by
  classical
  let GR : Matrix (Fin n) (Fin n) ℝ := G.map (Int.castRingHom ℝ)
  let GQ : Matrix (Fin n) (Fin n) ℚ := G.map (Int.castRingHom ℚ)
  let cQ : Fin n → ℚ := castVec ℚ c
  let cR : Fin n → ℝ := castVec ℝ c
  have hGR_symm : ∀ u v : Fin n → ℝ, dotProduct u (GR.mulVec v) = dotProduct v (GR.mulVec u) :=
    fun u v => by
      have := (matBilin_isSymm ℝ hG).eq u v
      simpa only [matBilin_eq_dotProduct_mulVec, GR] using this
  have hGQ_symm : ∀ u v : Fin n → ℚ, matBilin ℚ G u v = matBilin ℚ G v u :=
    fun u v => (matBilin_isSymm ℚ hG).eq u v
  obtain ⟨e₀, W₀, he₀_pos, hW₀_dim, hW₀_ort, hW₀_neg⟩ := hsig
  have hGR_nd : ∀ u : Fin n → ℝ, (∀ v, dotProduct u (GR.mulVec v) = 0) → u = 0 := by
    intro u hu
    have he₀_not : e₀ ∉ W₀ := fun h => by have := hW₀_ort e₀ h; linarith
    have hsup : Submodule.span ℝ {e₀} ⊔ W₀ = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hinf : Submodule.span ℝ {e₀} ⊓ W₀ = ⊥ := by
        rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx1
        by_cases ha : a = 0
        · simp [ha]
        · have : e₀ ∈ W₀ := by
            have := W₀.smul_mem a⁻¹ hx2
            rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
          exact (he₀_not this).elim
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {e₀}) W₀
      rw [hinf, finrank_bot, add_zero,
        finrank_span_singleton (fun h0 => by rw [h0, zero_dotProduct] at he₀_pos; linarith),
        hW₀_dim] at h1
      have hpos_n : 1 ≤ n := by
        by_contra h0; push_neg at h0
        have hn0 : n = 0 := by omega
        subst hn0
        have : e₀ = 0 := funext fun i => i.elim0
        rw [this, zero_dotProduct] at he₀_pos; linarith
      rw [Module.finrank_pi, Fintype.card_fin]; omega
    obtain ⟨x₁, hx₁, x₂, hx₂, hux⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := u))
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    have h1 := hu e₀
    rw [← hux, add_dotProduct, smul_dotProduct, hGR_symm x₂ e₀, hW₀_ort x₂ hx₂, add_zero,
      smul_eq_mul] at h1
    have ha0 : a = 0 := (mul_eq_zero.mp h1).resolve_right he₀_pos.ne'
    subst ha0; simp only [zero_smul, zero_add] at hux
    subst hux
    by_contra hx2_ne
    have hlt := hW₀_neg x₂ hx₂ hx2_ne
    have heq := hu x₂
    linarith
  have hcR_ne : cR ≠ 0 := fun h => hc_ne (funext fun i => Int.cast_eq_zero.mp (congrFun h i))
  have hcQ_iso : matBilin ℚ G cQ cQ = 0 := by
    rw [matBilin_castVec, hc_iso]; norm_num
  have hw_ex : ∃ wQ : Fin n → ℚ, matBilin ℚ G cQ wQ = 1 ∧ matBilin ℚ G wQ wQ = 0 := by
    have hgc_ne : GQ.mulVec cQ ≠ 0 := by
      intro h0
      apply hcR_ne; apply hGR_nd; intro v
      rw [hGR_symm]
      have hGRc : GR.mulVec cR = 0 := by
        ext i; have hi := congrFun h0 i
        have hcast : (GR.mulVec cR) i = ((GQ.mulVec cQ i : ℚ) : ℝ) := by
          simp [GR, GQ, cR, cQ, castVec, Matrix.mulVec, dotProduct]
        rw [hcast, hi]; simp
      rw [hGRc, dotProduct_zero]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, GQ.mulVec cQ i₀ ≠ 0 := by
      by_contra! hall; exact hgc_ne (funext hall)
    let w₀ : Fin n → ℚ := (GQ.mulVec cQ i₀)⁻¹ • Pi.single i₀ 1
    have hcw₀ : matBilin ℚ G cQ w₀ = 1 := by
      rw [hGQ_symm, matBilin_eq_dotProduct_mulVec]
      change dotProduct ((GQ.mulVec cQ i₀)⁻¹ • Pi.single i₀ 1) (GQ.mulVec cQ) = 1
      rw [smul_dotProduct, smul_eq_mul]
      have hdot : dotProduct (Pi.single i₀ (1 : ℚ)) (GQ.mulVec cQ) = GQ.mulVec cQ i₀ := by
        simp [dotProduct, Pi.single_apply]
      rw [hdot, inv_mul_cancel₀ hi₀]
    let wQ : Fin n → ℚ := w₀ - (matBilin ℚ G w₀ w₀ / 2) • cQ
    refine ⟨wQ, ?_, ?_⟩
    · simp only [wQ, map_sub, map_smul, smul_eq_mul, hcw₀, hcQ_iso]; ring
    · simp only [wQ, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hcw₀, hGQ_symm w₀ cQ, hcQ_iso]; ring
  obtain ⟨wQ, hcwQ, hwwQ⟩ := hw_ex
  let πW : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x => x - matBilin ℚ G wQ x • cQ - matBilin ℚ G cQ x • wQ
      map_add' := fun x y => by simp only [map_add, add_smul]; abel
      map_smul' := fun r x => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul] }
  have hπW_c : ∀ x, matBilin ℚ G cQ (πW x) = 0 := fun x => by
    simp only [πW, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, smul_eq_mul, hcQ_iso, hcwQ]
    ring
  have hπW_w : ∀ x, matBilin ℚ G wQ (πW x) = 0 := fun x => by
    simp only [πW, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_smul, smul_eq_mul, hwwQ,
      hGQ_symm wQ cQ, hcwQ]
    ring
  have hπW_c_zero : πW cQ = 0 := by
    simp only [πW, LinearMap.coe_mk, AddHom.coe_mk, hGQ_symm wQ cQ, hcwQ, hcQ_iso, one_smul,
      zero_smul, sub_self]
  let wR : Fin n → ℝ := fun i => (wQ i : ℝ)
  let WR : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {x | dotProduct cR (GR.mulVec x) = 0 ∧ dotProduct wR (GR.mulVec x) = 0}
      add_mem' := fun hx hy => ⟨by rw [Matrix.mulVec_add, dotProduct_add, hx.1, hy.1, add_zero],
        by rw [Matrix.mulVec_add, dotProduct_add, hx.2, hy.2, add_zero]⟩
      zero_mem' := ⟨by simp, by simp⟩
      smul_mem' := fun r _ hx => ⟨by rw [Matrix.mulVec_smul, dotProduct_smul, hx.1, smul_zero],
        by rw [Matrix.mulVec_smul, dotProduct_smul, hx.2, smul_zero]⟩ }
  have hbilR : ∀ u v : Fin n → ℚ,
      dotProduct (fun i => (u i : ℝ)) (GR.mulVec fun i => (v i : ℝ)) =
        (matBilin ℚ G u v : ℝ) := fun u v => by
    rw [matBilin_eq_dotProduct_mulVec]
    simp [GR, dotProduct, Matrix.mulVec]
  have hcwR : dotProduct cR (GR.mulVec wR) = 1 := by
    have h1 := hbilR cQ wQ; rw [hcwQ, Rat.cast_one] at h1
    simpa [cR, wR, cQ] using h1
  have hccR : dotProduct cR (GR.mulVec cR) = 0 := by
    have h1 := hbilR cQ cQ; rw [hcQ_iso, Rat.cast_zero] at h1
    simpa [cR, cQ, castVec] using h1
  have hwwR : dotProduct wR (GR.mulVec wR) = 0 := by
    have h1 := hbilR wQ wQ; rw [hwwQ, Rat.cast_zero] at h1
    simpa [wR] using h1
  have hWR_neg : ∀ x ∈ WR, x ≠ 0 → dotProduct x (GR.mulVec x) < 0 := by
    intro x hx hx_ne
    let p : Fin n → ℝ := cR + wR
    have hp_pos : 0 < dotProduct p (GR.mulVec p) := by
      simp only [p, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hccR, hwwR, hcwR,
        hGR_symm wR cR]; norm_num
    have hpx : dotProduct p (GR.mulVec x) = 0 := by
      simp only [p, add_dotProduct, hx.1, hx.2, add_zero]
    have hpx_li : LinearIndependent ℝ ![p, x] := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      have h1 := congrArg (fun v => dotProduct p (GR.mulVec v)) ha
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hpx, mul_zero, add_zero, Matrix.mulVec_zero, dotProduct_zero] at h1
      have ha0 : a 0 = 0 := (mul_eq_zero.mp h1).resolve_right hp_pos.ne'
      rw [ha0, zero_smul, zero_add] at ha
      have ha1 : a 1 = 0 := (smul_eq_zero.mp ha).resolve_right hx_ne
      intro i; fin_cases i; exact ha0; exact ha1
    let P2 : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range ![p, x])
    have hP2_dim : Module.finrank ℝ P2 = 2 := by
      rw [finrank_span_eq_card hpx_li, Fintype.card_fin]
    have hinf_pos : 0 < Module.finrank ℝ ↥(P2 ⊓ W₀) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq P2 W₀
      have h2 : Module.finrank ℝ ↥(P2 ⊔ W₀) ≤ n := by
        simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le (P2 ⊔ W₀)
      omega
    have hinf_ne : P2 ⊓ W₀ ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hinf_pos; omega
    obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    have hzP2 : z ∈ P2 := hz_mem.1
    rw [Submodule.mem_span_range_iff_exists_fun] at hzP2
    obtain ⟨a, rfl⟩ := hzP2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hz_ne hz_mem
    have hz_neg : dotProduct (a 0 • p + a 1 • x) (GR.mulVec (a 0 • p + a 1 • x)) < 0 :=
      hW₀_neg _ hz_mem.2 hz_ne
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hpx, hGR_symm x p, mul_zero, add_zero,
      zero_add] at hz_neg
    have ha0_nn : 0 ≤ (a 0 * a 0) * dotProduct p (GR.mulVec p) :=
      mul_nonneg (mul_self_nonneg _) hp_pos.le
    have hprod : (a 1 * a 1) * dotProduct x (GR.mulVec x) < 0 := by linarith
    by_contra hge; push_neg at hge
    linarith [mul_nonneg (mul_self_nonneg (a 1)) hge]
  let A : Subgroup (IntOrthGroup G) :=
    { carrier := {g | g ∈ CuspStab G c ∧ ∀ x : Fin n → ℚ, matBilin ℚ G cQ x = 0 → πW (g.val x) = πW x}
      one_mem' := ⟨(CuspStab G c).one_mem, fun _ _ => rfl⟩
      mul_mem' := by
        rintro g₁ g₂ ⟨h1c, h1W⟩ ⟨h2c, h2W⟩
        refine ⟨(CuspStab G c).mul_mem h1c h2c, fun x hx => ?_⟩
        have hg2_ort : matBilin ℚ G cQ (g₂.val x) = 0 := by
          have := g₂.2.1 cQ x; rw [h2c] at this; rw [this, hx]
        change πW (g₁.val (g₂.val x)) = πW x
        rw [h1W _ hg2_ort, h2W x hx]
      inv_mem' := by
        rintro g ⟨hc, hW⟩
        refine ⟨(CuspStab G c).inv_mem hc, fun x hx => ?_⟩
        have hginv_ort : matBilin ℚ G cQ (g⁻¹.val x) = 0 := by
          have := g⁻¹.2.1 cQ x
          have hcinv : g⁻¹.val cQ = cQ := (CuspStab G c).inv_mem hc
          rw [hcinv] at this; rw [this, hx]
        have h1 := hW (g⁻¹.val x) hginv_ort
        have hinv : g.val (g⁻¹.val x) = x := by
          change (g * g⁻¹).val x = x; rw [mul_inv_cancel]; rfl
        rw [hinv] at h1; exact h1.symm }
  have hA_le : A ≤ CuspStab G c := fun _ hg => hg.1
  have hA_abel : ∀ g₁ ∈ A, ∀ g₂ ∈ A, g₁ * g₂ = g₂ * g₁ := by
    rintro g₁ ⟨h1c, h1W⟩ g₂ ⟨h2c, h2W⟩
    have hformula : ∀ (g : IntOrthGroup G), g ∈ CuspStab G c →
        (∀ x, matBilin ℚ G cQ x = 0 → πW (g.val x) = πW x) →
        let u := πW (g.val wQ)
        (∀ x, matBilin ℚ G cQ x = 0 → g.val x = x - matBilin ℚ G u x • cQ) ∧
        g.val wQ = wQ + u - (matBilin ℚ G u u / 2) • cQ := by
      intro g hgc hgW u
      have hcw_g : matBilin ℚ G cQ (g.val wQ) = 1 := by
        have := g.2.1 cQ wQ; rw [hgc] at this; rw [this, hcwQ]
      have hdecomp_w : g.val wQ = wQ + u + matBilin ℚ G wQ (g.val wQ) • cQ := by
        have : u = g.val wQ - matBilin ℚ G wQ (g.val wQ) • cQ - (1 : ℚ) • wQ := by
          simp only [u, πW, LinearMap.coe_mk, AddHom.coe_mk, hcw_g]
        rw [this, one_smul]; abel
      have hu_c : matBilin ℚ G cQ u = 0 := hπW_c (g.val wQ)
      have hu_w : matBilin ℚ G wQ u = 0 := hπW_w (g.val wQ)
      have ht_val : matBilin ℚ G wQ (g.val wQ) = -(matBilin ℚ G u u / 2) := by
        have h0 : matBilin ℚ G (g.val wQ) (g.val wQ) = 0 := by rw [g.2.1, hwwQ]
        rw [hdecomp_w] at h0
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hwwQ, hcwQ, hcQ_iso, hGQ_symm wQ cQ, hGQ_symm u wQ, hGQ_symm u cQ, hu_w, hu_c] at h0
        linarith
      refine ⟨fun x hx => ?_, ?_⟩
      · have hgx_ort : matBilin ℚ G cQ (g.val x) = 0 := by
          have := g.2.1 cQ x; rw [hgc] at this; rw [this, hx]
        have hdiff : πW (g.val x - x) = 0 := by rw [map_sub, hgW x hx, sub_self]
        have hgx_eq : g.val x = x + matBilin ℚ G wQ (g.val x - x) • cQ := by
          have h1 : πW (g.val x - x) = (g.val x - x) - matBilin ℚ G wQ (g.val x - x) • cQ -
              matBilin ℚ G cQ (g.val x - x) • wQ := rfl
          have hcx : matBilin ℚ G cQ (g.val x - x) = 0 := by rw [map_sub, hgx_ort, hx, sub_self]
          rw [hdiff, hcx, zero_smul, sub_zero] at h1
          exact eq_add_of_sub_eq' (sub_eq_zero.mp h1.symm)
        have hlam : matBilin ℚ G wQ (g.val x - x) = -matBilin ℚ G u x := by
          have hip2 := g.2.1 wQ x
          rw [hdecomp_w, hgx_eq] at hip2
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            hcQ_iso, hcwQ, hGQ_symm wQ cQ, hx, hGQ_symm u cQ, hu_c] at hip2
          linarith
        rw [hgx_eq, hlam, neg_smul, sub_eq_add_neg]
      · rw [hdecomp_w, ht_val, neg_smul, sub_eq_add_neg]
    obtain ⟨h1x, h1w⟩ := hformula g₁ h1c h1W
    obtain ⟨h2x, h2w⟩ := hformula g₂ h2c h2W
    let u₁ := πW (g₁.val wQ)
    let u₂ := πW (g₂.val wQ)
    have hact_x : ∀ x, matBilin ℚ G cQ x = 0 → (g₁ * g₂).val x = (g₂ * g₁).val x := fun x hx => by
      change g₁.val (g₂.val x) = g₂.val (g₁.val x)
      rw [h2x x hx, h1x x hx, map_sub, map_smul, map_sub, map_smul, h1c, h2c, h1x x hx, h2x x hx]
      abel
    have hact_w : (g₁ * g₂).val wQ = (g₂ * g₁).val wQ := by
      have hL : g₁.val (g₂.val wQ) =
          wQ + u₁ - (matBilin ℚ G u₁ u₁ / 2) • cQ + (u₂ - matBilin ℚ G u₁ u₂ • cQ) -
          (matBilin ℚ G u₂ u₂ / 2) • cQ := by
        rw [h2w, map_sub, map_add, map_smul, h1w, h1x u₂ (hπW_c _), h1c]
      have hR : g₂.val (g₁.val wQ) =
          wQ + u₂ - (matBilin ℚ G u₂ u₂ / 2) • cQ + (u₁ - matBilin ℚ G u₂ u₁ • cQ) -
          (matBilin ℚ G u₁ u₁ / 2) • cQ := by
        rw [h1w, map_sub, map_add, map_smul, h2w, h2x u₁ (hπW_c _), h2c]
      change g₁.val (g₂.val wQ) = g₂.val (g₁.val wQ)
      rw [hL, hR, hGQ_symm u₁ u₂]; abel
    apply Subtype.ext; apply LinearEquiv.ext; intro x
    have hx_decomp : x = matBilin ℚ G cQ x • wQ + (x - matBilin ℚ G cQ x • wQ) := by abel
    have hx_ort : matBilin ℚ G cQ (x - matBilin ℚ G cQ x • wQ) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul, hcwQ]; ring
    conv_lhs => rw [hx_decomp, map_add, map_smul]
    conv_rhs => rw [hx_decomp, map_add, map_smul]
    rw [hact_w, hact_x _ hx_ort]
  have hA_finIdx : (A.subgroupOf (CuspStab G c)).index ≠ 0 := by
    let eQ : Fin n → (Fin n → ℚ) := fun i => Pi.single i 1
    let D : ℕ := (Finset.univ.prod fun i : Fin n =>
      Finset.univ.prod fun j : Fin n => (πW (eQ i) j).den)
    have hD_pos : 0 < D := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _
    have hD_clear : ∀ x ∈ stdIntLattice n,
        ∀ j : Fin n, ∃ z : ℤ, (D : ℚ) * πW x j = z := by
      intro x hx j
      choose xz hxz using hx
      have hx_eq : x = ∑ i : Fin n, (xz i : ℚ) • eQ i := by
        ext k; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eQ, Pi.single_apply]
        rw [Finset.sum_eq_single k]
        · simp [hxz k]
        · intro b _ hbk; simp [Ne.symm hbk]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hterm : ∀ i : Fin n, ∃ z : ℤ, (D : ℚ) * πW (eQ i) j = z := fun i => by
        have hdvd : (πW (eQ i) j).den ∣ D :=
          dvd_trans (Finset.dvd_prod_of_mem (fun l => (πW (eQ i) l).den) (Finset.mem_univ j))
            (Finset.dvd_prod_of_mem (fun k => Finset.univ.prod fun l => (πW (eQ k) l).den)
              (Finset.mem_univ i))
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨(q : ℤ) * (πW (eQ i) j).num, ?_⟩
        rw [hq, Nat.cast_mul, mul_comm (((πW (eQ i) j).den : ℚ)), mul_assoc, Rat.den_mul_eq_num]; push_cast; ring
      choose zi hzi using hterm
      refine ⟨∑ i : Fin n, xz i * zi i, ?_⟩
      rw [hx_eq, map_sum, Finset.sum_apply, Finset.mul_sum]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hzi i]; ring
    let Vperp : Submodule ℚ (Fin n → ℚ) :=
      { carrier := {x | matBilin ℚ G cQ x = 0}
        add_mem' := fun hx hy => by
          show matBilin ℚ G cQ (_ + _) = 0
          rw [map_add, hx, hy, add_zero]
        zero_mem' := by show matBilin ℚ G cQ 0 = 0; simp
        smul_mem' := fun r _ hx => by
          show matBilin ℚ G cQ (r • _) = 0
          rw [map_smul, hx, smul_zero] }
    let B0 := Module.finBasis ℚ Vperp
    let mult : Fin (Module.finrank ℚ Vperp) → ℕ :=
      fun k => Finset.univ.prod fun j : Fin n => ((B0 k).val j).den
    have hmult_pos : ∀ k, 0 < mult k := fun k => Finset.prod_pos fun _ _ => Rat.den_pos _
    let bInt : Fin (Module.finrank ℚ Vperp) → (Fin n → ℚ) := fun k => (mult k : ℚ) • (B0 k).val
    have hbInt_int : ∀ k, bInt k ∈ stdIntLattice n := fun k i => by
      have hdvd : ((B0 k).val i).den ∣ mult k :=
        Finset.dvd_prod_of_mem (fun j => ((B0 k).val j).den) (Finset.mem_univ i)
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(q : ℤ) * ((B0 k).val i).num, ?_⟩
      change (((q : ℤ) * ((B0 k).val i).num : ℤ) : ℚ) = (mult k : ℚ) * (B0 k).val i
      rw [hq, Nat.cast_mul, mul_comm (((B0 k).val i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
      push_cast; ring
    have hbInt_perp : ∀ k, matBilin ℚ G cQ (bInt k) = 0 := fun k => by
      have hprop : matBilin ℚ G cQ (B0 k).val = 0 := (B0 k).property
      show matBilin ℚ G cQ ((mult k : ℚ) • (B0 k).val) = 0
      rw [map_smul, hprop, smul_zero]
    have hΦ_ex : ∀ (g : CuspStab G c) (k : Fin (Module.finrank ℚ Vperp)),
        ∃ v : Fin n → ℤ, (∀ j, (v j : ℚ) = (D : ℚ) * πW (g.val.val (bInt k)) j) := fun g k => by
      have hgb_int := (g.val.2.2 (bInt k)).mpr (hbInt_int k)
      choose z hz using hD_clear _ hgb_int
      exact ⟨z, fun j => (hz j).symm⟩
    choose Φ hΦ using hΦ_ex
    let M : ℝ := ∑ k : Fin (Module.finrank ℚ Vperp),
      |((D : ℝ) ^ 2 * (matBilin ℚ G (bInt k) (bInt k) : ℝ))| + 1
    have hball_fin := negDef_int_ball_finite GR WR hWR_neg M
    have hΦ_mem : ∀ g k, Φ g k ∈ {v : Fin n → ℤ | (fun i => (v i : ℝ)) ∈ WR ∧
        -(dotProduct (fun i => (v i : ℝ)) (GR.mulVec fun i => (v i : ℝ))) ≤ M} := by
      intro g k
      have hvecR : (fun i => ((Φ g k i : ℤ) : ℝ)) =
          fun i => ((D : ℚ) * πW (g.val.val (bInt k)) i : ℝ) := funext fun i => by
        have := congrArg (Rat.cast (K := ℝ)) (hΦ g k i); simpa using this
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have h1 := hbilR cQ ((D : ℚ) • πW (g.val.val (bInt k)))
        have h0 : matBilin ℚ G cQ ((D : ℚ) • πW (g.val.val (bInt k))) = 0 := by
          rw [map_smul, hπW_c, smul_zero]
        rw [h0, Rat.cast_zero] at h1
        simpa [hvecR, cR, cQ] using h1
      · have h1 := hbilR wQ ((D : ℚ) • πW (g.val.val (bInt k)))
        have h0 : matBilin ℚ G wQ ((D : ℚ) • πW (g.val.val (bInt k))) = 0 := by
          rw [map_smul, hπW_w, smul_zero]
        rw [h0, Rat.cast_zero] at h1
        simpa [hvecR, wR] using h1
      · have h1 := hbilR ((D : ℚ) • πW (g.val.val (bInt k))) ((D : ℚ) • πW (g.val.val (bInt k)))
        have hπ_norm : matBilin ℚ G (πW (g.val.val (bInt k))) (πW (g.val.val (bInt k))) =
            matBilin ℚ G (bInt k) (bInt k) := by
          have hg_ort : matBilin ℚ G cQ (g.val.val (bInt k)) = 0 := by
            have := g.val.2.1 cQ (bInt k); rw [g.property] at this; rw [this, hbInt_perp k]
          simp only [πW, LinearMap.coe_mk, AddHom.coe_mk, hg_ort, zero_smul, sub_zero,
            map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
            hcQ_iso, hGQ_symm (g.val.val (bInt k)) cQ, g.val.2.1]
          ring
        have h2 : matBilin ℚ G ((D : ℚ) • πW (g.val.val (bInt k))) ((D : ℚ) • πW (g.val.val (bInt k))) =
            (D : ℚ) ^ 2 * matBilin ℚ G (bInt k) (bInt k) := by
          rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hπ_norm]; ring
        rw [h2] at h1
        have hnorm_eq : -(dotProduct (fun i => ((Φ g k i : ℤ) : ℝ))
            (GR.mulVec fun i => ((Φ g k i : ℤ) : ℝ))) =
            -((D : ℝ) ^ 2 * (matBilin ℚ G (bInt k) (bInt k) : ℝ)) := by
          have h1' : dotProduct (fun i => (D : ℝ) * (πW (g.val.val (bInt k)) i : ℝ))
              (GR.mulVec fun i => (D : ℝ) * (πW (g.val.val (bInt k)) i : ℝ)) =
              (D : ℝ) ^ 2 * (matBilin ℚ G (bInt k) (bInt k) : ℝ) := by
            simpa [Pi.smul_apply, smul_eq_mul] using h1
          have hvecR' : (fun i => ((Φ g k i : ℤ) : ℝ)) =
              fun i => (D : ℝ) * (πW (g.val.val (bInt k)) i : ℝ) := by
            simpa [Rat.cast_natCast] using hvecR
          rw [hvecR', h1']
        rw [hnorm_eq]
        have hle_abs : -((D : ℝ) ^ 2 * (matBilin ℚ G (bInt k) (bInt k) : ℝ)) ≤
            |(D : ℝ) ^ 2 * (matBilin ℚ G (bInt k) (bInt k) : ℝ)| := neg_le_abs _
        have hle_sum : |(D : ℝ) ^ 2 * (matBilin ℚ G (bInt k) (bInt k) : ℝ)| ≤
            ∑ j : Fin (Module.finrank ℚ Vperp), |(D : ℝ) ^ 2 * (matBilin ℚ G (bInt j) (bInt j) : ℝ)| :=
          Finset.single_le_sum (f := fun j : Fin (Module.finrank ℚ Vperp) =>
            |(D : ℝ) ^ 2 * (matBilin ℚ G (bInt j) (bInt j) : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
        dsimp only [M]; linarith
    let Ksub := A.subgroupOf (CuspStab G c)
    have hΦ_coset : ∀ g₁ g₂ : CuspStab G c, Φ g₁ = Φ g₂ →
        (g₁ : CuspStab G c)⁻¹ * g₂ ∈ Ksub := by
      intro g₁ g₂ hΦeq
      refine ⟨(CuspStab G c).mul_mem ((CuspStab G c).inv_mem g₁.property) g₂.property, fun x hx => ?_⟩
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hπ_eq_b : ∀ k, πW (g₁.val.val (bInt k)) = πW (g₂.val.val (bInt k)) := fun k => by
        ext j
        have h1 := hΦ g₁ k j; have h2 := hΦ g₂ k j
        rw [hΦeq] at h1
        exact mul_left_cancel₀ hD_ne (h1.symm.trans h2)
      have hπ_eq_all : ∀ y : Fin n → ℚ, matBilin ℚ G cQ y = 0 →
          πW (g₁.val.val y) = πW (g₂.val.val y) := by
        intro y hy
        let yV : Vperp := ⟨y, hy⟩
        have hy_exp : y = ∑ k : Fin (Module.finrank ℚ Vperp),
            (B0.repr yV k / (mult k : ℚ)) • bInt k := by
          have h1 := B0.sum_repr yV
          have h2 : y = ∑ k, B0.repr yV k • (B0 k).val := by
            have h := congrArg Subtype.val h1
            simpa only [Submodule.coe_sum, SetLike.val_smul] using h.symm
          rw [h2]; refine Finset.sum_congr rfl fun k _ => ?_
          have hm_ne : (mult k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hmult_pos k).ne'
          simp only [bInt, smul_smul, div_mul_cancel₀ _ hm_ne]
        rw [hy_exp, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [map_smul, hπ_eq_b k]
      have hdiff_π : πW (g₂.val.val x - g₁.val.val x) = 0 := by
        rw [map_sub, ← hπ_eq_all x hx, sub_self]
      have hg2_ort : matBilin ℚ G cQ (g₂.val.val x) = 0 := by
        have := g₂.val.2.1 cQ x; rw [g₂.property] at this; rw [this, hx]
      have hg1_ort : matBilin ℚ G cQ (g₁.val.val x) = 0 := by
        have := g₁.val.2.1 cQ x; rw [g₁.property] at this; rw [this, hx]
      have hdiff_c : g₂.val.val x - g₁.val.val x =
          matBilin ℚ G wQ (g₂.val.val x - g₁.val.val x) • cQ := by
        have h1 : πW (g₂.val.val x - g₁.val.val x) = (g₂.val.val x - g₁.val.val x) -
            matBilin ℚ G wQ (g₂.val.val x - g₁.val.val x) • cQ -
            matBilin ℚ G cQ (g₂.val.val x - g₁.val.val x) • wQ := rfl
        have hcx : matBilin ℚ G cQ (g₂.val.val x - g₁.val.val x) = 0 := by
          rw [map_sub, hg2_ort, hg1_ort, sub_self]
        rw [hdiff_π, hcx, zero_smul, sub_zero] at h1
        exact sub_eq_zero.mp h1.symm
      have hact_c : g₁⁻¹.val.val cQ = cQ := (CuspStab G c).inv_mem g₁.property
      have hres : g₁⁻¹.val.val (g₂.val.val x) - x =
          matBilin ℚ G wQ (g₂.val.val x - g₁.val.val x) • cQ := by
        have h1 := congrArg (⇑g₁⁻¹.val.val) hdiff_c
        rw [map_sub, map_smul, hact_c] at h1
        have hinv : g₁⁻¹.val.val (g₁.val.val x) = x := by
          change (g₁.val⁻¹ * g₁.val).val x = x; rw [inv_mul_cancel]; rfl
        rwa [hinv] at h1
      have hfinal := congrArg (⇑πW) hres
      rw [map_sub, map_smul, hπW_c_zero, smul_zero] at hfinal
      exact sub_eq_zero.mp hfinal
    have hrange_fin : (Set.range Φ).Finite := by
      have hpi : (Set.univ.pi fun _ : Fin (Module.finrank ℚ Vperp) =>
          {v : Fin n → ℤ | (fun i => (v i : ℝ)) ∈ WR ∧
            -(dotProduct (fun i => (v i : ℝ)) (GR.mulVec fun i => (v i : ℝ))) ≤ M}).Finite :=
        Set.Finite.pi fun _ => hball_fin
      exact hpi.subset (by rintro _ ⟨g, rfl⟩ k _; exact hΦ_mem g k)
    have hquot_fin : Finite (CuspStab G c ⧸ Ksub) := by
      haveI : Finite (Set.range Φ) := hrange_fin.to_subtype
      let rep : (CuspStab G c ⧸ Ksub) → CuspStab G c := fun q => Classical.choose (Quotient.exists_rep q)
      have hrep : ∀ q : CuspStab G c ⧸ Ksub, (rep q : CuspStab G c ⧸ Ksub) = q :=
        fun q => Classical.choose_spec (Quotient.exists_rep q)
      let ψ : (CuspStab G c ⧸ Ksub) → Set.range Φ := fun q => ⟨Φ (rep q), ⟨rep q, rfl⟩⟩
      have hψ_inj : Function.Injective ψ := by
        intro q₁ q₂ hq
        have hΦeq : Φ (rep q₁) = Φ (rep q₂) := congrArg Subtype.val hq
        have hmem := hΦ_coset (rep q₁) (rep q₂) hΦeq
        have heq_q : (rep q₁ : CuspStab G c ⧸ Ksub) = (rep q₂ : CuspStab G c ⧸ Ksub) :=
          QuotientGroup.eq.mpr hmem
        rw [← hrep q₁, ← hrep q₂, heq_q]
      exact Finite.of_injective ψ hψ_inj
    haveI := hquot_fin
    exact Subgroup.index_ne_zero_of_finite
  exact ⟨A, hA_le, hA_finIdx, hA_abel⟩

/-- **Lemma 10.1(b) (`lem:cusp-quotient`)** (unconditional):
If `X ∈ CuspStab G c` and `J * intRootRefl hG r₀ hr₀ ∈ CuspStab G c`, then
`⟨J, X⟩ ≤ CuspStab G c ⊔ reflSubgroup hG`. -/
theorem closure_le_cusp_sup_refl {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : G.transpose = G)
    (c r₀ : Fin n → ℤ) (hr₀ : matBilin ℤ G r₀ r₀ = -2)
    (X J : IntOrthGroup G) (hXc : X ∈ CuspStab G c)
    (hZc : J * intRootRefl hG r₀ hr₀ ∈ CuspStab G c) :
    Subgroup.closure ({J, X} : Set (IntOrthGroup G)) ≤ CuspStab G c ⊔ reflSubgroup hG := by
  rw [Subgroup.closure_le]
  rintro g (hg | hg)
  · rw [hg]
    have hJ_eq : J = (J * intRootRefl hG r₀ hr₀) * intRootRefl hG r₀ hr₀ := by
      rw [mul_assoc, intRootRefl_sq, mul_one]
    rw [hJ_eq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hZc)
      (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨r₀, hr₀, rfl⟩))
  · rw [hg]; exact Subgroup.mem_sup_left hXc

/-! ### 3. Lemma 5.3 (`lem:cartan-path`): Finite timelike line stabilizer & Cartan paths -/

/-- Line stabilizer `Stab_{O(L)}(ℚ e) = {g ∈ IntOrthGroup G | g e = e ∨ g e = -e}`. -/
def LineStab {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (e : Fin n → ℤ) :
    Subgroup (IntOrthGroup G) where
  carrier := {g | g.val (castVec ℚ e) = castVec ℚ e ∨ g.val (castVec ℚ e) = -castVec ℚ e}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · left; change a.val (b.val _) = _; rw [hb, ha]
    · right; change a.val (b.val _) = _; rw [hb, map_neg, ha]
    · right; change a.val (b.val _) = _; rw [hb, ha]
    · left; change a.val (b.val _) = _; rw [hb, map_neg, ha, neg_neg]
  inv_mem' := by
    rintro a (ha | ha)
    · left; change a.val.symm _ = _; have := congrArg a.val.symm ha; simpa using this.symm
    · right; change a.val.symm _ = _; have := congrArg a.val.symm ha
      simp only [LinearEquiv.symm_apply_apply, map_neg] at this
      exact neg_eq_iff_eq_neg.mp this.symm

/-- **Lemma 10.3 (`lem:cartan-path`)** (unconditional):
For ANY symmetric integral matrix `G` of Lorentzian signature `(1, n - 1)` and ANY positive-norm
vector `e ∈ ℤ^n` (`eᵀ G e > 0`), the line stabilizer `LineStab G e` is FINITE. -/
theorem lineStab_finite {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (hG : G.transpose = G)
    (hsig : HasSigOneNeg G) (e : Fin n → ℤ) (he_pos : 0 < dotProduct e (G.mulVec e)) :
    (LineStab G e : Set (IntOrthGroup G)).Finite := by
  classical
  let GR : Matrix (Fin n) (Fin n) ℝ := G.map (Int.castRingHom ℝ)
  let eQ : Fin n → ℚ := castVec ℚ e
  let eR : Fin n → ℝ := castVec ℝ e
  have hGR_symm : ∀ u v : Fin n → ℝ, dotProduct u (GR.mulVec v) = dotProduct v (GR.mulVec u) :=
    fun u v => by
      have := (matBilin_isSymm ℝ hG).eq u v
      simpa only [matBilin_eq_dotProduct_mulVec, GR] using this
  have hGQ_symm : ∀ u v : Fin n → ℚ, matBilin ℚ G u v = matBilin ℚ G v u :=
    fun u v => (matBilin_isSymm ℚ hG).eq u v
  obtain ⟨_, W₀, _, hW₀_dim, _, hW₀_neg⟩ := hsig
  have heR_pos : 0 < dotProduct eR (GR.mulVec eR) := by
    have h1 : dotProduct eR (GR.mulVec eR) = ((dotProduct e (G.mulVec e) : ℤ) : ℝ) := by
      have := matBilin_castVec ℝ G e e
      simpa only [matBilin_eq_dotProduct_mulVec, GR, eR] using this
    rw [h1]; exact Int.cast_pos.mpr he_pos
  let W_e : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {x | dotProduct eR (GR.mulVec x) = 0}
      add_mem' := fun hx hy => by
        show dotProduct eR (GR.mulVec (_ + _)) = 0
        rw [Matrix.mulVec_add, dotProduct_add, hx, hy, add_zero]
      zero_mem' := by show dotProduct eR (GR.mulVec 0) = 0; simp
      smul_mem' := fun r _ hx => by
        show dotProduct eR (GR.mulVec (r • _)) = 0
        rw [Matrix.mulVec_smul, dotProduct_smul, hx, smul_zero] }
  have hWe_neg : ∀ x ∈ W_e, x ≠ 0 → dotProduct x (GR.mulVec x) < 0 := by
    intro x hx hx_ne
    have hx' : dotProduct eR (GR.mulVec x) = 0 := hx
    have hpx_li : LinearIndependent ℝ ![eR, x] := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at ha
      have h1 := congrArg (fun v => dotProduct eR (GR.mulVec v)) ha
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hx', mul_zero, add_zero, Matrix.mulVec_zero, dotProduct_zero] at h1
      have ha0 : a 0 = 0 := (mul_eq_zero.mp h1).resolve_right heR_pos.ne'
      rw [ha0, zero_smul, zero_add] at ha
      have ha1 : a 1 = 0 := (smul_eq_zero.mp ha).resolve_right hx_ne
      intro i; fin_cases i; exact ha0; exact ha1
    let P2 : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range ![eR, x])
    have hP2_dim : Module.finrank ℝ P2 = 2 := by
      rw [finrank_span_eq_card hpx_li, Fintype.card_fin]
    have hinf_pos : 0 < Module.finrank ℝ ↥(P2 ⊓ W₀) := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq P2 W₀
      have h2 : Module.finrank ℝ ↥(P2 ⊔ W₀) ≤ n := by
        simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le (P2 ⊔ W₀)
      omega
    have hinf_ne : P2 ⊓ W₀ ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hinf_pos; omega
    obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    have hzP2 : z ∈ P2 := hz_mem.1
    rw [Submodule.mem_span_range_iff_exists_fun] at hzP2
    obtain ⟨a, rfl⟩ := hzP2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hz_ne hz_mem
    have hz_neg : dotProduct (a 0 • eR + a 1 • x) (GR.mulVec (a 0 • eR + a 1 • x)) < 0 :=
      hW₀_neg _ hz_mem.2 hz_ne
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hx', hGR_symm x eR, mul_zero,
      add_zero, zero_add] at hz_neg
    have h0_nn : 0 ≤ (a 0 * a 0) * dotProduct eR (GR.mulVec eR) :=
      mul_nonneg (mul_self_nonneg _) heR_pos.le
    have hprod : (a 1 * a 1) * dotProduct x (GR.mulVec x) < 0 := by linarith
    by_contra hge; push_neg at hge
    linarith [mul_nonneg (mul_self_nonneg (a 1)) hge]
  let D : ℤ := dotProduct e (G.mulVec e)
  have hD_pos : (0 : ℚ) < (D : ℚ) := Int.cast_pos.mpr he_pos
  have heeQ : matBilin ℚ G eQ eQ = (D : ℚ) := matBilin_castVec ℚ G e e
  let proj : (Fin n → ℚ) → (Fin n → ℚ) := fun x =>
    (D : ℚ) • x - matBilin ℚ G eQ x • eQ
  have hproj_int : ∀ x ∈ stdIntLattice n,
      ∃ v : Fin n → ℤ, ∀ i, (v i : ℚ) = proj x i := by
    intro x hx; choose xz hxz using hx
    have hx_eq : x = castVec ℚ xz := funext fun i => (hxz i).symm
    refine ⟨fun i => D * xz i - dotProduct e (G.mulVec xz) * e i, fun i => ?_⟩
    have hbil : matBilin ℚ G eQ x = ((dotProduct e (G.mulVec xz) : ℤ) : ℚ) := by
      rw [hx_eq]; exact matBilin_castVec ℚ G e xz
    simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hbil, ← hxz i, eQ, castVec]
    push_cast; ring
  have hM_ex : ∀ g : LineStab G e, ∀ j : Fin n, ∃ v : Fin n → ℤ,
      ∀ i, (v i : ℚ) = proj (g.val.val (Pi.single j 1)) i := fun g j =>
    hproj_int _ ((g.val.2.2 _).mpr fun i =>
      ⟨if i = j then 1 else 0, by simp [Pi.single_apply]⟩)
  choose Ψ hΨ using hM_ex
  let M : ℝ := (D : ℝ) ^ 2 * (∑ j : Fin n, |(G j j : ℝ)| + 1) +
    (D : ℝ) * (∑ j : Fin n, |((dotProduct e (G.mulVec fun i => if i = j then (1 : ℤ) else 0) : ℤ) : ℝ)| ^ 2 + 1)
  have hball_fin := negDef_int_ball_finite GR W_e hWe_neg M
  have hΨ_inj : Function.Injective (fun g : LineStab G e => (decide (g.val.val eQ = eQ), Ψ g)) := by
    intro g₁ g₂ heq
    have hsign : g₁.val.val eQ = g₂.val.val eQ := by
      have h1 : (g₁.val.val eQ = eQ) ↔ (g₂.val.val eQ = eQ) := by
        simpa [decide_eq_decide] using congrArg Prod.fst heq
      rcases g₁.property with h1e | h1n <;> rcases g₂.property with h2e | h2n
      · rw [h1e, h2e]
      · exfalso
        have : eQ = -eQ := by
          have : g₂.val.val eQ = eQ := h1.mp h1e
          rw [h2n] at this; exact this.symm
        have h0 : matBilin ℚ G eQ eQ = 0 := by
          have h2 : matBilin ℚ G eQ eQ = matBilin ℚ G (-eQ) eQ := congrArg (fun v => matBilin ℚ G v eQ) this
          rw [map_neg, LinearMap.neg_apply] at h2; linarith
        linarith [heeQ ▸ hD_pos]
      · exfalso
        have : eQ = -eQ := by
          have : g₁.val.val eQ = eQ := h1.mpr h2e
          rw [h1n] at this; exact this.symm
        have h0 : matBilin ℚ G eQ eQ = 0 := by
          have h2 : matBilin ℚ G eQ eQ = matBilin ℚ G (-eQ) eQ := congrArg (fun v => matBilin ℚ G v eQ) this
          rw [map_neg, LinearMap.neg_apply] at h2; linarith
        linarith [heeQ ▸ hD_pos]
      · rw [h1n, h2n]
    have hΨeq : Ψ g₁ = Ψ g₂ := congrArg Prod.snd heq
    apply Subtype.ext; apply Subtype.ext; apply LinearEquiv.ext; intro x
    have hx_eq : x = ∑ j : Fin n, x j • Pi.single j (1 : ℚ) := by
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [Ne.symm hbi]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hx_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]; congr 1
    have hproj_eq : proj (g₁.val.val (Pi.single j 1)) = proj (g₂.val.val (Pi.single j 1)) := by
      ext i; rw [← hΨ g₁ j i, ← hΨ g₂ j i, hΨeq]
    have hbil_eq : matBilin ℚ G eQ (g₁.val.val (Pi.single j 1)) =
        matBilin ℚ G eQ (g₂.val.val (Pi.single j 1)) := by
      rcases g₁.property with h1e | h1n
      · have h2e : g₂.val.val eQ = eQ := hsign ▸ h1e
        calc matBilin ℚ G eQ (g₁.val.val (Pi.single j 1))
            = matBilin ℚ G (g₁.val.val eQ) (g₁.val.val (Pi.single j 1)) := by rw [h1e]
          _ = matBilin ℚ G eQ (Pi.single j 1) := g₁.val.2.1 _ _
          _ = matBilin ℚ G (g₂.val.val eQ) (g₂.val.val (Pi.single j 1)) := (g₂.val.2.1 _ _).symm
          _ = matBilin ℚ G eQ (g₂.val.val (Pi.single j 1)) := by rw [h2e]
      · have h2n : g₂.val.val eQ = -eQ := hsign ▸ h1n
        have h1 : matBilin ℚ G (-eQ) (g₁.val.val (Pi.single j 1)) = matBilin ℚ G eQ (Pi.single j 1) := by
          rw [← h1n]; exact g₁.val.2.1 _ _
        have h2 : matBilin ℚ G (-eQ) (g₂.val.val (Pi.single j 1)) = matBilin ℚ G eQ (Pi.single j 1) := by
          rw [← h2n]; exact g₂.val.2.1 _ _
        simp only [map_neg, LinearMap.neg_apply] at h1 h2; linarith
    ext i
    have hi := congrFun hproj_eq i
    simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hbil_eq] at hi
    exact mul_left_cancel₀ hD_pos.ne' (sub_left_inj.mp hi)
  have hbilR : ∀ u v : Fin n → ℚ,
      dotProduct (fun i => (u i : ℝ)) (GR.mulVec fun i => (v i : ℝ)) = (matBilin ℚ G u v : ℝ) :=
    fun u v => by rw [matBilin_eq_dotProduct_mulVec]; simp [GR, dotProduct, Matrix.mulVec]
  have hΨ_mem : ∀ g j, Ψ g j ∈ {v : Fin n → ℤ | (fun i => (v i : ℝ)) ∈ W_e ∧
      -(dotProduct (fun i => (v i : ℝ)) (GR.mulVec fun i => (v i : ℝ))) ≤ M} := by
    intro g j
    have hvecR : (fun i => ((Ψ g j i : ℤ) : ℝ)) = fun i => (proj (g.val.val (Pi.single j 1)) i : ℝ) :=
      funext fun i => by have := congrArg (Rat.cast (K := ℝ)) (hΨ g j i); simpa using this
    refine ⟨?_, ?_⟩
    · have h1 := hbilR eQ (proj (g.val.val (Pi.single j 1)))
      simp only [proj, map_sub, map_smul, smul_eq_mul, heeQ] at h1
      have : (D : ℚ) * matBilin ℚ G eQ (g.val.val (Pi.single j 1)) -
          matBilin ℚ G eQ (g.val.val (Pi.single j 1)) * (D : ℚ) = 0 := by ring
      rw [this, Rat.cast_zero] at h1
      show dotProduct eR (GR.mulVec fun i => ((Ψ g j i : ℤ) : ℝ)) = 0
      rw [hvecR]
      have heeq : (fun i => (eQ i : ℝ)) = eR := funext fun i => by simp [eQ, eR, castVec]
      rwa [heeq] at h1
    · have h1 := hbilR (proj (g.val.val (Pi.single j 1))) (proj (g.val.val (Pi.single j 1)))
      have hsq : matBilin ℚ G (proj (g.val.val (Pi.single j 1))) (proj (g.val.val (Pi.single j 1))) =
          (D : ℚ) ^ 2 * matBilin ℚ G (Pi.single j 1) (Pi.single j 1) -
          (D : ℚ) * (matBilin ℚ G eQ (Pi.single j 1)) ^ 2 := by
        have hsq_e : (matBilin ℚ G eQ (g.val.val (Pi.single j 1))) ^ 2 =
            (matBilin ℚ G eQ (Pi.single j 1)) ^ 2 := by
          rcases g.property with hge | hgn
          · have h := g.val.2.1 eQ (Pi.single j 1); rw [hge] at h; rw [h]
          · have h := g.val.2.1 eQ (Pi.single j 1); rw [hgn, map_neg, LinearMap.neg_apply] at h
            have : matBilin ℚ G eQ (g.val.val (Pi.single j 1)) = -matBilin ℚ G eQ (Pi.single j 1) := by linarith
            rw [this, neg_sq]
        simp only [proj, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          heeQ, g.val.2.1, hGQ_symm (g.val.val (Pi.single j 1)) eQ]
        linear_combination -(D : ℚ) * hsq_e
      rw [hsq] at h1
      have hGjj : (matBilin ℚ G (Pi.single j 1) (Pi.single j 1) : ℝ) = (G j j : ℝ) := by
        simp [matBilin_apply, Pi.single_apply]
      have heej : (matBilin ℚ G eQ (Pi.single j 1) : ℝ) =
          ((dotProduct e (G.mulVec fun i => if i = j then (1 : ℤ) else 0) : ℤ) : ℝ) := by
        have h1' : Pi.single j (1 : ℚ) = castVec ℚ (fun i => if i = j then 1 else 0) := by
          ext i; simp [castVec, Pi.single_apply]
        rw [h1', matBilin_castVec]; simp
      have hval : -(dotProduct (fun i => ((Ψ g j i : ℤ) : ℝ))
          (GR.mulVec fun i => ((Ψ g j i : ℤ) : ℝ))) =
          -(D : ℝ) ^ 2 * (G j j : ℝ) +
            (D : ℝ) * ((dotProduct e (G.mulVec fun i => if i = j then (1 : ℤ) else 0) : ℤ) : ℝ) ^ 2 := by
        have h2 := congrArg Neg.neg h1
        push_cast at h2; rw [hGjj, heej] at h2
        simpa [hvecR] using by linarith
      rw [hval]
      have h1le : -(G j j : ℝ) ≤ ∑ k : Fin n, |(G k k : ℝ)| + 1 := by
        have := Finset.single_le_sum (fun k _ => abs_nonneg (G k k : ℝ)) (Finset.mem_univ j)
        linarith [neg_le_abs (G j j : ℝ)]
      have h2le : ((dotProduct e (G.mulVec fun i => if i = j then (1 : ℤ) else 0) : ℤ) : ℝ) ^ 2 ≤
          ∑ k : Fin n, |((dotProduct e (G.mulVec fun i => if i = k then (1 : ℤ) else 0) : ℤ) : ℝ)| ^ 2 + 1 := by
        have hle := Finset.single_le_sum (f := fun k : Fin n =>
          |((dotProduct e (G.mulVec fun i => if i = k then (1 : ℤ) else 0) : ℤ) : ℝ)| ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        dsimp only at hle
        rw [sq_abs] at hle; linarith
      have hDR_pos : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr he_pos
      dsimp only [M]
      nlinarith [sq_nonneg (D : ℝ)]
  have hrange_fin : (Set.range fun g : LineStab G e => (decide (g.val.val eQ = eQ), Ψ g)).Finite := by
    let Bset : Set (Fin n → ℤ) :=
      {v : Fin n → ℤ | (fun i => (v i : ℝ)) ∈ W_e ∧
        -(dotProduct (fun i => (v i : ℝ)) (GR.mulVec fun i => (v i : ℝ))) ≤ M}
    have hfin_all : ((Set.univ : Set Bool) ×ˢ (Set.univ.pi fun _ : Fin n => Bset)).Finite :=
      Set.Finite.prod Set.finite_univ (Set.Finite.pi fun _ => hball_fin)
    exact hfin_all.subset (by rintro _ ⟨g, rfl⟩; exact ⟨trivial, fun j _ => hΨ_mem g j⟩)
  haveI : Finite (Set.range fun g : LineStab G e => (decide (g.val.val eQ = eQ), Ψ g)) :=
    hrange_fin.to_subtype
  let φ_inj : LineStab G e → Set.range (fun g : LineStab G e => (decide (g.val.val eQ = eQ), Ψ g)) :=
    fun g => ⟨(decide (g.val.val eQ = eQ), Ψ g), ⟨g, rfl⟩⟩
  haveI : Finite (LineStab G e) :=
    Finite.of_injective φ_inj (fun a b h => hΨ_inj (congrArg Subtype.val h))
  exact Set.finite_coe_iff.mp inferInstance

/-- **Lemma 10.3 (`lem:cartan-path`, infinite-index deduction)** (unconditional):
If `U ∈ LineStab G e`, `s ∈ reflSubgroup hG` satisfies `s(e) = X(e)`, and `(reflSubgroup hG).index = 0`,
then `(Subgroup.closure {U, X}).index = 0`. -/
theorem index_eq_zero_of_cartan_path {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
    (hG : G.transpose = G) (hsig : HasSigOneNeg G)
    (e : Fin n → ℤ) (he_pos : 0 < dotProduct e (G.mulVec e))
    (U X s : IntOrthGroup G)
    (hU : U ∈ LineStab G e) (hs : s ∈ reflSubgroup hG)
    (hs_eq : s.val (castVec ℚ e) = X.val (castVec ℚ e))
    (hR_inf : (reflSubgroup hG).index = 0) :
    (Subgroup.closure ({U, X} : Set (IntOrthGroup G))).index = 0 := by
  let R := reflSubgroup hG
  let S := LineStab G e
  have hS_fin : (S : Set (IntOrthGroup G)).Finite := lineStab_finite G hG hsig e he_pos
  have hle : Subgroup.closure ({U, X} : Set (IntOrthGroup G)) ≤ S ⊔ R := by
    rw [Subgroup.closure_le]
    rintro g (hg | hg)
    · rw [hg]; exact Subgroup.mem_sup_left hU
    · rw [hg]
      have hsX : s⁻¹ * X ∈ S := by
        left; change s.val.symm (X.val (castVec ℚ e)) = castVec ℚ e
        rw [← hs_eq, s.val.symm_apply_apply]
      have hX_eq : X = s * (s⁻¹ * X) := by group
      rw [hX_eq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hs) (Subgroup.mem_sup_left hsX)
  have hSR_inf : (S ⊔ R).index = 0 := by
    haveI hR_norm : R.Normal := reflSubgroup_normal hG
    have hmul : ∀ x ∈ S ⊔ R, ∃ s0 ∈ S, ∃ r0 ∈ R, x = s0 * r0 := by
      intro x hx
      have hcl : S ⊔ R = Subgroup.closure ((S : Set (IntOrthGroup G)) ∪ (R : Set (IntOrthGroup G))) :=
        Subgroup.sup_eq_closure S R
      rw [hcl] at hx
      induction hx using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with hgS | hgR
        · exact ⟨g, hgS, 1, R.one_mem, (mul_one g).symm⟩
        · exact ⟨1, S.one_mem, g, hgR, (one_mul g).symm⟩
      | one => exact ⟨1, S.one_mem, 1, R.one_mem, (mul_one 1).symm⟩
      | mul a b _ _ ha hb =>
        obtain ⟨s1, hs1, r1, hr1, rfl⟩ := ha
        obtain ⟨s2, hs2, r2, hr2, rfl⟩ := hb
        refine ⟨s1 * s2, S.mul_mem hs1 hs2, (s2⁻¹ * r1 * s2) * r2,
          R.mul_mem (by simpa [inv_inv] using hR_norm.conj_mem r1 hr1 s2⁻¹) hr2, by group⟩
      | inv a _ ha =>
        obtain ⟨s1, hs1, r1, hr1, rfl⟩ := ha
        refine ⟨s1⁻¹, S.inv_mem hs1, s1 * r1⁻¹ * s1⁻¹,
          hR_norm.conj_mem r1⁻¹ (R.inv_mem hr1) s1, by group⟩
    have hrel_fin : (R.subgroupOf (S ⊔ R)).index ≠ 0 := by
      haveI : Finite S := hS_fin.to_subtype
      let φ : S → (↥(S ⊔ R) ⧸ R.subgroupOf (S ⊔ R)) := fun g =>
        (⟨g.val, Subgroup.mem_sup_left g.property⟩ : ↥(S ⊔ R))
      have hφ_surj : Function.Surjective φ := by
        intro q
        obtain ⟨⟨x, hx⟩, rfl⟩ := Quotient.exists_rep q
        obtain ⟨s0, hs0, r0, hr0, rfl⟩ := hmul x hx
        refine ⟨⟨s0, hs0⟩, ?_⟩
        symm
        apply QuotientGroup.eq.mpr
        change ((s0 * r0)⁻¹ * s0) ∈ R
        have heq : (s0 * r0)⁻¹ * s0 = r0⁻¹ := by group
        rw [heq]; exact R.inv_mem hr0
      haveI : Finite (↥(S ⊔ R) ⧸ R.subgroupOf (S ⊔ R)) := Finite.of_surjective φ hφ_surj
      exact Subgroup.index_ne_zero_of_finite
    by_contra hne
    have hprod := Subgroup.relIndex_mul_index (le_sup_right : R ≤ S ⊔ R)
    rw [hR_inf] at hprod
    exact absurd hprod (mul_ne_zero hrel_fin hne)
  have hmul := Subgroup.relIndex_mul_index hle
  rw [hSR_inf, mul_zero] at hmul; exact hmul.symm

/-! ### 4. Proposition 10.4 (`prop:named-nonreflective`): unconditional re-export -/

/-- **Proposition 10.4 (`prop:named-nonreflective`)** (unconditional, zero Nikulin dependence):
All 30 named nonreflective low-rank groups (`M_1(j, n)`, `M_2(j, n) \ {M_2(3, 5)}`,
`N_1(j, n, n)`, `N_2(j, n - 1, n)`, `N_1(1, 1, n)` for `n ∈ {5, 7, 9}`, and `N_2(1, 2, 7)`) are
unconditionally thin, discharged via `HGM.Core.HoroballCusp` in `HGM.Lorentzian.LowRankWalls`. -/
def named_nonreflective_cusps :=
  And.intro HGM.Lorentzian.corollary_5_3_low_rank_walls HGM.Lorentzian.proposition_5_5_special_lattices

/-! ### 5. Classification statements (the Nikulin statement is no longer used by the universal theorem) -/

/-- The discriminant group `L*/L` of `(ℤ^n, G)` contains an element of order strictly greater than `B`. -/
def HasDiscOrderGt {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (B : ℕ) : Prop :=
  ∃ v : Fin n → ℚ,
    (∀ i : Fin n, ∃ z : ℤ, (G.map (Int.castRingHom ℚ)).mulVec v i = z) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ B → ∃ i : Fin n, ∀ z : ℤ, (m : ℚ) * v i ≠ z)

/-- Certify `HasDiscOrderGt G B` directly from a single column `v_int` satisfying
`G * v_int ≡ 0 (mod D)` (`D > 0`) such that `∀ m ∈ {1..B}, ∃ i, (m * v_int i) % D ≠ 0`. -/
theorem hasDiscOrderGt_of_witness {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (B : ℕ)
    (D : ℤ) (hD : 0 < D) (v_int : Fin n → ℤ)
    (hdiv : ∀ i : Fin n, G.mulVec v_int i % D = 0)
    (hord : ∀ m : ℕ, 1 ≤ m → m ≤ B → ∃ i : Fin n, ((m : ℤ) * v_int i) % D ≠ 0) :
    HasDiscOrderGt G B := by
  have hDQ : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  refine ⟨fun i => (v_int i : ℚ) / (D : ℚ), ?_, ?_⟩
  · intro i
    refine ⟨G.mulVec v_int i / D, ?_⟩
    have hmul : (G.mulVec v_int i / D) * D = G.mulVec v_int i :=
      Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero (hdiv i))
    have hvec : (G.map (Int.castRingHom ℚ)).mulVec (fun j => (v_int j : ℚ) / (D : ℚ)) i =
        ((G.mulVec v_int i : ℤ) : ℚ) / (D : ℚ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
        Int.cast_sum, Int.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hvec, div_eq_iff hDQ]
    exact_mod_cast hmul.symm
  · intro m hm1 hmB
    obtain ⟨i, hi⟩ := hord m hm1 hmB
    refine ⟨i, fun z hz => hi ?_⟩
    have hmul : ((m : ℤ) * v_int i : ℚ) = (z : ℚ) * (D : ℚ) := by
      have h1 : ((m : ℚ) * ((v_int i : ℚ) / (D : ℚ))) * (D : ℚ) = (z : ℚ) * (D : ℚ) :=
        congrArg (· * (D : ℚ)) hz
      have h2 : ((m : ℚ) * ((v_int i : ℚ) / (D : ℚ))) * (D : ℚ) = (m : ℚ) * (v_int i : ℚ) := by
        field_simp [hDQ]
      rw [h2] at h1; simpa using h1
    have hZ : (m : ℤ) * v_int i = z * D := by exact_mod_cast hmul
    rw [hZ, Int.mul_emod_left]

/-! ### 6. Kernel checkers & full thinness bridges (Part II, §10) -/

/-- Construct an `IntOrthGroup G` directly from an integer matrix `M` with `Mᵀ G M = G` and `M * Minv = 1`. -/
def intOrthOfMat {n : ℕ} (G M Minv : Matrix (Fin n) (Fin n) ℤ)
    (hL : Minv * M = 1) (hR : M * Minv = 1)
    (horth : M.transpose * G * M = G) : IntOrthGroup G := by
  let MQ : Matrix (Fin n) (Fin n) ℚ := M.map (Int.castRingHom ℚ)
  let MinvQ : Matrix (Fin n) (Fin n) ℚ := Minv.map (Int.castRingHom ℚ)
  have hLQ : MinvQ * MQ = 1 := by
    dsimp only [MQ, MinvQ]; rw [← Matrix.map_mul, hL, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)]
  have hRQ : MQ * MinvQ = 1 := by
    dsimp only [MQ, MinvQ]; rw [← Matrix.map_mul, hR, Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)]
  let f : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x => MQ.mulVec x
      invFun := fun x => MinvQ.mulVec x
      left_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, hLQ, Matrix.one_mulVec]
      right_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, hRQ, Matrix.one_mulVec]
      map_add' := fun x y => Matrix.mulVec_add MQ x y
      map_smul' := fun c x => Matrix.mulVec_smul MQ c x }
  have hf_orth : ∀ u v : Fin n → ℚ, matBilin ℚ G (f u) (f v) = matBilin ℚ G u v := by
    intro u v
    have horthQ : MQ.transpose * G.map (Int.castRingHom ℚ) * MQ = G.map (Int.castRingHom ℚ) := by
      dsimp only [MQ]; rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, horth]
    rw [matBilin_eq_dotProduct_mulVec, matBilin_eq_dotProduct_mulVec]
    change (MQ.mulVec u) ⬝ᵥ ((G.map (Int.castRingHom ℚ)).mulVec (MQ.mulVec v)) = _
    calc (MQ.mulVec u) ⬝ᵥ ((G.map (Int.castRingHom ℚ)).mulVec (MQ.mulVec v))
        = (Matrix.vecMul u MQ.transpose) ⬝ᵥ ((G.map (Int.castRingHom ℚ) * MQ).mulVec v) := by
          rw [← Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = u ⬝ᵥ ((MQ.transpose * G.map (Int.castRingHom ℚ) * MQ).mulVec v) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec,
            Matrix.mul_assoc]
      _ = u ⬝ᵥ ((G.map (Int.castRingHom ℚ)).mulVec v) := by rw [horthQ]
  have hf_int : ∀ x : Fin n → ℚ, f x ∈ stdIntLattice n ↔ x ∈ stdIntLattice n := fun x => by
    constructor
    · intro hfx i; choose xz hxz using hfx
      refine ⟨Minv.mulVec xz i, ?_⟩
      have hx_eq : x = MinvQ.mulVec (f x) := (f.left_inv x).symm
      rw [hx_eq]
      simp only [MinvQ, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
        Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [← hxz j]
    · intro hx i; choose xz hxz using hx
      refine ⟨M.mulVec xz i, ?_⟩
      simp only [f, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, MQ, Matrix.mulVec,
        dotProduct, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [← hxz j]
  exact ⟨f, hf_orth, hf_int⟩

theorem intOrthOfMat_apply {n : ℕ} (G M Minv : Matrix (Fin n) (Fin n) ℤ)
    (hL : Minv * M = 1) (hR : M * Minv = 1)
    (horth : M.transpose * G * M = G) (x : Fin n → ℚ) :
    (intOrthOfMat G M Minv hL hR horth).val x = (M.map (Int.castRingHom ℚ)).mulVec x := rfl

/-- Nondegeneracy of `matBilin ℚ G` directly from an upper-triangular Sylvester congruence. -/
theorem matBilin_nondegenerate_of_upperTriangular {m : ℕ}
    (G S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (hG : G.transpose = G)
    (d : Fin (m + 1) → ℤ) (hd_pos : 0 < d 0) (hd_neg : ∀ j : Fin m, d j.succ < 0)
    (hSyl : ∀ i j : Fin (m + 1),
      intMatMul (intMatMul S.transpose G) S i j = if i = j then d i else 0) :
    (matBilin ℚ G).Nondegenerate := by
  have hZ : S.transpose * G * S = Matrix.diagonal d := by
    ext i j; have h := hSyl i j
    rw [intMatMul_eq_mul, intMatMul_eq_mul] at h
    simpa [Matrix.diagonal_apply] using h
  have hdet_ne : (G.map (Int.castRingHom ℚ)).det ≠ 0 := by
    have hQ : (S.map (Int.castRingHom ℚ)).transpose * G.map (Int.castRingHom ℚ) *
        S.map (Int.castRingHom ℚ) = Matrix.diagonal (fun i => (d i : ℚ)) := by
      rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hZ]
      ext i j; simp [Matrix.diagonal_apply]
    have hdet := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
    intro h0; rw [h0, mul_zero, zero_mul] at hdet
    have hd_prod : ∏ i : Fin (m + 1), (d i : ℚ) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro i _
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Int.cast_ne_zero.mpr hd_pos.ne'
      · exact Int.cast_ne_zero.mpr (hd_neg j).ne
    exact hd_prod hdet.symm
  have hleft : (matBilin ℚ G).SeparatingLeft := by
    intro x hx
    have hmul0 : (G.map (Int.castRingHom ℚ)).mulVec x = 0 := by
      ext i
      have h0 := hx (Pi.single i 1)
      have heq : matBilin ℚ G x (Pi.single i 1) = (G.map (Int.castRingHom ℚ)).mulVec x i := by
        rw [(matBilin_isSymm ℚ hG).eq, matBilin_eq_dotProduct_mulVec]
        simp [dotProduct, Pi.single_apply]
      rw [← heq]; exact h0
    have hinv := Matrix.nonsing_inv_mul (G.map (Int.castRingHom ℚ)) (isUnit_iff_ne_zero.mpr hdet_ne)
    calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
      _ = ((G.map (Int.castRingHom ℚ))⁻¹ * G.map (Int.castRingHom ℚ)) *ᵥ x := by rw [hinv]
      _ = (G.map (Int.castRingHom ℚ))⁻¹ *ᵥ ((G.map (Int.castRingHom ℚ)) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
  refine ⟨hleft, fun y hy => hleft y fun x => ?_⟩
  rw [(matBilin_isSymm ℚ hG).eq y x]; exact hy x

/-- Upper-triangular Sylvester determinant formula: `|det G| = (∏ |d_i|) / (∏ |S_{ii}|)^2`. -/
theorem abs_det_gt_of_sylvester {m : ℕ} (G S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hup : ∀ i j : Fin (m + 1), j < i → S i j = 0)
    (d : Fin (m + 1) → ℤ)
    (hSyl : ∀ i j : Fin (m + 1),
      intMatMul (intMatMul S.transpose G) S i j = if i = j then d i else 0)
    (B : ℤ) (hgt : B * (∏ i : Fin (m + 1), S i i) ^ 2 < |∏ i : Fin (m + 1), d i|) :
    B < |G.det| := by
  have hZ : S.transpose * G * S = Matrix.diagonal d := by
    ext i j; have h := hSyl i j
    rw [intMatMul_eq_mul, intMatMul_eq_mul] at h
    simpa [Matrix.diagonal_apply] using h
  have hdet := congrArg Matrix.det hZ
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hdet
  have hStri : S.BlockTriangular id := fun i j hji => hup i j hji
  rw [Matrix.det_of_upperTriangular hStri] at hdet
  have hprod : (∏ i : Fin (m + 1), S i i) ^ 2 * G.det = ∏ i : Fin (m + 1), d i := by
    linear_combination hdet
  have habs : (∏ i : Fin (m + 1), S i i) ^ 2 * |G.det| = |∏ i : Fin (m + 1), d i| := by
    rw [← hprod, abs_mul, abs_of_nonneg (sq_nonneg (∏ i : Fin (m + 1), S i i))]
  have hS_sq_pos : 0 < (∏ i : Fin (m + 1), S i i) ^ 2 := by
    by_contra h0; push_neg at h0
    have hsq0 : (∏ i : Fin (m + 1), S i i) ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    rw [hsq0, zero_mul] at habs
    have := abs_nonneg (∏ i : Fin (m + 1), d i)
    rw [hsq0, mul_zero] at hgt; linarith
  nlinarith

/-- **Lemma 5.5(a) — Cusp-Quotient Certificate Bridge (`Prop. 5.2` & `Cor. 5.6(ii)`)**:
Certifies `T.Lorentzian ∧ ZariskiDense T ∧ Thin T` directly from kernel-checked orbit Gram
`G = orbGramMat q_vec`, upper-triangular Sylvester `(S, d)`, isotropic cusp `c = e_0 - r_0` fixed
by `X` and `Z = J s_{r_0}`, and a direct infinite-index proof for the cusp stabilizer
joined with the root-reflection subgroup. -/
theorem cusp_cert {m : ℕ}
    (mp mq : List ℕ)
    (hp : ∀ k ∈ mp, 3 ≤ k) (hq : ∀ k ∈ mq, 3 ≤ k) (hdisj : ∀ k ∈ mp, k ∉ mq)
    (hdp : (mp.map Nat.totient).sum < m + 1) (hdq : (mq.map Nat.totient).sum < m + 1)
    (htp : ∀ k ∈ mp, isTableOrder k = true) (htq : ∀ k ∈ mq, isTableOrder k = true)
    (hodd : Odd (m + 1)) (hm5 : 5 ≤ m + 1)
    (delta_list negF_list : List ℤ)
    (hdl : delta_list.length ≤ m + 2) (hnl : negF_list.length ≤ m + 2)
    (hΔ_chk : listEq delta_list (mkDeltaList mq (m + 1)) = true)
    (hN_chk : listEq negF_list (mkNegFList mp (m + 1)) = true)
    (q_vec : Fin (m + 1) → ℤ)
    (hd0 : listCoeff delta_list 0 = 1)
    (hdn : listCoeff delta_list (m + 1) = -1)
    (hrec : ∀ k : Fin (m + 1),
      (∑ j : Fin (k.val + 1), listCoeff delta_list j.val * q_vec ⟨k.val - j.val, by omega⟩) =
        listCoeff delta_list k.val + listCoeff negF_list k.val)
    (hδ_gt : 2 < |q_vec ⟨1, by omega⟩|)
    (_heven : ∀ i : Fin (m + 1), Even (orbGramMat q_vec i i))
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hup : ∀ i j : Fin (m + 1), j < i → S i j = 0)
    (hdiag : ∀ i : Fin (m + 1), S i i ≠ 0)
    (d : Fin (m + 1) → ℤ) (hd_pos : 0 < d 0) (hd_neg : ∀ j : Fin m, d j.succ < 0)
    (hSyl : ∀ i j : Fin (m + 1),
      intMatMul (intMatMul S.transpose (orbGramMat q_vec)) S i j = if i = j then d i else 0)
    (Xinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hXL : ∀ i j, intMatMul Xinv (orbXMat (vecOfList delta_list (m + 2))) i j = if i = j then 1 else 0)
    (hXR : ∀ i j, intMatMul (orbXMat (vecOfList delta_list (m + 2))) Xinv i j = if i = j then 1 else 0)
    (hXorth : ∀ i j,
      intMatMul (intMatMul (orbXMat (vecOfList delta_list (m + 2))).transpose (orbGramMat q_vec))
        (orbXMat (vecOfList delta_list (m + 2))) i j = orbGramMat q_vec i j)
    (hUorth : ∀ i j,
      intMatMul (intMatMul (orbUMat q_vec).transpose (orbGramMat q_vec))
        (orbUMat q_vec) i j = orbGramMat q_vec i j)
    (hUsq : ∀ i j, intMatMul (orbUMat q_vec) (orbUMat q_vec) i j = if i = j then 1 else 0)
    (r₀ : Fin (m + 1) → ℤ) (hr₀ : dotProduct r₀ ((orbGramMat q_vec).mulVec r₀) = -2)
    (_hc_ne : (fun i : Fin (m + 1) => (if i.val = 0 then (1 : ℤ) else 0) - r₀ i) ≠ 0)
    (_hc_iso : let c := fun i : Fin (m + 1) => (if i.val = 0 then (1 : ℤ) else 0) - r₀ i
      dotProduct c ((orbGramMat q_vec).mulVec c) = 0)
    (hXc : let c := fun i : Fin (m + 1) => (if i.val = 0 then (1 : ℤ) else 0) - r₀ i
      ∀ i, (orbXMat (vecOfList delta_list (m + 2))).mulVec c i = c i)
    (hZc : let c := fun i : Fin (m + 1) => (if i.val = 0 then (1 : ℤ) else 0) - r₀ i
      let sr_c := fun i => c i + dotProduct c ((orbGramMat q_vec).mulVec r₀) * r₀ i
      ∀ i, -((orbUMat q_vec).mulVec sr_c i) = c i)
    (hcusp : ∀ hG : (orbGramMat q_vec).transpose = orbGramMat q_vec,
      (CuspStab (orbGramMat q_vec)
        (fun i : Fin (m + 1) => (if i.val = 0 then (1 : ℤ) else 0) - r₀ i) ⊔
        reflSubgroup hG).index = 0) :
    let T := mkCycTriple mp mq (m + 1) hp hq hdisj hdp hdq
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ mp) (cycProdZ mq)
      (mkCycTriple_p_map mp mq (m + 1) hp hq hdisj hdp hdq)
      (mkCycTriple_q_map mp mq (m + 1) hp hq hdisj hdp hdq) := by
  intro T
  -- The legacy finite checks are retained, while the index step uses the direct cusp proof.
  clear _heven _hc_ne _hc_iso
  let G := orbGramMat q_vec
  have hTd : T.d = m + 1 := rfl
  have hG_symm : G.transpose = G := by
    ext i j; simp only [G, orbGramMat, Matrix.transpose_apply, Matrix.of_apply]
    congr 1; exact Fin.ext (by dsimp only; omega)
  have hΔ : (polyOfList delta_list).map (Int.castRingHom ℝ) = T.delta := by
    rw [polyOfList_eq_of_listEq hΔ_chk]
    exact mkCycTriple_delta_eq_polyOfList mp mq (m + 1) hp hq hdisj hdp hdq htq
  have hN : (polyOfList negF_list).map (Int.castRingHom ℝ) = -(T.f.comp (-X)) := by
    rw [polyOfList_eq_of_listEq hN_chk]
    exact mkCycTriple_negF_eq_polyOfList mp mq (m + 1) hp hq hdisj hdp hdq hodd htp
  have hsig_T : T.HasLorentzSignature 1 :=
    hasLorentzSignature_of_upperTriangular T hodd rfl delta_list negF_list hdl hnl hΔ hN
      q_vec hd0 hrec S hup hdiag d hd_pos hd_neg hSyl
  have hLor : T.Lorentzian := ⟨mkCycTriple_admissible mp mq (m + 1) hp hq hdisj hdp hdq, hodd, hsig_T, by change 3 ≤ m + 1; omega⟩
  have hq_val := orbit_moments_eq T hodd rfl (vecOfList delta_list (m + 2))
    (vecOfList negF_list (m + 2)) q_vec
    (by rw [polyOfVec_vecOfList hdl]; exact hΔ)
    (by rw [polyOfVec_vecOfList hnl]; exact hN) hd0 hrec
  have hδ_T : 2 < |T.traceDifference| := by
    rw [← HGM.Lorentzian.orthogonalForm_e_X_e T hodd]
    have h1 := hq_val 1 (by omega)
    rw [pow_one] at h1; rw [h1]; exact_mod_cast hδ_gt
  have hZar := HGM.Lorentzian.zariski_dense_of_abs_delta_gt_two T hodd hδ_T
  let delta_vec := vecOfList delta_list (m + 2)
  let XM := orbXMat delta_vec
  let UM := orbUMat q_vec
  have hXL' : Xinv * XM = 1 := by
    ext i j; have := hXL i j; rw [intMatMul_eq_mul] at this; simpa [Matrix.one_apply] using this
  have hXR' : XM * Xinv = 1 := by
    ext i j; have := hXR i j; rw [intMatMul_eq_mul] at this; simpa [Matrix.one_apply] using this
  have hXorth' : XM.transpose * G * XM = G := by
    ext i j; have := hXorth i j; rwa [intMatMul_eq_mul, intMatMul_eq_mul] at this
  have hUorth' : UM.transpose * G * UM = G := by
    ext i j; have := hUorth i j; rwa [intMatMul_eq_mul, intMatMul_eq_mul] at this
  have hUsq' : UM * UM = 1 := by
    ext i j; have := hUsq i j; rw [intMatMul_eq_mul] at this; simpa [Matrix.one_apply] using this
  let X_g : IntOrthGroup G := intOrthOfMat G XM Xinv hXL' hXR' hXorth'
  let U_g : IntOrthGroup G := intOrthOfMat G UM UM hUsq' hUsq' hUorth'
  let J_g : IntOrthGroup G := negIntOrth G * U_g
  let c : Fin (m + 1) → ℤ := fun i => (if i.val = 0 then (1 : ℤ) else 0) - r₀ i
  have hr₀' : matBilin ℤ G r₀ r₀ = -2 := by rw [matBilin_int_eq_dotProduct]; exact hr₀
  have hXc_mem : X_g ∈ CuspStab G c := by
    ext i; rw [intOrthOfMat_apply]
    have h1 : (XM.map (Int.castRingHom ℚ)).mulVec (castVec ℚ c) i = ((XM.mulVec c i : ℤ) : ℚ) := by
      simp [castVec, Matrix.mulVec, dotProduct]
    rw [h1, hXc i]; rfl
  have hZc_mem : J_g * intRootRefl hG_symm r₀ hr₀' ∈ CuspStab G c := by
    ext i
    change -(U_g.val ((intRootRefl hG_symm r₀ hr₀').val (castVec ℚ c))) i = castVec ℚ c i
    have hsr : (intRootRefl hG_symm r₀ hr₀').val (castVec ℚ c) =
        castVec ℚ (fun j => c j + dotProduct c (G.mulVec r₀) * r₀ j) := by
      ext j; rw [intRootRefl_apply, matBilin_castVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, castVec]; push_cast; ring
    rw [hsr, intOrthOfMat_apply]
    have h1 : (UM.map (Int.castRingHom ℚ)).mulVec
        (castVec ℚ (fun j => c j + dotProduct c (G.mulVec r₀) * r₀ j)) i =
        ((UM.mulVec (fun j => c j + dotProduct c (G.mulVec r₀) * r₀ j) i : ℤ) : ℚ) := by
      simp [castVec, Matrix.mulVec, dotProduct]
    rw [h1, ← Int.cast_neg, hZc i]; rfl
  have hle := closure_le_cusp_sup_refl hG_symm c r₀ hr₀' X_g J_g hXc_mem hZc_mem
  have hsup_inf : (CuspStab G c ⊔ reflSubgroup hG_symm).index = 0 := hcusp hG_symm
  have hJX_inf : (Subgroup.closure ({J_g, X_g} : Set (IntOrthGroup G))).index = 0 := by
    have hmul := Subgroup.relIndex_mul_index hle
    rw [hsup_inf, mul_zero] at hmul; exact hmul.symm
  have hG_nd : (matBilin ℚ G).Nondegenerate :=
    matBilin_nondegenerate_of_upperTriangular G S hG_symm d hd_pos hd_neg hSyl
  have hThin := thin_of_intOrth_JX_index_eq_zero (show 1 ≤ m + 1 by omega) T hodd rfl (cycProdZ mp) (cycProdZ mq)
    (mkCycTriple_p_map mp mq (m + 1) hp hq hdisj hdp hdq)
    (mkCycTriple_q_map mp mq (m + 1) hp hq hdisj hdp hdq)
    hZar G hG_nd XM (-UM) X_g J_g
    (fun x => intOrthOfMat_apply G XM Xinv hXL' hXR' hXorth' x)
    (fun x => by
      change -(U_g.val x) = ((-UM).map (Int.castRingHom ℚ)).mulVec x
      rw [intOrthOfMat_apply]
      have hneg : (-UM).map (Int.castRingHom ℚ) = -(UM.map (Int.castRingHom ℚ)) := by ext i j; simp
      rw [hneg, Matrix.neg_mulVec])
    hJX_inf 1 1 1 one_pos one_pos one_pos 1
    delta_vec (vecOfList negF_list (m + 2)) q_vec
    (by rw [polyOfVec_vecOfList hdl]; exact hΔ)
    (by rw [polyOfVec_vecOfList hnl]; exact hN) hd0 hdn hrec
    (fun i j => by rw [intMatMul_eq_mul, intMatMul_eq_mul]; simp only [G, Matrix.transpose_one, one_mul, mul_one]; rfl)
    (fun i j => by rw [intMatMul_eq_mul, intMatMul_eq_mul]; simp only [XM, Matrix.mul_one, Matrix.one_mul]; rfl)
    (fun i j => by rw [intMatMul_eq_mul, intMatMul_eq_mul]; simp only [UM, Matrix.mul_one, Matrix.one_mul, Matrix.neg_apply, neg_neg]; rfl)
  exact ⟨hLor, hZar, hThin⟩

/-- **Lemma 5.5(b) — Cartan-Path Certificate Bridge (`Cor. 5.6(i)` on `L_0` or an overlattice `L^+`)**:
Certifies `T.Lorentzian ∧ ZariskiDense T ∧ Thin T` from an integral even hyperbolic lattice
`(ℤ^n, G)` containing `L_0` via rational basis matrix `(1 / B_den) • B_col` (`B_den = 1, B_col = 1`
for `L_0`; `B_den = 3, B_col = 3 P_+` for `A1.1.1.5_B2.3.12`), an explicit Cartan-root path `[e_0 = v_0, ...,
v_k = e_1]` in `L` (`v_jᵀ G v_j = 2`, `v_jᵀ G v_{j+1} = 3`), a rank-7/9 discriminant-order-`> 12`
witness, and a proof of nonreflectivity of the exact lattice. The 25 concrete instances
discharge this last input by finite `HoroballCert` records in `RemainingCuspData`. -/
theorem cartan_path_cert {m : ℕ}
    (hm79 : m + 1 = 7 ∨ m + 1 = 9)
    (mp mq : List ℕ)
    (hp : ∀ k ∈ mp, 3 ≤ k) (hq : ∀ k ∈ mq, 3 ≤ k) (hdisj : ∀ k ∈ mp, k ∉ mq)
    (hdp : (mp.map Nat.totient).sum < m + 1) (hdq : (mq.map Nat.totient).sum < m + 1)
    (htp : ∀ k ∈ mp, isTableOrder k = true) (htq : ∀ k ∈ mq, isTableOrder k = true)
    (delta_list negF_list : List ℤ)
    (hdl : delta_list.length ≤ m + 2) (hnl : negF_list.length ≤ m + 2)
    (hΔ_chk : listEq delta_list (mkDeltaList mq (m + 1)) = true)
    (hN_chk : listEq negF_list (mkNegFList mp (m + 1)) = true)
    (q_vec : Fin (m + 1) → ℤ)
    (hd0 : listCoeff delta_list 0 = 1)
    (hdn : listCoeff delta_list (m + 1) = -1)
    (hrec : ∀ k : Fin (m + 1),
      (∑ j : Fin (k.val + 1), listCoeff delta_list j.val * q_vec ⟨k.val - j.val, by omega⟩) =
        listCoeff delta_list k.val + listCoeff negF_list k.val)
    (hδ_gt : 2 < |q_vec ⟨1, by omega⟩|)
    (S_orb : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hup_orb : ∀ i j : Fin (m + 1), j < i → S_orb i j = 0)
    (hdiag_orb : ∀ i : Fin (m + 1), S_orb i i ≠ 0)
    (d_orb : Fin (m + 1) → ℤ) (hd_orb_pos : 0 < d_orb 0) (hd_orb_neg : ∀ j : Fin m, d_orb j.succ < 0)
    (hSyl_orb : ∀ i j : Fin (m + 1),
      intMatMul (intMatMul S_orb.transpose (orbGramMat q_vec)) S_orb i j = if i = j then d_orb i else 0)
    (B_den : ℕ) (hB_den : 0 < B_den)
    (B_col G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hG_symm : G.transpose = G)
    (_heven : ∀ i : Fin (m + 1), Even (G i i))
    (hG_eq : ∀ i j : Fin (m + 1),
      intMatMul (intMatMul B_col.transpose (orbGramMat q_vec)) B_col i j =
        ((B_den * B_den : ℕ) : ℤ) * G i j)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hup : ∀ i j : Fin (m + 1), j < i → S i j = 0)
    (hdiag : ∀ i : Fin (m + 1), S i i ≠ 0)
    (d : Fin (m + 1) → ℤ) (hd_pos : 0 < d 0) (hd_neg : ∀ j : Fin m, d j.succ < 0)
    (hSyl : ∀ i j : Fin (m + 1),
      intMatMul (intMatMul S.transpose G) S i j = if i = j then d i else 0)
    (X_mat X_inv U_mat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hX_eq : ∀ i j, intMatMul (orbXMat (vecOfList delta_list (m + 2))) B_col i j = intMatMul B_col X_mat i j)
    (hU_eq : ∀ i j, intMatMul (orbUMat q_vec) B_col i j = intMatMul B_col U_mat i j)
    (hXL : ∀ i j, intMatMul X_inv X_mat i j = if i = j then 1 else 0)
    (hXR : ∀ i j, intMatMul X_mat X_inv i j = if i = j then 1 else 0)
    (hXorth : ∀ i j, intMatMul (intMatMul X_mat.transpose G) X_mat i j = G i j)
    (hUorth : ∀ i j, intMatMul (intMatMul U_mat.transpose G) U_mat i j = G i j)
    (hUsq : ∀ i j, intMatMul U_mat U_mat i j = if i = j then 1 else 0)
    (e₀ e₁ : Fin (m + 1) → ℤ)
    (he₀_pos : 0 < dotProduct e₀ (G.mulVec e₀))
    (hU_e₀ : ∀ i, U_mat.mulVec e₀ i = -(e₀ i))
    (hX_e₀ : ∀ i, X_mat.mulVec e₀ i = e₁ i)
    (path : List (Fin (m + 1) → ℤ))
    (hpath_ne : 2 ≤ path.length)
    (hpath_start : path.getD 0 0 = e₀)
    (hpath_end : path.getD (path.length - 1) 0 = e₁)
    (hpath_norm : ∀ k < path.length, dotProduct (path.getD k 0) (G.mulVec (path.getD k 0)) = 2)
    (hpath_step : ∀ k < path.length - 1, dotProduct (path.getD k 0) (G.mulVec (path.getD (k + 1) 0)) = 3)
    (_hdisc : HasDiscOrderGt G 12)
    (hnonrefl : (reflSubgroup hG_symm).index = 0) :
    let T := mkCycTriple mp mq (m + 1) hp hq hdisj hdp hdq
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ mp) (cycProdZ mq)
      (mkCycTriple_p_map mp mq (m + 1) hp hq hdisj hdp hdq)
      (mkCycTriple_q_map mp mq (m + 1) hp hq hdisj hdp hdq) := by
  intro T
  have hTd : T.d = m + 1 := rfl
  have hodd : Odd (m + 1) := by rcases hm79 with h | h <;> rw [h] <;> decide
  have hΔ : (polyOfList delta_list).map (Int.castRingHom ℝ) = T.delta := by
    rw [polyOfList_eq_of_listEq hΔ_chk]
    exact mkCycTriple_delta_eq_polyOfList mp mq (m + 1) hp hq hdisj hdp hdq htq
  have hN : (polyOfList negF_list).map (Int.castRingHom ℝ) = -(T.f.comp (-X)) := by
    rw [polyOfList_eq_of_listEq hN_chk]
    exact mkCycTriple_negF_eq_polyOfList mp mq (m + 1) hp hq hdisj hdp hdq hodd htp
  have hsig_T : T.HasLorentzSignature 1 :=
    hasLorentzSignature_of_upperTriangular T hodd rfl delta_list negF_list hdl hnl hΔ hN
      q_vec hd0 hrec S_orb hup_orb hdiag_orb d_orb hd_orb_pos hd_orb_neg hSyl_orb
  have hLor : T.Lorentzian := ⟨mkCycTriple_admissible mp mq (m + 1) hp hq hdisj hdp hdq, hodd, hsig_T, by change 3 ≤ m + 1; omega⟩
  have hsig_G : HasSigOneNeg G := hasSigOneNeg_of_upperTriangular G S hup hdiag d hd_pos hd_neg hSyl
  have hq_val := orbit_moments_eq T hodd rfl (vecOfList delta_list (m + 2))
    (vecOfList negF_list (m + 2)) q_vec
    (by rw [polyOfVec_vecOfList hdl]; exact hΔ)
    (by rw [polyOfVec_vecOfList hnl]; exact hN) hd0 hrec
  have hδ_T : 2 < |T.traceDifference| := by
    rw [← HGM.Lorentzian.orthogonalForm_e_X_e T hodd]
    have h1 := hq_val 1 (by omega)
    rw [pow_one] at h1; rw [h1]; exact_mod_cast hδ_gt
  have hZar := HGM.Lorentzian.zariski_dense_of_abs_delta_gt_two T hodd hδ_T
  have hXL' : X_inv * X_mat = 1 := by
    ext i j; have := hXL i j; rw [intMatMul_eq_mul] at this; simpa [Matrix.one_apply] using this
  have hXR' : X_mat * X_inv = 1 := by
    ext i j; have := hXR i j; rw [intMatMul_eq_mul] at this; simpa [Matrix.one_apply] using this
  have hXorth' : X_mat.transpose * G * X_mat = G := by
    ext i j; have := hXorth i j; rwa [intMatMul_eq_mul, intMatMul_eq_mul] at this
  have hUorth' : U_mat.transpose * G * U_mat = G := by
    ext i j; have := hUorth i j; rwa [intMatMul_eq_mul, intMatMul_eq_mul] at this
  have hUsq' : U_mat * U_mat = 1 := by
    ext i j; have := hUsq i j; rw [intMatMul_eq_mul] at this; simpa [Matrix.one_apply] using this
  let X_g : IntOrthGroup G := intOrthOfMat G X_mat X_inv hXL' hXR' hXorth'
  let U_g : IntOrthGroup G := intOrthOfMat G U_mat U_mat hUsq' hUsq' hUorth'
  have hs_ex : ∀ k < path.length, ∃ s ∈ reflSubgroup hG_symm,
      s.val (castVec ℚ (path.getD 0 0)) = castVec ℚ (path.getD k 0) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨1, (reflSubgroup hG_symm).one_mem, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, hsR, hsk⟩ := ih (by omega)
      let u := path.getD k 0
      let w := path.getD (k + 1) 0
      let r := u - w
      have hG_symm_dot : ∀ a b : Fin (m + 1) → ℤ, dotProduct a (G.mulVec b) = dotProduct b (G.mulVec a) :=
        fun a b => by
          have := (matBilin_isSymm ℤ hG_symm).eq a b
          simpa only [matBilin_int_eq_dotProduct] using this
      have hu2 : dotProduct u (G.mulVec u) = 2 := hpath_norm k (by omega)
      have hw2 : dotProduct w (G.mulVec w) = 2 := hpath_norm (k + 1) hk
      have huw : dotProduct u (G.mulVec w) = 3 := hpath_step k (by omega)
      have hr2 : matBilin ℤ G r r = -2 := by
        rw [matBilin_int_eq_dotProduct]
        simp only [r, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hu2, hw2, huw,
          hG_symm_dot w u]; ring
      let sr := intRootRefl hG_symm r hr2
      refine ⟨sr * s, (reflSubgroup hG_symm).mul_mem (Subgroup.subset_closure ⟨r, hr2, rfl⟩) hsR, ?_⟩
      change sr.val (s.val _) = _
      rw [hsk, intRootRefl_apply, matBilin_castVec]
      have hbil : dotProduct u (G.mulVec r) = -1 := by
        simp only [r, Matrix.mulVec_sub, dotProduct_sub, hu2, huw]; ring
      rw [hbil]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, castVec, r, Pi.sub_apply]
      push_cast; ring
  obtain ⟨s, hsR, hs_end⟩ := hs_ex (path.length - 1) (by omega)
  have hU_line : U_g ∈ LineStab G e₀ := by
    right; ext i; rw [intOrthOfMat_apply]
    have h1 : (U_mat.map (Int.castRingHom ℚ)).mulVec (castVec ℚ e₀) i = ((U_mat.mulVec e₀ i : ℤ) : ℚ) := by
      simp [castVec, Matrix.mulVec, dotProduct]
    rw [h1, hU_e₀ i]; simp [castVec]
  have hs_Xe : s.val (castVec ℚ e₀) = X_g.val (castVec ℚ e₀) := by
    conv_lhs => rw [← hpath_start, hs_end, hpath_end]
    ext i; rw [intOrthOfMat_apply]
    have h1 : (X_mat.map (Int.castRingHom ℚ)).mulVec (castVec ℚ e₀) i = ((X_mat.mulVec e₀ i : ℤ) : ℚ) := by
      simp [castVec, Matrix.mulVec, dotProduct]
    rw [h1, hX_e₀ i]; rfl
  clear _heven _hdisc
  have hR_inf : (reflSubgroup hG_symm).index = 0 := hnonrefl
  have hUX_inf : (Subgroup.closure ({U_g, X_g} : Set (IntOrthGroup G))).index = 0 :=
    index_eq_zero_of_cartan_path G hG_symm hsig_G e₀ he₀_pos U_g X_g s hU_line hsR hs_Xe hR_inf
  have hG_nd : (matBilin ℚ G).Nondegenerate :=
    matBilin_nondegenerate_of_upperTriangular G S hG_symm d hd_pos hd_neg hSyl
  have hThin := thin_of_intOrth_index_eq_zero (show 1 ≤ m + 1 by omega) T hodd rfl (cycProdZ mp) (cycProdZ mq)
    (mkCycTriple_p_map mp mq (m + 1) hp hq hdisj hdp hdq)
    (mkCycTriple_q_map mp mq (m + 1) hp hq hdisj hdp hdq)
    hZar G hG_nd X_mat U_mat X_g U_g
    (fun x => intOrthOfMat_apply G X_mat X_inv hXL' hXR' hXorth' x)
    (fun x => intOrthOfMat_apply G U_mat U_mat hUsq' hUsq' hUorth' x)
    hUX_inf B_den 1 1 hB_den one_pos one_pos B_col
    (vecOfList delta_list (m + 2)) (vecOfList negF_list (m + 2)) q_vec
    (by rw [polyOfVec_vecOfList hdl]; exact hΔ)
    (by rw [polyOfVec_vecOfList hnl]; exact hN) hd0 hdn hrec
    (fun i j => by simpa [one_mul] using hG_eq i j)
    hX_eq hU_eq
  exact ⟨hLor, hZar, hThin⟩

/-- **Table 6 Unimodular Reflective Orbit-Lattice Isometry Certificate** (unconditional):
Certifies that the orbit Gram matrix `G_{L_0} = orbGramMat q_vec` of `T` satisfies
`Uᵀ (-G_{L_0}) U = G_ref` with `U ∈ GL_n(ℤ)` (`U * U_inv = 1`). -/
theorem table_6_isometry_cert {m : ℕ}
    (mp mq : List ℕ)
    (hp : ∀ k ∈ mp, 3 ≤ k) (hq : ∀ k ∈ mq, 3 ≤ k) (hdisj : ∀ k ∈ mp, k ∉ mq)
    (hdp : (mp.map Nat.totient).sum < m + 1) (hdq : (mq.map Nat.totient).sum < m + 1)
    (htp : ∀ k ∈ mp, isTableOrder k = true) (htq : ∀ k ∈ mq, isTableOrder k = true)
    (hodd : Odd (m + 1))
    (delta_list negF_list : List ℤ)
    (hdl : delta_list.length ≤ m + 2) (hnl : negF_list.length ≤ m + 2)
    (hΔ_chk : listEq delta_list (mkDeltaList mq (m + 1)) = true)
    (hN_chk : listEq negF_list (mkNegFList mp (m + 1)) = true)
    (q_vec : Fin (m + 1) → ℤ)
    (hd0 : listCoeff delta_list 0 = 1)
    (hrec : ∀ k : Fin (m + 1),
      (∑ j : Fin (k.val + 1), listCoeff delta_list j.val * q_vec ⟨k.val - j.val, by omega⟩) =
        listCoeff delta_list k.val + listCoeff negF_list k.val)
    (G_ref U Uinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hU_inv : ∀ i j, intMatMul U Uinv i j = if i = j then 1 else 0)
    (hiso : ∀ i j, intMatMul (intMatMul U.transpose (-(orbGramMat q_vec))) U i j = G_ref i j) :
    let T := mkCycTriple mp mq (m + 1) hp hq hdisj hdp hdq
    (∀ i j : Fin (m + 1),
      T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
        (orbGramMat q_vec i j : ℝ)) ∧
    U * Uinv = 1 ∧
    U.transpose * (-(orbGramMat q_vec)) * U = G_ref := by
  intro T
  have hTd : T.d = m + 1 := rfl
  have hΔ : (polyOfList delta_list).map (Int.castRingHom ℝ) = T.delta := by
    rw [polyOfList_eq_of_listEq hΔ_chk]
    exact mkCycTriple_delta_eq_polyOfList mp mq (m + 1) hp hq hdisj hdp hdq htq
  have hN : (polyOfList negF_list).map (Int.castRingHom ℝ) = -(T.f.comp (-X)) := by
    rw [polyOfList_eq_of_listEq hN_chk]
    exact mkCycTriple_negF_eq_polyOfList mp mq (m + 1) hp hq hdisj hdp hdq hodd htp
  have hq_val := orbit_moments_eq T hodd rfl (vecOfList delta_list (m + 2))
    (vecOfList negF_list (m + 2)) q_vec
    (by rw [polyOfVec_vecOfList hdl]; exact hΔ)
    (by rw [polyOfVec_vecOfList hnl]; exact hN) hd0 hrec
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rcases le_or_gt i.val j.val with hij | hji
    · have h1 : T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
          T.orthogonalForm T.e ((T.system.X ^ (j.val - i.val)) T.e) := by
        have hpow : (T.system.X ^ j.val) T.e = (T.system.X ^ i.val) ((T.system.X ^ (j.val - i.val)) T.e) := by
          rw [← LinearEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
        rw [hpow, HGM.Lorentzian.orthogonalForm_X_pow]
      rw [h1, hq_val (j.val - i.val) (by omega)]
      simp only [orbGramMat, Matrix.of_apply]; congr 2; exact Fin.ext (by dsimp only; omega)
    · have h1 : T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
          T.orthogonalForm T.e ((T.system.X ^ (i.val - j.val)) T.e) := by
        rw [HGM.Lorentzian.orthogonalForm_symm T hodd]
        have hpow : (T.system.X ^ i.val) T.e = (T.system.X ^ j.val) ((T.system.X ^ (i.val - j.val)) T.e) := by
          rw [← LinearEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hji.le]
        rw [hpow, HGM.Lorentzian.orthogonalForm_X_pow]
      rw [h1, hq_val (i.val - j.val) (by omega)]
      simp only [orbGramMat, Matrix.of_apply]; congr 2; exact Fin.ext (by dsimp only; omega)
  · ext i j; have := hU_inv i j; rw [intMatMul_eq_mul] at this; simpa [Matrix.one_apply] using this
  · ext i j; have := hiso i j; rwa [intMatMul_eq_mul, intMatMul_eq_mul] at this

end HGM.Lorentzian.CuspReflection
