import HGM.Lorentzian.UniversalADE.UniformGenericEngine
import HGM.Lorentzian.UniversalADE.UniformADEEngineData

/-!
# Part II, Theorem 8.6: Universal High-Rank ADE Engine (All Generic & Sporadic Seeds)

This module proves the universal high-rank case of Part II, Theorem 8.6:
- **Block-diagonal rotated `E_8` frame `blockRot8Equiv ℓ`** on `ℝ^{8ℓ}`, transferring
  `UniversalADE.E8_rot_l1_le_two_sqrt_two` to all `ℓ`-fold direct sums `D_4^ℓ, E_6^ℓ, E_7^ℓ, E_8^ℓ`
  (`ℓ¹ ≤ 2√2`), together with the standard `ℓ¹ ≤ 2` bound for `D_4^ℓ`.
- **General sporadic ADE drivers (`sporadic_hemisphere_driver`, `sporadic_vertical_driver`)**:
  using the cyclic spatial orbit `S = span {R_op^k β}`, explicit polynomial-constructed hemisphere
  center `z_0 ∈ S`, `CoxeterStar.realization_lorentzian_zariski_dense`, `UniversalADE.cube_section_star_witness`,
  and `UniversalADE.RootSystemData.universal_ade_{hemisphere,vertical}_thin`.
- **All 52 signed sporadic McKee–Smyth seeds (`sporadic_origin_thin`)**: handles ALL 26 sporadic
  seeds `A`–`Z`, BOTH pre-dilation signs, ALL dilations `ℓ ≥ 1`, and ALL four endpoint surgeries
  `S0, S2, Splus, Sminus` for `n ≥ 19` (and `n ≥ 11` for pure-AD seed `A` / `D_4^ℓ`).
- **Master theorem `uniform_ade_universal`**: combines `UniformGenericEngine.generic_origin_thin` and
  `sporadic_origin_thin` into one universal theorem covering every admissible `FiniteCoreOrigin`
  above the uniform threshold (`n ≥ 19`, or `n ≥ 11` for pure `A/D` cores).
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian.UniformADEEngine

open HGM.Lorentzian
open HGM.Lorentzian.CyclotomicTable
open HGM.Lorentzian.Classification
open HGM.Lorentzian.ClassificationBridge
open HGM.Lorentzian.UniversalADE
open HGM.Lorentzian.UniversalADECases
open HGM.Lorentzian.UniformGenericEngine
open HGM.Lorentzian.UniformADEEngineData

/-! ### 1. Block-diagonal rotated `E_8` frame and `ℓ¹` bounds on `RS₀^ℓ` -/

/-- Block-diagonal application of `rotE8Equiv` to every 8-coordinate block of `ℝ^{ℓ * 8}`. -/
def blockRot8Equiv (ℓ : ℕ) :
    EuclideanSpace ℝ (Fin (ℓ * 8)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ * 8)) where
  toFun v := ∑ j : Fin ℓ, injBlock j (rotE8Equiv (projBlock j v))
  invFun v := ∑ j : Fin ℓ, injBlock j (rotE8Equiv.symm (projBlock j v))
  left_inv v := by
    dsimp only
    conv_rhs => rw [← sum_injBlock_projBlock v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.sum_eq_single j]
    · rw [projBlock_injBlock, if_pos rfl, rotE8Equiv.symm_apply_apply]
    · intro b _ hbj; rw [projBlock_injBlock, if_neg (Ne.symm hbj)]
    · intro h; exact absurd (Finset.mem_univ j) h
  right_inv v := by
    dsimp only
    conv_rhs => rw [← sum_injBlock_projBlock v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.sum_eq_single j]
    · rw [projBlock_injBlock, if_pos rfl, rotE8Equiv.apply_symm_apply]
    · intro b _ hbj; rw [projBlock_injBlock, if_neg (Ne.symm hbj)]
    · intro h; exact absurd (Finset.mem_univ j) h
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_add, map_add]
  map_smul' c u := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, map_smul]; rfl

theorem blockRot8Equiv_injBlock {ℓ : ℕ} (j : Fin ℓ) (u : EuclideanSpace ℝ (Fin 8)) :
    blockRot8Equiv ℓ (injBlock j u) = injBlock j (rotE8Equiv u) := by
  simp only [blockRot8Equiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · rw [projBlock_injBlock, if_pos rfl]
  · intro b _ hbj; rw [projBlock_injBlock, if_neg hbj, map_zero, map_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem blockRot8Equiv_isom (ℓ : ℕ) (u v : EuclideanSpace ℝ (Fin (ℓ * 8))) :
    inner ℝ (blockRot8Equiv ℓ u) (blockRot8Equiv ℓ v) = inner ℝ u v := by
  have hu := sum_injBlock_projBlock u
  have hv := sum_injBlock_projBlock v
  conv_lhs => rw [← hu, ← hv, map_sum, map_sum]
  conv_rhs => rw [← hu, ← hv]
  simp only [sum_inner, inner_sum, blockRot8Equiv_injBlock, inner_injBlock]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact rotE8Equiv_isom _ _
  · rfl

private theorem sum_abs_injBlock {ℓ N₀ : ℕ} (j : Fin ℓ) (u : EuclideanSpace ℝ (Fin N₀)) :
    ∑ i : Fin (ℓ * N₀), |(injBlock j u).ofLp i| = ∑ k : Fin N₀, |u.ofLp k| := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [injBlock, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj; simp [hbj]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem blockRot8Equiv_l1_le (rt : SporadicRootType) (ℓ : ℕ) :
    ∀ α ∈ (powRootSystem (sporadicRootSystem rt) ℓ).roots,
      ∑ i : Fin (ℓ * 8), |(blockRot8Equiv ℓ α).ofLp i| ≤ 2 * Real.sqrt 2 := by
  intro α hα
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hα
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
  rw [sporadicRootSystem_roots] at hr
  obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
  have hv_E8 : Classification.isScaledE8Root v = true :=
    List.all_eq_true.mp (rootTree_all_E8 rt) v hv_mem
  rw [blockRot8Equiv_injBlock, sum_abs_injBlock]
  exact E8_rot_l1_le_two_sqrt_two v hv_E8

theorem powD4_l1_le (ℓ : ℕ) :
    ∀ α ∈ (powRootSystem D4_rootSystem ℓ).roots,
      ∑ i : Fin (ℓ * 8), |α.ofLp i| ≤ 2 := by
  intro α hα
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hα
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
  rw [show D4_rootSystem = sporadicRootSystem .D4 from rfl, sporadicRootSystem_roots] at hr
  obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
  have hv_E8 : Classification.isScaledE8Root v = true :=
    List.all_eq_true.mp D4_all_E8 v hv_mem
  have hv_len : v.length = 8 := by
    simp only [Classification.isScaledE8Root, Bool.and_eq_true, beq_iff_eq] at hv_E8
    exact hv_E8.1
  have hv_l1 : (v.map Int.natAbs).sum ≤ 4 := by
    have h := List.all_eq_true.mp D4_all_l1_le_4 v hv_mem
    simpa only [decide_eq_true_eq] using h
  rw [sum_abs_injBlock]
  have hsum_eq : (∑ k : Fin 8, |(vecOfIntList 8 2 v).ofLp k|) =
      ((∑ k : Fin 8, (v.getD k.val 0).natAbs : ℕ) : ℝ) / 2 := by
    simp only [vecOfIntList, Nat.cast_ofNat, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      ← Finset.sum_div, Nat.cast_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Int.cast_abs, Nat.cast_natAbs]
  have hlist_sum : (∑ k : Fin 8, (v.getD k.val 0).natAbs) = (v.map Int.natAbs).sum := by
    rcases v with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      try simp at hv_len
    simp [Fin.sum_univ_eight]; omega
  rw [hsum_eq, hlist_sum]
  have h4 : ((v.map Int.natAbs).sum : ℝ) ≤ 4 := by exact_mod_cast hv_l1
  linarith

/-! ### 2. General hemisphere annihilation, explicit center `z_0`, and ADE drivers -/

private theorem aeval_linearEquiv_pow' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] V) (k : ℕ) (v : V) :
    Polynomial.aeval L.toLinearMap (X ^ k : ℝ[X]) v = (L ^ k) v := by
  rw [map_pow, Polynomial.aeval_X, linearEquiv_toLinearMap_pow_apply]

private theorem aeval_comm_X {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] V) (P : ℝ[X]) (v : V) :
    Polynomial.aeval L.toLinearMap P (L v) = L (Polynomial.aeval L.toLinearMap P v) := by
  have h := congrArg (fun f : Module.End ℝ V => f v)
    (show Polynomial.aeval L.toLinearMap P * Polynomial.aeval L.toLinearMap (X : ℝ[X]) =
      Polynomial.aeval L.toLinearMap (X : ℝ[X]) * Polynomial.aeval L.toLinearMap P by
      rw [← map_mul, mul_comm, map_mul])
  simpa using h

/-- General shifted-hemisphere annihilation lemma: if `q(R_op) = 0` on `S` and `z₀ - R_op z₀ = β`,
then `((X - 1) * q)(XHatR R_op β) = 0` on `V = {(2t + 2⟨z₀, u⟩, u, t) | u ∈ S}`. -/
private theorem hemisphere_V_ann {N : ℕ}
    (R_op : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hR : ∀ u v, inner ℝ (R_op u) (R_op v) = inner ℝ u v)
    (β : EuclideanSpace ℝ (Fin N))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (z₀ : EuclideanSpace ℝ (Fin N)) (hz₀S : z₀ ∈ S) (hz₀_eq : z₀ - R_op z₀ = β)
    (q : ℝ[X]) (hqS : ∀ u ∈ S, Polynomial.aeval R_op.toLinearMap q u = 0)
    (v : HatR N) (hvS : v.2.1 ∈ S) (hv1 : v.1 = 2 * v.2.2 + 2 * inner ℝ z₀ v.2.1) :
    Polynomial.aeval (XHatR R_op hR β).toLinearMap ((X - 1) * q) v = 0 := by
  let XH := XHatR R_op hR β
  have hRz₀ : R_op z₀ = z₀ - β := by rw [← hz₀_eq]; abel
  have hβ_norm : inner ℝ β β = 2 * inner ℝ z₀ β := by
    have h1 := hR z₀ z₀
    rw [hRz₀, inner_sub_left, inner_sub_right, inner_sub_right, ← real_inner_comm β z₀] at h1
    linarith
  let v_fix : HatR N := (2 + 2 * inner ℝ z₀ z₀, z₀, 1)
  have hv_fix : XH v_fix = v_fix := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change (2 + 2 * inner ℝ z₀ z₀) + 2 * inner ℝ β (R_op z₀) + inner ℝ β β * 1 =
        2 + 2 * inner ℝ z₀ z₀
      rw [hRz₀, inner_sub_right, real_inner_comm z₀ β, hβ_norm]; ring
    · change R_op z₀ + (1 : ℝ) • β = z₀
      rw [hRz₀, one_smul, sub_add_cancel]
  let lift : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] HatR N :=
    { toFun := fun u => (2 * inner ℝ z₀ u, u, 0)
      map_add' := fun u1 u2 => Prod.ext (by simp [inner_add_right]; ring) (Prod.ext rfl (by simp))
      map_smul' := fun c u => Prod.ext (by simp [real_inner_smul_right]; ring) (Prod.ext rfl (by simp)) }
  have hlift_X : ∀ u : EuclideanSpace ℝ (Fin N), XH (lift u) = lift (R_op u) := fun u => by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change 2 * inner ℝ z₀ u + 2 * inner ℝ β (R_op u) + inner ℝ β β * 0 = 2 * inner ℝ z₀ (R_op u)
      have hβRu : inner ℝ β (R_op u) = inner ℝ z₀ (R_op u) - inner ℝ z₀ u := by
        rw [← hz₀_eq, inner_sub_left, hR]
      rw [hβRu]; ring
    · change R_op u + (0 : ℝ) • β = R_op u; simp
  have hlift_poly : ∀ (P : ℝ[X]) (u : EuclideanSpace ℝ (Fin N)),
      Polynomial.aeval XH.toLinearMap P (lift u) = lift (Polynomial.aeval R_op.toLinearMap P u) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p1 p2 hp1 hp2 => intro u; simp [map_add, hp1, hp2]
    | monomial k c =>
      intro u
      have hpow : ∀ n x, (XH.toLinearMap ^ n) (lift x) = lift ((R_op.toLinearMap ^ n) x) := by
        intro n; induction n with
        | zero => intro x; rfl
        | succ n ih =>
          intro x
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih,
            LinearEquiv.coe_coe, LinearEquiv.coe_coe, hlift_X]
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, Module.End.mul_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply,
        hpow k, map_smul]
  rcases v with ⟨s, u, t⟩
  dsimp only at hvS hv1
  have hdecomp : (s, u, t) = t • v_fix + lift (u - t • z₀) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change s = t * (2 + 2 * inner ℝ z₀ z₀) + 2 * inner ℝ z₀ (u - t • z₀)
      rw [inner_sub_right, real_inner_smul_right, hv1]; ring
    · change u = t • z₀ + (u - t • z₀); abel
    · change t = t * 1 + 0; ring
  rw [hdecomp, map_add, map_smul]
  have h1 : Polynomial.aeval XH.toLinearMap ((X - 1) * q) v_fix = 0 := by
    rw [mul_comm, map_mul, Module.End.mul_apply]
    have hX1 : Polynomial.aeval XH.toLinearMap (X - 1 : ℝ[X]) v_fix = 0 := by
      simp [hv_fix]
    rw [hX1, map_zero]
  have h2 : Polynomial.aeval XH.toLinearMap ((X - 1) * q) (lift (u - t • z₀)) = 0 := by
    rw [map_mul, Module.End.mul_apply, hlift_poly, hqS _ (S.sub_mem hvS (S.smul_mem t hz₀S)),
      map_zero, map_zero]
  rw [h1, h2, smul_zero, add_zero]

/-- Explicit polynomial construction of the hemisphere center `z₀ ∈ S` satisfying `z₀ - R_op z₀ = β`
whenever `q(R_op) β = 0` and `q(1) ≠ 0`! -/
private theorem exists_hemisphere_center_of_ann {N : ℕ}
    (R_op : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (β : EuclideanSpace ℝ (Fin N)) (hβ_ne : β ≠ 0)
    (q : ℝ[X]) (hq1 : q.eval 1 ≠ 0) (hqβ : Polynomial.aeval R_op.toLinearMap q β = 0) :
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
      Submodule.span ℝ (Set.range fun k : ℕ => (R_op ^ k) β)
    ∃ z₀ ∈ S, z₀ ≠ 0 ∧ z₀ - R_op z₀ = β := by
  intro S
  have hroot : (q - C (q.eval 1)).IsRoot 1 := by simp
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hS_aeval : ∀ (P : ℝ[X]), Polynomial.aeval R_op.toLinearMap P β ∈ S := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p1 p2 hp1 hp2 => simp only [map_add, LinearMap.add_apply]; exact S.add_mem hp1 hp2
    | monomial k c =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
        LinearMap.smul_apply, Module.End.one_apply, linearEquiv_toLinearMap_pow_apply]
      exact S.smul_mem c (Submodule.subset_span ⟨k, rfl⟩)
  let z₀ : EuclideanSpace ℝ (Fin N) := (q.eval 1)⁻¹ • Polynomial.aeval R_op.toLinearMap r β
  have hz₀S : z₀ ∈ S := S.smul_mem _ (hS_aeval r)
  have hz₀_eq : z₀ - R_op z₀ = β := by
    have hstep := congrArg (fun P => Polynomial.aeval R_op.toLinearMap P β) hr
    simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_one,
      LinearMap.sub_apply, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_apply, hqβ, zero_sub] at hstep
    -- `hstep : -(q.eval 1 • β) = R_op (r(R_op) β) - r(R_op) β`
    have hstep' : Polynomial.aeval R_op.toLinearMap r β - R_op (Polynomial.aeval R_op.toLinearMap r β) =
        q.eval 1 • β := by
      have := congrArg Neg.neg hstep
      simp only [neg_neg, neg_sub] at this
      exact this.symm
    dsimp only [z₀]
    rw [map_smul, ← smul_sub, hstep', smul_smul, inv_mul_cancel₀ hq1, one_smul]
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0; rw [h0, map_zero, sub_self] at hz₀_eq; exact hβ_ne hz₀_eq.symm
  exact ⟨z₀, hz₀S, hz₀_ne, hz₀_eq⟩

private theorem orbit_span_R_invariance {N : ℕ}
    (R_op : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (β : EuclideanSpace ℝ (Fin N)) {M_ord : ℕ} (hM : 0 < M_ord) (hpow : R_op ^ M_ord = 1) :
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
      Submodule.span ℝ (Set.range fun k : ℕ => (R_op ^ k) β)
    (∀ u ∈ S, R_op u ∈ S) ∧ (∀ u ∈ S, R_op.symm u ∈ S) := by
  intro S
  have hR_S : ∀ u ∈ S, R_op u ∈ S := by
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by rw [map_add]; exact S.add_mem hx hy)
      (fun c x _ hx => by rw [map_smul]; exact S.smul_mem c hx) hu
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨k + 1, by dsimp only; rw [pow_succ', LinearEquiv.mul_apply]⟩
  have hR_pow_S : ∀ k : ℕ, ∀ u ∈ S, (R_op ^ k) u ∈ S := fun k => by
    induction k with
    | zero => intro u hu; exact hu
    | succ k ih => intro u hu; rw [pow_succ', LinearEquiv.mul_apply]; exact hR_S _ (ih u hu)
  have hR_inv_S : ∀ u ∈ S, R_op.symm u ∈ S := by
    intro u hu
    have hsymm : R_op.symm u = (R_op ^ (M_ord - 1)) u := by
      have h1 : R_op ((R_op ^ (M_ord - 1)) u) = u := by
        rw [← LinearEquiv.mul_apply, ← pow_succ', show M_ord - 1 + 1 = M_ord by omega, hpow]; rfl
      exact R_op.symm_apply_eq.mpr h1.symm
    rw [hsymm]; exact hR_pow_S (M_ord - 1) u hu
  exact ⟨hR_S, hR_inv_S⟩

/-- Master universal ADE hemisphere driver: turns any finite-order root-automorphism `R_op` with
`q(R_op) β = 0`, `q(1) ≠ 0`, `T.delta = -(X - 1) * q`, matching moments, and `ℓ¹` frame bound
into `(Lorentzian, 2 < |δ|, ZariskiDense, Thin)`! -/
private theorem sporadic_hemisphere_driver {N : ℕ} (RS : RootSystemData N)
    (U : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hU_isom : ∀ u v, inner ℝ (U u) (U v) = inner ℝ u v)
    (M_l1 : ℝ) (hM_pos : 0 < M_l1)
    (hl1 : ∀ α ∈ RS.roots, ∑ i : Fin N, |(U α).ofLp i| ≤ M_l1)
    (H_euc : Subgroup (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)))
    (hH_fin : (H_euc : Set (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))).Finite)
    (hH_isom : ∀ g ∈ H_euc, ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v)
    (hH_roots : ∀ g ∈ H_euc, ∀ α ∈ RS.roots, g α ∈ RS.roots)
    (hneg_mem : (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) ∈ H_euc)
    (R_op : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (hR_mem : R_op ∈ H_euc)
    {M_ord : ℕ} (hM_ord : 0 < M_ord) (hR_pow : R_op ^ M_ord = 1)
    (a : EuclideanSpace ℝ (Fin N)) (ha_mem : a ∈ RS.roots) (hβ_ne : a + R_op a ≠ 0)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d) (huc : T.UnitCircle)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (q : ℝ[X]) (hq_ne : q ≠ 0) (hq1 : q.eval 1 ≠ 0) (hq_deg : q.natDegree + 1 ≤ T.d)
    (hdel : T.delta = -((X - 1) * q))
    (hqβ : Polynomial.aeval R_op.toLinearMap q (a + R_op a) = 0)
    (hmom : ∀ k : ℕ,
      Q2R N (eHatR N) (((XHatR R_op (hH_isom R_op hR_mem) (a + R_op a)) ^ k) (eHatR N)) =
        PowerSeries.coeff k (1 + T.functionSeries))
    (hthr : 2 < ((T.d - 2 : ℕ) : ℝ) / M_l1 ^ 2) :
    T.Lorentzian ∧ 2 < |T.traceDifference| ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  let hR := hH_isom R_op hR_mem
  let β := a + R_op a
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    Submodule.span ℝ (Set.range fun k : ℕ => (R_op ^ k) β)
  obtain ⟨hR_S, hR_inv_S⟩ := orbit_span_R_invariance R_op β hM_ord hR_pow
  obtain ⟨hqS, hS_dim_le⟩ := finrank_orbit_le_and_ann R_op.toLinearMap β q hq_ne hqβ
  have hS_eq : Submodule.span ℝ (Set.range fun h : ℕ => (R_op.toLinearMap ^ h) β) = S := by
    congr 1; ext x; simp [linearEquiv_toLinearMap_pow_apply]
  rw [hS_eq] at hqS hS_dim_le
  obtain ⟨z₀, hz₀S, hz₀_ne, hz₀_eq⟩ := exists_hemisphere_center_of_ann R_op β hβ_ne q hq1 hqβ
  have hV_dim_le : Module.finrank ℝ S + 1 ≤ T.d := by omega
  have hann : ∀ v : HatR N, v.2.1 ∈ S → v.1 = 2 * v.2.2 + 2 * inner ℝ z₀ v.2.1 →
      Polynomial.aeval (XHatR R_op hR β).toLinearMap T.delta v = 0 := by
    intro v hvS hv1
    rw [hdel, map_neg, LinearMap.neg_apply,
      hemisphere_V_ann R_op hR β S z₀ hz₀S hz₀_eq q hqS v hvS hv1, neg_zero]
  -- Build shifted hemisphere subspace `V` to obtain `finrank V = T.d` and `2 < |δ|`!
  let V : Submodule ℝ (HatR N) :=
    { carrier := {x | x.2.1 ∈ S ∧ x.1 = 2 * x.2.2 + 2 * inner ℝ z₀ x.2.1}
      add_mem' := fun hx hy => ⟨S.add_mem hx.1 hy.1, by
        simp only [Prod.fst_add, Prod.snd_add, inner_add_right, hx.2, hy.2]; ring⟩
      zero_mem' := ⟨S.zero_mem, by simp⟩
      smul_mem' := fun c _ hx => ⟨S.smul_mem c hx.1, by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right, hx.2]; ring⟩ }
  have hV_fr : Module.finrank ℝ V = Module.finrank ℝ S + 1 := by
    let eV : V ≃ₗ[ℝ] (S × ℝ) :=
      { toFun := fun v => (⟨v.val.2.1, v.property.1⟩, v.val.2.2)
        invFun := fun z => ⟨(2 * z.2 + 2 * inner ℝ z₀ z.1.val, z.1.val, z.2), ⟨z.1.property, rfl⟩⟩
        left_inv := fun v => Subtype.ext (Prod.ext v.property.2.symm (Prod.ext rfl rfl))
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [eV.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hRz₀ : R_op z₀ = z₀ - β := by rw [← hz₀_eq]; abel
  have hβ_norm : inner ℝ β β = 2 * inner ℝ z₀ β := by
    have h1 := hR z₀ z₀
    rw [hRz₀, inner_sub_left, inner_sub_right, inner_sub_right, ← real_inner_comm β z₀] at h1
    linarith
  have hβ_S : β ∈ S := Submodule.subset_span ⟨0, by simp⟩
  have hX_inv : ∀ v ∈ V, XHatR R_op hR β v ∈ V := by
    rintro ⟨s, u, t⟩ ⟨huS, hs⟩
    refine ⟨S.add_mem (hR_S u huS) (S.smul_mem t hβ_S), ?_⟩
    change s + 2 * inner ℝ β (R_op u) + inner ℝ β β * t = 2 * t + 2 * inner ℝ z₀ (R_op u + t • β)
    have hβRu : inner ℝ β (R_op u) = inner ℝ z₀ (R_op u) - inner ℝ z₀ u := by
      rw [← hz₀_eq, inner_sub_left, hR]
    change s = 2 * t + 2 * inner ℝ z₀ u at hs
    rw [hs, hβRu, hβ_norm]
    conv_rhs => rw [inner_add_right, real_inner_smul_right]
    ring
  have hX_inv_symm : ∀ v ∈ V, (XHatR R_op hR β).symm v ∈ V := by
    rintro ⟨s, u, t⟩ ⟨huS, hs⟩
    refine ⟨hR_inv_S _ (S.sub_mem huS (S.smul_mem t hβ_S)), ?_⟩
    change s - 2 * inner ℝ β u + inner ℝ β β * t = 2 * t + 2 * inner ℝ z₀ (R_op.symm (u - t • β))
    have hRsymm : ∀ w, inner ℝ z₀ (R_op.symm w) = inner ℝ (R_op z₀) w := fun w => by
      have h := hR z₀ (R_op.symm w); rw [R_op.apply_symm_apply] at h; exact h.symm
    change s = 2 * t + 2 * inner ℝ z₀ u at hs
    rw [hs, hRsymm, hRz₀, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, hβ_norm]; ring
  obtain ⟨hLor, hδ, hdense, hV_eq, _⟩ :=
    realization_lorentzian_zariski_dense T hadm hodd R_op hR β hβ_ne V
      ⟨S.zero_mem, by simp [eHatR]⟩ hX_inv hX_inv_symm (fun v hv => hann v hv.1 hv.2) hmom
      (by omega)
  let T_sub : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    S ⊓ LinearMap.ker (innerSL ℝ z₀).toLinearMap
  have hT_dim : T.d - 2 ≤ Module.finrank ℝ T_sub := by
    let f : S →ₗ[ℝ] ℝ := (innerSL ℝ z₀).toLinearMap.comp S.subtype
    have hker_eq : (LinearMap.ker f).map S.subtype = T_sub := by
      ext u; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, T_sub, Submodule.mem_inf]
      exact ⟨fun ⟨⟨v, hvS⟩, hfv, hvu⟩ => hvu ▸ ⟨hvS, hfv⟩, fun ⟨huS, hfu⟩ => ⟨⟨u, huS⟩, hfu, rfl⟩⟩
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    have hrange_le : Module.finrank ℝ (LinearMap.range f) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
    have hker_dim : Module.finrank ℝ T_sub = Module.finrank ℝ (LinearMap.ker f) := by
      rw [← hker_eq, Submodule.finrank_map_subtype_eq]
    omega
  obtain ⟨y, hyT, hyK, hy_norm⟩ := cube_section_star_witness RS U hU_isom M_l1 hM_pos hl1 T_sub
  have hy2 : 2 < inner ℝ y y := by
    have h1 : ((T.d - 2 : ℕ) : ℝ) ≤ (Module.finrank ℝ T_sub : ℝ) := by exact_mod_cast hT_dim
    have h2 : ((T.d - 2 : ℕ) : ℝ) / M_l1 ^ 2 ≤ (Module.finrank ℝ T_sub : ℝ) / M_l1 ^ 2 :=
      div_le_div_of_nonneg_right h1 (by positivity)
    linarith
  have ⟨_, _, hThin⟩ := RS.universal_ade_hemisphere_thin T hadm hodd hd5 huc P Q hP hQ
    H_euc hH_fin hH_isom hH_roots hneg_mem R_op hR_mem a ha_mem hβ_ne S z₀ hz₀S hz₀_ne hz₀_eq
    hR_S hR_inv_S hV_dim_le hann hmom y hyT.1 hyT.2 hyK hy2
  exact ⟨hLor, hδ, hdense, hThin⟩

/-- Master universal ADE vertical driver: turns any finite-order root-automorphism `R_op` with
`((X - 1) * pS)(R_op) β = 0`, `T.delta = -(X - 1)^3 * pS`, matching moments, and `ℓ¹` frame bound
into `(Lorentzian, 2 < |δ|, ZariskiDense, Thin)`! -/
private theorem sporadic_vertical_driver {N : ℕ} (RS : RootSystemData N)
    (U : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hU_isom : ∀ u v, inner ℝ (U u) (U v) = inner ℝ u v)
    (M_l1 : ℝ) (hM_pos : 0 < M_l1)
    (hl1 : ∀ α ∈ RS.roots, ∑ i : Fin N, |(U α).ofLp i| ≤ M_l1)
    (H_euc : Subgroup (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)))
    (hH_fin : (H_euc : Set (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))).Finite)
    (hH_isom : ∀ g ∈ H_euc, ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v)
    (hH_roots : ∀ g ∈ H_euc, ∀ α ∈ RS.roots, g α ∈ RS.roots)
    (hneg_mem : (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) ∈ H_euc)
    (R_op : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (hR_mem : R_op ∈ H_euc)
    {M_ord : ℕ} (hM_ord : 0 < M_ord) (hR_pow : R_op ^ M_ord = 1)
    (a : EuclideanSpace ℝ (Fin N)) (ha_mem : a ∈ RS.roots) (hβ_ne : a + R_op a ≠ 0)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d) (huc : T.UnitCircle)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (pS : ℝ[X]) (hpS_ne : pS ≠ 0) (hpS_deg : pS.natDegree + 3 ≤ T.d)
    (hdel : T.delta = -((X - 1) ^ 3 * pS))
    (hpSβ : Polynomial.aeval R_op.toLinearMap ((X - 1) * pS) (a + R_op a) = 0)
    (hmom : ∀ k : ℕ,
      Q2R N (eHatR N) (((XHatR R_op (hH_isom R_op hR_mem) (a + R_op a)) ^ k) (eHatR N)) =
        PowerSeries.coeff k (1 + T.functionSeries))
    (hthr : 2 < ((T.d - 2 : ℕ) : ℝ) / M_l1 ^ 2) :
    T.Lorentzian ∧ 2 < |T.traceDifference| ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  let hR := hH_isom R_op hR_mem
  let β := a + R_op a
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    Submodule.span ℝ (Set.range fun k : ℕ => (R_op ^ k) β)
  obtain ⟨hR_S, hR_inv_S⟩ := orbit_span_R_invariance R_op β hM_ord hR_pow
  have hq_ne : ((X - 1 : ℝ[X]) * pS) ≠ 0 :=
    mul_ne_zero (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero hpS_ne
  obtain ⟨hqS, hS_dim_le⟩ := finrank_orbit_le_and_ann R_op.toLinearMap β ((X - 1) * pS) hq_ne hpSβ
  have hS_eq : Submodule.span ℝ (Set.range fun h : ℕ => (R_op.toLinearMap ^ h) β) = S := by
    congr 1; ext x; simp [linearEquiv_toLinearMap_pow_apply]
  rw [hS_eq] at hqS hS_dim_le
  have hq_deg : ((X - 1 : ℝ[X]) * pS).natDegree = pS.natDegree + 1 := by
    rw [show (X - 1 : ℝ[X]) = X - C 1 by simp,
      Polynomial.natDegree_mul (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero hpS_ne,
      Polynomial.natDegree_X_sub_C]; omega
  have hV_dim_le : Module.finrank ℝ S + 2 ≤ T.d := by omega
  have hβ_S : β ∈ S := Submodule.subset_span ⟨0, by simp⟩
  have hann : ∀ v : HatR N, v.2.1 ∈ S →
      Polynomial.aeval (XHatR R_op hR β).toLinearMap T.delta v = 0 := by
    intro v hv
    rw [hdel, map_neg, LinearMap.neg_apply,
      aeval_XHatR_cube_mul_eq_zero R_op hR β S hβ_S hR_S pS hqS v hv, neg_zero]
  let V : Submodule ℝ (HatR N) :=
    { carrier := {x | x.2.1 ∈ S}
      add_mem' := fun hx hy => S.add_mem hx hy
      zero_mem' := S.zero_mem
      smul_mem' := fun c _ hx => S.smul_mem c hx }
  have hV_fr : Module.finrank ℝ V = Module.finrank ℝ S + 2 := by
    let eV : V ≃ₗ[ℝ] (ℝ × S × ℝ) :=
      { toFun := fun v => (v.val.1, ⟨v.val.2.1, v.property⟩, v.val.2.2)
        invFun := fun z => ⟨(z.1, z.2.1.val, z.2.2), z.2.1.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [eV.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]; omega
  obtain ⟨hLor, hδ, hdense, hV_eq, _⟩ :=
    realization_lorentzian_zariski_dense T hadm hodd R_op hR β hβ_ne V
      S.zero_mem
      (fun v hv => S.add_mem (hR_S v.2.1 hv) (S.smul_mem v.2.2 hβ_S))
      (fun v hv => hR_inv_S _ (S.sub_mem hv (S.smul_mem v.2.2 hβ_S)))
      (fun v hv => hann v hv) hmom (by omega)
  have hS_dim : Module.finrank ℝ S = T.d - 2 := by omega
  obtain ⟨y, hyS, hyK, hy_norm⟩ := cube_section_star_witness RS U hU_isom M_l1 hM_pos hl1 S
  have hy2 : 2 < inner ℝ y y := by
    rw [hS_dim] at hy_norm; linarith
  have ⟨_, _, hThin⟩ := RS.universal_ade_vertical_thin T hadm hodd hd5 huc P Q hP hQ
    H_euc hH_fin hH_isom hH_roots hneg_mem R_op hR_mem a ha_mem hβ_ne S hβ_S hR_S hR_inv_S
    hV_dim_le hann hmom y hyS hyK hy2
  exact ⟨hLor, hδ, hdense, hThin⟩

/-! ### 3. Sporadic seed `R_0` moment series, dilation, and universal theorem (`A`–`Z`) -/

private theorem neg_mul_linearEquiv_pow {N : ℕ}
    (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin N)) :
    (((LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) * R) ^ k) u =
      (-1 : ℝ) ^ k • (R ^ k) u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, LinearEquiv.mul_apply, map_smul, map_smul,
      pow_succ', pow_succ', LinearEquiv.mul_apply]
    change (-1 : ℝ) ^ k • -R ((R ^ k) u) = ((-1 : ℝ) * (-1 : ℝ) ^ k) • R ((R ^ k) u)
    rw [mul_comm (-1 : ℝ), mul_smul, neg_one_smul]

private theorem listEval_eq_polyOfList_eval (L : List ℤ) (x : ℤ) :
    listEval L x = (polyOfList L).eval x := by
  induction L with
  | nil => simp [listEval, polyOfList]
  | cons a as ih =>
    simp only [listEval, polyOfList, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, ih]

private theorem map_int_eval (P : ℤ[X]) (x : ℤ) :
    (P.map (Int.castRingHom ℝ)).eval (x : ℝ) = ((P.eval x : ℤ) : ℝ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k c => simp

private theorem map_comp_neg_X' (P : ℤ[X]) :
    (P.map (Int.castRingHom ℝ)).comp (-X) = (P.comp (-X)).map (Int.castRingHom ℝ) := by
  rw [show (-X : ℝ[X]) = (-X : ℤ[X]).map (Int.castRingHom ℝ) by simp, ← Polynomial.map_comp]

private theorem triple_delta_eq' (T : HGM.Triple) : T.delta = T.g.comp (-X) := rfl

private theorem polyOfList_dilate_series {P Q : List ℤ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (c₀ : ℕ → ℝ) (c : ℕ → ℝ)
    (hc_dil : ∀ n : ℕ, c n = if ℓ ∣ n then c₀ (n / ℓ) else 0)
    (hser₀ : (((polyOfList P).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) *
      (PowerSeries.mk c₀ - 1) = -(((polyOfList Q).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ)) :
    ((((polyOfList P).comp (X ^ ℓ)).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) *
      (PowerSeries.mk c - 1) =
    -((((polyOfList Q).comp (X ^ ℓ)).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) := by
  have hcomp_coeff : ∀ (L : List ℤ) (n : ℕ),
      (((polyOfList L).comp (X ^ ℓ)).map (Int.castRingHom ℝ)).coeff n =
        if ℓ ∣ n then ((L.getD (n / ℓ) 0 : ℤ) : ℝ) else 0 := by
    intro L n
    rw [Polynomial.coeff_map, Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finset_sum_coeff]
    simp only [← pow_mul, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    by_cases hdiv : ℓ ∣ n
    · rw [if_pos hdiv]
      obtain ⟨r, rfl⟩ := hdiv
      rw [Nat.mul_div_cancel_left r (by omega)]
      have hterm : ∀ i ∈ (polyOfList L).support,
          (if ℓ * i = ℓ * r then (polyOfList L).coeff i else 0) =
            if i = r then (polyOfList L).coeff r else 0 := fun i _ => by
        by_cases hir : i = r
        · subst hir; simp
        · have : ℓ * i ≠ ℓ * r := fun h => hir (Nat.eq_of_mul_eq_mul_left (by omega) h)
          simp [hir, this]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : r ∈ (polyOfList L).support
      · rw [if_pos hmem, polyOfList_coeff, listCoeff_eq_getD]; rfl
      · rw [if_neg hmem]
        have h0 : (polyOfList L).coeff r = 0 := Polynomial.notMem_support_iff.mp hmem
        rw [polyOfList_coeff, listCoeff_eq_getD] at h0; rw [h0]; simp
    · rw [if_neg hdiv]
      have h0 : (∑ i ∈ (polyOfList L).support, if ℓ * i = n then (polyOfList L).coeff i else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        have hne : ℓ * i ≠ n := fun h => hdiv ⟨i, h.symm⟩
        simp [hne]
      rw [h0]; simp
  have hP_coeff : ∀ j, (((polyOfList P).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ).coeff j =
      ((P.getD j 0 : ℤ) : ℝ) := fun j => by
    rw [Polynomial.coeff_coe, Polynomial.coeff_map, polyOfList_coeff, listCoeff_eq_getD]; rfl
  have hQ_coeff : ∀ j, (((polyOfList Q).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ).coeff j =
      ((Q.getD j 0 : ℤ) : ℝ) := fun j => by
    rw [Polynomial.coeff_coe, Polynomial.coeff_map, polyOfList_coeff, listCoeff_eq_getD]; rfl
  ext n
  rw [PowerSeries.coeff_mul, map_neg, Polynomial.coeff_coe, hcomp_coeff Q n]
  by_cases hdiv : ℓ ∣ n
  · obtain ⟨r, rfl⟩ := hdiv
    rw [if_pos (dvd_mul_right ℓ r), Nat.mul_div_cancel_left r (by omega)]
    have hr := congrArg (PowerSeries.coeff r) hser₀
    rw [PowerSeries.coeff_mul, map_neg, hQ_coeff r] at hr
    rw [← hr]
    -- Show antidiagonal sum over `ℓ * r` equals antidiagonal sum over `r`!
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit : (∑ i ∈ Finset.range (ℓ * r + 1),
        ((((polyOfList P).comp (X ^ ℓ)).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ).coeff i *
        (PowerSeries.mk c - 1).coeff (ℓ * r - i)) =
      ∑ k ∈ Finset.range (r + 1),
        ((((polyOfList P).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ).coeff k *
        (PowerSeries.mk c₀ - 1).coeff (r - k)) := by
      have hinj : ∀ k ∈ Finset.range (r + 1), ℓ * k ∈ Finset.range (ℓ * r + 1) := fun k hk => by
        rw [Finset.mem_range] at hk ⊢; nlinarith
      rw [← Finset.sum_subset (Finset.image_subset_iff.mpr (fun k hk => hinj k hk))]
      · rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (by omega) hab)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkr : k ≤ r := by rw [Finset.mem_range] at hk; omega
        rw [Polynomial.coeff_coe, hcomp_coeff P (ℓ * k), if_pos (dvd_mul_right ℓ k),
          Nat.mul_div_cancel_left k (by omega), hP_coeff k]
        congr 1
        have hsub : ℓ * r - ℓ * k = ℓ * (r - k) := (Nat.mul_sub_left_distrib ℓ r k).symm
        simp only [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one, hsub, hc_dil,
          if_pos (dvd_mul_right ℓ (r - k))]
        rw [Nat.mul_div_cancel_left (r - k) (by omega : 0 < ℓ)]
        by_cases h0 : r - k = 0
        · simp [h0]
        · have hne0 : ℓ * (r - k) ≠ 0 := Nat.mul_ne_zero (by omega) h0
          simp [h0, hne0]
      · intro i hi hni
        rw [Polynomial.coeff_coe, hcomp_coeff P i]
        by_cases hdi : ℓ ∣ i
        · exfalso; obtain ⟨k, rfl⟩ := hdi
          apply hni; rw [Finset.mem_image]
          refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
          rw [Finset.mem_range] at hi
          by_contra hge; have : r + 1 ≤ k := by omega
          have : ℓ * (r + 1) ≤ ℓ * k := Nat.mul_le_mul_left ℓ this
          nlinarith
        · simp [hdi]
    exact hsplit
  · rw [if_neg hdiv, neg_zero]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_eq_zero; intro i hi
    rw [Polynomial.coeff_coe, hcomp_coeff P i]
    by_cases hdi : ℓ ∣ i
    · have hnd : ¬ (ℓ ∣ n - i) := by
        intro hni; apply hdiv
        have hle : i ≤ n := by rw [Finset.mem_range] at hi; omega
        rw [← Nat.add_sub_of_le hle]; exact dvd_add hdi hni
      have hne0 : n - i ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero ℓ)
      simp only [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one, hc_dil, if_neg hnd,
        if_neg hne0, sub_zero, mul_zero]
    · simp [hdi]

private theorem neg_comp_series {A B : ℝ[X]} {c : ℕ → ℝ}
    (hser : (A : PowerSeries ℝ) * (PowerSeries.mk c - 1) = -(B : PowerSeries ℝ)) :
    ((A.comp (-X) : ℝ[X]) : PowerSeries ℝ) *
      (PowerSeries.mk (fun k => (-1 : ℝ) ^ k * c k) - 1) =
    -((B.comp (-X) : ℝ[X]) : PowerSeries ℝ) := by
  have hcomp_c : ∀ (P : ℝ[X]) (k : ℕ), (P.comp (-X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
    intro P k
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
    | monomial j r =>
      rw [Polynomial.monomial_comp, neg_pow, ← C_mul_X_pow_eq_monomial, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, show (-1 : ℝ[X]) ^ j = C ((-1 : ℝ) ^ j) by simp,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hkj : k = j
      · subst hkj; simp; ring
      · simp [hkj]
  ext n
  have hn := congrArg (PowerSeries.coeff n) hser
  rw [PowerSeries.coeff_mul, map_neg, Polynomial.coeff_coe] at hn
  rw [PowerSeries.coeff_mul, map_neg, Polynomial.coeff_coe, hcomp_c B n,
    show -((-1 : ℝ) ^ n * B.coeff n) = (-1 : ℝ) ^ n * -B.coeff n by ring, ← hn]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := by rw [Finset.mem_range] at hi; omega
  rw [Polynomial.coeff_coe, hcomp_c A i, Polynomial.coeff_coe]
  simp only [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have hpow : (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - i) = (-1 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hin]
  by_cases h0 : n - i = 0
  · have hni : i = n := by omega
    subst hni; simp; ring
  · simp only [if_neg h0, sub_zero]
    calc ((-1 : ℝ) ^ i * A.coeff i) * ((-1 : ℝ) ^ (n - i) * c (n - i))
        = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - i)) * (A.coeff i * c (n - i)) := by ring
      _ = (-1 : ℝ) ^ n * (A.coeff i * c (n - i)) := by rw [hpow]

set_option maxHeartbeats 1200000 in
/-- **Universal Sporadic-Seed High-Rank Theorem**: every admissible sporadic `FiniteCoreOrigin`
(`A`–`Z`, either pre-dilation sign, any `ℓ ≥ 1`, any of the four surgeries) above the uniform
threshold (`n ≥ 19`, or `n ≥ 11` for seed `A` / `D_4^ℓ`) is Lorentzian, Zariski dense, and thin. -/
theorem sporadic_origin_thin (sp : SporadicSeed) (negSign : Bool) (ℓ : ℕ) (surg : EndpointSurgery)
    (ho : (⟨.inr sp, negSign, ℓ, surg⟩ : FiniteCoreOrigin).Admissible)
    (hthr : 19 ≤ (⟨.inr sp, negSign, ℓ, surg⟩ : FiniteCoreOrigin).degree ∨
      ((⟨.inr sp, negSign, ℓ, surg⟩ : FiniteCoreOrigin).isPureAD = true ∧
        11 ≤ (⟨.inr sp, negSign, ℓ, surg⟩ : FiniteCoreOrigin).degree))
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d) (huc : T.UnitCircle)
    (P Q : ℤ[X]) (hreal : RealizesOrigin ⟨.inr sp, negSign, ℓ, surg⟩ T)
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly) (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  classical
  have ho_deg : (⟨.inr sp, negSign, ℓ, surg⟩ : FiniteCoreOrigin).degree = T.d :=
    realizesOrigin_degree _ ho T hreal
  obtain ⟨_, hℓ1, hpar, _⟩ := ho
  change 1 ≤ ℓ at hℓ1
  have hℓ_pos : 0 < ℓ := by omega
  let cert := sporadicR0Cert sp negSign
  have hcert_seed : cert.seed = sp := by cases sp <;> cases negSign <;> rfl
  have hcert_neg : cert.negSign = negSign := by cases sp <;> cases negSign <;> rfl
  have hc := sporadicR0Cert_ok sp negSign
  let m := cert.seed.rank
  let rt := cert.seed.rootType
  let tree := rootTree rt
  let P_list := listProd ((cert.seed.orders cert.negSign).1.map cycList)
  let Q_list := listProd ((cert.seed.orders cert.negSign).2.map cycList)
  let rhs : List ℤ := (List.range 8).map fun j =>
    -(((List.range m).map fun k => P_list.getD k 0 * (cert.emb.getD k []).getD j 0).sum)
  have hc_unp :
      (0 < cert.D_R) ∧ (0 < m) ∧
      (cert.R0_int.length = 8) ∧ (∀ r ∈ cert.R0_int, r.length = 8) ∧
      (cert.emb.length = m) ∧ (∀ v ∈ cert.emb, v.length = 8 ∧ tree.mem v = true) ∧
      (cert.c_seq.length = m + 1) ∧ (P_list.length = m + 1) ∧ (Q_list.length = m + 1) ∧
      (P_list.getD m 0 = 1) ∧ (P_list.getD 0 0 = 1) ∧
      (∀ i < m + 1, P_list.getD (m - i) 0 = P_list.getD i 0) ∧
      (listEval P_list 1 ≠ 0) ∧
      ((if m % 2 = 0 then listEval P_list (-1) != 0
        else cert.p_red.length == m && listEq P_list (listMul [1, 1] cert.p_red) &&
             listEval cert.p_red 1 != 0 && cert.p_red.getD (m - 1) 0 == 1) = true) ∧
      (∀ i < 8, ∀ j < 8, ((List.range 8).map fun k =>
          (cert.R0_int.getD k []).getD i 0 * (cert.R0_int.getD k []).getD j 0).sum =
          if i = j then (cert.D_R : ℤ) * (cert.D_R : ℤ) else 0) ∧
      (∀ r ∈ rootSimple rt, (∀ x ∈ matVecInt cert.R0_int r, x % (cert.D_R : ℤ) = 0) ∧
          tree.mem ((matVecInt cert.R0_int r).map (· / (cert.D_R : ℤ))) = true) ∧
      (∀ v ∈ rootPerp rt, matVecInt cert.R0_int v = v.map ((cert.D_R : ℤ) * ·)) ∧
      (∀ k < m - 1, matVecInt cert.R0_int (cert.emb.getD k []) =
          (cert.emb.getD (k + 1) []).map ((cert.D_R : ℤ) * ·)) ∧
      (matVecInt cert.R0_int (cert.emb.getD (m - 1) []) = rhs.map ((cert.D_R : ℤ) * ·)) ∧
      (cert.c_seq.getD 0 0 = 2) ∧
      (cert.c_seq.getD 1 0 = -1 ∨ cert.c_seq.getD 1 0 = 0 ∨ cert.c_seq.getD 1 0 = 1) ∧
      (∀ k < m, UniversalADECases.listDot (cert.emb.getD 0 []) (cert.emb.getD k []) =
          cert.c_seq.getD k 0 * 4) ∧
      (UniversalADECases.listDot (cert.emb.getD 0 []) rhs = cert.c_seq.getD m 0 * 4) ∧
      (∀ k < m + 1, ((List.range (k + 1)).map fun j =>
          P_list.getD j 0 * (cert.c_seq.getD (k - j) 0 - if k - j = 0 then 1 else 0)).sum =
          -Q_list.getD k 0) := by
    simp only [checkSporadicR0, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, bne_iff_ne, List.all_eq_true, List.mem_range] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
      h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
    refine ⟨h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, ?_, h17, h18,
      h19, h20, h21, ?_, h23, h24, ?_⟩
    · exact h15
    · intro i hi j hj
      simpa only [beq_iff_eq] using h16 i hi j hj
    · rcases h22 with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · intro k hk
      simpa only [beq_iff_eq] using h25 k hk
  obtain ⟨hDR_pos, hm_pos, hR0_len, hR0_row, hemb_len, hemb_all, hcseq_len,
    hP_len, hQ_len, hP_top, hP_0, hP_pal, hP_ev1, hP_par_chk, horth_chk, hR0_simp_chk,
    hR0_perp_chk, hcyc_step, hcyc_last, hc0_eq, hc1_pm, hcmom_lt, hcmom_m, hconv_init⟩ := hc_unp
  have hDR_ne : (cert.D_R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrange_sum : ∀ (K : ℕ) (f : ℕ → ℤ), ((List.range K).map f).sum = ∑ i : Fin K, f i.val := by
    intro K f; induction K with
    | zero => simp
    | succ K ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Fin.sum_univ_castSucc, ih]; rfl
  -- Build orthogonal operator `R₀` on `ℝ^8`
  have horthR : ∀ i j : Fin 8,
      (∑ k : Fin 8, ((cert.R0_int.getD k.val []).getD i.val 0 : ℝ) *
        ((cert.R0_int.getD k.val []).getD j.val 0 : ℝ)) =
      if i = j then ((cert.D_R : ℝ) * (cert.D_R : ℝ)) else 0 := by
    intro i j
    have hZ := horth_chk i.val i.isLt j.val j.isLt
    rw [hrange_sum] at hZ
    have hR : ((∑ k : Fin 8, (cert.R0_int.getD k.val []).getD i.val 0 *
        (cert.R0_int.getD k.val []).getD j.val 0 : ℤ) : ℝ) =
      ((if i.val = j.val then (cert.D_R : ℤ) * (cert.D_R : ℤ) else 0 : ℤ) : ℝ) := congrArg Int.cast hZ
    push_cast at hR
    by_cases hij : i = j
    · subst hij; simpa using hR
    · have hv : i.val ≠ j.val := Fin.val_ne_of_ne hij; simpa [hij, hv] using hR
  let R₀ : EuclideanSpace ℝ (Fin 8) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 8) :=
    matEquivOfInt cert.D_R hDR_pos cert.R0_int horthR
  have hR₀_isom : ∀ u v, inner ℝ (R₀ u) (R₀ v) = inner ℝ u v :=
    matEquivOfInt_isom cert.D_R hDR_pos cert.R0_int horthR
  have hR₀_vec : ∀ (u : List ℤ), u.length = 8 →
      ∀ (w : List ℤ), w.length = 8 → matVecInt cert.R0_int u = w.map ((cert.D_R : ℤ) * ·) →
      R₀ (vecOfIntList 8 2 u) = vecOfIntList 8 2 w := by
    intro u hu w hw heq
    ext i
    simp only [R₀, matEquivOfInt, LinearEquiv.ofBijective_apply, LinearMap.coe_mk, AddHom.coe_mk,
      vecOfIntList]
    have hrow_len : (cert.R0_int.getD i.val []).length = 8 := by
      have hi : i.val < cert.R0_int.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hR0_row _ (List.getElem_mem hi)
    have hget : (matVecInt cert.R0_int u).getD i.val 0 = (cert.D_R : ℤ) * w.getD i.val 0 := by
      rw [heq, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : i.val < w.length), Option.map_some, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < w.length),
        Option.getD_some]
    have hmv : (matVecInt cert.R0_int u).getD i.val 0 = UniversalADECases.listDot (cert.R0_int.getD i.val []) u := by
      have hi : i.val < cert.R0_int.length := by omega
      simp only [matVecInt, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    rw [hmv, listDot_eq_fin_sum _ _ hrow_len hu] at hget
    have hsumR : (∑ j : Fin 8, ((cert.R0_int.getD i.val []).getD j.val 0 : ℝ) *
        (((u.getD j.val 0 : ℤ) : ℝ) / ((2 : ℕ) : ℝ))) =
        ((cert.D_R : ℝ) * ((w.getD i.val 0 : ℤ) : ℝ)) / ((2 : ℕ) : ℝ) := by
      have hcast : (∑ j : Fin 8, ((cert.R0_int.getD i.val []).getD j.val 0 : ℝ) *
          ((u.getD j.val 0 : ℤ) : ℝ)) = (cert.D_R : ℝ) * ((w.getD i.val 0 : ℤ) : ℝ) := by
        exact_mod_cast hget
      rw [← hcast, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hsumR]; field_simp [hDR_ne]
  let RS₀ : RootSystemData 8 := sporadicRootSystem rt
  let RS : RootSystemData (ℓ * 8) := powRootSystem RS₀ ℓ
  -- Full root preservation from simple-root preservation + Weyl-orbit induction!
  have hR₀_simp : ∀ i : RS₀.ιS, R₀ (RS₀.simple i) ∈ RS₀.roots := by
    intro i
    obtain ⟨r, hr_mem, hr_eq⟩ := sporadicRootSystem_simple_mem_list rt i
    rw [hr_eq, sporadicRootSystem_roots]
    have hr_len : r.length = 8 := by
      have h := List.all_eq_true.mp (rootSimple_all_mem_tree rt) r hr_mem
      simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1
    obtain ⟨hdiv, hmem⟩ := hR0_simp_chk r hr_mem
    let w := (matVecInt cert.R0_int r).map (· / (cert.D_R : ℤ))
    have hw_len : w.length = 8 := by simp [w, matVecInt, hR0_len]
    have heq : matVecInt cert.R0_int r = w.map ((cert.D_R : ℤ) * ·) := by
      simp only [w, List.map_map]
      exact (list_map_mul_ediv_cancel (cert.D_R : ℤ) (matVecInt cert.R0_int r) hdiv).symm
    rw [hR₀_vec r hr_len w hw_len heq]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, IntListTree.mem_toList_of_mem hmem, rfl⟩)
  have hR₀_conj_W0 : ∀ w ∈ RS₀.W0Euc, ∀ γ ∈ RS₀.roots, (R₀ * w * R₀⁻¹) γ ∈ RS₀.roots := by
    intro w hw γ hγ
    induction hw using Subgroup.closure_induction generalizing γ with
    | mem _ hm =>
      obtain ⟨i, rfl⟩ := hm
      rw [liftEuc_conj_reflEuc hR₀_isom]
      exact RS₀.roots_refl_closed _ (hR₀_simp i) γ hγ
    | one => simp [hγ]
    | mul a b _ _ ha hb =>
      have : R₀ * (a * b) * R₀⁻¹ = (R₀ * a * R₀⁻¹) * (R₀ * b * R₀⁻¹) := by group
      rw [this, LinearEquiv.mul_apply]; exact ha _ (hb γ hγ)
    | inv a _ ih =>
      let a' := R₀ * a * R₀⁻¹
      have hsub : RS₀.roots.image a' ⊆ RS₀.roots := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact ih y hy
      have heq : RS₀.roots.image a' = RS₀.roots :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ a'.injective])
      obtain ⟨δ, hδ, hδ_eq⟩ := Finset.mem_image.mp (heq.symm ▸ hγ)
      have hinv : R₀ * a⁻¹ * R₀⁻¹ = a'⁻¹ := by dsimp [a']; group
      rw [hinv, show a'⁻¹ γ = δ by rw [← hδ_eq]; exact a'.symm_apply_apply δ]
      exact hδ
  have hR₀_roots : ∀ α ∈ RS₀.roots, R₀ α ∈ RS₀.roots := by
    intro α hα
    obtain ⟨w, hwW, i, rfl⟩ := RS₀.orbit_simple α hα
    have heq : R₀ (w (RS₀.simple i)) = (R₀ * w * R₀⁻¹) (R₀ (RS₀.simple i)) := by
      simp [LinearEquiv.mul_apply]
    rw [heq]
    exact hR₀_conj_W0 w hwW _ (hR₀_simp i)
  -- `R₀` fixes every orthogonal-complement basis vector `v ∈ rootPerp rt`
  have hR₀_perp : ∀ v ∈ rootPerp rt, R₀ (vecOfIntList 8 2 v) = vecOfIntList 8 2 v := by
    intro v hv
    have hv_len : v.length = 8 := by
      have hsp := rootBasisSpan_ok rt
      simp only [checkRootBasisSpan, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsp
      exact hsp.1.1.2 v (List.mem_append_right _ hv)
    exact hR₀_vec v hv_len v hv_len (hR0_perp_chk v hv)
  -- Cyclic orbit of `a₀ = embVec 0` under `R₀`, annihilation `P₁(R₀) a₀ = 0`, and `P₁ * F₁ = -Q₁`
  let embVec : Fin m → EuclideanSpace ℝ (Fin 8) := fun k => vecOfIntList 8 2 (cert.emb.getD k.val [])
  have hemb_len_k : ∀ k : Fin m, (cert.emb.getD k.val []).length = 8 := fun k => by
    have hk : k.val < cert.emb.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact (hemb_all _ (List.getElem_mem hk)).1
  have hemb_mem_k : ∀ k : Fin m, embVec k ∈ RS₀.roots := fun k => by
    rw [sporadicRootSystem_roots]
    have hk : k.val < cert.emb.length := by omega
    have hm := (hemb_all _ (List.getElem_mem hk)).2
    have hget : cert.emb.getD k.val [] = cert.emb[k.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨cert.emb.getD k.val [],
      IntListTree.mem_toList_of_mem (hget ▸ hm), rfl⟩)
  let a₀ := embVec ⟨0, hm_pos⟩
  have hR₀_step : ∀ k : Fin m, (hk : k.val + 1 < m) → R₀ (embVec k) = embVec ⟨k.val + 1, hk⟩ := fun k hk =>
    hR₀_vec _ (hemb_len_k k) _ (hemb_len_k ⟨k.val + 1, hk⟩) (hcyc_step k.val (by omega))
  have hR₀_last : R₀ (embVec ⟨m - 1, by omega⟩) =
      -∑ k : Fin m, ((P_list.getD k.val 0 : ℤ) : ℝ) • embVec k := by
    have hrhs_len : rhs.length = 8 := by simp [rhs]
    rw [hR₀_vec _ (hemb_len_k ⟨m - 1, by omega⟩) rhs hrhs_len hcyc_last]
    ext j
    have hget : rhs.getD j.val 0 = -∑ k : Fin m, P_list.getD k.val 0 * (cert.emb.getD k.val []).getD j.val 0 := by
      simp only [rhs, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
      congr 1; exact hrange_sum m _
    simp only [embVec, vecOfIntList, PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, hget, Int.cast_neg, Int.cast_sum, Int.cast_mul, neg_div,
      Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_; ring
  have hR₀_pow_emb : ∀ k : Fin m, (R₀ ^ k.val) a₀ = embVec k := by
    intro ⟨k, hk⟩; induction k with
    | zero => simp [a₀]
    | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, ih (by omega), hR₀_step ⟨k, by omega⟩ hk]
  let P₁ : ℤ[X] := polyOfList P_list
  let Q₁ : ℤ[X] := polyOfList Q_list
  have hseed_pair : seedPolyPair (.inr sp) negSign = (P₁, Q₁) := by
    dsimp only [seedPolyPair, P₁, Q₁, P_list, Q_list]
    rw [hcert_seed, hcert_neg]
  have hP₁_ann_a₀ : Polynomial.aeval R₀.toLinearMap (P₁.map (Int.castRingHom ℝ)) a₀ = 0 := by
    have hP_eq : P₁ = ∑ k : Fin (m + 1), Polynomial.monomial k.val (P_list.getD k.val 0) := by
      ext j; rw [polyOfList_coeff, Polynomial.finset_sum_coeff]
      by_cases hj : j < m + 1
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp [listCoeff_eq_getD]
        · intro b _ hbj; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hbj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero (fun b _ => by simp [Polynomial.coeff_monomial]; omega)]
        rw [listCoeff_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [hP_eq, Polynomial.map_sum, map_sum, LinearMap.sum_apply, Fin.sum_univ_castSucc]
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
      linearEquiv_toLinearMap_pow_apply, Fin.val_castSucc, Fin.val_last, hP_top,
      Int.coe_castRingHom, Int.cast_one, one_smul]
    have hm_pow : (R₀ ^ m) a₀ = R₀ (embVec ⟨m - 1, by omega⟩) := by
      have hm1 : m = (m - 1) + 1 := by omega
      have h1 : R₀ ^ m = R₀ * R₀ ^ (m - 1) := by conv_lhs => rw [hm1, pow_succ']
      rw [h1, LinearEquiv.mul_apply, hR₀_pow_emb ⟨m - 1, by omega⟩]
    rw [hm_pow, hR₀_last]
    have hsum_emb : (∑ k : Fin m, ((P_list.getD k.val 0 : ℤ) : ℝ) • (R₀ ^ k.val) a₀) =
        ∑ k : Fin m, ((P_list.getD k.val 0 : ℤ) : ℝ) • embVec k :=
      Finset.sum_congr rfl fun k _ => by rw [hR₀_pow_emb k]
    rw [hsum_emb, add_neg_cancel]
  -- Exact moments `c₀ k = ⟨a₀, R₀^k a₀⟩` satisfy `P₁ * (F₁) = -Q₁`!
  let c₀ : ℕ → ℝ := fun k => inner ℝ a₀ ((R₀ ^ k) a₀)
  have hc₀_init : ∀ k ≤ m, c₀ k = ((cert.c_seq.getD k 0 : ℤ) : ℝ) := by
    intro k hk
    by_cases hkm : k < m
    · dsimp only [c₀]; rw [hR₀_pow_emb ⟨k, hkm⟩]
      rw [inner_vecOfIntList _ _ (hemb_len_k ⟨0, hm_pos⟩) (hemb_len_k ⟨k, hkm⟩), hcmom_lt k hkm]
      push_cast; ring
    · have hkeq : k = m := by omega
      subst hkeq
      have hm_pow : (R₀ ^ m) a₀ = vecOfIntList 8 2 rhs := by
        have hm1 : m = (m - 1) + 1 := by omega
        have h1 : R₀ ^ m = R₀ * R₀ ^ (m - 1) := by conv_lhs => rw [hm1, pow_succ']
        rw [h1, LinearEquiv.mul_apply, hR₀_pow_emb ⟨m - 1, by omega⟩]
        exact hR₀_vec _ (hemb_len_k ⟨m - 1, by omega⟩) rhs (by simp [rhs]) hcyc_last
      dsimp only [c₀]; rw [hm_pow, inner_vecOfIntList _ _ (hemb_len_k ⟨0, hm_pos⟩) (by simp [rhs]), hcmom_m]
      push_cast; ring
  have hP₁_ser : ((P₁.map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) *
      (PowerSeries.mk c₀ - 1) = -((Q₁.map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) := by
    ext k
    rw [PowerSeries.coeff_mul, map_neg, Polynomial.coeff_coe, Polynomial.coeff_map,
      polyOfList_coeff, listCoeff_eq_getD, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    by_cases hkm : k ≤ m
    · have hterm : ∀ j ∈ Finset.range (k + 1),
          ((P₁.map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ).coeff j *
            (PowerSeries.mk c₀ - 1).coeff (k - j) =
          (((P_list.getD j 0 * (cert.c_seq.getD (k - j) 0 - if k - j = 0 then 1 else 0) : ℤ)) : ℝ) := by
        intro j hj
        have hjk : k - j ≤ m := by omega
        rw [Polynomial.coeff_coe, Polynomial.coeff_map, polyOfList_coeff, listCoeff_eq_getD,
          map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one, hc₀_init (k - j) hjk,
          Int.coe_castRingHom]
        split_ifs <;> push_cast <;> ring
      rw [Finset.sum_congr rfl hterm, ← Int.cast_sum]
      have hconv := hconv_init k (by omega)
      rw [hrange_sum] at hconv
      have hsum_eq : (∑ j ∈ Finset.range (k + 1),
          P_list.getD j 0 * (cert.c_seq.getD (k - j) 0 - if k - j = 0 then 1 else 0)) =
          ∑ j : Fin (k + 1),
          P_list.getD j.val 0 * (cert.c_seq.getD (k - j.val) 0 - if k - j.val = 0 then 1 else 0) :=
        (Fin.sum_univ_eq_sum_range _ (k + 1)).symm
      rw [hsum_eq, hconv]; push_cast; rfl
    · have hQ0 : Q_list.getD k 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hQ0, map_zero, neg_zero]
      -- Split range `(k + 1)` to `Fin (m + 1)` since `P_list[j] = 0` for `j > m`!
      have htrunc : (∑ j ∈ Finset.range (k + 1),
          ((P₁.map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ).coeff j *
            (PowerSeries.mk c₀ - 1).coeff (k - j)) =
          ∑ j : Fin (m + 1), ((P_list.getD j.val 0 : ℤ) : ℝ) * c₀ (k - j.val) := by
        rw [← Finset.sum_subset (Finset.range_mono (show m + 1 ≤ k + 1 by omega))]
        · rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.coeff_coe, Polynomial.coeff_map, polyOfList_coeff, listCoeff_eq_getD,
            map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one,
            if_neg (show k - j.val ≠ 0 by omega), sub_zero]
          rfl
        · intro j hj hjm
          rw [Finset.mem_range] at hjm
          rw [Polynomial.coeff_coe, Polynomial.coeff_map, polyOfList_coeff, listCoeff_eq_getD,
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          simp
      rw [htrunc]
      -- Reindex `j ↦ m - j` using palindromicity `P_list[m - j] = P_list[j]`!
      have hrev : (∑ j : Fin (m + 1), ((P_list.getD j.val 0 : ℤ) : ℝ) * c₀ (k - j.val)) =
          ∑ j : Fin (m + 1), ((P_list.getD j.val 0 : ℤ) : ℝ) * c₀ ((k - m) + j.val) := by
        refine Fintype.sum_equiv (Fin.revPerm) _ _ fun j => ?_
        have hjv : (Fin.revPerm j).val = m - j.val := by simp [Fin.revPerm, Fin.val_rev]
        rw [hjv, hP_pal j.val j.isLt, show (k - m) + (m - j.val) = k - j.val by omega]
      rw [hrev]
      have hinner : (∑ j : Fin (m + 1), ((P_list.getD j.val 0 : ℤ) : ℝ) * c₀ ((k - m) + j.val)) =
          inner ℝ a₀ ((R₀ ^ (k - m)) (Polynomial.aeval R₀.toLinearMap (P₁.map (Int.castRingHom ℝ)) a₀)) := by
        have hP_eq : P₁ = ∑ j : Fin (m + 1), Polynomial.monomial j.val (P_list.getD j.val 0) := by
          ext t; rw [polyOfList_coeff, Polynomial.finset_sum_coeff]
          by_cases ht : t < m + 1
          · rw [Finset.sum_eq_single ⟨t, ht⟩]
            · simp [listCoeff_eq_getD]
            · intro b _ hbt; simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hbt]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero (fun b _ => by simp [Polynomial.coeff_monomial]; omega)]
            rw [listCoeff_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [hP_eq, Polynomial.map_sum, map_sum, LinearMap.sum_apply, map_sum, inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
          linearEquiv_toLinearMap_pow_apply, map_smul, real_inner_smul_right,
          ← LinearEquiv.mul_apply, ← pow_add]; rfl
      rw [hinner, hP₁_ann_a₀, map_zero, inner_zero_right]
  -- Lift to `R_shift = blockShiftEquiv hℓ_pos R₀` and `R_neg = -R_shift` on `RS = RS₀^ℓ`!
  let R_shift : EuclideanSpace ℝ (Fin (ℓ * 8)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ * 8)) :=
    blockShiftEquiv hℓ_pos R₀
  let R_neg : EuclideanSpace ℝ (Fin (ℓ * 8)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ * 8)) :=
    LinearEquiv.neg ℝ * R_shift
  have hRsh_isom : ∀ u v, inner ℝ (R_shift u) (R_shift v) = inner ℝ u v :=
    blockShiftEquiv_isom hℓ_pos R₀ hR₀_isom
  have hRsh_roots : ∀ α ∈ RS.roots, R_shift α ∈ RS.roots := by
    intro α hα
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hα
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
    dsimp only [R_shift]; rw [blockShiftEquiv_injBlock]
    split_ifs with h
    · exact Finset.mem_biUnion.mpr ⟨⟨0, hℓ_pos⟩, Finset.mem_univ _, Finset.mem_image_of_mem _ (hR₀_roots r hr)⟩
    · exact Finset.mem_biUnion.mpr ⟨⟨j.val + 1, by omega⟩, Finset.mem_univ _, Finset.mem_image_of_mem _ hr⟩
  let H_euc : Subgroup (EuclideanSpace ℝ (Fin (ℓ * 8)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ * 8))) :=
    Subgroup.closure ({R_shift, LinearEquiv.neg ℝ} : Set _)
  -- Automatic finiteness of `H_euc` from the finite spanning invariant set `RS.roots ∪ ±(rootPerp)^ℓ`!
  have hH_fin : (H_euc : Set (EuclideanSpace ℝ (Fin (ℓ * 8)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ * 8)))).Finite := by
    let Pset0 : Finset (EuclideanSpace ℝ (Fin 8)) :=
      ((rootPerp rt).map (vecOfIntList 8 2)).toFinset ∪
      ((rootPerp rt).map (fun v => -vecOfIntList 8 2 v)).toFinset
    let S_fin : Finset (EuclideanSpace ℝ (Fin (ℓ * 8))) :=
      RS.roots ∪ Finset.univ.biUnion fun j : Fin ℓ => Pset0.image (injBlock j)
    have hRsh_Sfin : ∀ x ∈ S_fin, R_shift x ∈ S_fin := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxR | hxP
      · exact Finset.mem_union_left _ (hRsh_roots x hxR)
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hxP
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
        dsimp only [R_shift]; rw [blockShiftEquiv_injBlock]
        split_ifs with h
        · have hR₀_u : R₀ u = u := by
            rcases Finset.mem_union.mp hu with h1 | h2
            · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
              exact hR₀_perp v hv
            · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
              rw [map_neg, hR₀_perp v hv]
          rw [hR₀_u]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨0, hℓ_pos⟩, Finset.mem_univ _,
            Finset.mem_image_of_mem _ hu⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨j.val + 1, by omega⟩, Finset.mem_univ _,
            Finset.mem_image_of_mem _ hu⟩)
    have hneg_Sfin : ∀ x ∈ S_fin, -x ∈ S_fin := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxR | hxP
      · exact Finset.mem_union_left _ (RS.roots_neg x hxR)
      · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hxP
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
        rw [← map_neg]
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_image_of_mem _ ?_⟩)
        rcases Finset.mem_union.mp hu with h1 | h2
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h1)
          exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩))
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
          rw [neg_neg]
          exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩))
    have hH_Sfin : ∀ g ∈ H_euc, ∀ x ∈ S_fin, g x ∈ S_fin := by
      intro g hg x hx
      induction hg using Subgroup.closure_induction generalizing x with
      | mem _ hm => rcases hm with rfl | rfl; exact hRsh_Sfin x hx; exact hneg_Sfin x hx
      | one => exact hx
      | mul a b _ _ ha hb => rw [LinearEquiv.mul_apply]; exact ha _ (hb x hx)
      | inv a _ ih =>
        have hsub : S_fin.image a ⊆ S_fin := fun y hy => by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact ih z hz
        have heq : S_fin.image a = S_fin :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ a.injective])
        obtain ⟨z, hz, hz_eq⟩ := Finset.mem_image.mp (heq.symm ▸ hx)
        rw [show a⁻¹ x = z by rw [← hz_eq]; exact a.symm_apply_apply z]; exact hz
    have hspan_top : Submodule.span ℝ (S_fin : Set (EuclideanSpace ℝ (Fin (ℓ * 8)))) = ⊤ := by
      rw [eq_top_iff]; intro v _
      rw [← sum_injBlock_projBlock v]
      refine Submodule.sum_mem _ fun j _ => ?_
      -- Show every `injBlock j u` (`u : ℝ^8`) is in `span S_fin` via `rootBasisSpan_ok rt`!
      have hsp := rootBasisSpan_ok rt
      simp only [checkRootBasisSpan, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        List.all_eq_true, List.mem_range] at hsp
      obtain ⟨⟨⟨⟨⟨hc_pos, hB_len⟩, hBi_len⟩, hB_row⟩, hBi_row⟩, hmul_chk⟩ := hsp
      let B := rootSimple rt ++ rootPerp rt
      let c := (rootBasisInv rt).1
      let Binv := (rootBasisInv rt).2
      have hB_mem : ∀ k : Fin 8, injBlock j (vecOfIntList 8 2 (B.getD k.val [])) ∈ S_fin := by
        intro k
        have hget : B.getD k.val [] ∈ B := by
          have hk : k.val < B.length := by dsimp only [B]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          exact List.getElem_mem hk
        rcases List.mem_append.mp hget with hs | hp
        · have hmem_t : (rootTree rt).mem (B.getD k.val []) = true :=
            (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp (rootSimple_all_mem_tree rt) _ hs)).2
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
            Finset.mem_image_of_mem _ ?_⟩)
          rw [sporadicRootSystem_roots]
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, IntListTree.mem_toList_of_mem hmem_t, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
            Finset.mem_image_of_mem _ (Finset.mem_union_left _
              (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hp, rfl⟩)))⟩)
      have he_mem : ∀ i : Fin 8,
          injBlock j (EuclideanSpace.single i (1 : ℝ)) ∈
            Submodule.span ℝ (S_fin : Set (EuclideanSpace ℝ (Fin (ℓ * 8)))) := by
        intro i
        have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcomb : EuclideanSpace.single i (1 : ℝ) =
            (2 / (c : ℝ)) • ∑ k : Fin 8,
              (((Binv.getD i.val []).getD k.val 0 : ℤ) : ℝ) • vecOfIntList 8 2 (B.getD k.val []) := by
          ext t
          simp only [EuclideanSpace.single_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
            smul_eq_mul, vecOfIntList, Nat.cast_ofNat]
          have hZ := hmul_chk i.val i.isLt t.val t.isLt
          rw [hrange_sum] at hZ
          have hR : ((∑ k : Fin 8, (Binv.getD i.val []).getD k.val 0 * (B.getD k.val []).getD t.val 0 : ℤ) : ℝ) =
              ((if i.val = t.val then (c : ℤ) else 0 : ℤ) : ℝ) := congrArg Int.cast hZ
          push_cast at hR
          have hsum_eq : (∑ k : Fin 8, ((Binv.getD i.val []).getD k.val 0 : ℝ) *
              (((B.getD k.val []).getD t.val 0 : ℝ) / 2)) =
              (if i.val = t.val then (c : ℝ) else 0) / 2 := by
            rw [← hR, Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hsum_eq]
          by_cases hit : t = i
          · subst hit; simp [hcR]
          · have hv : i.val ≠ t.val := fun h => hit (Fin.ext h.symm)
            simp [hit, hv]
        rw [hcomb, map_smul, map_sum]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => by
          rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span (hB_mem k)))
      have hu_eq : projBlock j v = ∑ i : Fin 8, (projBlock j v).ofLp i • EuclideanSpace.single i (1 : ℝ) := by
        ext t; simp [Pi.single_apply]
      rw [hu_eq, map_sum]
      exact Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (he_mem i)
    let φ : H_euc → (S_fin → S_fin) := fun g x => ⟨g.val x.val, hH_Sfin g.val g.property x.val x.property⟩
    have hφ_inj : Function.Injective φ := by
      intro g₁ g₂ heq
      apply Subtype.ext; apply LinearEquiv.ext; intro v
      have hv : v ∈ Submodule.span ℝ (S_fin : Set (EuclideanSpace ℝ (Fin (ℓ * 8)))) := hspan_top ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by rw [map_add, map_add, hx, hy])
        (fun c x _ hx => by rw [map_smul, map_smul, hx]) hv
      intro x hx
      exact congrArg Subtype.val (congrFun heq ⟨x, hx⟩)
    haveI : Finite H_euc := Finite.of_injective φ hφ_inj
    exact Set.finite_coe_iff.mp inferInstance
  haveI : Finite H_euc := Set.finite_coe_iff.mpr hH_fin
  have hH_ord : ∀ g : EuclideanSpace ℝ (Fin (ℓ * 8)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ * 8)),
      g ∈ H_euc → ∃ M_ord : ℕ, 0 < M_ord ∧ g ^ M_ord = 1 := by
    intro g hg
    obtain ⟨M_ord, hM_pos, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨g, hg⟩ : H_euc))
    exact ⟨M_ord, hM_pos, by simpa using congrArg Subtype.val hpow⟩
  have hH_isom : ∀ g ∈ H_euc, ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v := by
    intro g hg u v
    induction hg using Subgroup.closure_induction generalizing u v with
    | mem _ hm => rcases hm with rfl | rfl; exact hRsh_isom u v; simp
    | one => rfl
    | mul a b _ _ ha hb => rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha, hb]
    | inv a _ ha =>
      have h1 := ha (a⁻¹ u) (a⁻¹ v)
      have hinv : ∀ x, a (a⁻¹ x) = x := fun x => by
        rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]
      rw [hinv, hinv] at h1; exact h1.symm
  have hH_roots : ∀ g ∈ H_euc, ∀ α ∈ RS.roots, g α ∈ RS.roots := by
    intro g hg α hα
    induction hg using Subgroup.closure_induction generalizing α with
    | mem _ hm => rcases hm with rfl | rfl; exact hRsh_roots α hα; exact RS.roots_neg α hα
    | one => exact hα
    | mul a b _ _ ha hb => rw [LinearEquiv.mul_apply]; exact ha _ (hb α hα)
    | inv a _ ih =>
      have hsub : RS.roots.image a ⊆ RS.roots := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact ih y hy
      have heq : RS.roots.image a = RS.roots :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ a.injective])
      obtain ⟨γ, hγ, hγ_eq⟩ := Finset.mem_image.mp (heq.symm ▸ hα)
      have : a⁻¹ α = γ := by rw [← hγ_eq]; exact a.symm_apply_apply γ
      rw [this]; exact hγ
  have hRsh_mem : R_shift ∈ H_euc := Subgroup.subset_closure (Or.inl rfl)
  have hneg_mem : (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin (ℓ * 8)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ * 8))) ∈ H_euc :=
    Subgroup.subset_closure (Or.inr rfl)
  have hRneg_mem : R_neg ∈ H_euc := H_euc.mul_mem hneg_mem hRsh_mem
  obtain ⟨M_sh, hMsh_pos, hRsh_pow⟩ := hH_ord R_shift hRsh_mem
  obtain ⟨M_neg, hMneg_pos, hRneg_pow⟩ := hH_ord R_neg hRneg_mem
  let a : EuclideanSpace ℝ (Fin (ℓ * 8)) := injBlock ⟨0, hℓ_pos⟩ a₀
  have ha_mem : a ∈ RS.roots :=
    Finset.mem_biUnion.mpr ⟨⟨0, hℓ_pos⟩, Finset.mem_univ _, Finset.mem_image_of_mem _ (hemb_mem_k ⟨0, hm_pos⟩)⟩
  have ha_norm : inner ℝ a a = 2 := RS.roots_norm a ha_mem
  have hc_pos_dil : ∀ n : ℕ, inner ℝ a ((R_shift ^ n) a) = if ℓ ∣ n then c₀ (n / ℓ) else 0 := fun n => by
    dsimp only [a, R_shift]
    rw [blockShiftEquiv_pow_injBlock_zero, inner_injBlock]
    by_cases hdiv : ℓ ∣ n
    · rw [if_pos hdiv, if_pos (Fin.ext (Nat.mod_eq_zero_of_dvd hdiv).symm)]
    · rw [if_neg hdiv, if_neg (fun h => hdiv (Nat.dvd_of_mod_eq_zero (congrArg Fin.val h).symm))]
  have hβ_pos_ne : a + R_shift a ≠ 0 := by
    intro h0
    have hnorm : inner ℝ (a + R_shift a) (a + R_shift a) = 0 := by rw [h0, inner_zero_left]
    rw [inner_add_left, inner_add_right, inner_add_right, hRsh_isom, ha_norm,
      ← real_inner_comm (R_shift a) a] at hnorm
    have h1 := hc_pos_dil 1
    rw [pow_one] at h1
    by_cases hℓeq : ℓ = 1
    · have hdiv1 : ℓ ∣ 1 := by rw [hℓeq]
      have h1div : 1 / ℓ = 1 := by rw [hℓeq]
      rw [if_pos hdiv1, h1div] at h1
      rw [h1, hc₀_init 1 (by omega)] at hnorm
      rcases hc1_pm with h | h | h <;> (rw [h] at hnorm; norm_num at hnorm)
    · have hnd : ¬ (ℓ ∣ 1) := by intro h; have := Nat.le_of_dvd (by omega) h; omega
      rw [if_neg hnd] at h1; rw [h1] at hnorm; norm_num at hnorm
  have hβ_neg_ne : a + R_neg a ≠ 0 := by
    intro h0
    have hnorm : inner ℝ (a + R_neg a) (a + R_neg a) = 0 := by rw [h0, inner_zero_left]
    rw [inner_add_left, inner_add_right, inner_add_right, hH_isom R_neg hRneg_mem, ha_norm,
      ← real_inner_comm (R_neg a) a] at hnorm
    have h1 : inner ℝ a (R_neg a) = -(inner ℝ a (R_shift a)) := by
      change inner ℝ a (-(R_shift a)) = _; rw [inner_neg_right]
    have h2 := hc_pos_dil 1; rw [pow_one] at h2
    rw [h1, h2] at hnorm
    by_cases hℓeq : ℓ = 1
    · have hdiv1 : ℓ ∣ 1 := by rw [hℓeq]
      have h1div : 1 / ℓ = 1 := by rw [hℓeq]
      rw [if_pos hdiv1, h1div, hc₀_init 1 (by omega)] at hnorm
      rcases hc1_pm with h | h | h <;> (rw [h] at hnorm; norm_num at hnorm)
    · have hnd : ¬ (ℓ ∣ 1) := by intro h; have := Nat.le_of_dvd (by omega) h; omega
      rw [if_neg hnd] at hnorm; norm_num at hnorm
  -- Annihilation `P₀(R_shift) a = 0` and `P₀(-R_neg) a = 0`
  let P₀ : ℤ[X] := P₁.comp (X ^ ℓ)
  let Q₀ : ℤ[X] := Q₁.comp (X ^ ℓ)
  have hreal' : SurgeryRel P₀ Q₀ surg T := by
    simpa only [RealizesOrigin, FiniteCoreOrigin.dilatedPair, hseed_pair] using hreal
  have hP₀_ann_a : Polynomial.aeval R_shift.toLinearMap (P₀.map (Int.castRingHom ℝ)) a = 0 := by
    have hpow_ell : ∀ k : ℕ, (R_shift ^ (ℓ * k)) a = injBlock ⟨0, hℓ_pos⟩ ((R₀ ^ k) a₀) := fun k => by
      dsimp only [R_shift, a]
      rw [blockShiftEquiv_pow_injBlock_zero, Nat.mul_div_cancel_left k hℓ_pos]
      have hidx : (⟨(ℓ * k) % ℓ, Nat.mod_lt _ hℓ_pos⟩ : Fin ℓ) = ⟨0, hℓ_pos⟩ :=
        Fin.ext (Nat.mul_mod_right ℓ k)
      rw [hidx]
    have hcomp : ∀ (f : ℤ[X]), Polynomial.aeval R_shift.toLinearMap ((f.comp (X ^ ℓ)).map (Int.castRingHom ℝ)) a =
        injBlock ⟨0, hℓ_pos⟩ (Polynomial.aeval R₀.toLinearMap (f.map (Int.castRingHom ℝ)) a₀) := by
      intro f; induction f using Polynomial.induction_on' with
      | add p q hp hq => simp [Polynomial.add_comp, hp, hq]
      | monomial k c =>
        rw [Polynomial.monomial_comp, ← pow_mul, ← Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, Module.End.mul_apply,
          aeval_linearEquiv_pow', aeval_linearEquiv_pow', LinearMap.smul_apply, LinearMap.smul_apply,
          Module.End.one_apply, Module.End.one_apply, hpow_ell k, map_smul]
    rw [hcomp P₁, hP₁_ann_a₀, map_zero]
  have hP₀_neg_ann_a : Polynomial.aeval R_neg.toLinearMap ((P₀.comp (-X)).map (Int.castRingHom ℝ)) a = 0 := by
    have hcomp_neg : ∀ (f : ℤ[X]),
        Polynomial.aeval R_neg.toLinearMap ((f.comp (-X)).map (Int.castRingHom ℝ)) a =
          Polynomial.aeval R_shift.toLinearMap (f.map (Int.castRingHom ℝ)) a := by
      intro f; induction f using Polynomial.induction_on' with
      | add p q hp hq => simp [Polynomial.add_comp, hp, hq]
      | monomial k c =>
        rw [Polynomial.monomial_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_neg, Polynomial.map_X, Polynomial.map_monomial, Polynomial.aeval_monomial,
          Algebra.algebraMap_eq_smul_one, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          map_pow, map_neg, Polynomial.aeval_X, Module.End.mul_apply, Module.End.mul_apply,
          LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply,
          linearEquiv_toLinearMap_pow_apply, neg_pow]
        have hpow : (((-1 : Module.End ℝ (EuclideanSpace ℝ (Fin (ℓ * 8)))) ^ k) *
            (R_neg.toLinearMap ^ k)) a = (R_shift ^ k) a := by
          rw [Module.End.mul_apply, linearEquiv_toLinearMap_pow_apply, neg_mul_linearEquiv_pow]
          have h1 : ∀ n (v : EuclideanSpace ℝ (Fin (ℓ * 8))),
              ((-1 : Module.End ℝ (EuclideanSpace ℝ (Fin (ℓ * 8)))) ^ n) v = (-1 : ℝ) ^ n • v := by
            intro n; induction n with
            | zero => intro v; simp
            | succ n ih => intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; simp
          rw [h1, smul_smul, ← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow, one_smul]
        rw [hpow]
    rw [hcomp_neg P₀, hP₀_ann_a]
  -- Moment series for `R_shift` and `R_neg`
  have hP₀_ser_pos := polyOfList_dilate_series hℓ1 c₀
    (fun k => inner ℝ a ((R_shift ^ k) a)) hc_pos_dil hP₁_ser
  have hP₀_ser_neg : (((P₀.comp (-X)).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) *
      (PowerSeries.mk (fun k => inner ℝ a ((R_neg ^ k) a)) - 1) =
      -(((Q₀.comp (-X)).map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) := by
    have hc_neg : (fun k => inner ℝ a ((R_neg ^ k) a)) = fun k => (-1 : ℝ) ^ k * inner ℝ a ((R_shift ^ k) a) := by
      funext k; rw [neg_mul_linearEquiv_pow, real_inner_smul_right]
    rw [hc_neg, ← map_comp_neg_X', ← map_comp_neg_X']
    exact neg_comp_series hP₀_ser_pos
  have hP₀_coeff0 : (P₀.map (Int.castRingHom ℝ)).coeff 0 = 1 := by
    rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), ← Polynomial.coeff_zero_eq_eval_zero,
      polyOfList_coeff, listCoeff_eq_getD, hP_0, map_one]
  -- Select the `ℓ¹` frame `(U, M_l1)` and verify `2 < (T.d - 2) / M_l1^2`!
  have hframe : ∃ (U : EuclideanSpace ℝ (Fin (ℓ * 8)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (ℓ * 8))) (M_l1 : ℝ),
      (∀ u v, inner ℝ (U u) (U v) = inner ℝ u v) ∧ 0 < M_l1 ∧
      (∀ α ∈ RS.roots, ∑ i : Fin (ℓ * 8), |(U α).ofLp i| ≤ M_l1) ∧
      2 < ((T.d - 2 : ℕ) : ℝ) / M_l1 ^ 2 := by
    by_cases hA : sp = .A
    · have hrt : rt = .D4 := by dsimp [rt]; rw [hcert_seed, hA]; rfl
      have hRS_eq : RS = powRootSystem D4_rootSystem ℓ := by dsimp [RS, RS₀]; rw [hrt]; rfl
      have h11 : 11 ≤ T.d := by
        rcases hthr with h19 | ⟨_, h11⟩ <;> omega
      refine ⟨1, 2, fun _ _ => rfl, by norm_num, ?_, ?_⟩
      · rw [hRS_eq]; exact powD4_l1_le ℓ
      · have h9 : (9 : ℝ) ≤ ((T.d - 2 : ℕ) : ℝ) := by exact_mod_cast (show 9 ≤ T.d - 2 by omega)
        linarith
    · have h19 : 19 ≤ T.d := by
        rcases hthr with h19 | ⟨hpure, _⟩
        · omega
        · exfalso; dsimp only [FiniteCoreOrigin.isPureAD] at hpure
          cases sp <;> simp at hA hpure
      refine ⟨blockRot8Equiv ℓ, 2 * Real.sqrt 2, blockRot8Equiv_isom ℓ, by positivity,
        blockRot8Equiv_l1_le rt ℓ, ?_⟩
      have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith
      rw [hsq]
      have h17 : (17 : ℝ) ≤ ((T.d - 2 : ℕ) : ℝ) := by exact_mod_cast (show 17 ≤ T.d - 2 by omega)
      linarith
  obtain ⟨U, M_l1, hU_isom, hM_pos, hl1, hthr_M⟩ := hframe
  have hTd_adm := T.dual_admissible hadm
  have hTd_uc := dual_unitCircle T hadm huc
  have ⟨hTd_f, hTd_del⟩ := dual_neg_f_comp_neg_and_delta T hadm hodd
  have hP₁_mon : P₁.Monic := by
    have hdeg : P₁.natDegree = m := by
      have h1 := seedPolyPair_fst_natDegree (.inr sp) negSign trivial
      rw [hseed_pair] at h1; exact h1.trans (by dsimp [m]; rw [hcert_seed])
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, polyOfList_coeff, listCoeff_eq_getD, hP_top]
  have hP₀_deg : P₀.natDegree = m * ℓ := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow,
      show P₁.natDegree = m by
        have h1 := seedPolyPair_fst_natDegree (.inr sp) negSign trivial
        rw [hseed_pair] at h1; exact h1.trans (by dsimp [m]; rw [hcert_seed])]
  have hP₀_mon : P₀.Monic := hP₁_mon.comp (Polynomial.monic_X_pow ℓ) (by rw [Polynomial.natDegree_X_pow]; omega)
  have hP₁_ev1_ne : P₁.eval 1 ≠ 0 := by rw [← listEval_eq_polyOfList_eval]; exact hP_ev1
  have hP₀_ev1_ne : (P₀.map (Int.castRingHom ℝ)).eval 1 ≠ 0 := by
    rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, map_int_eval, Polynomial.eval_comp,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow]
    exact_mod_cast hP₁_ev1_ne
  -- Dispatch the 4 endpoint surgeries!
  cases surg with
  | Splus =>
    -- `T.dual`, `R_op = +R_shift`, hemisphere, `q = P₀R`
    have hmom_d : ∀ k : ℕ, Q2R (ℓ * 8) (eHatR (ℓ * 8))
        (((XHatR R_shift hRsh_isom (a + R_shift a)) ^ k) (eHatR (ℓ * 8))) =
        PowerSeries.coeff k (1 + (T.dual hadm).functionSeries) := by
      have hser_amb := universal_ade_moment_series R_shift hRsh_isom a ha_norm
      let Wamb : PowerSeries ℝ :=
        PowerSeries.mk (fun k => Q2R (ℓ * 8) (eHatR (ℓ * 8)) (((XHatR R_shift hRsh_isom (a + R_shift a)) ^ k) (eHatR (ℓ * 8)))) - 1
      let D : ℝ[X] := (1 - X) ^ 2 * P₀.map (Int.castRingHom ℝ)
      let Np : ℝ[X] := (1 + X) ^ 2 * (-Q₀.map (Int.castRingHom ℝ))
      have hDW : (D : PowerSeries ℝ) * Wamb = (Np : PowerSeries ℝ) := by
        dsimp only [D, Np]; push_cast
        calc ((1 - PowerSeries.X) ^ 2 * (P₀.map (Int.castRingHom ℝ) : PowerSeries ℝ)) * Wamb
            = (P₀.map (Int.castRingHom ℝ) : PowerSeries ℝ) * ((1 - PowerSeries.X) ^ 2 * Wamb) := by ring
          _ = (P₀.map (Int.castRingHom ℝ) : PowerSeries ℝ) *
                ((1 + PowerSeries.X) ^ 2 * (PowerSeries.mk (fun k => inner ℝ a ((R_shift ^ k) a)) - 1)) := by rw [hser_amb]
          _ = (1 + PowerSeries.X) ^ 2 *
                ((P₀.map (Int.castRingHom ℝ) : PowerSeries ℝ) * (PowerSeries.mk (fun k => inner ℝ a ((R_shift ^ k) a)) - 1)) := by ring
          _ = (1 + PowerSeries.X) ^ 2 * -(Q₀.map (Int.castRingHom ℝ) : PowerSeries ℝ) := by rw [hP₀_ser_pos]
      have hD0 : D.coeff 0 = 1 := by
        dsimp only [D]; rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
          ← Polynomial.coeff_zero_eq_eval_zero, hP₀_coeff0]; norm_num
      have hpoly : D * (-((T.dual hadm).f.comp (-X))) = Np * (T.dual hadm).delta := by
        rw [hTd_f, hTd_del]; dsimp only [D, Np]
        have hX1_ne : (X - 1 : ℝ[X]) ≠ 0 := (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero
        apply mul_left_cancel₀ hX1_ne
        have hf := hreal'.1; have hg := hreal'.2
        linear_combination ((1 - X) ^ 2 * P₀.map (Int.castRingHom ℝ)) * hg +
          ((1 + X) ^ 2 * (-Q₀.map (Int.castRingHom ℝ)) * (X - 1)) * hf
      have hW_eq := functionSeries_eq_of_poly_mul (T.dual hadm) hodd Wamb D Np hD0 hDW hpoly
      intro k
      have hc := congrArg (PowerSeries.coeff k) (congrArg (1 + ·) hW_eq)
      simpa only [Wamb, add_sub_cancel, PowerSeries.coeff_mk] using hc
    have hq_deg : (P₀.map (Int.castRingHom ℝ)).natDegree + 1 ≤ (T.dual hadm).d := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP₀_deg]
      have hTd : T.d = m * ℓ + 1 := by
        dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank] at ho_deg
        dsimp only [m]; rw [hcert_seed]; exact ho_deg.symm
      change m * ℓ + 1 ≤ T.d; omega
    have hqβ : Polynomial.aeval R_shift.toLinearMap (P₀.map (Int.castRingHom ℝ)) (a + R_shift a) = 0 := by
      rw [map_add, hP₀_ann_a, zero_add, aeval_comm_X, hP₀_ann_a, map_zero]
    have ⟨hL, hδ, _, hTh⟩ := sporadic_hemisphere_driver RS U hU_isom M_l1 hM_pos hl1
      H_euc hH_fin hH_isom hH_roots hneg_mem R_shift hRsh_mem hMsh_pos hRsh_pow
      a ha_mem hβ_pos_ne (T.dual hadm) hTd_adm hodd hd5 hTd_uc (Q.comp (-X)) (P.comp (-X))
      (T.dual_p_map_int hadm Q hQ) (T.dual_q_map_int hadm P hP)
      (P₀.map (Int.castRingHom ℝ)) (hP₀_mon.map _).ne_zero hP₀_ev1_ne hq_deg
      (by rw [hTd_del, hreal'.1]) hqβ hmom_d hthr_M
    exact transfer_from_dual T hadm hodd P Q hP hQ hL hδ hTh
  | Sminus =>
    -- `T`, `R_op = -R_shift`, hemisphere, `q = P₀(-X)`
    have hM_ev : Even (m * ℓ) := by
      have h1 : (⟨.inr sp, negSign, ℓ, EndpointSurgery.Sminus⟩ : FiniteCoreOrigin).coreRank = m * ℓ := by
        dsimp [FiniteCoreOrigin.coreRank, m]; rw [hcert_seed]
      exact h1 ▸ hpar
    have hP₀_ev_neg1_ne : ((P₀.comp (-X)).map (Int.castRingHom ℝ)).eval 1 ≠ 0 := by
      rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, map_int_eval, Polynomial.eval_comp,
        Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_pow,
        Polynomial.eval_X]
      rcases Nat.even_or_odd ℓ with hℓ_ev | hℓ_odd
      · rw [hℓ_ev.neg_one_pow]; exact_mod_cast hP₁_ev1_ne
      · have hm_ev : Even m := by
          rcases Nat.even_or_odd m with hev | hod
          · exact hev
          · exact (Nat.not_even_iff_odd.mpr (hod.mul hℓ_odd) hM_ev).elim
        rw [hℓ_odd.neg_one_pow]
        have hm2 : m % 2 = 0 := by obtain ⟨r, hr⟩ := hm_ev; omega
        rw [if_pos hm2, bne_iff_ne] at hP_par_chk
        rw [← listEval_eq_polyOfList_eval]; exact_mod_cast hP_par_chk
    have hmom_t : ∀ k : ℕ, Q2R (ℓ * 8) (eHatR (ℓ * 8))
        (((XHatR R_neg (hH_isom R_neg hRneg_mem) (a + R_neg a)) ^ k) (eHatR (ℓ * 8))) =
        PowerSeries.coeff k (1 + T.functionSeries) := by
      have hser_amb := universal_ade_moment_series R_neg (hH_isom R_neg hRneg_mem) a ha_norm
      let Wamb : PowerSeries ℝ :=
        PowerSeries.mk (fun k => Q2R (ℓ * 8) (eHatR (ℓ * 8))
          (((XHatR R_neg (hH_isom R_neg hRneg_mem) (a + R_neg a)) ^ k) (eHatR (ℓ * 8)))) - 1
      let D : ℝ[X] := (1 - X) ^ 2 * (P₀.comp (-X)).map (Int.castRingHom ℝ)
      let Np : ℝ[X] := (1 + X) ^ 2 * -((Q₀.comp (-X)).map (Int.castRingHom ℝ))
      have hDW : (D : PowerSeries ℝ) * Wamb = (Np : PowerSeries ℝ) := by
        dsimp only [D, Np]; push_cast
        calc ((1 - PowerSeries.X) ^ 2 * ((P₀.comp (-X)).map (Int.castRingHom ℝ) : PowerSeries ℝ)) * Wamb
            = ((P₀.comp (-X)).map (Int.castRingHom ℝ) : PowerSeries ℝ) * ((1 - PowerSeries.X) ^ 2 * Wamb) := by ring
          _ = ((P₀.comp (-X)).map (Int.castRingHom ℝ) : PowerSeries ℝ) *
                ((1 + PowerSeries.X) ^ 2 * (PowerSeries.mk (fun k => inner ℝ a ((R_neg ^ k) a)) - 1)) := by rw [hser_amb]
          _ = (1 + PowerSeries.X) ^ 2 *
                (((P₀.comp (-X)).map (Int.castRingHom ℝ) : PowerSeries ℝ) *
                  (PowerSeries.mk (fun k => inner ℝ a ((R_neg ^ k) a)) - 1)) := by ring
          _ = (1 + PowerSeries.X) ^ 2 * -((Q₀.comp (-X)).map (Int.castRingHom ℝ) : PowerSeries ℝ) := by rw [hP₀_ser_neg]
      have hD0 : D.coeff 0 = 1 := by
        dsimp only [D]; rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
          show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, map_int_eval, Polynomial.eval_comp,
          Polynomial.eval_neg, Polynomial.eval_X, neg_zero, ← Polynomial.coeff_zero_eq_eval_zero,
          show P₀.coeff 0 = 1 by
            have := hP₀_coeff0; rw [Polynomial.coeff_map] at this; exact Int.cast_injective (by simpa using this)]
        norm_num
      have hpoly : D * (-(T.f.comp (-X))) = Np * T.delta := by
        dsimp only [D, Np]
        have hX1_ne : (X - 1 : ℝ[X]) ≠ 0 := (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero
        apply mul_left_cancel₀ hX1_ne
        have hf := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.1
        have hg := congrArg (fun p : ℝ[X] => p.comp (-X)) hreal'.2
        simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.one_comp, map_comp_neg_X'] at hf hg
        rw [triple_delta_eq']
        linear_combination ((1 - X) ^ 2 * (P₀.comp (-X)).map (Int.castRingHom ℝ)) * hf -
          ((1 + X) ^ 2 * -((Q₀.comp (-X)).map (Int.castRingHom ℝ)) * (X - 1)) * hg
      have hW_eq := functionSeries_eq_of_poly_mul T hodd Wamb D Np hD0 hDW hpoly
      intro k
      have hc := congrArg (PowerSeries.coeff k) (congrArg (1 + ·) hW_eq)
      simpa only [Wamb, add_sub_cancel, PowerSeries.coeff_mk] using hc
    have hq_deg : ((P₀.comp (-X)).map (Int.castRingHom ℝ)).natDegree + 1 ≤ T.d := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, Polynomial.natDegree_comp,
        Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one, hP₀_deg]
      have hTd : T.d = m * ℓ + 1 := by
        dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank] at ho_deg
        dsimp only [m]; rw [hcert_seed]; exact ho_deg.symm
      omega
    have hq_ne : ((P₀.comp (-X)).map (Int.castRingHom ℝ)) ≠ 0 := by
      intro h0; rw [h0, Polynomial.eval_zero] at hP₀_ev_neg1_ne; exact hP₀_ev_neg1_ne rfl
    have hdel : T.delta = -((X - 1) * (P₀.comp (-X)).map (Int.castRingHom ℝ)) := by
      rw [triple_delta_eq', hreal'.2, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.one_comp, map_comp_neg_X']
      ring
    have hqβ : Polynomial.aeval R_neg.toLinearMap ((P₀.comp (-X)).map (Int.castRingHom ℝ)) (a + R_neg a) = 0 := by
      rw [map_add, hP₀_neg_ann_a, zero_add, aeval_comm_X, hP₀_neg_ann_a, map_zero]
    have ⟨hL, _, hZ, hTh⟩ := sporadic_hemisphere_driver RS U hU_isom M_l1 hM_pos hl1
      H_euc hH_fin hH_isom hH_roots hneg_mem R_neg hRneg_mem hMneg_pos hRneg_pow
      a ha_mem hβ_neg_ne T hadm hodd hd5 huc P Q hP hQ
      ((P₀.comp (-X)).map (Int.castRingHom ℝ)) hq_ne hP₀_ev_neg1_ne hq_deg hdel hqβ hmom_t hthr_M
    exact ⟨hL, hZ, hTh⟩
  | S0 =>
    -- `Odd M` ⇒ `Odd m` and `Odd ℓ`; `P₁ = (X + 1) * p_red`, `P₀ = (X + 1) * p_sub`!
    have hM_odd : Odd (m * ℓ) := by
      have h1 : (⟨.inr sp, negSign, ℓ, EndpointSurgery.S0⟩ : FiniteCoreOrigin).coreRank = m * ℓ := by
        dsimp [FiniteCoreOrigin.coreRank, m]; rw [hcert_seed]
      exact h1 ▸ hpar
    have hm_odd : Odd m := (Nat.odd_mul.mp hM_odd).1
    have hℓ_odd : Odd ℓ := (Nat.odd_mul.mp hM_odd).2
    have hm2 : ¬(m % 2 = 0) := by obtain ⟨r, hr⟩ := hm_odd; omega
    rw [if_neg hm2] at hP_par_chk
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hP_par_chk
    obtain ⟨⟨⟨hpred_len, hP_fac_list⟩, hpred_ev1⟩, hpred_top⟩ := hP_par_chk
    let p_red : ℤ[X] := polyOfList cert.p_red
    have hP₁_fac : P₁ = (X + 1) * p_red := by
      have h1 := polyOfList_eq_of_listEq hP_fac_list
      rw [polyOfList_listMul] at h1
      have h2 : polyOfList [1, 1] = X + 1 := by simp [polyOfList]; ring
      rwa [h2] at h1
    let p_sub : ℤ[X] := altSum ℓ * p_red.comp (X ^ ℓ)
    have hP₀_fac : P₀ = (X + 1) * p_sub := by
      dsimp only [P₀, p_sub]
      rw [hP₁_fac, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
        ← mul_assoc, X_add_one_mul_altSum hℓ_odd]
    have hp_red_deg : p_red.natDegree = m - 1 := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
        rw [polyOfList_coeff, listCoeff_eq_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega)]; rfl
      · exact Polynomial.le_natDegree_of_ne_zero (by
          rw [polyOfList_coeff, listCoeff_eq_getD, hpred_top]; norm_num)
    have hp_red_mon : p_red.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_red_deg, polyOfList_coeff,
        listCoeff_eq_getD, hpred_top]
    have hp_sub_mon : p_sub.Monic := by
      have h1 : (altSum ℓ).Monic := by
        rw [altSum_eq_blockAltSum]; exact (blockAltSum_natDegree_and_monic (by omega : 0 < 1) hℓ_odd).2
      exact h1.mul (hp_red_mon.comp (Polynomial.monic_X_pow ℓ) (by rw [Polynomial.natDegree_X_pow]; omega))
    have hp_sub_deg : p_sub.natDegree + 1 ≤ T.d := by
      have h1 : (altSum ℓ).Monic := by
        rw [altSum_eq_blockAltSum]; exact (blockAltSum_natDegree_and_monic (by omega : 0 < 1) hℓ_odd).2
      have h1d : (altSum ℓ).natDegree = ℓ - 1 := by
        rw [altSum_eq_blockAltSum]; simpa using (blockAltSum_natDegree_and_monic (by omega : 0 < 1) hℓ_odd).1
      rw [h1.natDegree_mul (hp_red_mon.comp (Polynomial.monic_X_pow ℓ) (by rw [Polynomial.natDegree_X_pow]; omega)),
        h1d, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, hp_red_deg]
      have hTd : T.d = m * ℓ := by
        dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank] at ho_deg
        dsimp only [m]; rw [hcert_seed]; exact ho_deg.symm
      have : (m - 1) * ℓ + ℓ = m * ℓ := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left ℓ hm_pos)]
      omega
    have hp_sub_ev1_ne : (p_sub.map (Int.castRingHom ℝ)).eval 1 ≠ 0 := by
      rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, map_int_eval]
      have h1 := congrArg (fun f : ℤ[X] => f.eval 1) hP₀_fac
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at h1
      intro h0
      have h0Z : p_sub.eval 1 = 0 := by exact_mod_cast h0
      rw [h0Z, mul_zero] at h1
      have hP0_1 : P₀.eval 1 = P₁.eval 1 := by simp [P₀]
      rw [hP0_1] at h1; exact hP₁_ev1_ne h1
    have hdel_d : (T.dual hadm).delta = -((X - 1) * p_sub.map (Int.castRingHom ℝ)) := by
      have hXm1_ne : (X + 1 : ℝ[X]) ≠ 0 := (Polynomial.monic_X_add_C (1 : ℝ)).ne_zero
      apply mul_left_cancel₀ hXm1_ne
      have hf := hreal'.1
      rw [hTd_del, hP₀_fac] at *
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one] at hf
      linear_combination -hf
    have hqβ : Polynomial.aeval R_shift.toLinearMap (p_sub.map (Int.castRingHom ℝ)) (a + R_shift a) = 0 := by
      have h1 : a + R_shift a = Polynomial.aeval R_shift.toLinearMap (X + 1 : ℝ[X]) a := by
        simp [add_comm]
      rw [h1, ← Module.End.mul_apply, ← map_mul, mul_comm (p_sub.map _)]
      have hfacR : (X + 1 : ℝ[X]) * p_sub.map (Int.castRingHom ℝ) = P₀.map (Int.castRingHom ℝ) := by
        rw [hP₀_fac]; simp
      rw [hfacR]; exact hP₀_ann_a
    have hmom_d : ∀ k : ℕ, Q2R (ℓ * 8) (eHatR (ℓ * 8))
        (((XHatR R_shift hRsh_isom (a + R_shift a)) ^ k) (eHatR (ℓ * 8))) =
        PowerSeries.coeff k (1 + (T.dual hadm).functionSeries) := by
      have hser_amb := universal_ade_moment_series R_shift hRsh_isom a ha_norm
      let Wamb : PowerSeries ℝ :=
        PowerSeries.mk (fun k => Q2R (ℓ * 8) (eHatR (ℓ * 8))
          (((XHatR R_shift hRsh_isom (a + R_shift a)) ^ k) (eHatR (ℓ * 8)))) - 1
      let D : ℝ[X] := (1 - X) ^ 2 * P₀.map (Int.castRingHom ℝ)
      let Np : ℝ[X] := (1 + X) ^ 2 * (-Q₀.map (Int.castRingHom ℝ))
      have hDW : (D : PowerSeries ℝ) * Wamb = (Np : PowerSeries ℝ) := by
        dsimp only [D, Np]; push_cast
        calc ((1 - PowerSeries.X) ^ 2 * (P₀.map (Int.castRingHom ℝ) : PowerSeries ℝ)) * Wamb
            = (P₀.map (Int.castRingHom ℝ) : PowerSeries ℝ) * ((1 - PowerSeries.X) ^ 2 * Wamb) := by ring
          _ = (P₀.map (Int.castRingHom ℝ) : PowerSeries ℝ) *
                ((1 + PowerSeries.X) ^ 2 * (PowerSeries.mk (fun k => inner ℝ a ((R_shift ^ k) a)) - 1)) := by rw [hser_amb]
          _ = (1 + PowerSeries.X) ^ 2 *
                ((P₀.map (Int.castRingHom ℝ) : PowerSeries ℝ) * (PowerSeries.mk (fun k => inner ℝ a ((R_shift ^ k) a)) - 1)) := by ring
          _ = (1 + PowerSeries.X) ^ 2 * -(Q₀.map (Int.castRingHom ℝ) : PowerSeries ℝ) := by rw [hP₀_ser_pos]
      have hD0 : D.coeff 0 = 1 := by
        dsimp only [D]; rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
          ← Polynomial.coeff_zero_eq_eval_zero, hP₀_coeff0]; norm_num
      have hpoly : D * (-((T.dual hadm).f.comp (-X))) = Np * (T.dual hadm).delta := by
        rw [hTd_f, hTd_del]; dsimp only [D, Np]
        have hX1_ne : (X - 1 : ℝ[X]) ≠ 0 := (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero
        have hXm1_ne : (X + 1 : ℝ[X]) ≠ 0 := (Polynomial.monic_X_add_C (1 : ℝ)).ne_zero
        apply mul_left_cancel₀ (mul_ne_zero hX1_ne hXm1_ne)
        have hf := hreal'.1; have hg := hreal'.2
        linear_combination ((1 - X) ^ 2 * P₀.map (Int.castRingHom ℝ) * (X + 1)) * hg +
          ((1 + X) ^ 2 * (-Q₀.map (Int.castRingHom ℝ)) * (X - 1)) * hf
      have hW_eq := functionSeries_eq_of_poly_mul (T.dual hadm) hodd Wamb D Np hD0 hDW hpoly
      intro k
      have hc := congrArg (PowerSeries.coeff k) (congrArg (1 + ·) hW_eq)
      simpa only [Wamb, add_sub_cancel, PowerSeries.coeff_mk] using hc
    have ⟨hL, hδ, _, hTh⟩ := sporadic_hemisphere_driver RS U hU_isom M_l1 hM_pos hl1
      H_euc hH_fin hH_isom hH_roots hneg_mem R_shift hRsh_mem hMsh_pos hRsh_pow
      a ha_mem hβ_pos_ne (T.dual hadm) hTd_adm hodd hd5 hTd_uc (Q.comp (-X)) (P.comp (-X))
      (T.dual_p_map_int hadm Q hQ) (T.dual_q_map_int hadm P hP)
      (p_sub.map (Int.castRingHom ℝ)) (hp_sub_mon.map _).ne_zero hp_sub_ev1_ne
      (by rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; exact hp_sub_deg)
      hdel_d hqβ hmom_d hthr_M
    exact transfer_from_dual T hadm hodd P Q hP hQ hL hδ hTh
  | S2 =>
    -- `Odd M` ⇒ `Odd m` and `Odd ℓ`; `T`, `R_op = -R_shift`, vertical, `pS = p_sub(-X)`!
    have hM_odd : Odd (m * ℓ) := by
      have h1 : (⟨.inr sp, negSign, ℓ, EndpointSurgery.S2⟩ : FiniteCoreOrigin).coreRank = m * ℓ := by
        dsimp [FiniteCoreOrigin.coreRank, m]; rw [hcert_seed]
      exact h1 ▸ hpar
    have hm_odd : Odd m := (Nat.odd_mul.mp hM_odd).1
    have hℓ_odd : Odd ℓ := (Nat.odd_mul.mp hM_odd).2
    have hm2 : ¬(m % 2 = 0) := by obtain ⟨r, hr⟩ := hm_odd; omega
    rw [if_neg hm2] at hP_par_chk
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hP_par_chk
    obtain ⟨⟨⟨hpred_len, hP_fac_list⟩, hpred_ev1⟩, hpred_top⟩ := hP_par_chk
    let p_red : ℤ[X] := polyOfList cert.p_red
    have hP₁_fac : P₁ = (X + 1) * p_red := by
      have h1 := polyOfList_eq_of_listEq hP_fac_list
      rw [polyOfList_listMul] at h1
      have h2 : polyOfList [1, 1] = X + 1 := by simp [polyOfList]; ring
      rwa [h2] at h1
    let p_sub : ℤ[X] := altSum ℓ * p_red.comp (X ^ ℓ)
    have hP₀_fac : P₀ = (X + 1) * p_sub := by
      dsimp only [P₀, p_sub]
      rw [hP₁_fac, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
        ← mul_assoc, X_add_one_mul_altSum hℓ_odd]
    have hp_red_deg : p_red.natDegree = m - 1 := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
        rw [polyOfList_coeff, listCoeff_eq_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega)]; rfl
      · exact Polynomial.le_natDegree_of_ne_zero (by
          rw [polyOfList_coeff, listCoeff_eq_getD, hpred_top]; norm_num)
    have hp_red_mon : p_red.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_red_deg, polyOfList_coeff,
        listCoeff_eq_getD, hpred_top]
    have hp_sub_mon : p_sub.Monic := by
      have h1 : (altSum ℓ).Monic := by
        rw [altSum_eq_blockAltSum]; exact (blockAltSum_natDegree_and_monic (by omega : 0 < 1) hℓ_odd).2
      exact h1.mul (hp_red_mon.comp (Polynomial.monic_X_pow ℓ) (by rw [Polynomial.natDegree_X_pow]; omega))
    have hp_sub_deg : p_sub.natDegree = m * ℓ - 1 := by
      have h1 : (altSum ℓ).Monic := by
        rw [altSum_eq_blockAltSum]; exact (blockAltSum_natDegree_and_monic (by omega : 0 < 1) hℓ_odd).2
      have h1d : (altSum ℓ).natDegree = ℓ - 1 := by
        rw [altSum_eq_blockAltSum]; simpa using (blockAltSum_natDegree_and_monic (by omega : 0 < 1) hℓ_odd).1
      rw [h1.natDegree_mul (hp_red_mon.comp (Polynomial.monic_X_pow ℓ) (by rw [Polynomial.natDegree_X_pow]; omega)),
        h1d, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, hp_red_deg]
      have : (m - 1) * ℓ + ℓ = m * ℓ := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left ℓ hm_pos)]
      omega
    let pS : ℝ[X] := (p_sub.comp (-X)).map (Int.castRingHom ℝ)
    have hpS_deg : pS.natDegree + 3 ≤ T.d := by
      dsimp only [pS]
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, Polynomial.natDegree_comp,
        Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one, hp_sub_deg]
      have hTd : T.d = m * ℓ + 2 := by
        dsimp only [FiniteCoreOrigin.degree, FiniteCoreOrigin.coreRank] at ho_deg
        dsimp only [m]; rw [hcert_seed]; exact ho_deg.symm
      omega
    have hpS_ne : pS ≠ 0 := by
      intro h0
      have h1 : (p_sub.comp (-X)) = 0 := by
        exact Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by simpa [pS] using h0)
      have h2 := congrArg (fun f : ℤ[X] => f.comp (-X)) h1
      dsimp only at h2
      rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X,
        Polynomial.zero_comp] at h2
      exact hp_sub_mon.ne_zero h2
    have hP₀_neg_fac : (P₀.comp (-X)).map (Int.castRingHom ℝ) = -((X - 1) * pS) := by
      dsimp only [pS]; rw [hP₀_fac, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.one_comp, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_neg,
        Polynomial.map_X, Polynomial.map_one]
      ring
    have hdel : T.delta = -((X - 1) ^ 3 * pS) := by
      rw [triple_delta_eq', hreal'.2, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.one_comp, map_comp_neg_X', hP₀_neg_fac]
      ring
    have hpSβ : Polynomial.aeval R_neg.toLinearMap ((X - 1) * pS) (a + R_neg a) = 0 := by
      have h1 : ((X - 1 : ℝ[X]) * pS) = -((P₀.comp (-X)).map (Int.castRingHom ℝ)) := by
        rw [hP₀_neg_fac, neg_neg]
      rw [h1, map_neg, LinearMap.neg_apply, map_add, hP₀_neg_ann_a, zero_add, aeval_comm_X,
        hP₀_neg_ann_a, map_zero, neg_zero]
    have hmom_t : ∀ k : ℕ, Q2R (ℓ * 8) (eHatR (ℓ * 8))
        (((XHatR R_neg (hH_isom R_neg hRneg_mem) (a + R_neg a)) ^ k) (eHatR (ℓ * 8))) =
        PowerSeries.coeff k (1 + T.functionSeries) := by
      have hser_amb := universal_ade_moment_series R_neg (hH_isom R_neg hRneg_mem) a ha_norm
      let Wamb : PowerSeries ℝ :=
        PowerSeries.mk (fun k => Q2R (ℓ * 8) (eHatR (ℓ * 8))
          (((XHatR R_neg (hH_isom R_neg hRneg_mem) (a + R_neg a)) ^ k) (eHatR (ℓ * 8)))) - 1
      let D : ℝ[X] := (1 - X) ^ 2 * (P₀.comp (-X)).map (Int.castRingHom ℝ)
      let Np : ℝ[X] := (1 + X) ^ 2 * -((Q₀.comp (-X)).map (Int.castRingHom ℝ))
      have hDW : (D : PowerSeries ℝ) * Wamb = (Np : PowerSeries ℝ) := by
        dsimp only [D, Np]; push_cast
        calc ((1 - PowerSeries.X) ^ 2 * ((P₀.comp (-X)).map (Int.castRingHom ℝ) : PowerSeries ℝ)) * Wamb
            = ((P₀.comp (-X)).map (Int.castRingHom ℝ) : PowerSeries ℝ) * ((1 - PowerSeries.X) ^ 2 * Wamb) := by ring
          _ = ((P₀.comp (-X)).map (Int.castRingHom ℝ) : PowerSeries ℝ) *
                ((1 + PowerSeries.X) ^ 2 * (PowerSeries.mk (fun k => inner ℝ a ((R_neg ^ k) a)) - 1)) := by rw [hser_amb]
          _ = (1 + PowerSeries.X) ^ 2 *
                (((P₀.comp (-X)).map (Int.castRingHom ℝ) : PowerSeries ℝ) *
                  (PowerSeries.mk (fun k => inner ℝ a ((R_neg ^ k) a)) - 1)) := by ring
          _ = (1 + PowerSeries.X) ^ 2 * -((Q₀.comp (-X)).map (Int.castRingHom ℝ) : PowerSeries ℝ) := by rw [hP₀_ser_neg]
      have hD0 : D.coeff 0 = 1 := by
        dsimp only [D]; rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
          show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, map_int_eval, Polynomial.eval_comp,
          Polynomial.eval_neg, Polynomial.eval_X, neg_zero, ← Polynomial.coeff_zero_eq_eval_zero,
          show P₀.coeff 0 = 1 by
            have := hP₀_coeff0; rw [Polynomial.coeff_map] at this; exact Int.cast_injective (by simpa using this)]
        norm_num
      have hpoly : D * (-(T.f.comp (-X))) = Np * T.delta := by
        dsimp only [D, Np]; rw [triple_delta_eq', hreal'.1, hreal'.2]
        simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.one_comp, map_comp_neg_X']
        ring
      have hW_eq := functionSeries_eq_of_poly_mul T hodd Wamb D Np hD0 hDW hpoly
      intro k
      have hc := congrArg (PowerSeries.coeff k) (congrArg (1 + ·) hW_eq)
      simpa only [Wamb, add_sub_cancel, PowerSeries.coeff_mk] using hc
    have ⟨hL, _, hZ, hTh⟩ := sporadic_vertical_driver RS U hU_isom M_l1 hM_pos hl1
      H_euc hH_fin hH_isom hH_roots hneg_mem R_neg hRneg_mem hMneg_pos hRneg_pow
      a ha_mem hβ_neg_ne T hadm hodd hd5 huc P Q hP hQ pS hpS_ne hpS_deg hdel hpSβ hmom_t hthr_M
    exact ⟨hL, hZ, hTh⟩

/-! ### 4. Master Universal Theorem 3.6 (`uniform_ade_universal`) -/

/-- **Part II, Theorem 8.6 (Full Universal Form)**:
For EVERY admissible `o : FiniteCoreOrigin` above the uniform threshold (`o.degree ≥ 19`, or
`o.degree ≥ 11` for pure `A/D` cores — covering all generic seeds `A(m, j), D(m, j)` and all
52 signed sporadic McKee–Smyth seeds `A`–`Z`, all dilations `ℓ ≥ 1`, and all four endpoint
surgeries), any unit-circle triple `T` realizing `o` is **Lorentzian**, **Zariski dense** in
`O(Q)`, and **thin** unconditionally. -/
theorem uniform_ade_universal (o : FiniteCoreOrigin) (ho : o.Admissible)
    (hthr : 19 ≤ o.degree ∨ (o.isPureAD = true ∧ 11 ≤ o.degree))
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d) (huc : T.UnitCircle)
    (P Q : ℤ[X]) (hreal : RealizesOrigin o T)
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  rcases o with ⟨seed, negSign, ℓ, surg⟩
  cases seed with
  | inl g =>
    have hd11 : 11 ≤ (⟨.inl g, negSign, ℓ, surg⟩ : FiniteCoreOrigin).degree := by
      rcases hthr with h19 | ⟨_, h11⟩ <;> omega
    exact generic_origin_thin g negSign ℓ surg ho hd11 T hadm hodd hd5 huc P Q hreal hP hQ
  | inr sp =>
    exact sporadic_origin_thin sp negSign ℓ surg ho hthr T hadm hodd hd5 huc P Q hreal hP hQ

end HGM.Lorentzian.UniformADEEngine
