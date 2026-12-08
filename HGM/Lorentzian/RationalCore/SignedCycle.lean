import HGM.Lorentzian.IntrinsicADE.ModelCoxeterStar
import HGM.Lorentzian.Classification.Families

/-!
# Part II, §8.3: Unified Signed-Cycle Model and Theorem 8.6 on the Seven Named Families

This module formalizes:
- Spectral-duality isometry on `T.ModelSpace` (`starredEquiv_isometry`), transferring
  `T.Lorentzian`, `T.traceDifference`, and Zariski density across duality.
- The signed `N`-cycle `R` (`signedCycleR`) and two-factor translation vector
  `β = (I + R)(I + ε R^a) e_0 ∈ D_N` (`betaCycle`), placing `XHatR` and `JHatR` inside
  the `D_N` normalizer extension `Δ''(D_N)`.
- **Signed-cycle transfer identities (supporting Theorem 3.6 `thm:uniform-ade`)**:
  - (a) Exact moment series `(1 - t)^2 (1 - σ t^N) W(t) = (1 + t)^2 (1 + ε t^a)(1 + ε σ t^{N-a})`;
  - (b) Finite-order hemisphere subspace `V` (`ε = -1`), annihilation by `(X - 1) q(X)`, and
    dimension bound `finrank ℝ V ≤ q.natDegree + 1`;
  - (c) Unipotent vertical subspace `V` (`σ = ε = +1`), annihilation by `(X - 1)^3 q(X)`, and
    dimension bound `finrank ℝ V ≤ q.natDegree + 3`.
- **Table 1 Families & High-Rank Theorem 3.6 (`thm:uniform-ade`)**:
  - Every admissible Table 1 parameter (`n ≥ 5` odd) is Lorentzian with `|δ| > 2`
    and Zariski dense in `O(Q)` (`FMSParam.lorentzian_and_zariski_dense`).
  - Every admissible Table 1 parameter in odd degree `n ≥ 11` is thin (`FMSParam.thin_of_eleven_le`),
    unconditionally (without invoking `[LM]` or `[BHC]`).
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian

/-! ### 1. Spectral duality isometry and transfer of Lorentzian signature & trace difference -/

/-- `T.orthogonalForm` is `U`-invariant (immediate from `T.omegaForm_U`). -/
theorem orthogonalForm_U (T : HGM.Triple) (u v : T.ModelSpace) :
    T.orthogonalForm (T.system.U u) (T.system.U v) = T.orthogonalForm u v := by
  change -T.omegaForm (T.system.U u) (T.system.U v) = -T.omegaForm u v
  rw [T.omegaForm_U]

/-- `T.starredEquiv ha` is an isometry `(T.ModelSpace, T.orthogonalForm) ≃ ((T.dual ha).ModelSpace, (T.dual ha).orthogonalForm)` in odd dimension. -/
theorem starredEquiv_isometry (T : HGM.Triple) (ha : T.Admissible) (hodd : Odd T.d)
    (u v : T.ModelSpace) :
    (T.dual ha).orthogonalForm (T.starredEquiv ha u) (T.starredEquiv ha v) =
      T.orthogonalForm u v := by
  let S := T.dual ha
  let φ := T.starredEquiv ha
  have he_left : ∀ w : T.ModelSpace, S.orthogonalForm S.e (φ w) = T.orthogonalForm T.e w := by
    intro w
    change -S.omegaForm S.e (φ w) = -T.omegaForm T.e w
    rw [S.omegaForm_e_left, T.omegaForm_e_left, T.starredEquiv_φ ha, T.starredSystem_φ ha]
    have hnu : T.nu = -1 := hodd.neg_one_pow
    rw [hnu]; ring
  have hφX_isom : ∀ x y : T.ModelSpace,
      S.orthogonalForm (φ (T.system.X x)) (φ (T.system.X y)) =
        S.orthogonalForm (φ x) (φ y) := by
    intro x y
    rw [T.starredEquiv_original_X ha x, T.starredEquiv_original_X ha y,
      HGM.PingPong.A_eq_U_mul_B, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
      orthogonalForm_U, HGM.RankOneSystem.B_apply, HGM.RankOneSystem.B_apply,
      map_neg, map_neg, LinearMap.neg_apply, neg_neg, S.orthogonalForm_X]
  have hφX_pow : ∀ (k : ℕ) (x y : T.ModelSpace),
      S.orthogonalForm (φ ((T.system.X ^ k) x)) (φ ((T.system.X ^ k) y)) =
        S.orthogonalForm (φ x) (φ y) := by
    intro k; induction k with
    | zero => intro x y; simp
    | succ k ih =>
      intro x y
      rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, hφX_isom, ih]
  have hgen : ∀ (k : ℕ) (w : T.ModelSpace),
      S.orthogonalForm (φ ((T.system.X ^ k) T.e)) (φ w) =
        T.orthogonalForm ((T.system.X ^ k) T.e) w := by
    intro k w
    have h1 := hφX_pow k T.e ((T.system.X ^ k)⁻¹ w)
    have hinv : (T.system.X ^ k) ((T.system.X ^ k)⁻¹ w) = w := by
      rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]
    rw [hinv, T.starredEquiv_e ha] at h1
    rw [h1, he_left]
    have h2 := orthogonalForm_X_pow T k T.e ((T.system.X ^ k)⁻¹ w)
    rw [hinv] at h2
    exact h2.symm
  have hmem_span : u ∈ Submodule.span ℝ (Set.range fun k : ℕ => (T.system.X ^ k) T.e) := by
    have hcyc : Submodule.span ℝ (Set.range fun k : ℕ => (T.system.X ^ k) T.e) = ⊤ := by
      simpa only [linearEquiv_toLinearMap_pow_apply] using T.modelX_cyclic
    rw [hcyc]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem_span
  · rintro _ ⟨k, rfl⟩; exact hgen k v
  · simp
  · intro x y _ _ hx hy; simp [map_add, hx, hy]
  · intro a x _ hx; simp [map_smul, hx]

/-- Spectral duality preserves `Lorentzian` in odd dimension. -/
theorem dual_lorentzian_iff (T : HGM.Triple) (ha : T.Admissible) (hodd : Odd T.d) :
    (T.dual ha).Lorentzian ↔ T.Lorentzian := by
  have hda : (T.dual ha).Admissible := T.dual_admissible ha
  constructor
  · intro hL
    have hsig : T.HasLorentzSignature 1 := by
      obtain ⟨e, he⟩ := hL.2.2.1
      refine ⟨(T.starredEquiv ha).trans e, fun u v => ?_⟩
      rw [← starredEquiv_isometry T ha hodd u v, he]
      rfl
    exact ⟨ha, hodd, hsig, hL.2.2.2⟩
  · intro hL
    have hsig : (T.dual ha).HasLorentzSignature 1 := by
      obtain ⟨e, he⟩ := hL.2.2.1
      refine ⟨(T.starredEquiv ha).symm.trans e, fun u v => ?_⟩
      have h1 := starredEquiv_isometry T ha hodd ((T.starredEquiv ha).symm u) ((T.starredEquiv ha).symm v)
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h1
      rw [h1, he]
      rfl
    exact ⟨hda, hodd, hsig, hL.2.2.2⟩

/-- Spectral duality preserves `traceDifference` in odd dimension. -/
theorem dual_traceDifference (T : HGM.Triple) (ha : T.Admissible) (hodd : Odd T.d) :
    (T.dual ha).traceDifference = T.traceDifference := by
  rw [← orthogonalForm_e_X_e (T.dual ha) hodd, ← T.orthogonalForm_e_Ae hodd,
    ← T.starredEquiv_e ha, ← T.starredEquiv_original_A ha T.e,
    starredEquiv_isometry T ha hodd]

/-- Transfer `(Lorentzian, 2 < |δ|, ZariskiDense)` from `T.dual ha` to `T`. -/
theorem lorentzian_zariski_of_dual (T : HGM.Triple) (ha : T.Admissible) (hodd : Odd T.d)
    (hL : (T.dual ha).Lorentzian) (hδ : 2 < |(T.dual ha).traceDifference|) :
    T.Lorentzian ∧
    2 < |T.traceDifference| ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ := by
  have hδ' : 2 < |T.traceDifference| := by rwa [dual_traceDifference T ha hodd] at hδ
  exact ⟨(dual_lorentzian_iff T ha hodd).mp hL, hδ', zariski_dense_of_abs_delta_gt_two T hodd hδ'⟩

/-! ### 2. Signed `N`-cycle `R` and unified translation vector `β` (Part II, §8.3) -/

/-- Cyclic predecessor permutation `i ↦ (i + N - 1) mod N` on `Fin N` (`1 ≤ N`). -/
def signedCyclePerm {N : ℕ} (hN : 1 ≤ N) : Equiv.Perm (Fin N) where
  toFun i := ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    apply Fin.ext; dsimp only
    by_cases h0 : i.val = 0
    · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : N - 1 < N), show N - 1 + 1 = N by omega]
    · have hlt : i.val - 1 < N := by omega
      rw [show i.val + N - 1 = (i.val - 1) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    apply Fin.ext; dsimp only
    by_cases hlast : i.val + 1 = N
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N)]; omega
    · have hlt : i.val + 1 < N := by omega
      rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + N - 1 = i.val + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Sign bit function for the signed `N`-cycle: negate coordinate `0` iff `σ = -1`. -/
def signedCycleSign (N : ℕ) (σ : ℝ) : Fin N → Bool :=
  fun i => decide (i.val = 0 ∧ σ = -1)

/-- The signed `N`-cycle `R` on `EuclideanSpace ℝ (Fin N)` sending `e_i ↦ e_{i+1}` (`i < N-1`)
and `e_{N-1} ↦ σ • e_0` (`σ ∈ {±1}`). -/
def signedCycleR {N : ℕ} (hN : 1 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun u := WithLp.toLp 2 fun i =>
    (if i.val = 0 then σ else 1) * u.ofLp (signedCyclePerm hN i)
  invFun u := WithLp.toLp 2 fun i =>
    (if (signedCyclePerm hN).symm i = ⟨0, by omega⟩ then σ else 1) *
      u.ofLp ((signedCyclePerm hN).symm i)
  left_inv u := by
    ext i; dsimp only
    rw [Equiv.apply_symm_apply]
    have hiff : ((signedCyclePerm hN).symm i = ⟨0, by omega⟩) ↔ ((signedCyclePerm hN).symm i).val = 0 :=
      ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    simp only [hiff]
    split_ifs <;> rcases hσ with rfl | rfl <;> ring
  right_inv u := by
    ext i; dsimp only
    rw [Equiv.symm_apply_apply]
    have hiff : (i = ⟨0, by omega⟩) ↔ i.val = 0 :=
      ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    simp only [hiff]
    split_ifs <;> rcases hσ with rfl | rfl <;> ring
  map_add' u v := by ext i; simp [mul_add]
  map_smul' a u := by ext i; simp [mul_left_comm]

theorem signedCycleR_isom {N : ℕ} (hN : 1 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (u v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (signedCycleR hN σ hσ u) (signedCycleR hN σ hσ v) = inner ℝ u v := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Fintype.sum_equiv (signedCyclePerm hN) _ _ (fun i => ?_)
  simp only [signedCycleR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    RCLike.inner_apply, conj_trivial]
  split_ifs <;> rcases hσ with rfl | rfl <;> ring

theorem XHatR_signedCycleR_eq_transHatR_mul_signedPermHat {N : ℕ} (hN : 1 ≤ N)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (β : EuclideanSpace ℝ (Fin N)) :
    XHatR (signedCycleR hN σ hσ) (signedCycleR_isom hN σ hσ) β =
      transHatR β * signedPermHat (signedCyclePerm hN) (signedCycleSign N σ) := by
  apply LinearEquiv.ext; rintro ⟨s, u, t⟩
  have hcoord : signedCycleR hN σ hσ u =
      WithLp.toLp 2 (fun i =>
        (if signedCycleSign N σ i then (-1 : ℝ) else 1) * u.ofLp (signedCyclePerm hN i)) := by
    ext i
    simp only [signedCycleR, signedCycleSign, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hi : i.val = 0 <;> rcases hσ with rfl | rfl <;> (simp [hi]; try norm_num)
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [LinearEquiv.mul_apply, transHatR, XHatR, signedPermHat,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_one, id_eq, hcoord]
  · simp only [LinearEquiv.mul_apply, transHatR, XHatR, signedPermHat,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_one, id_eq, hcoord]

theorem signedCycleR_eucBasis {N : ℕ} (hN : 1 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (j : Fin N) :
    signedCycleR hN σ hσ (eucBasis j) =
      if h : j.val + 1 < N then eucBasis ⟨j.val + 1, h⟩ else σ • eucBasis ⟨0, by omega⟩ := by
  ext i
  have hperm_eq : signedCyclePerm hN i = j ↔ i = (signedCyclePerm hN).symm j :=
    Equiv.apply_eq_iff_eq_symm_apply _
  by_cases hj : j.val + 1 < N
  · simp only [hj, ↓reduceDIte, signedCycleR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      eucBasis_ofLp, hperm_eq]
    have hsymm : (signedCyclePerm hN).symm j = ⟨j.val + 1, hj⟩ := by
      apply Fin.ext; simp [signedCyclePerm, Nat.mod_eq_of_lt hj]
    rw [hsymm]
    by_cases hi : i = ⟨j.val + 1, hj⟩
    · subst hi; simp
    · simp [hi]
  · simp only [hj, ↓reduceDIte, signedCycleR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.smul_apply, smul_eq_mul, eucBasis_ofLp, hperm_eq]
    have hj_last : j.val + 1 = N := by omega
    have hsymm : (signedCyclePerm hN).symm j = ⟨0, by omega⟩ := by
      apply Fin.ext; simp [signedCyclePerm, hj_last]
    rw [hsymm]
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp
    · simp [hi]

theorem signedCycleR_pow_eucBasis_zero {N : ℕ} (hN : 1 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (k : ℕ) (hk : k < N) :
    ((signedCycleR hN σ hσ) ^ k) (eucBasis ⟨0, by omega⟩) = eucBasis ⟨k, hk⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih (by omega), signedCycleR_eucBasis]
    simp [hk]

theorem eucSpace_eq_sum_eucBasis {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    u = ∑ j : Fin N, u.ofLp j • eucBasis j := by
  ext k
  rw [← inner_eucBasis_left k (∑ j : Fin N, u.ofLp j • eucBasis j), inner_sum]
  simp only [real_inner_smul_right, inner_eucBasis_eucBasis, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem signedCycleR_pow_N {N : ℕ} (hN : 1 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (u : EuclideanSpace ℝ (Fin N)) :
    ((signedCycleR hN σ hσ) ^ N) u = σ • u := by
  have hbasis : ∀ j : Fin N, ((signedCycleR hN σ hσ) ^ N) (eucBasis j) = σ • eucBasis j := by
    intro j
    have h0 : ((signedCycleR hN σ hσ) ^ N) (eucBasis ⟨0, by omega⟩) = σ • eucBasis ⟨0, by omega⟩ := by
      have hpow : (signedCycleR hN σ hσ) ^ N =
          signedCycleR hN σ hσ * (signedCycleR hN σ hσ) ^ (N - 1) := by
        rw [← pow_succ', show N - 1 + 1 = N by omega]
      rw [hpow, LinearEquiv.mul_apply,
        signedCycleR_pow_eucBasis_zero hN σ hσ (N - 1) (by omega), signedCycleR_eucBasis]
      simp [show ¬ (N - 1 + 1 < N) by omega]
    rw [← signedCycleR_pow_eucBasis_zero hN σ hσ j.val j.isLt,
      ← LinearEquiv.mul_apply, ← pow_add, add_comm, pow_add, LinearEquiv.mul_apply,
      h0, map_smul]
  have hdecomp : u = ∑ j : Fin N, u.ofLp j • eucBasis j := eucSpace_eq_sum_eucBasis u
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [map_smul, hbasis, smul_comm]

theorem signedCycleR_pow_add_N {N : ℕ} (hN : 1 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (k : ℕ) (u : EuclideanSpace ℝ (Fin N)) :
    ((signedCycleR hN σ hσ) ^ (k + N)) u = σ • ((signedCycleR hN σ hσ) ^ k) u := by
  rw [pow_add, LinearEquiv.mul_apply, signedCycleR_pow_N, map_smul]

/-- The all-ones vector `1_N ∈ EuclideanSpace ℝ (Fin N)`. -/
def onesVec (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun _ => (1 : ℝ)

@[simp] theorem onesVec_ofLp (N : ℕ) (i : Fin N) : (onesVec N).ofLp i = 1 := rfl

theorem inner_onesVec_right {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    inner ℝ u (onesVec N) = ∑ i : Fin N, u.ofLp i := by
  rw [PiLp.inner_apply]; simp [onesVec]

theorem inner_onesVec_left {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (onesVec N) u = ∑ i : Fin N, u.ofLp i := by
  rw [real_inner_comm, inner_onesVec_right]

theorem inner_onesVec_self (N : ℕ) : inner ℝ (onesVec N) (onesVec N) = (N : ℝ) := by
  rw [inner_onesVec_right]; simp

theorem signedCycleR_onesVec {N : ℕ} (hN : 1 ≤ N) :
    signedCycleR hN 1 (Or.inl rfl) (onesVec N) = onesVec N := by
  ext i; simp [signedCycleR, onesVec]

theorem signedCycleR_pow_onesVec {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ((signedCycleR hN 1 (Or.inl rfl)) ^ k) (onesVec N) = onesVec N := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, ih, signedCycleR_onesVec]

theorem signedCycleR_sum_orbit_eq_onesVec {N : ℕ} (hN : 1 ≤ N) :
    ∑ h ∈ Finset.range N, ((signedCycleR hN 1 (Or.inl rfl)) ^ h) (eucBasis ⟨0, by omega⟩) =
      onesVec N := by
  ext i
  rw [← inner_eucBasis_left i, ← inner_eucBasis_left i, inner_sum, inner_eucBasis_left, onesVec_ofLp]
  have hterm : ∀ h ∈ Finset.range N,
      inner ℝ (eucBasis i) (((signedCycleR hN 1 (Or.inl rfl)) ^ h) (eucBasis ⟨0, by omega⟩)) =
        if h = i.val then 1 else 0 := by
    intro h hh
    have hhN : h < N := Finset.mem_range.mp hh
    rw [signedCycleR_pow_eucBasis_zero hN 1 (Or.inl rfl) h hhN, inner_eucBasis_eucBasis]
    by_cases heq : h = i.val
    · have hi : i = ⟨h, hhN⟩ := Fin.ext heq.symm; rw [if_pos hi, if_pos heq]
    · have hi : i ≠ ⟨h, hhN⟩ := fun h1 => heq (congrArg Fin.val h1).symm; rw [if_neg hi, if_neg heq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr i.isLt)]

theorem signedCycleR_sum_orbit_eq_inner_onesVec {N : ℕ} (hN : 1 ≤ N)
    (u : EuclideanSpace ℝ (Fin N)) :
    ∑ h ∈ Finset.range N, ((signedCycleR hN 1 (Or.inl rfl)) ^ h) u =
      inner ℝ u (onesVec N) • onesVec N := by
  let R := signedCycleR hN 1 (Or.inl rfl)
  have hbasis : ∀ j : Fin N, ∑ h ∈ Finset.range N, (R ^ h) (eucBasis j) = onesVec N := by
    intro j
    rw [← signedCycleR_pow_eucBasis_zero hN 1 (Or.inl rfl) j.val j.isLt]
    have hcomm : ∀ h ∈ Finset.range N, (R ^ h) ((R ^ j.val) (eucBasis ⟨0, by omega⟩)) =
        (R ^ j.val) ((R ^ h) (eucBasis ⟨0, by omega⟩)) := fun h _ => by
      rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← pow_add, add_comm, pow_add]
    rw [Finset.sum_congr rfl hcomm, ← map_sum, signedCycleR_sum_orbit_eq_onesVec hN,
      signedCycleR_pow_onesVec]
  have hdecomp : u = ∑ j : Fin N, u.ofLp j • eucBasis j := eucSpace_eq_sum_eucBasis u
  conv_lhs => rw [hdecomp]
  have h1 : ∀ h ∈ Finset.range N, (R ^ h) (∑ j : Fin N, u.ofLp j • eucBasis j) =
      ∑ j : Fin N, u.ofLp j • (R ^ h) (eucBasis j) := fun h _ => by
    rw [map_sum]; apply Finset.sum_congr rfl; intro j _; rw [map_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      ∑ h ∈ Finset.range N, u.ofLp j • (R ^ h) (eucBasis j) = u.ofLp j • onesVec N := fun j _ => by
    rw [← Finset.smul_sum, hbasis j]
  rw [Finset.sum_congr rfl h2, ← Finset.sum_smul, inner_onesVec_right]

/-- **Equation (3.4)**: the unified signed-cycle translation vector
`β = (I + R)(I + ε R^a) e_0 ∈ D_N` (`N ≥ 3`, `1 ≤ a < N`, `σ, ε ∈ {±1}`). -/
def betaCycle {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (a : ℕ) (ε : ℝ) : EuclideanSpace ℝ (Fin N) :=
  let R := signedCycleR (by omega : 1 ≤ N) σ hσ
  let e0 : EuclideanSpace ℝ (Fin N) := eucBasis ⟨0, by omega⟩
  (e0 + R e0) + ε • ((R ^ a) e0 + (R ^ (a + 1)) e0)

/-- `β` is nonzero for EVERY `N ≥ 3`, `1 ≤ a < N`, `σ, ε ∈ {±1}`. -/
theorem betaCycle_ne_zero {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (a : ℕ) (ha1 : 1 ≤ a) (haN : a < N) (ε : ℝ) :
    betaCycle hN σ hσ a ε ≠ 0 := by
  have h1 : signedCycleR (by omega : 1 ≤ N) σ hσ (eucBasis ⟨0, by omega⟩) = eucBasis ⟨1, by omega⟩ := by
    rw [signedCycleR_eucBasis]; simp [show 0 + 1 < N by omega]
  have ha : ((signedCycleR (by omega : 1 ≤ N) σ hσ) ^ a) (eucBasis ⟨0, by omega⟩) = eucBasis ⟨a, haN⟩ :=
    signedCycleR_pow_eucBasis_zero _ σ hσ a haN
  have ha1_eq : ((signedCycleR (by omega : 1 ≤ N) σ hσ) ^ (a + 1)) (eucBasis ⟨0, by omega⟩) =
      if h : a + 1 < N then eucBasis ⟨a + 1, h⟩ else σ • eucBasis ⟨0, by omega⟩ := by
    rw [pow_succ', LinearEquiv.mul_apply, ha, signedCycleR_eucBasis]
  by_cases hlast : a + 1 < N
  · intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin N) => v.ofLp ⟨0, by omega⟩) h0
    dsimp only [betaCycle] at hc
    rw [h1, ha, ha1_eq, dif_pos hlast] at hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eucBasis_ofLp, PiLp.zero_apply] at hc
    have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have h0a : (⟨0, by omega⟩ : Fin N) ≠ ⟨a, haN⟩ := by simp [Fin.ext_iff]; omega
    have h0a1 : (⟨0, by omega⟩ : Fin N) ≠ ⟨a + 1, hlast⟩ := by simp [Fin.ext_iff]
    simp [h01, h0a, h0a1] at hc
  · intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin N) => v.ofLp ⟨1, by omega⟩) h0
    dsimp only [betaCycle] at hc
    rw [h1, ha, ha1_eq, dif_neg hlast] at hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eucBasis_ofLp, PiLp.zero_apply] at hc
    have h10 : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    have h1a : (⟨1, by omega⟩ : Fin N) ≠ ⟨a, haN⟩ := by simp [Fin.ext_iff]; omega
    simp [h10, h1a] at hc

/-- Every signed-cycle operator `XHatR (signedCycleR ...) (betaCycle ...)` lies in the
`D_N` Coxeter normalizer extension `Δ''(D_N) = ⟨Δ(D_N), B_N, -I⟩`. -/
theorem XHatR_betaCycle_mem_DN_ext {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (a : ℕ) (ha1 : 1 ≤ a) (haN : a < N) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    XHatR (signedCycleR (by omega : 1 ≤ N) σ hσ) (signedCycleR_isom _ σ hσ)
      (betaCycle hN σ hσ a ε) ∈
      Subgroup.closure
        (((DN_coxeterStarData hN).Δ : Set _) ∪ (hyperoctGroup N : Set _) ∪ {LinearEquiv.neg ℝ}) := by
  rw [XHatR_signedCycleR_eq_transHatR_mul_signedPermHat]
  refine Subgroup.mul_mem _ ?_
    (Subgroup.subset_closure (Or.inl (Or.inr ⟨⟨signedCyclePerm (by omega), signedCycleSign N σ⟩, rfl⟩)))
  apply Subgroup.subset_closure; left; left
  let R := signedCycleR (by omega : 1 ≤ N) σ hσ
  have h1 : R (eucBasis ⟨0, by omega⟩) = eucBasis ⟨1, by omega⟩ := by
    rw [signedCycleR_eucBasis]; simp [show 0 + 1 < N by omega]
  have ha : (R ^ a) (eucBasis ⟨0, by omega⟩) = eucBasis ⟨a, haN⟩ :=
    signedCycleR_pow_eucBasis_zero _ σ hσ a haN
  have hroot1 : transHatR (eucBasis ⟨0, by omega⟩ + eucBasis ⟨1, by omega⟩) ∈
      (DN_coxeterStarData hN).Δ := by
    have h := transHatR_DN_root_mem_Δ hN ⟨0, by omega⟩ ⟨1, by omega⟩
      (by simp [Fin.ext_iff]) 1 1 (Or.inl rfl) (Or.inl rfl)
    simpa only [one_smul] using h
  have hroot2 : transHatR (ε • ((R ^ a) (eucBasis ⟨0, by omega⟩) + (R ^ (a + 1)) (eucBasis ⟨0, by omega⟩))) ∈
      (DN_coxeterStarData hN).Δ := by
    rw [pow_succ', LinearEquiv.mul_apply, ha, signedCycleR_eucBasis]
    split_ifs with hlt
    · rw [smul_add]
      exact transHatR_DN_root_mem_Δ hN ⟨a, haN⟩ ⟨a + 1, hlt⟩
        (by simp [Fin.ext_iff]) ε ε hε hε
    · rw [smul_add, smul_smul]
      have hεσ : ε * σ = 1 ∨ ε * σ = -1 := by
        rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num
      exact transHatR_DN_root_mem_Δ hN ⟨a, haN⟩ ⟨0, by omega⟩
        (by simp [Fin.ext_iff]; omega) ε (ε * σ) hε hεσ
  have hβ_eq : betaCycle hN σ hσ a ε =
      (eucBasis ⟨0, by omega⟩ + eucBasis ⟨1, by omega⟩) +
      ε • ((R ^ a) (eucBasis ⟨0, by omega⟩) + (R ^ (a + 1)) (eucBasis ⟨0, by omega⟩)) := by
    simp only [betaCycle, R, h1]
  rw [hβ_eq, transHatR_add]
  exact (DN_coxeterStarData hN).Δ.mul_mem hroot1 hroot2

/-! ### 3. Signed-cycle transfer (a): Unified signed-cycle moment series -/

/-- Helper: proving `W = T.functionSeries` from a cleared-denominator polynomial identity
`D * (-T.f(-X)) = N * T.delta` with `D.coeff 0 = 1`. -/
theorem functionSeries_eq_of_poly_mul (T : HGM.Triple) (hodd : Odd T.d)
    (W : PowerSeries ℝ) (D N_poly : ℝ[X]) (hD0 : D.coeff 0 = 1)
    (hDW : (D : PowerSeries ℝ) * W = (N_poly : PowerSeries ℝ))
    (hpoly : D * (-(T.f.comp (-X))) = N_poly * T.delta) :
    W = T.functionSeries := by
  have hD_unit : IsUnit (D : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, hD0]
    exact isUnit_one
  have hdel_unit : IsUnit (T.delta : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, T.delta_series_constantCoeff]
    exact isUnit_one
  have hT_eq : (T.delta : PowerSeries ℝ) * T.functionSeries =
      ((-(T.f.comp (-X)) : ℝ[X]) : PowerSeries ℝ) := by
    rw [HGM.Triple.functionSeries, mul_left_comm,
      PowerSeries.mul_inv_cancel _ (by rw [T.delta_series_constantCoeff]; exact one_ne_zero), mul_one]
    have hnu : T.nu = -1 := hodd.neg_one_pow
    congr 1; simp [hnu]
  have hprod : (D : PowerSeries ℝ) * ((T.delta : PowerSeries ℝ) * W) =
      (D : PowerSeries ℝ) * ((T.delta : PowerSeries ℝ) * T.functionSeries) := by
    rw [hT_eq, ← mul_assoc, mul_comm (D : PowerSeries ℝ) (T.delta : PowerSeries ℝ),
      mul_assoc, hDW, ← Polynomial.coe_mul, ← Polynomial.coe_mul,
      mul_comm (T.delta : ℝ[X]) N_poly, hpoly]
  exact hdel_unit.mul_left_cancel (hD_unit.mul_left_cancel hprod)

/-- Helper: `aeval L.toLinearMap` evaluated on `1 + C r * X^k`. -/
private theorem aeval_linearEquiv_pow {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] V) (k : ℕ) (v : V) :
    Polynomial.aeval L.toLinearMap (X ^ k : ℝ[X]) v = (L ^ k) v := by
  rw [map_pow, Polynomial.aeval_X, linearEquiv_toLinearMap_pow_apply]

/-- Step 4a of the signed-cycle moment identity: `N_poly(R) e_0 = (X * C0_poly)(R) e_0`. -/
private theorem signed_cycle_N_aeval_eq {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (a : ℕ) (_ha1 : 1 ≤ a) (haN : a < N) (ε : ℝ) :
    let R := signedCycleR (by omega : 1 ≤ N) σ hσ
    let β := betaCycle hN σ hσ a ε
    let c : ℕ → ℝ := fun k => inner ℝ β ((R ^ k) β)
    let C0_poly : ℝ[X] := ∑ k ∈ Finset.range N, C (c k) * X ^ k
    let N_poly : ℝ[X] := (1 + X) ^ 2 * (1 + C ε * X ^ a) * (1 + C (ε * σ) * X ^ (N - a))
    Polynomial.aeval R.toLinearMap N_poly (eucBasis ⟨0, by omega⟩) =
      Polynomial.aeval R.toLinearMap (X * C0_poly) (eucBasis ⟨0, by omega⟩) := by
  intro R β c C0_poly N_poly
  let hR := signedCycleR_isom (by omega : 1 ≤ N) σ hσ
  let e0 : EuclideanSpace ℝ (Fin N) := eucBasis ⟨0, by omega⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hR_adj : ∀ u v, inner ℝ (R u) v = inner ℝ u (R.symm v) := fun u v => by
    have := hR u (R.symm v); rwa [R.apply_symm_apply] at this
  have hR_pow_adj : ∀ (k : ℕ) (u v : EuclideanSpace ℝ (Fin N)),
      inner ℝ ((R ^ k) u) v = inner ℝ u ((R.symm ^ k) v) := by
    intro k; induction k with
    | zero => intro u v; simp
    | succ k ih =>
      intro u v
      rw [pow_succ', pow_succ, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hR_adj, ih]
  have hR_pow_symm : ∀ (k : ℕ) (hk : k ≤ N) (u : EuclideanSpace ℝ (Fin N)),
      (R.symm ^ k) u = σ • (R ^ (N - k)) u := by
    intro k hk u
    have h1 : (R ^ k) (σ • (R ^ (N - k)) u) = u := by
      rw [map_smul, ← LinearEquiv.mul_apply, ← pow_add, show k + (N - k) = N by omega,
        signedCycleR_pow_N, smul_smul, hσ2, one_smul]
    have h2 : (R.symm ^ k) ((R ^ k) (σ • (R ^ (N - k)) u)) = σ • (R ^ (N - k)) u := by
      have hmul : (R.symm ^ k) * (R ^ k) = 1 := by
        have hcomm : Commute R.symm R := by ext x; simp
        rw [← hcomm.mul_pow]; have : R.symm * R = 1 := by ext x; simp
        rw [this, one_pow]
      rw [← LinearEquiv.mul_apply, hmul]; rfl
    rw [h1] at h2; exact h2
  have hβ_aeval : Polynomial.aeval R.toLinearMap ((1 + X) * (1 + C ε * X ^ a)) e0 = β := by
    simp only [map_mul, map_add, map_one, Polynomial.aeval_X, Polynomial.aeval_C, map_pow,
      Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply,
      Algebra.algebraMap_eq_smul_one, linearEquiv_toLinearMap_pow_apply, LinearEquiv.coe_coe,
      map_smul]
    rw [← LinearEquiv.mul_apply, ← pow_succ']
    rfl
  let w : EuclideanSpace ℝ (Fin N) :=
    Polynomial.aeval R.toLinearMap ((1 + C σ * X ^ (N - 1)) * (1 + C (ε * σ) * X ^ (N - a))) β
  have hN_eq_Rw : Polynomial.aeval R.toLinearMap N_poly e0 = R w := by
    have hfac : N_poly = (1 + X) * (1 + C (ε * σ) * X ^ (N - a)) * ((1 + X) * (1 + C ε * X ^ a)) := by
      dsimp only [N_poly]; ring
    rw [hfac, map_mul, Module.End.mul_apply, hβ_aeval]
    simp only [w, map_mul, map_add, map_one, Polynomial.aeval_X, Polynomial.aeval_C, map_pow,
      Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply,
      Algebra.algebraMap_eq_smul_one, linearEquiv_toLinearMap_pow_apply, LinearEquiv.coe_coe]
    have hstep : ∀ v : EuclideanSpace ℝ (Fin N), v + R v = R (v + σ • (R ^ (N - 1)) v) := fun v => by
      rw [map_add, map_smul, ← LinearEquiv.mul_apply, ← pow_succ',
        show N - 1 + 1 = N by omega, signedCycleR_pow_N, smul_smul, hσ2, one_smul, add_comm]
    rw [hstep β, hstep (ε • σ • (R ^ (N - a)) β), map_add, map_add]
  have hw_eq_C0 : w = Polynomial.aeval R.toLinearMap C0_poly e0 := by
    have hcoord : ∀ j : Fin N, inner ℝ (eucBasis j) w =
        inner ℝ (eucBasis j) (Polynomial.aeval R.toLinearMap C0_poly e0) := by
      intro j
      have hrhs : inner ℝ (eucBasis j) (Polynomial.aeval R.toLinearMap C0_poly e0) = c j.val := by
        simp only [C0_poly, map_sum, LinearMap.sum_apply, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one,
          LinearMap.smul_apply, Module.End.one_apply, linearEquiv_toLinearMap_pow_apply,
          inner_sum, real_inner_smul_right]
        have hterm : ∀ k ∈ Finset.range N,
            c k * inner ℝ (eucBasis j) ((R ^ k) e0) = if k = j.val then c k else 0 := by
          intro k hk
          have hkN : k < N := Finset.mem_range.mp hk
          rw [signedCycleR_pow_eucBasis_zero _ σ hσ k hkN, inner_eucBasis_eucBasis]
          by_cases heq : k = j.val
          · have hj : j = ⟨k, hkN⟩ := Fin.ext heq.symm; rw [if_pos hj, if_pos heq, mul_one]
          · have hj : j ≠ ⟨k, hkN⟩ := fun h => heq (congrArg Fin.val h).symm; rw [if_neg hj, if_neg heq, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr j.isLt)]
      have hlhs : inner ℝ (eucBasis j) w = c j.val := by
        have hw_symm : w = (β + R.symm β) + ε • ((R.symm ^ a) β + R.symm ((R.symm ^ a) β)) := by
          simp only [w, map_mul, map_add, map_one, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
            Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply,
            Algebra.algebraMap_eq_smul_one, linearEquiv_toLinearMap_pow_apply]
          have h1 : σ • (R ^ (N - 1)) β = R.symm β := by
            have := hR_pow_symm 1 (by omega) β; simpa using this.symm
          have h2 : σ • (R ^ (N - a)) β = (R.symm ^ a) β := (hR_pow_symm a (by omega) β).symm
          have h3 : σ • (R ^ (N - 1)) ((R.symm ^ a) β) = R.symm ((R.symm ^ a) β) := by
            have := hR_pow_symm 1 (by omega) ((R.symm ^ a) β); simpa using this.symm
          rw [h1, h2, map_smul, smul_comm σ ε, h3]
          module
        rw [hw_symm, inner_add_right, inner_add_right, real_inner_smul_right, inner_add_right,
          ← hR_adj, ← hR_pow_adj a, ← hR_adj, ← hR_pow_adj a]
        have hRj : (eucBasis j + R (eucBasis j)) +
            ε • ((R ^ a) (eucBasis j) + (R ^ a) (R (eucBasis j))) = (R ^ j.val) β := by
          rw [← signedCycleR_pow_eucBasis_zero _ σ hσ j.val j.isLt]
          simp only [β, betaCycle, map_add, map_smul]
          have hcomm1 : R ((R ^ j.val) e0) = (R ^ j.val) (R e0) := by
            rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← pow_succ', ← pow_succ]
          have hcomma : (R ^ a) ((R ^ j.val) e0) = (R ^ j.val) ((R ^ a) e0) := by
            rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← pow_add, add_comm, pow_add]
          have hcomma1 : (R ^ a) (R ((R ^ j.val) e0)) = (R ^ j.val) ((R ^ (a + 1)) e0) := by
            rw [hcomm1, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply,
              ← pow_add, ← pow_succ, ← pow_add]; congr 2; omega
          change ((R ^ j.val) e0 + R ((R ^ j.val) e0)) +
            ε • ((R ^ a) ((R ^ j.val) e0) + (R ^ a) (R ((R ^ j.val) e0))) =
            ((R ^ j.val) e0 + (R ^ j.val) (R e0)) +
            ε • ((R ^ j.val) ((R ^ a) e0) + (R ^ j.val) ((R ^ (a + 1)) e0))
          rw [hcomma1, hcomm1, hcomma]
        have hinner_eq : inner ℝ ((eucBasis j + R (eucBasis j)) +
            ε • ((R ^ a) (eucBasis j) + (R ^ a) (R (eucBasis j)))) β =
            inner ℝ (eucBasis j) β + inner ℝ (R (eucBasis j)) β +
              ε * (inner ℝ ((R ^ a) (eucBasis j)) β + inner ℝ ((R ^ a) (R (eucBasis j))) β) := by
          simp only [inner_add_left, real_inner_smul_left]
        rw [← hinner_eq, hRj, real_inner_comm]
      rw [hlhs, hrhs]
    ext j
    rw [← inner_eucBasis_left j, ← inner_eucBasis_left j, hcoord j]
  rw [hN_eq_Rw, hw_eq_C0, map_mul, Module.End.mul_apply, Polynomial.aeval_X]; rfl

/-- Step 4b–4c of Proposition 3.5(a): polynomial autocorrelation identity
`N_poly = (1 - σ X^N) (1 - (c 0 / 2) X - X^2) + X * C0_poly`. -/
private theorem signed_cycle_poly_id {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (a : ℕ) (ha1 : 1 ≤ a) (haN : a < N) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    let R := signedCycleR (by omega : 1 ≤ N) σ hσ
    let β := betaCycle hN σ hσ a ε
    let c : ℕ → ℝ := fun k => inner ℝ β ((R ^ k) β)
    let C0_poly : ℝ[X] := ∑ k ∈ Finset.range N, C (c k) * X ^ k
    let N_poly : ℝ[X] := (1 + X) ^ 2 * (1 + C ε * X ^ a) * (1 + C (ε * σ) * X ^ (N - a))
    N_poly = (1 - C σ * X ^ N) * (1 - C (c 0 / 2) * X - X ^ 2) + X * C0_poly := by
  intro R β c C0_poly N_poly
  let e0 : EuclideanSpace ℝ (Fin N) := eucBasis ⟨0, by omega⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσ_ne : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hC0_coeff : ∀ m : ℕ, C0_poly.coeff m = if m < N then c m else 0 := by
    intro m; simp [C0_poly, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hN_aeval_eq : Polynomial.aeval R.toLinearMap N_poly e0 =
      Polynomial.aeval R.toLinearMap (X * C0_poly) e0 :=
    signed_cycle_N_aeval_eq hN σ hσ a ha1 haN ε
  let D_diff : ℝ[X] := N_poly - X * C0_poly
  let M_poly : ℝ[X] := X ^ N - C σ
  have hM_monic : M_poly.Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_C hσ_ne]
    exact WithBot.coe_lt_coe.mpr (show 0 < N by omega)
  let Q_div : ℝ[X] := D_diff /ₘ M_poly
  let Rem : ℝ[X] := D_diff %ₘ M_poly
  have hdiv : Rem + M_poly * Q_div = D_diff := Polynomial.modByMonic_add_div D_diff hM_monic
  have hM_zero : Polynomial.aeval R.toLinearMap M_poly = 0 := by
    ext u
    simp only [M_poly, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, linearEquiv_toLinearMap_pow_apply, LinearMap.zero_apply]
    dsimp only [R]; rw [signedCycleR_pow_N, sub_self]
  have hRem_eval : Polynomial.aeval R.toLinearMap Rem e0 = 0 := by
    have h1 := congrArg (fun P => Polynomial.aeval R.toLinearMap P e0) hdiv
    simp only [map_add, map_mul, hM_zero, zero_mul, add_zero, D_diff, map_sub,
      LinearMap.sub_apply, hN_aeval_eq, sub_self] at h1
    exact h1
  have hRem_deg : Rem.degree < (N : WithBot ℕ) := by
    have hlt := Polynomial.degree_modByMonic_lt D_diff hM_monic
    have hdegM : M_poly.degree = (N : WithBot ℕ) := by
      rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < N)]
    rwa [hdegM] at hlt
  have hRem_zero : Rem = 0 := by
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hkN : k < N
    · have hsum : Polynomial.aeval R.toLinearMap Rem e0 =
          ∑ i ∈ Finset.range N, Rem.coeff i • (R ^ i) e0 := by
        rw [Polynomial.aeval_eq_sum_range' (n := N), LinearMap.sum_apply]
        · apply Finset.sum_congr rfl; intro i _
          rw [LinearMap.smul_apply, linearEquiv_toLinearMap_pow_apply]
        · rcases eq_or_ne Rem 0 with h0 | hne
          · rw [h0]; simp; omega
          · exact (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hRem_deg
      rw [hsum] at hRem_eval
      have hc := congrArg (fun u : EuclideanSpace ℝ (Fin N) => inner ℝ (eucBasis ⟨k, hkN⟩) u) hRem_eval
      simp only [inner_sum, real_inner_smul_right, inner_zero_right] at hc
      have hterm : ∀ i ∈ Finset.range N,
          Rem.coeff i * inner ℝ (eucBasis ⟨k, hkN⟩) ((R ^ i) e0) =
            if i = k then Rem.coeff i else 0 := by
        intro i hi
        have hiN : i < N := Finset.mem_range.mp hi
        rw [signedCycleR_pow_eucBasis_zero _ σ hσ i hiN, inner_eucBasis_eucBasis]
        by_cases heq : i = k
        · have : (⟨k, hkN⟩ : Fin N) = ⟨i, hiN⟩ := Fin.ext heq.symm; simp only [this, heq, ↓reduceIte, mul_one]
        · have : (⟨k, hkN⟩ : Fin N) ≠ ⟨i, hiN⟩ := fun h => heq (congrArg Fin.val h).symm; simp only [this, heq, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hterm] at hc
      simpa [hkN] using hc
    · exact Polynomial.coeff_eq_zero_of_degree_lt (hRem_deg.trans_le (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hkN)))
  let Q1 : ℝ[X] := -C σ * Q_div
  have hD_fac : D_diff = (1 - C σ * X ^ N) * Q1 := by
    have h1 : M_poly * Q_div = D_diff := by simpa [hRem_zero] using hdiv
    rw [← h1]
    have h2 : (1 - C σ * X ^ N) * (-C σ) = M_poly := by
      dsimp only [M_poly]
      calc (1 - C σ * X ^ N) * (-C σ) = -C σ + (C σ * C σ) * X ^ N := by ring
        _ = -C σ + C (σ * σ) * X ^ N := by rw [← map_mul]
        _ = X ^ N - C σ := by rw [hσ2, map_one, one_mul]; ring
    dsimp only [Q1]; rw [← mul_assoc, h2]
  have hN_expand : N_poly =
      (1 + C 2 * X + X ^ 2) * (1 + C ε * X ^ a + C (ε * σ) * X ^ (N - a) + C σ * X ^ N) := by
    dsimp only [N_poly]
    have hprod : (1 + C ε * X ^ a) * (1 + C (ε * σ) * X ^ (N - a)) =
        1 + C ε * X ^ a + C (ε * σ) * X ^ (N - a) + C σ * X ^ N := by
      have hε2' : C ε * C (ε * σ) = C σ := by
        rw [← map_mul]; congr 1; rw [← mul_assoc, hε2, one_mul]
      calc (1 + C ε * X ^ a) * (1 + C (ε * σ) * X ^ (N - a))
          = 1 + C ε * X ^ a + C (ε * σ) * X ^ (N - a) + (C ε * C (ε * σ)) * (X ^ a * X ^ (N - a)) := by ring
        _ = 1 + C ε * X ^ a + C (ε * σ) * X ^ (N - a) + C σ * X ^ N := by
            rw [hε2', ← pow_add, show a + (N - a) = N by omega]
    rw [mul_assoc, hprod, map_ofNat]; ring
  have hN_deg : N_poly.natDegree ≤ N + 2 := by
    rw [hN_expand]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (1 + C (2 : ℝ) * X + X ^ 2).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by
        refine (Polynomial.natDegree_mul_le).trans (by simp)))
    have h2 : (1 + C ε * X ^ a + C (ε * σ) * X ^ (N - a) + C σ * X ^ N).natDegree ≤ N := by
      have hcm : ∀ (r : ℝ) (m : ℕ), m ≤ N → (C r * X ^ m : ℝ[X]).natDegree ≤ N := fun r m hm =>
        (Polynomial.natDegree_mul_le).trans (by simp; omega)
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hcm σ N le_rfl))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hcm (ε * σ) (N - a) (by omega)))
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (hcm ε a (by omega)))
    omega
  have hXC0_deg : (X * C0_poly).natDegree ≤ N := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hC0_d : C0_poly.natDegree ≤ N - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm; rw [hC0_coeff, if_neg (by omega)]
    simp only [Polynomial.natDegree_X]; omega
  have hD_deg : D_diff.natDegree ≤ N + 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hN_deg (by omega))
  have hQ1_deg : Q1.natDegree ≤ 2 := by
    by_cases hQ0 : Q1 = 0
    · simp [hQ0]
    · have hfac_ne : (1 - C σ * X ^ N : ℝ[X]) ≠ 0 := by
        intro h0
        have hc := congrArg (fun P => P.coeff 0) h0
        simp [show (0 : ℕ) ≠ N by omega] at hc
      have hfac_deg : (1 - C σ * X ^ N : ℝ[X]).natDegree = N := by
        have h1 : (1 - C σ * X ^ N : ℝ[X]) = -(C σ * X ^ N - 1) := by ring
        rw [h1, Polynomial.natDegree_neg]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_C_mul_X_pow N σ hσ_ne
        · rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X_pow N σ hσ_ne]; omega
      have hmul_deg := Polynomial.natDegree_mul hfac_ne hQ0
      rw [← hD_fac, hfac_deg] at hmul_deg
      omega
  let a0 := Q1.coeff 0
  let a1 := Q1.coeff 1
  let a2 := Q1.coeff 2
  have hQ1_eq : Q1 = C a0 + C a1 * X + C a2 * X ^ 2 := by
    ext m
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    match m with
    | 0 => simp [a0]
    | 1 => simp [a1]
    | 2 => simp [a2]
    | k + 3 =>
      have hz : Q1.coeff (k + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hz]
  have hmul_coeff : ∀ m : ℕ, D_diff.coeff m =
      Q1.coeff m - (if N ≤ m then σ * Q1.coeff (m - N) else 0) := by
    intro m
    rw [hD_fac, sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs <;> ring
  let B2 : ℝ[X] := 1 + C ε * X ^ a + C (ε * σ) * X ^ (N - a) + C σ * X ^ N
  have hB2_coeff : ∀ k : ℕ, B2.coeff k =
      (if k = 0 then 1 else 0) + (if k = a then ε else 0) +
      (if k = N - a then ε * σ else 0) + (if k = N then σ else 0) := by
    intro k
    simp only [B2, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    split_ifs <;> ring
  have hN_coeff : ∀ m : ℕ, N_poly.coeff m =
      B2.coeff m + (if 1 ≤ m then 2 * B2.coeff (m - 1) else 0) +
      (if 2 ≤ m then B2.coeff (m - 2) else 0) := by
    intro m
    rw [hN_expand]
    change ((1 + C (2 : ℝ) * X + X ^ 2) * B2).coeff m = _
    rw [add_mul, add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    congr 1; congr 1
    cases m with
    | zero => simp
    | succ m => simp
  have hD_coeff : ∀ m : ℕ, D_diff.coeff m = N_poly.coeff m -
      (if m = 0 then 0 else if m - 1 < N then c (m - 1) else 0) := by
    intro m
    simp only [D_diff, Polynomial.coeff_sub]
    congr 1
    cases m with
    | zero => simp
    | succ m => simp [hC0_coeff]
  have ha0 : a0 = 1 := by
    have h1 := hmul_coeff 0
    rw [hD_coeff 0, hN_coeff 0, hB2_coeff 0] at h1
    simp only [show ¬ (N ≤ 0) by omega, show ¬ (1 ≤ 0) by omega, show ¬ (2 ≤ 0) by omega,
      show (0 : ℕ) ≠ a by omega, show (0 : ℕ) ≠ N - a by omega, show (0 : ℕ) ≠ N by omega,
      ↓reduceIte] at h1
    change Q1.coeff 0 = 1; linarith
  have ha2 : a2 = -1 := by
    have h1 := hmul_coeff (N + 2)
    rw [hD_coeff (N + 2), hN_coeff (N + 2), show N + 2 - 1 = N + 1 by omega,
      show N + 2 - 2 = N by omega, hB2_coeff (N + 2), hB2_coeff (N + 1), hB2_coeff N] at h1
    have hq_hi : Q1.coeff (N + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [hq_hi, show N ≤ N + 2 by omega, show N + 2 - N = 2 by omega,
      show N + 2 ≠ 0 by omega, show ¬ (N + 1 < N) by omega,
      show 1 ≤ N + 2 by omega, show 2 ≤ N + 2 by omega,
      show N + 2 ≠ a by omega, show N + 2 ≠ N - a by omega, show N + 2 ≠ N by omega,
      show N + 1 ≠ 0 by omega, show N + 1 ≠ a by omega, show N + 1 ≠ N - a by omega,
      show N + 1 ≠ N by omega, show N ≠ 0 by omega, show N ≠ a by omega,
      show N ≠ N - a by omega, ↓reduceIte] at h1
    have hmulσ : σ * (σ * Q1.coeff 2) = σ * (-σ) :=
      congrArg (σ * ·) (show σ * Q1.coeff 2 = -σ by linarith)
    have : Q1.coeff 2 = -1 := by
      have hstep1 : σ * (σ * Q1.coeff 2) = Q1.coeff 2 := by rw [← mul_assoc, hσ2, one_mul]
      have hstep2 : σ * (-σ) = -1 := by rw [mul_neg, hσ2]
      linarith
    exact this
  have ha1 : a1 = -(c 0 / 2) := by
    have hm1 := hmul_coeff 1
    rw [hD_coeff 1, hN_coeff 1, show (1 : ℕ) - 1 = 0 by decide, hB2_coeff 1, hB2_coeff 0] at hm1
    simp only [show ¬ (N ≤ 1) by omega, show (1 : ℕ) ≠ 0 by omega, show 0 < N by omega,
      show 1 ≤ (1 : ℕ) by omega, show ¬ (2 ≤ (1 : ℕ)) by omega,
      show (0 : ℕ) ≠ a by omega, show (0 : ℕ) ≠ N - a by omega, show (0 : ℕ) ≠ N by omega,
      show (1 : ℕ) ≠ N by omega, ↓reduceIte] at hm1
    have hmN1 := hmul_coeff (N + 1)
    rw [hD_coeff (N + 1), hN_coeff (N + 1), show N + 1 - 1 = N by omega,
      show N + 1 - 2 = N - 1 by omega, hB2_coeff (N + 1), hB2_coeff N, hB2_coeff (N - 1)] at hmN1
    have hq_hi : Q1.coeff (N + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [hq_hi, show N ≤ N + 1 by omega, show N + 1 - N = 1 by omega,
      show N + 1 ≠ 0 by omega, show ¬ (N < N) by omega,
      show 1 ≤ N + 1 by omega, show 2 ≤ N + 1 by omega,
      show N + 1 ≠ a by omega, show N + 1 ≠ N - a by omega, show N + 1 ≠ N by omega,
      show N ≠ 0 by omega, show N ≠ a by omega, show N ≠ N - a by omega,
      show N - 1 ≠ 0 by omega, show N - 1 ≠ N by omega, ↓reduceIte] at hmN1
    have hiff1 : (1 = a) ↔ (N - 1 = N - a) := by omega
    have hiff2 : (1 = N - a) ↔ (N - 1 = a) := by omega
    have hsym : ((if N - 1 = a then ε else 0) + (if N - 1 = N - a then ε * σ else 0)) =
        σ * ((if 1 = a then ε else 0) + (if 1 = N - a then ε * σ else 0)) := by
      simp only [← hiff1, ← hiff2]
      have hσε : σ * (ε * σ) = ε := by
        calc σ * (ε * σ) = ε * (σ * σ) := by ring
          _ = ε := by rw [hσ2, mul_one]
      split_ifs <;> (rw [mul_add]; try rw [hσε]) <;> ring
    have h1 : σ * a1 = -(2 * σ + (if N - 1 = a then ε else 0) + (if N - 1 = N - a then ε * σ else 0)) := by
      change σ * Q1.coeff 1 = _; linarith
    have h2 : a1 = (if 1 = a then ε else 0) + (if 1 = N - a then ε * σ else 0) + 2 - c 0 := by
      change Q1.coeff 1 = _; linarith
    have h3 : σ * (a1 + c 0) = -σ * a1 := by
      have : σ * (a1 + c 0) = 2 * σ + σ * ((if 1 = a then ε else 0) + (if 1 = N - a then ε * σ else 0)) := by
        rw [h2]; ring
      linarith
    have h4 : a1 + c 0 = -a1 := by
      calc a1 + c 0 = (σ * σ) * (a1 + c 0) := by rw [hσ2, one_mul]
        _ = σ * (σ * (a1 + c 0)) := by ring
        _ = σ * (-σ * a1) := by rw [h3]
        _ = -(σ * σ) * a1 := by ring
        _ = -a1 := by rw [hσ2]; ring
    linarith
  have hQ1_final : Q1 = 1 - C (c 0 / 2) * X - X ^ 2 := by
    rw [hQ1_eq, ha0, ha1, ha2, map_one, map_neg, C_neg, map_one]; ring
  rw [hQ1_final] at hD_fac
  have : D_diff + X * C0_poly = N_poly := by dsimp only [D_diff]; ring
  rw [← this, hD_fac]

/-- **Signed-cycle moment identity**:
The formal power series `W_cyc(t) = (∑_{k ≥ 0} Q_2(e, X^k e) t^k) - 1` satisfies
`(1 - t)^2 (1 - σ t^N) W_cyc(t) = (1 + t)^2 (1 + ε t^a) (1 + ε σ t^{N-a})`. -/
theorem signed_cycle_moment_series {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (a : ℕ) (ha1 : 1 ≤ a) (haN : a < N) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    let R := signedCycleR (by omega : 1 ≤ N) σ hσ
    let hR := signedCycleR_isom (by omega : 1 ≤ N) σ hσ
    let β := betaCycle hN σ hσ a ε
    let W_cyc : PowerSeries ℝ :=
      PowerSeries.mk (fun k => Q2R N (eHatR N) (((XHatR R hR β) ^ k) (eHatR N))) - 1
    let D_poly : ℝ[X] := (1 - X) ^ 2 * (1 - C σ * X ^ N)
    let N_poly : ℝ[X] := (1 + X) ^ 2 * (1 + C ε * X ^ a) * (1 + C (ε * σ) * X ^ (N - a))
    (D_poly : PowerSeries ℝ) * W_cyc = (N_poly : PowerSeries ℝ) := by
  intro R hR β W_cyc D_poly N_poly
  let c : ℕ → ℝ := fun k => inner ℝ β ((R ^ k) β)
  let q : ℕ → ℝ := fun k => Q2R N (eHatR N) (((XHatR R hR β) ^ k) (eHatR N))
  have hq_eq : ∀ k, q k = 2 + inner ℝ (betaPowR R β k) (betaPowR R β k) / 2 :=
    fun k => Q2R_eHatR_XHatR_pow R hR β k
  -- Step 1: First and second differences of `q_k`:
  have hdiff1 : ∀ k : ℕ,
      inner ℝ (betaPowR R β (k + 1)) (betaPowR R β (k + 1)) -
        inner ℝ (betaPowR R β k) (betaPowR R β k) =
      c 0 + 2 * ∑ j ∈ Finset.range k, c (j + 1) := by
    intro k
    rw [betaPowR_succ, inner_add_left, inner_add_right, inner_add_right, hR]
    have hsum : inner ℝ β (R (betaPowR R β k)) = ∑ j ∈ Finset.range k, c (j + 1) := by
      unfold betaPowR
      rw [map_sum, inner_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [← LinearEquiv.mul_apply, ← pow_succ']
    rw [real_inner_comm β (R (betaPowR R β k)), hsum]
    change inner ℝ (betaPowR R β k) (betaPowR R β k) + (∑ j ∈ Finset.range k, c (j + 1)) +
      ((∑ j ∈ Finset.range k, c (j + 1)) + inner ℝ β β) -
      inner ℝ (betaPowR R β k) (betaPowR R β k) = inner ℝ β ((R ^ 0) β) + _
    simp only [pow_zero, LinearEquiv.coe_one, id_eq]; ring
  have hc0 : c 0 = inner ℝ β β := by simp [c]
  have hb0 : betaPowR R β 0 = 0 := by simp [betaPowR]
  have hb1 : betaPowR R β 1 = β := by simp [betaPowR]
  have hq0 : q 0 = 2 := by rw [hq_eq 0, hb0, inner_zero_left]; norm_num
  have hq1 : q 1 = 2 + c 0 / 2 := by
    rw [hq_eq 1, hb1, hc0]
  have hq2 : q 2 = 2 + c 0 + c 1 := by
    have h1 := hdiff1 1
    rw [hb1, Finset.sum_range_one, zero_add, ← hc0] at h1
    rw [hq_eq 2]; linarith
  have hdiff2 : ∀ k : ℕ, 1 ≤ k → q (k + 1) - 2 * q k + q (k - 1) = c k := by
    intro k hk
    have h1 := hdiff1 k
    have h0 := hdiff1 (k - 1)
    have hsub : ∑ j ∈ Finset.range k, c (j + 1) - ∑ j ∈ Finset.range (k - 1), c (j + 1) = c k := by
      have hsplit : ∑ j ∈ Finset.range k, c (j + 1) =
          (∑ j ∈ Finset.range (k - 1), c (j + 1)) + c k := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [Finset.sum_range_succ, show k - 1 + 1 = k by omega]
      linarith
    rw [hq_eq (k + 1), hq_eq k, hq_eq (k - 1), show k - 1 + 1 = k by omega] at *
    linarith
  -- Step 2: `c` is `σ`-periodic with period `N`, so `(1 - σ X^N) * C_ser = C0_poly`:
  have hc_per : ∀ k : ℕ, c (k + N) = σ * c k := by
    intro k; dsimp only [c, R]; rw [signedCycleR_pow_add_N, real_inner_smul_right]
  let C_ser : PowerSeries ℝ := PowerSeries.mk c
  let C0_poly : ℝ[X] := ∑ k ∈ Finset.range N, C (c k) * X ^ k
  have hC0_coeff : ∀ m : ℕ, C0_poly.coeff m = if m < N then c m else 0 := by
    intro m; simp [C0_poly, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hC_rel : ((1 - C σ * X ^ N : ℝ[X]) : PowerSeries ℝ) * C_ser = (C0_poly : PowerSeries ℝ) := by
    ext m
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, sub_mul, one_mul, map_sub,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      Polynomial.coeff_coe, hC0_coeff]
    simp only [C_ser, PowerSeries.coeff_mk]
    by_cases hmN : N ≤ m
    · rw [if_pos hmN, if_neg (by omega)]
      have hcm : c m = σ * c (m - N) := by
        have hm : m = (m - N) + N := by omega
        conv_lhs => rw [hm]
        exact hc_per (m - N)
      rw [hcm]; ring
    · rw [if_neg hmN, if_pos (by omega)]; ring
  -- Step 3: `(1 - t)^2 * W_cyc = (1 - (c 0 / 2) t - t^2) + t * C_ser`:
  have hW_rel : (((1 - X) ^ 2 : ℝ[X]) : PowerSeries ℝ) * W_cyc =
      ((1 - C (c 0 / 2) * X - X ^ 2 : ℝ[X]) : PowerSeries ℝ) + PowerSeries.X * C_ser := by
    have hsq : ((1 - X) ^ 2 : ℝ[X]) = 1 - C 2 * X + X ^ 2 := by rw [map_ofNat]; ring
    have hW_coeff : ∀ m : ℕ, PowerSeries.coeff m W_cyc = if m = 0 then 1 else q m := by
      intro m
      simp only [W_cyc, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      split_ifs with h0
      · subst h0; linarith [hq0]
      · ring
    ext m
    rw [hsq, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, add_mul, sub_mul, one_mul,
      mul_assoc, map_add, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    match m with
    | 0 =>
      simp only [PowerSeries.coeff_zero_X_mul, hW_coeff, ↓reduceIte]
      norm_num
    | 1 =>
      simp only [PowerSeries.coeff_succ_X_mul, hW_coeff, C_ser, PowerSeries.coeff_mk,
        show (1 : ℕ) ≠ 0 by decide, show ¬ (2 ≤ (1 : ℕ)) by decide, show (1 : ℕ) ≠ 2 by decide,
        ↓reduceIte]
      linarith [hq1]
    | 2 =>
      simp only [PowerSeries.coeff_succ_X_mul, C_ser, PowerSeries.coeff_mk, le_rfl,
        show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, hW_coeff, show (2 : ℕ) ≠ 0 by decide,
        show (1 : ℕ) ≠ 0 by decide]
      linarith [hq1, hq2]
    | k + 3 =>
      simp only [PowerSeries.coeff_succ_X_mul, C_ser, PowerSeries.coeff_mk,
        show 2 ≤ k + 3 by omega, show (1 : ℕ) ≠ k + 3 by omega, show k + 3 ≠ 2 by omega,
        show k + 3 - 2 = k + 1 by omega, ↓reduceIte, hW_coeff, show k + 3 ≠ 0 by omega,
        show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega]
      have hd := hdiff2 (k + 2) (by omega)
      simp only [show k + 2 + 1 = k + 3 by omega, show k + 2 - 1 = k + 1 by omega] at hd
      linarith
  -- Step 4: Polynomial autocorrelation identity from `signed_cycle_poly_id`:
  have hpoly_id : N_poly = (1 - C σ * X ^ N) * (1 - C (c 0 / 2) * X - X ^ 2) + X * C0_poly :=
    signed_cycle_poly_id hN σ hσ a ha1 haN ε hε
  -- Step 5: Combine `hW_rel`, `hC_rel`, and `hpoly_id`!
  calc (D_poly : PowerSeries ℝ) * W_cyc
      = ((1 - C σ * X ^ N : ℝ[X]) : PowerSeries ℝ) *
          ((((1 - X) ^ 2 : ℝ[X]) : PowerSeries ℝ) * W_cyc) := by
        dsimp only [D_poly]
        rw [Polynomial.coe_mul, mul_comm (((1 - X) ^ 2 : ℝ[X]) : PowerSeries ℝ), mul_assoc]
    _ = ((1 - C σ * X ^ N : ℝ[X]) : PowerSeries ℝ) *
          (((1 - C (c 0 / 2) * X - X ^ 2 : ℝ[X]) : PowerSeries ℝ) + PowerSeries.X * C_ser) := by
        rw [hW_rel]
    _ = (((1 - C σ * X ^ N) * (1 - C (c 0 / 2) * X - X ^ 2) : ℝ[X]) : PowerSeries ℝ) +
          PowerSeries.X * (((1 - C σ * X ^ N : ℝ[X]) : PowerSeries ℝ) * C_ser) := by
        rw [mul_add, Polynomial.coe_mul, mul_left_comm]
    _ = ((((1 - C σ * X ^ N) * (1 - C (c 0 / 2) * X - X ^ 2) + X * C0_poly : ℝ[X])) : PowerSeries ℝ) := by
        rw [hC_rel, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_X]
    _ = (N_poly : PowerSeries ℝ) := by rw [← hpoly_id]

/-! ### 4. Orbit dimension helper and signed-cycle hemisphere model (`ε = -1`) -/

/-- For any endomorphism `R : E →ₗ[ℝ] E`, vector `v : E`, and nonzero polynomial `q : ℝ[X]`
with `q(R) v = 0`, the cyclic orbit `span {R^h v}` has dimension at most `q.natDegree` and
is annihilated by `q(R)`. -/
theorem finrank_orbit_le_and_ann {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (R : E →ₗ[ℝ] E) (v : E) (q : ℝ[X]) (hq_ne : q ≠ 0)
    (hqv : Polynomial.aeval R q v = 0) :
    (∀ u ∈ Submodule.span ℝ (Set.range fun h : ℕ => (R ^ h) v), Polynomial.aeval R q u = 0) ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun h : ℕ => (R ^ h) v)) ≤ q.natDegree := by
  let S := Submodule.span ℝ (Set.range fun h : ℕ => (R ^ h) v)
  constructor
  · intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨h, rfl⟩
      have hcomm : Polynomial.aeval R q ((R ^ h) v) = (R ^ h) (Polynomial.aeval R q v) := by
        have hpow : R ^ h = Polynomial.aeval R (X ^ h : ℝ[X]) := by simp
        have := congrArg (fun f : E →ₗ[ℝ] E => f v)
          (show Polynomial.aeval R q * R ^ h = R ^ h * Polynomial.aeval R q by
            rw [hpow, ← map_mul, mul_comm, map_mul])
        exact this
      rw [hcomm, hqv, map_zero]
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro a x _ hx; rw [map_smul, hx, smul_zero]
  · -- Show `S ≤ span {R^i v | i : Fin q.natDegree}` via Euclidean division by monic `q / lc(q)`!
    let S0 := Submodule.span ℝ (Set.range fun i : Fin q.natDegree => (R ^ i.val) v)
    let qm : ℝ[X] := C q.leadingCoeff⁻¹ * q
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hqm_monic : qm.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hlc]
    have hqm_deg : qm.natDegree = q.natDegree := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc)]
    have hqm_v : Polynomial.aeval R qm v = 0 := by
      simp [qm, hqv]
    have hle : S ≤ S0 := by
      rw [Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      have hdiv := Polynomial.modByMonic_add_div (X ^ h : ℝ[X]) hqm_monic
      let Rem := (X ^ h : ℝ[X]) %ₘ qm
      have hRem_deg : Rem.natDegree < q.natDegree ∨ Rem = 0 := by
        by_cases h0 : Rem = 0
        · exact Or.inr h0
        · left
          have hlt := Polynomial.degree_modByMonic_lt (X ^ h : ℝ[X]) hqm_monic
          rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hqm_monic.ne_zero,
            hqm_deg] at hlt
          exact WithBot.coe_lt_coe.mp hlt
      have heval : (R ^ h) v = Polynomial.aeval R Rem v := by
        have h1 := congrArg (fun P => Polynomial.aeval R P v) hdiv
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, LinearMap.add_apply,
          Module.End.mul_apply] at h1
        have h2 : Polynomial.aeval R qm (Polynomial.aeval R ((X ^ h : ℝ[X]) /ₘ qm) v) = 0 := by
          have hcomm := congrArg (fun f : E →ₗ[ℝ] E => f v)
            (show Polynomial.aeval R qm * Polynomial.aeval R ((X ^ h : ℝ[X]) /ₘ qm) =
                Polynomial.aeval R ((X ^ h : ℝ[X]) /ₘ qm) * Polynomial.aeval R qm by
              rw [← map_mul, mul_comm, map_mul])
          dsimp only at hcomm
          rw [Module.End.mul_apply, Module.End.mul_apply, hqm_v, map_zero] at hcomm
          exact hcomm
        rw [h2, add_zero] at h1
        exact h1.symm
      dsimp only
      rw [heval]
      rcases hRem_deg with hlt | h0
      · rw [Polynomial.aeval_eq_sum_range' hlt, LinearMap.sum_apply]
        refine Submodule.sum_mem _ fun i hi => ?_
        rw [LinearMap.smul_apply]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)
      · rw [h0, map_zero, LinearMap.zero_apply]; exact S0.zero_mem
    have hfin1 : Module.finrank ℝ S ≤ Module.finrank ℝ S0 := Submodule.finrank_mono hle
    have hfin2 : Module.finrank ℝ S0 ≤ q.natDegree := by
      classical
      have h1 := finrank_span_le_card (R := ℝ) (Set.range fun i : Fin q.natDegree => (R ^ i.val) v)
      have h2 : (Set.range fun i : Fin q.natDegree => (R ^ i.val) v).toFinset.card ≤ q.natDegree := by
        calc (Set.range fun i : Fin q.natDegree => (R ^ i.val) v).toFinset.card
            ≤ Fintype.card (Fin q.natDegree) := by
              rw [Set.toFinset_range]; exact Finset.card_image_le
          _ = q.natDegree := Fintype.card_fin _
      exact h1.trans (by simpa using h2)
    exact hfin1.trans hfin2

/-- Helper: finite geometric sum `z = (1 + R) ∑_{i=0}^{a-1} R^i e_0` satisfies `(1 - R) z = β` (`ε = -1`). -/
def hemisphereRawZ {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (a : ℕ) :
    EuclideanSpace ℝ (Fin N) :=
  let R := signedCycleR (by omega : 1 ≤ N) σ hσ
  let e0 : EuclideanSpace ℝ (Fin N) := eucBasis ⟨0, by omega⟩
  ∑ i ∈ Finset.range a, ((R ^ i) e0 + (R ^ (i + 1)) e0)

/-- The hemisphere center `z₀` of the signed-cycle hemisphere model: `z` when `σ = -1`, and
`z - (2 a / N) • 1_N` when `σ = +1`. -/
def hemisphereCenter {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (a : ℕ) :
    EuclideanSpace ℝ (Fin N) :=
  if σ = 1 then
    hemisphereRawZ hN σ hσ a - ((2 * (a : ℝ)) / (N : ℝ)) • onesVec N
  else
    hemisphereRawZ hN σ hσ a

theorem hemisphereCenter_diff {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (a : ℕ) :
    let R := signedCycleR (by omega : 1 ≤ N) σ hσ
    hemisphereCenter hN σ hσ a - R (hemisphereCenter hN σ hσ a) = betaCycle hN σ hσ a (-1) := by
  intro R
  let e0 : EuclideanSpace ℝ (Fin N) := eucBasis ⟨0, by omega⟩
  have hraw : hemisphereRawZ hN σ hσ a - R (hemisphereRawZ hN σ hσ a) = betaCycle hN σ hσ a (-1) := by
    have htele : ∀ (m : ℕ) (v : EuclideanSpace ℝ (Fin N)),
        (∑ i ∈ Finset.range m, (R ^ i) v) - R (∑ i ∈ Finset.range m, (R ^ i) v) =
          v - (R ^ m) v := by
      intro m v
      rw [map_sum]
      have hshift : ∑ i ∈ Finset.range m, R ((R ^ i) v) =
          ∑ i ∈ Finset.range m, (R ^ (i + 1)) v := by
        apply Finset.sum_congr rfl; intro i _; rw [pow_succ', LinearEquiv.mul_apply]
      rw [hshift]; clear hshift
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        calc (∑ i ∈ Finset.range k, (R ^ i) v + (R ^ k) v) -
              (∑ i ∈ Finset.range k, (R ^ (i + 1)) v + (R ^ (k + 1)) v)
            = ((∑ i ∈ Finset.range k, (R ^ i) v) - ∑ i ∈ Finset.range k, (R ^ (i + 1)) v) +
                ((R ^ k) v - (R ^ (k + 1)) v) := by abel
          _ = (v - (R ^ k) v) + ((R ^ k) v - (R ^ (k + 1)) v) := by rw [ih]
          _ = v - (R ^ (k + 1)) v := by abel
    have hsplit : hemisphereRawZ hN σ hσ a =
        ∑ i ∈ Finset.range a, (R ^ i) (e0 + R e0) := by
      unfold hemisphereRawZ
      apply Finset.sum_congr rfl; intro i _
      rw [map_add, ← LinearEquiv.mul_apply, ← pow_succ]
    rw [hsplit, htele a (e0 + R e0), map_add, ← LinearEquiv.mul_apply, ← pow_succ]
    simp only [betaCycle, R, e0, neg_one_smul]; abel
  unfold hemisphereCenter
  split_ifs with h1
  · subst h1
    dsimp only [R]
    rw [map_sub, map_smul, signedCycleR_onesVec]
    calc (hemisphereRawZ hN 1 hσ a - ((2 : ℝ) * (a : ℝ) / (N : ℝ)) • onesVec N) -
          (signedCycleR (by omega : 1 ≤ N) 1 hσ (hemisphereRawZ hN 1 hσ a) -
            ((2 : ℝ) * (a : ℝ) / (N : ℝ)) • onesVec N)
        = hemisphereRawZ hN 1 hσ a - signedCycleR (by omega : 1 ≤ N) 1 hσ (hemisphereRawZ hN 1 hσ a) := by abel
      _ = betaCycle hN 1 hσ a (-1) := hraw
  · exact hraw

theorem hemisphereCenter_ne_zero {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (a : ℕ) (ha1 : 1 ≤ a) (haN : a < N) :
    hemisphereCenter hN σ hσ a ≠ 0 := by
  intro h0
  have h := hemisphereCenter_diff hN σ hσ a
  dsimp only at h
  rw [h0, map_zero, sub_zero] at h
  exact betaCycle_ne_zero hN σ hσ a ha1 haN (-1) h.symm

/-- The cyclic spatial subspace `S = span {R^h z₀}` for the hemisphere model (`ε = -1`). -/
def hemisphereS {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (a : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  Submodule.span ℝ (Set.range fun h : ℕ =>
    ((signedCycleR (by omega : 1 ≤ N) σ hσ) ^ h) (hemisphereCenter hN σ hσ a))

theorem hemisphereCenter_mem_S {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (a : ℕ) :
    hemisphereCenter hN σ hσ a ∈ hemisphereS hN σ hσ a :=
  Submodule.subset_span ⟨0, by simp⟩

theorem signedCycleR_mem_hemisphereS {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (a : ℕ) {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ hemisphereS hN σ hσ a) :
    signedCycleR (by omega : 1 ≤ N) σ hσ u ∈ hemisphereS hN σ hσ a := by
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hu
  rintro _ ⟨h, rfl⟩
  exact Submodule.subset_span ⟨h + 1, by dsimp only; rw [pow_succ', LinearEquiv.mul_apply]⟩

theorem signedCycleR_symm_mem_hemisphereS {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (a : ℕ) {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ hemisphereS hN σ hσ a) :
    (signedCycleR (by omega : 1 ≤ N) σ hσ).symm u ∈ hemisphereS hN σ hσ a := by
  let R := signedCycleR (by omega : 1 ≤ N) σ hσ
  have hsymm_eq : R.symm u = σ • (R ^ (N - 1)) u := by
    have h1 : R (σ • (R ^ (N - 1)) u) = u := by
      rw [map_smul, ← LinearEquiv.mul_apply, ← pow_succ', show N - 1 + 1 = N by omega,
        signedCycleR_pow_N, smul_smul, show σ * σ = 1 by rcases hσ with h | h <;> rw [h] <;> norm_num, one_smul]
    exact (R.symm_apply_eq.mpr h1.symm)
  rw [hsymm_eq]
  apply Submodule.smul_mem
  have hpow : ∀ k, (R ^ k) u ∈ hemisphereS hN σ hσ a := by
    intro k; induction k with
    | zero => simpa using hu
    | succ k ih => rw [pow_succ', LinearEquiv.mul_apply]; exact signedCycleR_mem_hemisphereS hN σ hσ a ih
  exact hpow (N - 1)

/-- The invariant Lorentzian hemisphere subspace
`V = {(2 t + 2⟨z₀, u⟩, u, t) | u ∈ S, t ∈ ℝ}` of the hemisphere model. -/
def hemisphereV {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (a : ℕ) :
    Submodule ℝ (HatR N) where
  carrier := {x | x.2.1 ∈ hemisphereS hN σ hσ a ∧
    x.1 = 2 * x.2.2 + 2 * inner ℝ (hemisphereCenter hN σ hσ a) x.2.1}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := fun ⟨hxS, hxs⟩ ⟨hyS, hys⟩ =>
    ⟨Submodule.add_mem _ hxS hyS, by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; linarith⟩
  smul_mem' := fun c _ ⟨hxS, hxs⟩ =>
    ⟨Submodule.smul_mem _ c hxS, by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right, hxs]; ring⟩

theorem eHatR_mem_hemisphereV {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (a : ℕ) :
    eHatR N ∈ hemisphereV hN σ hσ a :=
  ⟨Submodule.zero_mem _, by simp [eHatR]⟩

theorem XHatR_mem_hemisphereV {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (a : ℕ) :
    ∀ v ∈ hemisphereV hN σ hσ a,
      XHatR (signedCycleR (by omega : 1 ≤ N) σ hσ) (signedCycleR_isom _ σ hσ)
        (betaCycle hN σ hσ a (-1)) v ∈ hemisphereV hN σ hσ a := by
  let R := signedCycleR (by omega : 1 ≤ N) σ hσ
  let hR := signedCycleR_isom (by omega : 1 ≤ N) σ hσ
  let z₀ := hemisphereCenter hN σ hσ a
  let β := betaCycle hN σ hσ a (-1)
  have hβ : β = z₀ - R z₀ := (hemisphereCenter_diff hN σ hσ a).symm
  have hβS : β ∈ hemisphereS hN σ hσ a := by
    rw [hβ]
    exact Submodule.sub_mem _ (hemisphereCenter_mem_S hN σ hσ a)
      (signedCycleR_mem_hemisphereS hN σ hσ a (hemisphereCenter_mem_S hN σ hσ a))
  intro ⟨s, u, t⟩ ⟨huS, hs⟩
  refine ⟨Submodule.add_mem _ (signedCycleR_mem_hemisphereS hN σ hσ a huS)
    (Submodule.smul_mem _ t hβS), ?_⟩
  change s + 2 * inner ℝ β (R u) + inner ℝ β β * t = 2 * t + 2 * inner ℝ z₀ (R u + t • β)
  dsimp only at hs
  rw [hs, hβ]
  simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_comm (R z₀) z₀]
  rw [hR z₀ u, hR z₀ z₀]
  ring

theorem XHatR_symm_mem_hemisphereV {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (a : ℕ) :
    ∀ v ∈ hemisphereV hN σ hσ a,
      (XHatR (signedCycleR (by omega : 1 ≤ N) σ hσ) (signedCycleR_isom _ σ hσ)
        (betaCycle hN σ hσ a (-1))).symm v ∈ hemisphereV hN σ hσ a := by
  let R := signedCycleR (by omega : 1 ≤ N) σ hσ
  let hR := signedCycleR_isom (by omega : 1 ≤ N) σ hσ
  let z₀ := hemisphereCenter hN σ hσ a
  let β := betaCycle hN σ hσ a (-1)
  have hβ : β = z₀ - R z₀ := (hemisphereCenter_diff hN σ hσ a).symm
  have hβS : β ∈ hemisphereS hN σ hσ a := by
    rw [hβ]
    exact Submodule.sub_mem _ (hemisphereCenter_mem_S hN σ hσ a)
      (signedCycleR_mem_hemisphereS hN σ hσ a (hemisphereCenter_mem_S hN σ hσ a))
  have hR_adj : ∀ x y, inner ℝ x (R.symm y) = inner ℝ (R x) y := fun x y => by
    have := hR x (R.symm y); rw [R.apply_symm_apply] at this; exact this.symm
  intro ⟨s, u, t⟩ ⟨huS, hs⟩
  refine ⟨signedCycleR_symm_mem_hemisphereS hN σ hσ a
    (Submodule.sub_mem _ huS (Submodule.smul_mem _ t hβS)), ?_⟩
  change s - 2 * inner ℝ β u + inner ℝ β β * t = 2 * t + 2 * inner ℝ z₀ (R.symm (u - t • β))
  dsimp only at hs
  rw [hs, hR_adj, hβ]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_right,
    real_inner_comm (R z₀) z₀]
  rw [hR z₀ z₀]
  ring

theorem hemisphereV_finrank {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (a : ℕ) :
    Module.finrank ℝ (hemisphereV hN σ hσ a) = Module.finrank ℝ (hemisphereS hN σ hσ a) + 1 := by
  let z₀ := hemisphereCenter hN σ hσ a
  let e : (hemisphereS hN σ hσ a × ℝ) ≃ₗ[ℝ] hemisphereV hN σ hσ a :=
    { toFun := fun p => ⟨(2 * p.2 + 2 * inner ℝ z₀ p.1.val, p.1.val, p.2), ⟨p.1.property, rfl⟩⟩
      invFun := fun v => (⟨v.val.2.1, v.property.1⟩, v.val.2.2)
      left_inv := fun ⟨⟨u, hu⟩, t⟩ => rfl
      right_inv := fun ⟨⟨s, u, t⟩, ⟨huS, hs⟩⟩ => Subtype.ext (Prod.ext hs.symm (Prod.ext rfl rfl))
      map_add' := fun p q => Subtype.ext (Prod.ext (by simp [inner_add_right]; ring) (Prod.ext rfl rfl))
      map_smul' := fun c p => Subtype.ext (Prod.ext (by simp [real_inner_smul_right]; ring) (Prod.ext rfl rfl)) }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- **Signed-cycle hemisphere core criterion**: if a nonzero polynomial `q : ℝ[X]` satisfies `q(R) z₀ = 0`,
then `((X - 1) * q)(XHatR)` annihilates ALL of `hemisphereV` and `dim hemisphereV ≤ q.natDegree + 1`! -/
theorem hemisphereV_ann_and_dim {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (a : ℕ)
    (q : ℝ[X]) (hq_ne : q ≠ 0)
    (hqz : Polynomial.aeval (signedCycleR (by omega : 1 ≤ N) σ hσ).toLinearMap q
      (hemisphereCenter hN σ hσ a) = 0) :
    (∀ v ∈ hemisphereV hN σ hσ a,
      Polynomial.aeval (XHatR (signedCycleR (by omega : 1 ≤ N) σ hσ)
        (signedCycleR_isom _ σ hσ) (betaCycle hN σ hσ a (-1))).toLinearMap
        ((X - 1) * q) v = 0) ∧
    Module.finrank ℝ (hemisphereV hN σ hσ a) ≤ q.natDegree + 1 := by
  let R := signedCycleR (by omega : 1 ≤ N) σ hσ
  let hR := signedCycleR_isom (by omega : 1 ≤ N) σ hσ
  let z₀ := hemisphereCenter hN σ hσ a
  let β := betaCycle hN σ hσ a (-1)
  let XH := XHatR R hR β
  have hβ : β = z₀ - R z₀ := (hemisphereCenter_diff hN σ hσ a).symm
  obtain ⟨hqS, hS_dim⟩ := finrank_orbit_le_and_ann R.toLinearMap z₀ q hq_ne hqz
  have hS_eq : Submodule.span ℝ (Set.range fun h : ℕ => (R.toLinearMap ^ h) z₀) = hemisphereS hN σ hσ a := by
    congr 1; ext x; simp [linearEquiv_toLinearMap_pow_apply, R, z₀]
  rw [hS_eq] at hqS hS_dim
  constructor
  · -- Split `v = t • v_fix + lift(u - t • z₀)` where `XH v_fix = v_fix` and `XH (lift w) = lift (R w)`!
    let v_fix : HatR N := (2 + 2 * inner ℝ z₀ z₀, z₀, 1)
    have hv_fix : XH v_fix = v_fix := by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · change 2 + 2 * inner ℝ z₀ z₀ + 2 * inner ℝ β (R z₀) + inner ℝ β β * 1 =
          2 + 2 * inner ℝ z₀ z₀
        rw [hβ]
        simp only [inner_sub_left, inner_sub_right, real_inner_comm (R z₀) z₀]
        rw [hR z₀ z₀]; ring
      · change R z₀ + (1 : ℝ) • β = z₀; rw [one_smul, hβ]; abel
    let lift : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] HatR N :=
      { toFun := fun w => (2 * inner ℝ z₀ w, w, 0)
        map_add' := fun u w => Prod.ext (by simp [inner_add_right]; ring) (Prod.ext rfl (by simp))
        map_smul' := fun c w => Prod.ext (by simp [real_inner_smul_right]; ring) (Prod.ext rfl (by simp)) }
    have hlift_X : ∀ w, XH (lift w) = lift (R w) := fun w => by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · change 2 * inner ℝ z₀ w + 2 * inner ℝ β (R w) + inner ℝ β β * 0 = 2 * inner ℝ z₀ (R w)
        rw [hβ, inner_sub_left, hR]; ring
      · change R w + (0 : ℝ) • β = R w; simp
    have hlift_poly : ∀ (P : ℝ[X]) (w : EuclideanSpace ℝ (Fin N)),
        Polynomial.aeval XH.toLinearMap P (lift w) = lift (Polynomial.aeval R.toLinearMap P w) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p1 p2 hp1 hp2 => intro w; simp [map_add, hp1, hp2]
      | monomial k r =>
        intro w
        have hpow : ∀ n u, (XH.toLinearMap ^ n) (lift u) = lift ((R.toLinearMap ^ n) u) := by
          intro n; induction n with
          | zero => intro u; rfl
          | succ n ih =>
            intro u
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih,
              LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, hlift_X]
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
          LinearMap.smul_apply, Module.End.one_apply, hpow, map_smul]
    intro ⟨s, u, t⟩ ⟨huS, hs⟩
    dsimp only at hs
    have hdecomp : ((s, u, t) : HatR N) = t • v_fix + lift (u - t • z₀) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change s = t * (2 + 2 * inner ℝ z₀ z₀) + 2 * inner ℝ z₀ (u - t • z₀)
        rw [hs, inner_sub_right, real_inner_smul_right]; ring
      · change u = t • z₀ + (u - t • z₀); abel
      · change t = t * 1 + 0; ring
    rw [hdecomp, map_add, map_smul]
    have h1 : Polynomial.aeval XH.toLinearMap ((X - 1) * q) v_fix = 0 := by
      rw [mul_comm, map_mul, Module.End.mul_apply]
      have hX1 : Polynomial.aeval XH.toLinearMap (X - 1 : ℝ[X]) v_fix = 0 := by
        simp [hv_fix]
      rw [hX1, map_zero]
    have h2 : Polynomial.aeval XH.toLinearMap ((X - 1) * q) (lift (u - t • z₀)) = 0 := by
      rw [map_mul, Module.End.mul_apply, hlift_poly,
        hqS (u - t • z₀) (Submodule.sub_mem _ huS (Submodule.smul_mem _ t (hemisphereCenter_mem_S hN σ hσ a))),
        map_zero, map_zero]
    rw [h1, h2, smul_zero, add_zero]
  · rw [hemisphereV_finrank]; omega

/-- Unified driver for all `ε = -1` (hemisphere) signed-cycle realizations:
- Gives `(Lorentzian, 2 < |δ|, ZariskiDense)` for ALL odd `T.d ≥ 5`;
- Gives `CompanionCoordinates.Thin` for ALL odd `T.d ≥ 11` via `DN_coxeterStarData` +
  `star_witness_hemisphere` + `ambient_dimension_witness`! -/
theorem hemisphere_model_results {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (a : ℕ) (ha1 : 1 ≤ a) (haN : a < N)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d)
    (huc : T.UnitCircle)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (qX : ℝ[X]) (hqX_ne : qX ≠ 0) (hqX_deg : qX.natDegree + 1 ≤ T.d)
    (hdelta_eq : T.delta = -((X - 1) * qX) ∨ T.delta = (X - 1) * qX)
    (hqz : Polynomial.aeval (signedCycleR (by omega : 1 ≤ N) σ hσ).toLinearMap qX
      (hemisphereCenter hN σ hσ a) = 0)
    (hpoly_W : ((1 - X) ^ 2 * (1 - C σ * X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
      ((1 + X) ^ 2 * (1 - X ^ a) * (1 - C σ * X ^ (N - a))) * T.delta) :
    (T.Lorentzian ∧
      2 < |T.traceDifference| ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ) ∧
    (11 ≤ T.d → HGM.CompanionCoordinates.Thin T P Q hP hQ) := by
  let R := signedCycleR (by omega : 1 ≤ N) σ hσ
  let hR := signedCycleR_isom (by omega : 1 ≤ N) σ hσ
  let β := betaCycle hN σ hσ a (-1)
  let V := hemisphereV hN σ hσ a
  have hβ_ne : β ≠ 0 := betaCycle_ne_zero hN σ hσ a ha1 haN (-1)
  obtain ⟨hann0, hV_dim0⟩ := hemisphereV_ann_and_dim hN σ hσ a qX hqX_ne hqz
  have hann : ∀ v ∈ V, Polynomial.aeval (XHatR R hR β).toLinearMap T.delta v = 0 := by
    intro v hv
    rcases hdelta_eq with h1 | h2
    · rw [h1, map_neg, LinearMap.neg_apply, hann0 v hv, neg_zero]
    · rw [h2]; exact hann0 v hv
  have hV_dim : Module.finrank ℝ V ≤ T.d := hV_dim0.trans hqX_deg
  have hmom : ∀ k : ℕ, Q2R N (eHatR N) (((XHatR R hR β) ^ k) (eHatR N)) =
      PowerSeries.coeff k (1 + T.functionSeries) := by
    have hser := signed_cycle_moment_series hN σ hσ a ha1 haN (-1) (Or.inr rfl)
    have hN_eq : ((1 + X) ^ 2 * (1 + C (-1 : ℝ) * X ^ a) * (1 + C ((-1 : ℝ) * σ) * X ^ (N - a))) =
        ((1 + X) ^ 2 * (1 - X ^ a) * (1 - C σ * X ^ (N - a)) : ℝ[X]) := by
      simp only [map_neg, map_one, neg_mul, one_mul]; ring
    rw [hN_eq] at hser
    have hD0 : (((1 - X) ^ 2 * (1 - C σ * X ^ N) : ℝ[X])).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [zero_pow (show N ≠ 0 by omega)]
    have hW_eq := functionSeries_eq_of_poly_mul T hodd _ _ _ hD0 hser hpoly_W
    intro k
    have hc := congrArg (PowerSeries.coeff k) (congrArg (1 + ·) hW_eq)
    simpa only [add_sub_cancel, PowerSeries.coeff_mk] using hc
  obtain ⟨hLor, hδ, hdense, hV_eq, _⟩ :=
    realization_lorentzian_zariski_dense T hadm hodd R hR β hβ_ne V
      (eHatR_mem_hemisphereV hN σ hσ a) (XHatR_mem_hemisphereV hN σ hσ a)
      (XHatR_symm_mem_hemisphereV hN σ hσ a) hann hmom hV_dim
  refine ⟨⟨hLor, hδ, hdense⟩, fun hd11 => ?_⟩
  -- For `T.d ≥ 11`, `dim S = T.d - 1 ≥ 10`, so `dim (S ∩ z₀^⊥) ≥ 9`!
  let S := hemisphereS hN σ hσ a
  let z₀ := hemisphereCenter hN σ hσ a
  have hS_dim : Module.finrank ℝ S = T.d - 1 := by
    have h1 : Module.finrank ℝ V = Module.finrank ℝ S + 1 := hemisphereV_finrank hN σ hσ a
    omega
  let T_sub : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    S ⊓ LinearMap.ker (innerSL ℝ z₀).toLinearMap
  have hT_dim : 9 ≤ Module.finrank ℝ T_sub := by
    let f : S →ₗ[ℝ] ℝ := (innerSL ℝ z₀).toLinearMap.comp S.subtype
    have hker_eq : (LinearMap.ker f).map S.subtype = T_sub := by
      ext u
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
        T_sub, Submodule.mem_inf]
      constructor
      · rintro ⟨⟨v, hvS⟩, hfv, rfl⟩; exact ⟨hvS, hfv⟩
      · rintro ⟨huS, hfu⟩; exact ⟨⟨u, huS⟩, hfu, rfl⟩
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    have hrange_le : Module.finrank ℝ (LinearMap.range f) ≤ 1 :=
      (Submodule.finrank_le _).trans (by simp)
    have hker_dim : Module.finrank ℝ T_sub = Module.finrank ℝ (LinearMap.ker f) := by
      rw [← hker_eq, Submodule.finrank_map_subtype_eq]
    omega
  obtain ⟨y, hyT, hyK, hy2⟩ := ambient_dimension_witness T_sub hT_dim
  have hyS : y ∈ S := hyT.1
  have hy_ort : inner ℝ z₀ y = 0 := hyT.2
  obtain ⟨y'', hy''S, hy''_int, hy''_2, hy''_hemi⟩ :=
    star_witness_hemisphere (hemisphereCenter_mem_S hN σ hσ a)
      (hemisphereCenter_ne_zero hN σ hσ a ha1 haN)
      (DN_K_scale (N := N)) (DN_K_convex N).interior (DN_zero_mem_interior N)
      hyS hy_ort hyK hy2
  have huStar_V : bdryHat y'' ∈ V := ⟨hy''S, by change inner ℝ y'' y'' = 2 * 1 + 2 * inner ℝ z₀ y''; linarith⟩
  have huStar_star : bdryHat y'' ∈ (DN_coxeterStarData hN).C_star :=
    bdryHat_mem_DN_C_star hy''_int hy''_2
  exact (star_restriction_thin T hadm hodd hd5 huc P Q hP hQ R hR β hβ_ne V
    (eHatR_mem_hemisphereV hN σ hσ a) (XHatR_mem_hemisphereV hN σ hσ a)
    (XHatR_symm_mem_hemisphereV hN σ hσ a) hann hmom
    (DN_coxeterStarData hN) (hyperoctGroup N) (hyperoctGroup_finite N)
    (fun h hh δ hδ => hyperoctGroup_normalizes_DN_Δ hN hh hδ)
    (fun h hh x hx => hyperoctGroup_preserves_DN_C_star hh hx)
    (fun h hh x hx => hyperoctGroup_preserves_futureTimelike hh x hx)
    (XHatR_betaCycle_mem_DN_ext hN σ hσ a ha1 haN (-1) (Or.inr rfl))
    (JHatR_mem_DN_ext hN)
    (bdryHat y'') huStar_V huStar_star (bdryHat_null y'') (bdryHat_ne_zero y'')
    (bdryHat_eHatR_nonneg y'') hV_dim).2.2

/-! ### 5. Signed-cycle unipotent vertical model (`σ = ε = +1`) -/

/-- The cyclic spatial subspace `S = span {R^h β}` for the vertical model (`σ = ε = +1`). -/
def verticalS {N : ℕ} (hN : 3 ≤ N) (a : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  Submodule.span ℝ (Set.range fun h : ℕ =>
    ((signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)) ^ h)
      (betaCycle hN 1 (Or.inl rfl) a 1))

theorem betaCycle_mem_verticalS {N : ℕ} (hN : 3 ≤ N) (a : ℕ) :
    betaCycle hN 1 (Or.inl rfl) a 1 ∈ verticalS hN a :=
  Submodule.subset_span ⟨0, by simp⟩

theorem signedCycleR_mem_verticalS {N : ℕ} (hN : 3 ≤ N) (a : ℕ)
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ verticalS hN a) :
    signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl) u ∈ verticalS hN a := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hu
  rintro _ ⟨h, rfl⟩
  exact Submodule.subset_span ⟨h + 1, by dsimp only; rw [pow_succ', LinearEquiv.mul_apply]⟩

theorem signedCycleR_symm_mem_verticalS {N : ℕ} (hN : 3 ≤ N) (a : ℕ)
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ verticalS hN a) :
    (signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)).symm u ∈ verticalS hN a := by
  let R := signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)
  have hsymm_eq : R.symm u = (R ^ (N - 1)) u := by
    have h1 : R ((R ^ (N - 1)) u) = u := by
      rw [← LinearEquiv.mul_apply, ← pow_succ', show N - 1 + 1 = N by omega,
        signedCycleR_pow_N, one_smul]
    exact R.symm_apply_eq.mpr h1.symm
  rw [hsymm_eq]
  have hpow : ∀ k, (R ^ k) u ∈ verticalS hN a := by
    intro k; induction k with
    | zero => simpa using hu
    | succ k ih => rw [pow_succ', LinearEquiv.mul_apply]; exact signedCycleR_mem_verticalS hN a ih
  exact hpow (N - 1)

/-- `⟨β, 1_N⟩ = 4` when `σ = ε = +1`. -/
theorem inner_betaCycle_onesVec {N : ℕ} (hN : 3 ≤ N) (a : ℕ) :
    inner ℝ (betaCycle hN 1 (Or.inl rfl) a 1) (onesVec N) = 4 := by
  let R := signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)
  let hR := signedCycleR_isom (by omega : 1 ≤ N) 1 (Or.inl rfl)
  have hR_pow_isom : ∀ k u v, inner ℝ ((R ^ k) u) ((R ^ k) v) = inner ℝ u v := by
    intro k; induction k with
    | zero => intro u v; simp
    | succ k ih => intro u v; rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, hR, ih]
  have hone : ∀ k, inner ℝ ((R ^ k) (eucBasis ⟨0, by omega⟩)) (onesVec N) = 1 := fun k => by
    rw [← signedCycleR_pow_onesVec (by omega : 1 ≤ N) k, hR_pow_isom, inner_eucBasis_left, onesVec_ofLp]
  simp only [betaCycle, one_smul, inner_add_left]
  have h0 : inner ℝ (eucBasis ⟨0, by omega⟩) (onesVec N) = 1 := by simpa using hone 0
  have h1 : inner ℝ (R (eucBasis ⟨0, by omega⟩)) (onesVec N) = 1 := by simpa using hone 1
  rw [h0, h1, hone a, hone (a + 1)]; norm_num

/-- `1_N ∈ verticalS hN a` because `∑_{h < N} R^h β = 4 • 1_N`. -/
theorem onesVec_mem_verticalS {N : ℕ} (hN : 3 ≤ N) (a : ℕ) :
    onesVec N ∈ verticalS hN a := by
  have hsum := signedCycleR_sum_orbit_eq_inner_onesVec (by omega : 1 ≤ N)
    (betaCycle hN 1 (Or.inl rfl) a 1)
  rw [inner_betaCycle_onesVec] at hsum
  have hmem : (4 : ℝ) • onesVec N ∈ verticalS hN a := by
    rw [← hsum]
    exact Submodule.sum_mem _ fun h _ => Submodule.subset_span ⟨h, rfl⟩
  have h1 : onesVec N = (4⁻¹ : ℝ) • ((4 : ℝ) • onesVec N) := by rw [smul_smul]; norm_num
  rw [h1]; exact Submodule.smul_mem _ _ hmem

/-- Projected vector `β' = β - (4 / N) • 1_N ∈ 1_N^⊥` of the vertical model. -/
def verticalBetaPrime {N : ℕ} (hN : 3 ≤ N) (a : ℕ) : EuclideanSpace ℝ (Fin N) :=
  betaCycle hN 1 (Or.inl rfl) a 1 - (4 / (N : ℝ)) • onesVec N

theorem inner_verticalBetaPrime_onesVec {N : ℕ} (hN : 3 ≤ N) (a : ℕ) :
    inner ℝ (verticalBetaPrime hN a) (onesVec N) = 0 := by
  unfold verticalBetaPrime
  rw [inner_sub_left, real_inner_smul_left, inner_betaCycle_onesVec, inner_onesVec_self]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]; ring

/-- The invariant vertical Lorentzian subspace `V = ℝ × verticalS × ℝ` of the vertical model. -/
def verticalV {N : ℕ} (hN : 3 ≤ N) (a : ℕ) : Submodule ℝ (HatR N) where
  carrier := {x | x.2.1 ∈ verticalS hN a}
  zero_mem' := by change (0 : EuclideanSpace ℝ (Fin N)) ∈ verticalS hN a; exact Submodule.zero_mem _
  add_mem' := fun hx hy => by change _ + _ ∈ verticalS hN a; exact Submodule.add_mem _ hx hy
  smul_mem' := fun c _ hx => by change c • _ ∈ verticalS hN a; exact Submodule.smul_mem _ c hx

@[simp] theorem mem_verticalV {N : ℕ} (hN : 3 ≤ N) (a : ℕ) (x : HatR N) :
    x ∈ verticalV hN a ↔ x.2.1 ∈ verticalS hN a := Iff.rfl

theorem eHatR_mem_verticalV {N : ℕ} (hN : 3 ≤ N) (a : ℕ) : eHatR N ∈ verticalV hN a := by
  rw [mem_verticalV]; exact Submodule.zero_mem _

theorem XHatR_mem_verticalV {N : ℕ} (hN : 3 ≤ N) (a : ℕ) :
    ∀ v ∈ verticalV hN a,
      XHatR (signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)) (signedCycleR_isom _ 1 (Or.inl rfl))
        (betaCycle hN 1 (Or.inl rfl) a 1) v ∈ verticalV hN a := by
  intro ⟨s, u, t⟩ huS
  rw [mem_verticalV] at huS ⊢
  exact Submodule.add_mem _ (signedCycleR_mem_verticalS hN a huS)
    (Submodule.smul_mem _ t (betaCycle_mem_verticalS hN a))

theorem XHatR_symm_mem_verticalV {N : ℕ} (hN : 3 ≤ N) (a : ℕ) :
    ∀ v ∈ verticalV hN a,
      (XHatR (signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)) (signedCycleR_isom _ 1 (Or.inl rfl))
        (betaCycle hN 1 (Or.inl rfl) a 1)).symm v ∈ verticalV hN a := by
  intro ⟨s, u, t⟩ huS
  rw [mem_verticalV] at huS ⊢
  exact signedCycleR_symm_mem_verticalS hN a
    (Submodule.sub_mem _ huS (Submodule.smul_mem _ t (betaCycle_mem_verticalS hN a)))

theorem verticalV_finrank {N : ℕ} (hN : 3 ≤ N) (a : ℕ) :
    Module.finrank ℝ (verticalV hN a) = Module.finrank ℝ (verticalS hN a) + 2 := by
  let e : (ℝ × verticalS hN a × ℝ) ≃ₗ[ℝ] verticalV hN a :=
    { toFun := fun p => ⟨(p.1, p.2.1.val, p.2.2), (mem_verticalV hN a _).mpr p.2.1.property⟩
      invFun := fun v => (v.val.1, ⟨v.val.2.1, (mem_verticalV hN a _).mp v.property⟩, v.val.2.2)
      left_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  omega

/-- **Signed-cycle vertical core criterion**: if a nonzero polynomial `q : ℝ[X]` satisfies `q(R) β' = 0`,
then `((X - 1)^3 * q)(XHatR)` annihilates ALL of `verticalV` and `dim verticalV ≤ q.natDegree + 3`! -/
theorem verticalV_ann_and_dim {N : ℕ} (hN : 3 ≤ N) (a : ℕ)
    (q : ℝ[X]) (hq_ne : q ≠ 0)
    (hqβ' : Polynomial.aeval (signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)).toLinearMap q
      (verticalBetaPrime hN a) = 0) :
    (∀ v ∈ verticalV hN a,
      Polynomial.aeval (XHatR (signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl))
        (signedCycleR_isom _ 1 (Or.inl rfl)) (betaCycle hN 1 (Or.inl rfl) a 1)).toLinearMap
        ((X - 1) ^ 3 * q) v = 0) ∧
    Module.finrank ℝ (verticalV hN a) ≤ q.natDegree + 3 := by
  let R := signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)
  let hR := signedCycleR_isom (by omega : 1 ≤ N) 1 (Or.inl rfl)
  let β := betaCycle hN 1 (Or.inl rfl) a 1
  let β' := verticalBetaPrime hN a
  let XH := XHatR R hR β
  let S' := Submodule.span ℝ (Set.range fun h : ℕ => (R ^ h) β')
  obtain ⟨hqS', hS'_dim⟩ := finrank_orbit_le_and_ann R.toLinearMap β' q hq_ne hqβ'
  have hS'_eq : Submodule.span ℝ (Set.range fun h : ℕ => (R.toLinearMap ^ h) β') = S' := by
    congr 1; ext x; simp [linearEquiv_toLinearMap_pow_apply]
  rw [hS'_eq] at hqS' hS'_dim
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- `S = ℝ • 1_N + S'`, so `dim S ≤ dim S' + 1`!
  have hS_le : verticalS hN a ≤ Submodule.span ℝ {onesVec N} ⊔ S' := by
    rw [verticalS, Submodule.span_le]
    rintro _ ⟨h, rfl⟩
    have hβ_eq : β = (4 / (N : ℝ)) • onesVec N + β' := by dsimp [β', verticalBetaPrime]; abel
    change (R ^ h) β ∈ _
    rw [hβ_eq, map_add, map_smul, signedCycleR_pow_onesVec]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨h, rfl⟩))
  -- Every `u ∈ S'` satisfies `⟨u, 1_N⟩ = 0`:
  have hS'_orth : ∀ u ∈ S', inner ℝ u (onesVec N) = 0 := by
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx => by rw [real_inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨h, rfl⟩
    have hR_pow_isom : ∀ k x y, inner ℝ ((R ^ k) x) ((R ^ k) y) = inner ℝ x y := by
      intro k; induction k with
      | zero => intro x y; simp
      | succ k ih => intro x y; rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, hR, ih]
    rw [← signedCycleR_pow_onesVec (by omega : 1 ≤ N) h, hR_pow_isom,
      inner_verticalBetaPrime_onesVec]
  -- Explicit `w' ∈ S'` with `(1 - R) w' = β'`!
  let w' : EuclideanSpace ℝ (Fin N) :=
    -(1 / (N : ℝ)) • ∑ m ∈ Finset.range N, (m : ℝ) • (R ^ m) β'
  have hw'_S' : w' ∈ S' :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩))
  have hw'_diff : w' - R w' = β' := by
    have hsum0 : ∑ m ∈ Finset.range N, (R ^ m) β' = 0 := by
      rw [signedCycleR_sum_orbit_eq_inner_onesVec, inner_verticalBetaPrime_onesVec, zero_smul]
    have hdiff_sum : (∑ m ∈ Finset.range N, (m : ℝ) • (R ^ m) β') -
        R (∑ m ∈ Finset.range N, (m : ℝ) • (R ^ m) β') = -(N : ℝ) • β' := by
      rw [map_sum]
      have hR_sum : ∑ m ∈ Finset.range N, R ((m : ℝ) • (R ^ m) β') =
          ∑ m ∈ Finset.range N, (m : ℝ) • (R ^ (m + 1)) β' := by
        apply Finset.sum_congr rfl; intro m _
        rw [map_smul, ← LinearEquiv.mul_apply, ← pow_succ']
      rw [hR_sum]
      -- Shift index on LHS (`m = 0` contributes `0`) and peel `m = N - 1` off RHS!
      have hrange : Finset.range N = Finset.range ((N - 1) + 1) := by congr 1; omega
      have hLHS : ∑ m ∈ Finset.range N, (m : ℝ) • (R ^ m) β' =
          ∑ k ∈ Finset.range (N - 1), ((k + 1 : ℕ) : ℝ) • (R ^ (k + 1)) β' := by
        rw [hrange, Finset.sum_range_succ']; simp
      have hRHS : ∑ m ∈ Finset.range N, (m : ℝ) • (R ^ (m + 1)) β' =
          (∑ k ∈ Finset.range (N - 1), (k : ℝ) • (R ^ (k + 1)) β') +
          ((N - 1 : ℕ) : ℝ) • β' := by
        rw [hrange, Finset.sum_range_succ,
          show N - 1 + 1 = N by omega, signedCycleR_pow_N, one_smul]
      rw [hLHS, hRHS]
      have hsub1 : (∑ k ∈ Finset.range (N - 1), ((k + 1 : ℕ) : ℝ) • (R ^ (k + 1)) β') -
          (∑ k ∈ Finset.range (N - 1), (k : ℝ) • (R ^ (k + 1)) β') =
          ∑ k ∈ Finset.range (N - 1), (R ^ (k + 1)) β' := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
      have hsum_tail : ∑ k ∈ Finset.range (N - 1), (R ^ (k + 1)) β' = -β' := by
        have h1 : β' + ∑ k ∈ Finset.range (N - 1), (R ^ (k + 1)) β' = 0 := by
          rw [← hsum0, hrange, Finset.sum_range_succ']; simp [add_comm]
        exact eq_neg_of_add_eq_zero_right h1
      calc (∑ k ∈ Finset.range (N - 1), ((k + 1 : ℕ) : ℝ) • (R ^ (k + 1)) β') -
            ((∑ k ∈ Finset.range (N - 1), (k : ℝ) • (R ^ (k + 1)) β') + ((N - 1 : ℕ) : ℝ) • β')
          = ((∑ k ∈ Finset.range (N - 1), ((k + 1 : ℕ) : ℝ) • (R ^ (k + 1)) β') -
              ∑ k ∈ Finset.range (N - 1), (k : ℝ) • (R ^ (k + 1)) β') - ((N - 1 : ℕ) : ℝ) • β' := by abel
        _ = -β' - ((N - 1 : ℕ) : ℝ) • β' := by rw [hsub1, hsum_tail]
        _ = -(N : ℝ) • β' := by
            rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; module
    change -(1 / (N : ℝ)) • _ - R (-(1 / (N : ℝ)) • _) = β'
    rw [map_smul, ← smul_sub, hdiff_sum, smul_smul]
    have : -(1 / (N : ℝ)) * -(N : ℝ) = 1 := by field_simp [hN_ne]
    rw [this, one_smul]
  constructor
  · -- Show `(X - 1)^3` kills `w1 = (1, 0, 0)`, `w2 = (0, 1_N, 0)`, `w3 = (0, w', 1)`
    -- and `q(X)` kills `lift(u) = (2⟨w', u⟩, u, 0)` for `u ∈ S'`!
    let w1 : HatR N := (1, 0, 0)
    let w2 : HatR N := (0, onesVec N, 0)
    let w3 : HatR N := (0, w', 1)
    have hX_w1 : Polynomial.aeval XH.toLinearMap (X - 1 : ℝ[X]) w1 = 0 := by
      simp only [map_sub, Polynomial.aeval_X, map_one, LinearMap.sub_apply, Module.End.one_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (1 + 2 * inner ℝ β (R 0) + inner ℝ β β * 0) - 1 = 0; simp
      · change (R 0 + (0 : ℝ) • β) - 0 = 0; simp
      · change (0 : ℝ) - 0 = 0; simp
    have hX_w2 : Polynomial.aeval XH.toLinearMap (X - 1 : ℝ[X]) w2 = (8 : ℝ) • w1 := by
      simp only [map_sub, Polynomial.aeval_X, map_one, LinearMap.sub_apply, Module.End.one_apply,
        LinearEquiv.coe_coe]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (0 + 2 * inner ℝ β (R (onesVec N)) + inner ℝ β β * 0) - 0 = 8 * 1
        rw [signedCycleR_onesVec, inner_betaCycle_onesVec]; ring
      · simp only [w1, w2, XH, XHatR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, zero_smul, add_zero, smul_zero]
        dsimp only [R]; rw [signedCycleR_onesVec, sub_self]
      · simp only [w1, w2, XH, XHatR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Prod.snd_sub, Prod.smul_snd, smul_zero, sub_self]
    have hX_w3 : Polynomial.aeval XH.toLinearMap (X - 1 : ℝ[X]) w3 =
        (2 * inner ℝ β (R w') + inner ℝ β β) • w1 + (4 / (N : ℝ)) • w2 := by
      simp only [map_sub, Polynomial.aeval_X, map_one, LinearMap.sub_apply, Module.End.one_apply,
        LinearEquiv.coe_coe]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (0 + 2 * inner ℝ β (R w') + inner ℝ β β * 1) - 0 =
          (2 * inner ℝ β (R w') + inner ℝ β β) * 1 + (4 / (N : ℝ)) * 0; ring
      · simp only [w1, w2, w3, XH, XHatR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Prod.snd_sub, Prod.fst_sub, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
          smul_zero, zero_add, one_smul]
        have hβ_eq : β = (4 / (N : ℝ)) • onesVec N + (w' - R w') := by
          rw [hw'_diff]; dsimp [β', verticalBetaPrime]; abel
        change R w' + β - w' = (4 / (N : ℝ)) • onesVec N
        rw [hβ_eq]; abel
      · simp only [w1, w2, w3, XH, XHatR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, sub_self]
    have hcube : ∀ v ∈ ({w1, w2, w3} : Set (HatR N)),
        Polynomial.aeval XH.toLinearMap ((X - 1) ^ 3 : ℝ[X]) v = 0 := by
      intro v hv
      have hpow3 : ((X - 1 : ℝ[X]) ^ 3) = (X - 1) * ((X - 1) * (X - 1)) := by ring
      rw [hpow3, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
      rcases hv with rfl | rfl | rfl
      · rw [hX_w1, map_zero, map_zero]
      · rw [hX_w2, map_smul, hX_w1, smul_zero, map_zero]
      · rw [hX_w3, map_add, map_smul, hX_w1, smul_zero, zero_add, map_smul, hX_w2,
          map_smul, map_smul, hX_w1, smul_zero, smul_zero]
    let lift : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] HatR N :=
      { toFun := fun u => (2 * inner ℝ w' u, u, 0)
        map_add' := fun u1 u2 => Prod.ext (by simp [inner_add_right]; ring) (Prod.ext rfl (by simp))
        map_smul' := fun c u => Prod.ext (by simp [real_inner_smul_right]; ring) (Prod.ext rfl (by simp)) }
    have hlift_X : ∀ u ∈ S', XH (lift u) = lift (R u) := by
      intro u hu
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · change 2 * inner ℝ w' u + 2 * inner ℝ β (R u) + inner ℝ β β * 0 = 2 * inner ℝ w' (R u)
        have hβ_eq : β = (4 / (N : ℝ)) • onesVec N + (w' - R w') := by
          rw [hw'_diff]; dsimp [β', verticalBetaPrime]; abel
        have hRu_orth : inner ℝ (onesVec N) (R u) = 0 := by
          rw [real_inner_comm, ← signedCycleR_onesVec (by omega : 1 ≤ N), hR, hS'_orth u hu]
        rw [hβ_eq, inner_add_left, real_inner_smul_left (onesVec N) (R u) (4 / (N : ℝ)),
          hRu_orth, inner_sub_left, hR w' u]; ring
      · change R u + (0 : ℝ) • β = R u; simp
    have hlift_S'_R : ∀ u ∈ S', R u ∈ S' := by
      intro u hu
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hu
      rintro _ ⟨h, rfl⟩
      exact Submodule.subset_span ⟨h + 1, by dsimp only; rw [pow_succ', LinearEquiv.mul_apply]⟩
    have hlift_poly : ∀ (P : ℝ[X]) (u : EuclideanSpace ℝ (Fin N)), u ∈ S' →
        Polynomial.aeval XH.toLinearMap P (lift u) = lift (Polynomial.aeval R.toLinearMap P u) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p1 p2 hp1 hp2 => intro u hu; simp [map_add, hp1 u hu, hp2 u hu]
      | monomial k r =>
        intro u hu
        have hpow : ∀ n x, x ∈ S' → (XH.toLinearMap ^ n) (lift x) = lift ((R.toLinearMap ^ n) x) := by
          intro n; induction n with
          | zero => intro x _; rfl
          | succ n ih =>
            intro x hx
            have hRn : (R.toLinearMap ^ n) x ∈ S' := by
              clear ih
              induction n with
              | zero => simpa using hx
              | succ m ihm => rw [pow_succ', Module.End.mul_apply]; exact hlift_S'_R _ ihm
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih x hx,
              LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, hlift_X _ hRn]
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
          LinearMap.smul_apply, Module.End.one_apply, hpow k u hu, map_smul]
    intro ⟨s, u, t⟩ huS
    rw [mem_verticalV] at huS
    -- Decompose `u = α • 1_N + u'` with `u' ∈ S'`:
    obtain ⟨u1, hu1, u', hu'S', hu_eq⟩ := Submodule.mem_sup.mp (hS_le huS)
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hu1
    let u0 : EuclideanSpace ℝ (Fin N) := u' - t • w'
    have hu0_S' : u0 ∈ S' := Submodule.sub_mem _ hu'S' (Submodule.smul_mem _ t hw'_S')
    have hdecomp : ((s, u, t) : HatR N) =
        (s - 2 * inner ℝ w' u0) • w1 + α • w2 + t • w3 + lift u0 := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change s = (s - 2 * inner ℝ w' u0) * 1 + α * 0 + t * 0 + 2 * inner ℝ w' u0; ring
      · simp only [w1, w2, w3, lift, u0, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.fst_add,
          Prod.smul_snd, Prod.smul_fst, smul_zero, zero_add]
        dsimp only at hu_eq
        rw [← hu_eq]; abel
      · change t = (s - 2 * inner ℝ w' u0) * 0 + α * 0 + t * 1 + 0; ring
    rw [hdecomp, map_add, map_add, map_add, map_smul, map_smul, map_smul]
    have hkill_w : ∀ w ∈ ({w1, w2, w3} : Set (HatR N)),
        Polynomial.aeval XH.toLinearMap ((X - 1) ^ 3 * q) w = 0 := fun w hw => by
      rw [mul_comm, map_mul, Module.End.mul_apply, hcube w hw, map_zero]
    have hkill_u0 : Polynomial.aeval XH.toLinearMap ((X - 1) ^ 3 * q) (lift u0) = 0 := by
      rw [map_mul, Module.End.mul_apply, hlift_poly q u0 hu0_S', hqS' u0 hu0_S', map_zero, map_zero]
    rw [hkill_w w1 (by simp), hkill_w w2 (by simp), hkill_w w3 (by simp), hkill_u0]
    simp
  · rw [verticalV_finrank]
    have hdimS : Module.finrank ℝ (verticalS hN a) ≤ Module.finrank ℝ S' + 1 := by
      have h1 := Submodule.finrank_mono hS_le
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {onesVec N}) S'
      have h3 : Module.finrank ℝ (Submodule.span ℝ {onesVec N}) ≤ 1 :=
        (finrank_span_le_card (R := ℝ) ({onesVec N} : Set _)).trans (by simp)
      omega
    omega

/-- Unified driver for all `σ = ε = +1` (vertical) signed-cycle realizations:
- Gives `(Lorentzian, 2 < |δ|, ZariskiDense)` for ALL odd `T.d ≥ 5`;
- Gives `CompanionCoordinates.Thin` for ALL odd `T.d ≥ 11` via `DN_coxeterStarData` +
  `star_witness_vertical` + `ambient_dimension_witness`! -/
theorem vertical_model_results {N : ℕ} (hN : 3 ≤ N) (a : ℕ) (ha1 : 1 ≤ a) (haN : a < N)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d)
    (huc : T.UnitCircle)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (qX : ℝ[X]) (hqX_ne : qX ≠ 0) (hqX_deg : qX.natDegree + 3 ≤ T.d)
    (hdelta_eq : T.delta = -((X - 1) ^ 3 * qX) ∨ T.delta = (X - 1) ^ 3 * qX)
    (hqβ' : Polynomial.aeval (signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)).toLinearMap qX
      (verticalBetaPrime hN a) = 0)
    (hpoly_W : ((1 - X) ^ 2 * (1 - X ^ N) : ℝ[X]) * (-(T.f.comp (-X))) =
      ((1 + X) ^ 2 * (1 + X ^ a) * (1 + X ^ (N - a))) * T.delta) :
    (T.Lorentzian ∧
      2 < |T.traceDifference| ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ) ∧
    (11 ≤ T.d → HGM.CompanionCoordinates.Thin T P Q hP hQ) := by
  let R := signedCycleR (by omega : 1 ≤ N) 1 (Or.inl rfl)
  let hR := signedCycleR_isom (by omega : 1 ≤ N) 1 (Or.inl rfl)
  let β := betaCycle hN 1 (Or.inl rfl) a 1
  let V := verticalV hN a
  have hβ_ne : β ≠ 0 := betaCycle_ne_zero hN 1 (Or.inl rfl) a ha1 haN 1
  obtain ⟨hann0, hV_dim0⟩ := verticalV_ann_and_dim hN a qX hqX_ne hqβ'
  have hann : ∀ v ∈ V, Polynomial.aeval (XHatR R hR β).toLinearMap T.delta v = 0 := by
    intro v hv
    rcases hdelta_eq with h1 | h2
    · rw [h1, map_neg, LinearMap.neg_apply, hann0 v hv, neg_zero]
    · rw [h2]; exact hann0 v hv
  have hV_dim : Module.finrank ℝ V ≤ T.d := hV_dim0.trans hqX_deg
  have hmom : ∀ k : ℕ, Q2R N (eHatR N) (((XHatR R hR β) ^ k) (eHatR N)) =
      PowerSeries.coeff k (1 + T.functionSeries) := by
    have hser := signed_cycle_moment_series hN 1 (Or.inl rfl) a ha1 haN 1 (Or.inl rfl)
    simp only [map_one, one_mul] at hser
    have hD0 : (((1 - X) ^ 2 * (1 - X ^ N) : ℝ[X])).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [zero_pow (show N ≠ 0 by omega)]
    have hW_eq := functionSeries_eq_of_poly_mul T hodd _ _ _ hD0 hser hpoly_W
    intro k
    have hc := congrArg (PowerSeries.coeff k) (congrArg (1 + ·) hW_eq)
    simpa only [add_sub_cancel, PowerSeries.coeff_mk] using hc
  obtain ⟨hLor, hδ, hdense, hV_eq, _⟩ :=
    realization_lorentzian_zariski_dense T hadm hodd R hR β hβ_ne V
      (eHatR_mem_verticalV hN a) (XHatR_mem_verticalV hN a)
      (XHatR_symm_mem_verticalV hN a) hann hmom hV_dim
  refine ⟨⟨hLor, hδ, hdense⟩, fun hd11 => ?_⟩
  let S := verticalS hN a
  have hS_dim : 9 ≤ Module.finrank ℝ S := by
    have h1 : Module.finrank ℝ V = Module.finrank ℝ S + 2 := verticalV_finrank hN a
    omega
  obtain ⟨y, hyS, hyK, hy2⟩ := ambient_dimension_witness S hS_dim
  obtain ⟨y', hy'S, hy'_int, hy'_2⟩ := star_witness_vertical (DN_K_scale (N := N)) hyS hyK hy2
  have huStar_V : bdryHat y' ∈ V := (mem_verticalV hN a _).mpr hy'S
  have huStar_star : bdryHat y' ∈ (DN_coxeterStarData hN).C_star :=
    bdryHat_mem_DN_C_star hy'_int hy'_2
  exact (star_restriction_thin T hadm hodd hd5 huc P Q hP hQ R hR β hβ_ne V
    (eHatR_mem_verticalV hN a) (XHatR_mem_verticalV hN a) (XHatR_symm_mem_verticalV hN a)
    hann hmom (DN_coxeterStarData hN) (hyperoctGroup N) (hyperoctGroup_finite N)
    (fun h hh δ hδ => hyperoctGroup_normalizes_DN_Δ hN hh hδ)
    (fun h hh x hx => hyperoctGroup_preserves_DN_C_star hh hx)
    (fun h hh x hx => hyperoctGroup_preserves_futureTimelike hh x hx)
    (XHatR_betaCycle_mem_DN_ext hN 1 (Or.inl rfl) a ha1 haN 1 (Or.inl rfl))
    (JHatR_mem_DN_ext hN)
    (bdryHat y') huStar_V huStar_star (bdryHat_null y') (bdryHat_ne_zero y')
    (bdryHat_eHatR_nonneg y') hV_dim).2.2

/-! ### 6. Signed-Cycle Dictionary and Theorem 3.6 on the Seven Named Families -/

private theorem geomSum_eval_one (m : ℕ) : (geomSum m).eval 1 = (m : ℤ) := by
  rw [geomSum_eq_blockGeomSum, eval_one_blockGeomSum]

/-- Helper: map an `ℤ[X]` polynomial identity through `Int.castRingHom ℝ`. -/
private theorem map_int_eq_real {A B : ℤ[X]} (h : A = B) :
    A.map (Int.castRingHom ℝ) = B.map (Int.castRingHom ℝ) :=
  congrArg (Polynomial.map (Int.castRingHom ℝ)) h

/-- Helper: `(-X : ℤ[X]) ^ k = if Even k then X ^ k else -(X ^ k)`. -/
private theorem neg_X_pow_even {k : ℕ} (hk : Even k) : ((-X : ℤ[X]) ^ k) = X ^ k := by
  rw [neg_pow (X : ℤ[X]) k, hk.neg_one_pow, one_mul]

private theorem neg_X_pow_odd {k : ℕ} (hk : Odd k) : ((-X : ℤ[X]) ^ k) = -(X ^ k) := by
  rw [neg_pow (X : ℤ[X]) k, hk.neg_one_pow]; ring

/-- Helper: evaluating `P.map (Int.castRingHom ℝ)` on `R` when `P = geomSum a` vs `hemisphereRawZ`. -/
private theorem hemisphereRawZ_eq_aeval {N : ℕ} (hN : 3 ≤ N) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (a : ℕ) :
    hemisphereRawZ hN σ hσ a =
      Polynomial.aeval (signedCycleR (by omega : 1 ≤ N) σ hσ).toLinearMap
        (((1 + X) * (geomSum a).map (Int.castRingHom ℝ)) : ℝ[X])
        (eucBasis ⟨0, by omega⟩) := by
  let R := signedCycleR (by omega : 1 ≤ N) σ hσ
  let e0 : EuclideanSpace ℝ (Fin N) := eucBasis ⟨0, by omega⟩
  have hg : (geomSum a).map (Int.castRingHom ℝ) = ∑ i ∈ Finset.range a, (X : ℝ[X]) ^ i := by
    simp [geomSum, Polynomial.map_sum]
  rw [hg, map_mul, Module.End.mul_apply, map_sum, LinearMap.sum_apply, map_add, map_one,
    Polynomial.aeval_X, LinearMap.add_apply, Module.End.one_apply, map_sum]
  unfold hemisphereRawZ
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [aeval_linearEquiv_pow, pow_succ', LinearEquiv.mul_apply]; rfl

/-- Helper: `aeval R (P.map (Int.castRingHom ℝ)) (onesVec N) = (P.eval 1 : ℝ) • onesVec N` for `σ = 1`. -/
private theorem aeval_signedCycleR_onesVec {N : ℕ} (hN : 1 ≤ N) (P : ℤ[X]) :
    Polynomial.aeval (signedCycleR hN 1 (Or.inl rfl)).toLinearMap
      (P.map (Int.castRingHom ℝ)) (onesVec N) = ((P.eval 1 : ℤ) : ℝ) • onesVec N := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add,
      Int.cast_add, add_smul]
  | monomial k a =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
      linearEquiv_toLinearMap_pow_apply, signedCycleR_pow_onesVec, Polynomial.eval_monomial,
      one_pow, mul_one]; rfl

/-- Helper: `aeval R (geomSum N) e0 = onesVec N` when `σ = 1`. -/
private theorem aeval_geomSum_e0_onesVec {N : ℕ} (hN : 1 ≤ N) :
    Polynomial.aeval (signedCycleR hN 1 (Or.inl rfl)).toLinearMap
      ((geomSum N).map (Int.castRingHom ℝ)) (eucBasis ⟨0, by omega⟩) = onesVec N := by
  have hg : (geomSum N).map (Int.castRingHom ℝ) = ∑ i ∈ Finset.range N, (X : ℝ[X]) ^ i := by
    simp [geomSum, Polynomial.map_sum]
  rw [hg, map_sum, LinearMap.sum_apply]
  have h1 : ∀ i ∈ Finset.range N,
      Polynomial.aeval (signedCycleR hN 1 (Or.inl rfl)).toLinearMap (X ^ i : ℝ[X])
        (eucBasis ⟨0, by omega⟩) =
      ((signedCycleR hN 1 (Or.inl rfl)) ^ i) (eucBasis ⟨0, by omega⟩) :=
    fun i _ => aeval_linearEquiv_pow _ i _
  rw [Finset.sum_congr rfl h1, signedCycleR_sum_orbit_eq_onesVec hN]

/-- Helper: `(geomSum (ℓ * j)) = geomSum ℓ * blockGeomSum ℓ j`. -/
private theorem geomSum_mul_eq (ℓ j : ℕ) :
    geomSum (ℓ * j) = geomSum ℓ * blockGeomSum ℓ j := by
  have hne : (X - 1 : ℤ[X]) ≠ 0 := by
    intro h0; have := congrArg (fun P => P.eval 0) h0; norm_num at this
  apply mul_left_cancel₀ hne
  rw [X_sub_one_mul_geomSum, ← mul_assoc, X_sub_one_mul_geomSum,
    X_pow_sub_one_mul_blockGeomSum]

/-- Helper: `((X ^ ℓ + 1) * blockAltSum ℓ j) = X ^ (ℓ * j) + 1` (odd `j`),
and `geomSum (ℓ * (2 * m)) = (X ^ ℓ + 1) * geomSum ℓ * blockGeomSum (2 * ℓ) m`! -/
private theorem geomSum_even_mul (ℓ m : ℕ) :
    geomSum (ℓ * (2 * m)) =
      (X ^ ℓ + 1) * geomSum ℓ * blockGeomSum (2 * ℓ) m := by
  have hne : (X - 1 : ℤ[X]) ≠ 0 := by
    intro h0; have := congrArg (fun P => P.eval 0) h0; norm_num at this
  apply mul_left_cancel₀ hne
  rw [X_sub_one_mul_geomSum]
  have hsq : (X ^ ℓ + 1 : ℤ[X]) * (X ^ ℓ - 1) = X ^ (2 * ℓ) - 1 := by
    rw [mul_comm 2 ℓ, pow_mul]; ring
  symm
  calc (X - 1 : ℤ[X]) * ((X ^ ℓ + 1) * geomSum ℓ * blockGeomSum (2 * ℓ) m)
      = ((X ^ ℓ + 1) * ((X - 1) * geomSum ℓ)) * blockGeomSum (2 * ℓ) m := by ring
    _ = (X ^ (2 * ℓ) - 1) * blockGeomSum (2 * ℓ) m := by
        rw [X_sub_one_mul_geomSum, hsq]
    _ = X ^ (ℓ * (2 * m)) - 1 := by
        rw [X_pow_sub_one_mul_blockGeomSum]
        congr 1; ring

/-- Helper: `q_X = (toTriple h).q.poly.comp (-X)` satisfies `q_X ≠ 0`, `q_X.natDegree = T.d - T.kappa2`,
and `T.delta = -(X - 1)^κ₂ * q_X` (since `κ₂` is odd)! -/
private theorem triple_delta_factor_odd_kappa2 (T : HGM.Triple) (hk2_odd : Odd T.kappa2) :
    let qX : ℝ[X] := T.q.poly.comp (-X)
    qX ≠ 0 ∧ qX.natDegree + T.kappa2 = T.d ∧ T.delta = -((X - 1) ^ T.kappa2 * qX) := by
  intro qX
  have hqX_deg : qX.natDegree = T.q.poly.natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
  have hqX_ne : qX ≠ 0 := by
    intro h0
    have hinv : T.q.poly = qX.comp (-X) := by
      simp [qX, Polynomial.comp_assoc]
    rw [h0, Polynomial.zero_comp] at hinv
    exact T.q.monic.ne_zero hinv
  have hdeg_sum : qX.natDegree + T.kappa2 = T.d := by
    rw [hqX_deg]; exact Nat.add_sub_of_le T.q_degree_le
  have hdel : T.delta = -((X - 1) ^ T.kappa2 * qX) := by
    change ((X + 1) ^ T.kappa2 * T.q.poly).comp (-X) = _
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.one_comp]
    have hneg : (-X + 1 : ℝ[X]) = -(X - 1) := by ring
    rw [hneg, neg_pow, hk2_odd.neg_one_pow]; ring
  exact ⟨hqX_ne, hdeg_sum, hdel⟩

/-- **Signed-cycle case 1: `M1(j, n)`** (`N = n`, `σ = -1`, `a = j`, `ε = -1`). -/
private theorem M1_high_rank {j n : ℕ} (h : (FMSParam.M1 j n).Admissible) :
    ((FMSParam.toTriple h).Lorentzian ∧
      2 < |(FMSParam.toTriple h).traceDifference| ∧
      HGM.Zariski.linearClosure (FMSParam.toTriple h).modelComplexBasis
        (FMSParam.toTriple h).complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup (FMSParam.toTriple h).complexQ) ∧
    (11 ≤ n → HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M1 j n).pInt (FMSParam.M1 j n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) := by
  have ⟨hn_odd, hn5, hj1, hjn, hj_odd⟩ := h
  have hN : 3 ≤ n := by omega
  let T := FMSParam.toTriple h
  have hκ2 : T.kappa2 = 1 := FMSParam.toTriple_kappa2 h
  obtain ⟨hqX_ne, hqX_deg, hdel⟩ := triple_delta_factor_odd_kappa2 T (by rw [hκ2]; exact odd_one)
  rw [hκ2] at hqX_deg hdel
  rw [pow_one] at hdel
  -- `qX = (geomSum n)(-X) = altSum n`, and `altSum n * (1 + X) = X^n + 1`, so `qX(R) z₀ = 0`!
  have hqX_eq : T.q.poly.comp (-X) = (altSum n).map (Int.castRingHom ℝ) := by
    have hq := FMSParam.toTriple_q_map h
    have hneg : (-X : ℝ[X]) = (-X : ℤ[X]).map (Int.castRingHom ℝ) := by simp
    rw [← hq, hneg, ← Polynomial.map_comp]
    congr 1; dsimp only [FMSParam.qInt]
    simp only [geomSum, altSum, Polynomial.sum_comp, Polynomial.pow_comp, Polynomial.X_comp]
    apply Finset.sum_congr rfl; intro i _
    rw [neg_pow (X : ℤ[X]) i]; simp
  have hqz : Polynomial.aeval (signedCycleR (by omega : 1 ≤ n) (-1) (Or.inr rfl)).toLinearMap
      (T.q.poly.comp (-X)) (hemisphereCenter hN (-1) (Or.inr rfl) j) = 0 := by
    rw [hqX_eq, hemisphereCenter, if_neg (by norm_num), hemisphereRawZ_eq_aeval]
    rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc]
    have hfac : (altSum n).map (Int.castRingHom ℝ) * (1 + X) = (X ^ n + 1 : ℝ[X]) := by
      have h1 := map_int_eq_real (X_add_one_mul_altSum hn_odd)
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one] at h1
      rw [mul_comm, add_comm (1 : ℝ[X]) X, h1]
    rw [hfac, map_mul, Module.End.mul_apply, map_add, map_one, LinearMap.add_apply,
      Module.End.one_apply, aeval_linearEquiv_pow, signedCycleR_pow_N]
    simp
  -- Cleared-denominator polynomial identity for `W(t)`!
  have hpoly_W : ((1 - X) ^ 2 * (1 - C (-1 : ℝ) * X ^ n) : ℝ[X]) * (-(T.f.comp (-X))) =
      ((1 + X) ^ 2 * (1 - X ^ j) * (1 - C (-1 : ℝ) * X ^ (n - j))) * T.delta := by
    have hnj_ev : Even (n - j) := by
      obtain ⟨a, rfl⟩ := hn_odd; obtain ⟨b, rfl⟩ := hj_odd; exact ⟨a - b, by omega⟩
    have hfZ : (1 - X : ℤ[X]) * (-(FMSParam.M1 j n).fInt.comp (-X)) =
        (1 + X) * (1 - X ^ j) * (1 + X ^ (n - j)) := by
      have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.M1_fInt_mul h)
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_odd hj_odd, neg_X_pow_even hnj_ev] at h1
      linear_combination -h1
    have hgZ : (1 + X : ℤ[X]) * (FMSParam.M1 j n).gInt.comp (-X) = (1 - X) * (1 + X ^ n) := by
      have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.M1_gInt_mul j n)
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_odd hn_odd] at h1
      linear_combination -h1
    have hcombZ : (1 - X : ℤ[X]) ^ 2 * (1 + X ^ n) * (-(FMSParam.M1 j n).fInt.comp (-X)) =
        (1 + X) ^ 2 * (1 - X ^ j) * (1 + X ^ (n - j)) * (FMSParam.M1 j n).gInt.comp (-X) := by
      calc (1 - X : ℤ[X]) ^ 2 * (1 + X ^ n) * (-(FMSParam.M1 j n).fInt.comp (-X))
          = ((1 - X) * (1 + X ^ n)) * ((1 - X) * (-(FMSParam.M1 j n).fInt.comp (-X))) := by ring
        _ = ((1 + X) * (FMSParam.M1 j n).gInt.comp (-X)) *
              ((1 + X) * (1 - X ^ j) * (1 + X ^ (n - j))) := by rw [← hgZ, hfZ]
        _ = _ := by ring
    have hR := map_int_eq_real hcombZ
    have hfR : T.f.comp (-X) = ((FMSParam.M1 j n).fInt.comp (-X)).map (Int.castRingHom ℝ) := by
      rw [FMSParam.toTriple_f_eq_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    have hgR : T.delta = ((FMSParam.M1 j n).gInt.comp (-X)).map (Int.castRingHom ℝ) := by
      change T.g.comp (-X) = _
      rw [FMSParam.toTriple_g_eq_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    rw [hfR, hgR]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_neg, Polynomial.map_X, Polynomial.map_one] at hR
    simpa only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add] using hR
  exact hemisphere_model_results hN (-1) (Or.inr rfl) j hj1 hjn T
    (FMSParam.toTriple_admissible h) hn_odd hn5 (FMSParam.toTriple_unitCircle h)
    _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)
    (T.q.poly.comp (-X)) hqX_ne (le_of_eq hqX_deg) (Or.inl hdel) hqz hpoly_W

/-- **Signed-cycle case 2: `M2(j, n)`** (`N = n - 1`, `σ = -1`, `a = n - 1 - j` if `j` odd else `j`, `ε = -1`). -/
private theorem M2_high_rank {j n : ℕ} (h : (FMSParam.M2 j n).Admissible) :
    ((FMSParam.toTriple h).Lorentzian ∧
      2 < |(FMSParam.toTriple h).traceDifference| ∧
      HGM.Zariski.linearClosure (FMSParam.toTriple h).modelComplexBasis
        (FMSParam.toTriple h).complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup (FMSParam.toTriple h).complexQ) ∧
    (11 ≤ n → HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M2 j n).pInt (FMSParam.M2 j n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) := by
  have ⟨hn_odd, hn5, hj1, hjm, _⟩ := h
  set m := n - 1
  have hm_ev : Even m := by obtain ⟨r, rfl⟩ := hn_odd; exact ⟨r, by omega⟩
  have hN : 3 ≤ m := by omega
  let a : ℕ := if Odd j then m - j else j
  have ha1 : 1 ≤ a := by dsimp [a]; split_ifs <;> omega
  have haN : a < m := by dsimp [a]; split_ifs <;> omega
  let T := FMSParam.toTriple h
  have hκ2 : T.kappa2 = 1 := FMSParam.toTriple_kappa2 h
  obtain ⟨hqX_ne, hqX_deg, hdel⟩ := triple_delta_factor_odd_kappa2 T (by rw [hκ2]; exact odd_one)
  rw [hκ2] at hqX_deg hdel
  rw [pow_one] at hdel
  -- `qX = (X^m + 1)(-X) = X^m + 1`, so `qX(R) = R^m + I = 0`!
  have hqX_eq : T.q.poly.comp (-X) = (X ^ m + 1 : ℝ[X]) := by
    have hq := FMSParam.toTriple_q_map h
    rw [← hq]; dsimp only [FMSParam.qInt]
    change ((X ^ m + 1 : ℤ[X]).map (Int.castRingHom ℝ)).comp (-X) = _
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
      neg_pow (X : ℝ[X]) m, hm_ev.neg_one_pow, one_mul]
  have hqz : Polynomial.aeval (signedCycleR (by omega : 1 ≤ m) (-1) (Or.inr rfl)).toLinearMap
      (T.q.poly.comp (-X)) (hemisphereCenter hN (-1) (Or.inr rfl) a) = 0 := by
    rw [hqX_eq, map_add, map_one, LinearMap.add_apply, Module.End.one_apply, aeval_linearEquiv_pow,
      signedCycleR_pow_N]
    simp
  have hpoly_W : ((1 - X) ^ 2 * (1 - C (-1 : ℝ) * X ^ m) : ℝ[X]) * (-(T.f.comp (-X))) =
      ((1 + X) ^ 2 * (1 - X ^ a) * (1 - C (-1 : ℝ) * X ^ (m - a))) * T.delta := by
    have hfZ : (1 - X : ℤ[X]) * (-(FMSParam.M2 j n).fInt.comp (-X)) =
        (1 + X) ^ 2 * (1 - X ^ a) * (1 + X ^ (m - a)) := by
      have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.M2_fInt_mul h)
      change ((X + 1 : ℤ[X]) * (FMSParam.M2 j n).fInt).comp (-X) =
        ((X - 1 : ℤ[X]) ^ 2 * (X ^ j - 1) * (X ^ (m - j) + 1)).comp (-X) at h1
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp] at h1
      by_cases hj_odd : Odd j
      · have ha_eq : a = m - j := if_pos hj_odd
        have hma_eq : m - a = j := by omega
        have hmj_odd : Odd (m - j) := by
          obtain ⟨r, hr⟩ := hm_ev; obtain ⟨s, rfl⟩ := hj_odd; exact ⟨r - s - 1, by omega⟩
        rw [hma_eq, ha_eq]
        rw [neg_X_pow_odd hj_odd, neg_X_pow_odd hmj_odd] at h1
        linear_combination -h1
      · have hj_ev : Even j := Nat.not_odd_iff_even.mp hj_odd
        have ha_eq : a = j := if_neg hj_odd
        have hmj_ev : Even (m - j) := by
          obtain ⟨r, hr⟩ := hm_ev; obtain ⟨s, rfl⟩ := hj_ev; exact ⟨r - s, by omega⟩
        rw [ha_eq]
        rw [neg_X_pow_even hj_ev, neg_X_pow_even hmj_ev] at h1
        linear_combination -h1
    have hgZ : (FMSParam.M2 j n).gInt.comp (-X) = (1 - X) * (1 + X ^ m) := by
      have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.M2_gInt_eq j n)
      change (FMSParam.M2 j n).gInt.comp (-X) = ((X + 1 : ℤ[X]) * (X ^ m + 1)).comp (-X) at h1
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_even hm_ev] at h1
      linear_combination h1
    have hcombZ : (1 - X : ℤ[X]) ^ 2 * (1 + X ^ m) * (-(FMSParam.M2 j n).fInt.comp (-X)) =
        (1 + X) ^ 2 * (1 - X ^ a) * (1 + X ^ (m - a)) * (FMSParam.M2 j n).gInt.comp (-X) := by
      rw [hgZ]; linear_combination (1 - X : ℤ[X]) * (1 + X ^ m) * hfZ
    have hR := map_int_eq_real hcombZ
    have hfR : T.f.comp (-X) = ((FMSParam.M2 j n).fInt.comp (-X)).map (Int.castRingHom ℝ) := by
      rw [FMSParam.toTriple_f_eq_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    have hgR : T.delta = ((FMSParam.M2 j n).gInt.comp (-X)).map (Int.castRingHom ℝ) := by
      change T.g.comp (-X) = _
      rw [FMSParam.toTriple_g_eq_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    rw [hfR, hgR]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_neg, Polynomial.map_X, Polynomial.map_one] at hR
    simpa only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add] using hR
  exact hemisphere_model_results hN (-1) (Or.inr rfl) a ha1 haN T
    (FMSParam.toTriple_admissible h) hn_odd hn5 (FMSParam.toTriple_unitCircle h)
    _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)
    (T.q.poly.comp (-X)) hqX_ne (le_of_eq hqX_deg) (Or.inl hdel) hqz hpoly_W

/-- **Signed-cycle case 3: `N1(j, k, n)`** (`N = L = ℓ(k+1)`, `σ = +1`, `a = ℓ j`, `ε = -1`). -/
private theorem N1_high_rank {j k n : ℕ} (h : (FMSParam.N1 j k n).Admissible) :
    ((FMSParam.toTriple h).Lorentzian ∧
      2 < |(FMSParam.toTriple h).traceDifference| ∧
      HGM.Zariski.linearClosure (FMSParam.toTriple h).modelComplexBasis
        (FMSParam.toTriple h).complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup (FMSParam.toTriple h).complexQ) ∧
    (11 ≤ n → HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N1 j k n).pInt (FMSParam.N1 j k n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) := by
  have ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
  set ℓ := n / k
  have hℓk : ℓ * k = n := Nat.div_mul_cancel hk_dvd
  have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hℓk; omega
  have hℓ_odd : Odd ℓ := by
    rcases Nat.even_or_odd ℓ with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hn_odd) (hℓk ▸ hev.mul_right k)
    · exact hod
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hn_odd) (hℓk ▸ hev.mul_left ℓ)
    · exact hod
  have hj_odd : Odd j := by
    rcases Nat.even_or_odd j with hev | hod
    · exfalso
      have h2d : 2 ∣ Nat.gcd j (k + 1) := Nat.dvd_gcd (even_iff_two_dvd.mp hev)
        (even_iff_two_dvd.mp (by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m + 1, by omega⟩))
      rw [hcop.gcd_eq_one] at h2d; omega
    · exact hod
  let L := ℓ * (k + 1)
  have hL_ev : Even L := (by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m + 1, by omega⟩ : Even (k + 1)).mul_left ℓ
  have hL3 : 3 ≤ L := by
    dsimp [L]
    have hlk : 3 ≤ ℓ * k := by omega
    nlinarith
  let a := ℓ * j
  have ha1 : 1 ≤ a := Nat.mul_pos hℓ_pos hj1
  have haL : a < L := by dsimp [a, L]; exact Nat.mul_lt_mul_of_pos_left (by omega) hℓ_pos
  have hLa : L - a = ℓ * (k + 1 - j) := by dsimp [L, a]; rw [← Nat.mul_sub_left_distrib]
  have ha_odd : Odd a := hℓ_odd.mul hj_odd
  have hb_odd : Odd (L - a) := by
    rw [hLa]; exact hℓ_odd.mul (by obtain ⟨r, rfl⟩ := hk_odd; obtain ⟨s, rfl⟩ := hj_odd; exact ⟨r - s, by omega⟩)
  let T := FMSParam.toTriple h
  have hκ2 : T.kappa2 = 1 := FMSParam.toTriple_kappa2 h
  obtain ⟨hqX_ne, hqX_deg, hdel⟩ := triple_delta_factor_odd_kappa2 T (by rw [hκ2]; exact odd_one)
  rw [hκ2] at hqX_deg hdel
  rw [pow_one] at hdel
  -- `qZ = (N1.qInt)(-X)` satisfies `(1 + X) * qZ * geomSum ℓ = geomSum L` and `qZ(1) = (k + 1) / 2`!
  let qZ : ℤ[X] := (FMSParam.N1 j k n).qInt.comp (-X)
  have hqX_eq : T.q.poly.comp (-X) = qZ.map (Int.castRingHom ℝ) := by
    rw [← FMSParam.toTriple_q_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
  have hqZ_mul : (1 + X : ℤ[X]) * qZ * geomSum ℓ = geomSum L := by
    have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.N1_gInt_mul h)
    dsimp only [FMSParam.gInt, FMSParam.kappa2] at h1
    change ((X - 1 : ℤ[X]) * (X ^ ℓ + 1) * ((X + 1) ^ 1 * (FMSParam.N1 j k n).qInt)).comp (-X) =
      ((X + 1 : ℤ[X]) * (X ^ L - 1)).comp (-X) at h1
    simp only [pow_one, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp,
      neg_X_pow_odd hℓ_odd, neg_X_pow_even hL_ev] at h1
    -- `h1 : (-X - 1) * (-X^ℓ + 1) * ((-X + 1) * qZ) = (-X + 1) * (X^L - 1)`!
    have h1' : (X - 1 : ℤ[X]) * ((X + 1) * (X ^ ℓ - 1) * qZ) = (X - 1) * (X ^ L - 1) := by
      linear_combination -h1
    have hX1_ne : (X - 1 : ℤ[X]) ≠ 0 := by
      intro h0; have := congrArg (fun P => P.eval 0) h0; norm_num at this
    have h2 : (X + 1 : ℤ[X]) * (X ^ ℓ - 1) * qZ = X ^ L - 1 := mul_left_cancel₀ hX1_ne h1'
    apply mul_left_cancel₀ hX1_ne
    calc (X - 1 : ℤ[X]) * ((1 + X) * qZ * geomSum ℓ)
        = (X + 1) * ((X - 1) * geomSum ℓ) * qZ := by ring
      _ = (X + 1) * (X ^ ℓ - 1) * qZ := by rw [X_sub_one_mul_geomSum]
      _ = X ^ L - 1 := h2
      _ = (X - 1) * geomSum L := (X_sub_one_mul_geomSum L).symm
  have hqZ_eval1 : 2 * qZ.eval 1 = ((k + 1 : ℕ) : ℤ) := by
    have h := congrArg (fun P => P.eval 1) hqZ_mul
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      geomSum_eval_one] at h
    have hℓ_ne : (ℓ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    apply mul_right_cancel₀ hℓ_ne
    have hL_cast : (L : ℤ) = (ℓ : ℤ) * ((k + 1 : ℕ) : ℤ) := Nat.cast_mul ℓ (k + 1)
    linarith
  have hqz : Polynomial.aeval (signedCycleR (by omega : 1 ≤ L) 1 (Or.inl rfl)).toLinearMap
      (T.q.poly.comp (-X)) (hemisphereCenter hL3 1 (Or.inl rfl) a) = 0 := by
    rw [hqX_eq, hemisphereCenter, if_pos rfl, map_sub, map_smul, hemisphereRawZ_eq_aeval,
      aeval_signedCycleR_onesVec]
    rw [← Module.End.mul_apply, ← map_mul]
    have hfac : qZ.map (Int.castRingHom ℝ) * ((1 + X) * (geomSum a).map (Int.castRingHom ℝ)) =
        (blockGeomSum ℓ j).map (Int.castRingHom ℝ) * (geomSum L).map (Int.castRingHom ℝ) := by
      have hZ : qZ * ((1 + X) * geomSum a) = blockGeomSum ℓ j * geomSum L := by
        rw [show a = ℓ * j from rfl, geomSum_mul_eq]
        calc qZ * ((1 + X) * (geomSum ℓ * blockGeomSum ℓ j))
            = blockGeomSum ℓ j * ((1 + X) * qZ * geomSum ℓ) := by ring
          _ = blockGeomSum ℓ j * geomSum L := by rw [hqZ_mul]
      simpa [Polynomial.map_mul, Polynomial.map_add] using map_int_eq_real hZ
    rw [hfac, map_mul, Module.End.mul_apply, aeval_geomSum_e0_onesVec, aeval_signedCycleR_onesVec,
      eval_one_blockGeomSum, smul_smul]
    have hcoeff : ((j : ℤ) : ℝ) - (2 * (a : ℝ) / (L : ℝ)) * ((qZ.eval 1 : ℤ) : ℝ) = 0 := by
      have hq1R : 2 * ((qZ.eval 1 : ℤ) : ℝ) = (k + 1 : ℝ) := by exact_mod_cast hqZ_eval1
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have haR : (a : ℝ) = (ℓ : ℝ) * (j : ℝ) := by dsimp [a]; push_cast; rfl
      have hLR : (L : ℝ) = (ℓ : ℝ) * (k + 1 : ℝ) := by dsimp [L]; push_cast; ring
      field_simp [hL_ne]; rw [haR, hLR]; push_cast; nlinarith [hq1R]
    rw [← sub_smul, hcoeff, zero_smul]
  have hpoly_W : ((1 - X) ^ 2 * (1 - C (1 : ℝ) * X ^ L) : ℝ[X]) * (-(T.f.comp (-X))) =
      ((1 + X) ^ 2 * (1 - X ^ a) * (1 - C (1 : ℝ) * X ^ (L - a))) * T.delta := by
    have hfZ : (1 - X : ℤ[X]) * (1 - X ^ ℓ) * (-(FMSParam.N1 j k n).fInt.comp (-X)) =
        (1 + X) * (1 - X ^ a) * (1 - X ^ (L - a)) := by
      have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.N1_fInt_mul h)
      dsimp only at h1
      rw [← hLa] at h1
      change ((X + 1 : ℤ[X]) * (X ^ ℓ + 1) * (FMSParam.N1 j k n).fInt).comp (-X) =
        ((X - 1 : ℤ[X]) * (X ^ a + 1) * (X ^ (L - a) + 1)).comp (-X) at h1
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_odd hℓ_odd, neg_X_pow_odd ha_odd,
        neg_X_pow_odd hb_odd] at h1
      linear_combination -h1
    have hgZ : (1 + X : ℤ[X]) * (1 - X ^ ℓ) * (FMSParam.N1 j k n).gInt.comp (-X) =
        (1 - X) * (1 - X ^ L) := by
      have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.N1_gInt_mul h)
      dsimp only at h1
      change ((X - 1 : ℤ[X]) * (X ^ ℓ + 1) * (FMSParam.N1 j k n).gInt).comp (-X) =
        ((X + 1 : ℤ[X]) * (X ^ L - 1)).comp (-X) at h1
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_odd hℓ_odd, neg_X_pow_even hL_ev] at h1
      linear_combination -h1
    have h1ℓ_ne : (1 - X ^ ℓ : ℤ[X]) ≠ 0 := by
      intro h0; have := congrArg (fun P => P.coeff 0) h0; simp [show (0 : ℕ) ≠ ℓ by omega] at this
    have hcombZ : (1 - X : ℤ[X]) ^ 2 * (1 - X ^ L) * (-(FMSParam.N1 j k n).fInt.comp (-X)) =
        (1 + X) ^ 2 * (1 - X ^ a) * (1 - X ^ (L - a)) * (FMSParam.N1 j k n).gInt.comp (-X) := by
      apply mul_left_cancel₀ h1ℓ_ne
      calc (1 - X ^ ℓ) * ((1 - X) ^ 2 * (1 - X ^ L) * (-(FMSParam.N1 j k n).fInt.comp (-X)))
          = ((1 - X) * (1 - X ^ L)) * ((1 - X) * (1 - X ^ ℓ) * (-(FMSParam.N1 j k n).fInt.comp (-X))) := by ring
        _ = ((1 + X) * (1 - X ^ ℓ) * (FMSParam.N1 j k n).gInt.comp (-X)) *
              ((1 + X) * (1 - X ^ a) * (1 - X ^ (L - a))) := by rw [← hgZ, hfZ]
        _ = _ := by ring
    have hR := map_int_eq_real hcombZ
    have hfR : T.f.comp (-X) = ((FMSParam.N1 j k n).fInt.comp (-X)).map (Int.castRingHom ℝ) := by
      rw [FMSParam.toTriple_f_eq_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    have hgR : T.delta = ((FMSParam.N1 j k n).gInt.comp (-X)).map (Int.castRingHom ℝ) := by
      change T.g.comp (-X) = _
      rw [FMSParam.toTriple_g_eq_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    rw [hfR, hgR]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_neg, Polynomial.map_X, Polynomial.map_one] at hR
    simpa only [map_one, one_mul] using hR
  exact hemisphere_model_results hL3 1 (Or.inl rfl) a ha1 haL T
    (FMSParam.toTriple_admissible h) hn_odd hn5 (FMSParam.toTriple_unitCircle h)
    _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)
    (T.q.poly.comp (-X)) hqX_ne (le_of_eq hqX_deg) (Or.inl hdel) hqz hpoly_W

/-- **Signed-cycle case 4: `N2(j, k, n)`** (via dual orientation: `N = L = ℓ(k+1)`, `σ = +1`, `a = ℓ j`, `ε = -1`). -/
private theorem N2_high_rank {j k n : ℕ} (h : (FMSParam.N2 j k n).Admissible) :
    ((FMSParam.toTriple h).Lorentzian ∧
      2 < |(FMSParam.toTriple h).traceDifference| ∧
      HGM.Zariski.linearClosure (FMSParam.toTriple h).modelComplexBasis
        (FMSParam.toTriple h).complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup (FMSParam.toTriple h).complexQ) ∧
    (11 ≤ n → HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N2 j k n).pInt (FMSParam.N2 j k n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) := by
  have ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, _⟩ := h
  set ℓ := (n - 1) / k
  have hℓk : ℓ * k = n - 1 := Nat.div_mul_cancel hk_dvd
  have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hℓk; omega
  let L := ℓ * (k + 1)
  have hL3 : 3 ≤ L := by
    dsimp [L]
    have hlk : 4 ≤ ℓ * k := by omega
    nlinarith
  let a := ℓ * j
  have ha1 : 1 ≤ a := Nat.mul_pos hℓ_pos hj1
  have haL : a < L := by dsimp [a, L]; exact Nat.mul_lt_mul_of_pos_left (by omega) hℓ_pos
  have hLa : L - a = ℓ * (k + 1 - j) := by dsimp [L, a]; rw [← Nat.mul_sub_left_distrib]
  let T := FMSParam.toTriple h
  have hT_adm := FMSParam.toTriple_admissible h
  let Td := T.dual hT_adm
  have hTd_adm : Td.Admissible := T.dual_admissible hT_adm
  have hTd_uc : Td.UnitCircle := by
    have huc := FMSParam.toTriple_unitCircle h
    constructor
    · intro z hz
      have : Polynomial.aeval (-z) T.q.poly = 0 := by
        change Polynomial.aeval z (T.q.poly.comp (-X)) = 0 at hz
        simpa [Polynomial.aeval_comp] using hz
      simpa using huc.2 (-z) this
    · intro z hz
      have : Polynomial.aeval (-z) T.p.poly = 0 := by
        change Polynomial.aeval z (T.p.poly.comp (-X)) = 0 at hz
        simpa [Polynomial.aeval_comp] using hz
      simpa using huc.1 (-z) this
  have hκ2_d : Td.kappa2 = 1 := by
    have h1 : Td.kappa2 = T.kappa1 := by
      dsimp only [Td, HGM.Triple.kappa2, HGM.Triple.kappa1, HGM.Triple.dual]
      change T.d - (T.p.poly.comp (-X)).natDegree = T.d - T.p.poly.natDegree
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    rw [h1]; exact FMSParam.toTriple_kappa1 h
  obtain ⟨hqX_ne, hqX_deg, hdel⟩ := triple_delta_factor_odd_kappa2 Td (by rw [hκ2_d]; exact odd_one)
  rw [hκ2_d] at hqX_deg hdel
  rw [pow_one] at hdel
  -- For `Td`, `Td.q.poly = T.p.poly.comp (-X)`, so `Td.q.poly.comp (-X) = T.p.poly = (blockGeomSum ℓ (k+1))`!
  have hqX_eq : Td.q.poly.comp (-X) = (blockGeomSum ℓ (k + 1)).map (Int.castRingHom ℝ) := by
    change (T.p.poly.comp (-X)).comp (-X) = _
    rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]
    exact (FMSParam.toTriple_p_map h).symm
  have hqz : Polynomial.aeval (signedCycleR (by omega : 1 ≤ L) 1 (Or.inl rfl)).toLinearMap
      (Td.q.poly.comp (-X)) (hemisphereCenter hL3 1 (Or.inl rfl) a) = 0 := by
    rw [hqX_eq, hemisphereCenter, if_pos rfl, map_sub, map_smul, hemisphereRawZ_eq_aeval,
      aeval_signedCycleR_onesVec, eval_one_blockGeomSum]
    rw [← Module.End.mul_apply, ← map_mul]
    have hfac : (blockGeomSum ℓ (k + 1)).map (Int.castRingHom ℝ) *
        ((1 + X) * (geomSum a).map (Int.castRingHom ℝ)) =
        ((1 + X) * (blockGeomSum ℓ j).map (Int.castRingHom ℝ)) *
          (geomSum L).map (Int.castRingHom ℝ) := by
      have hZ : blockGeomSum ℓ (k + 1) * ((1 + X) * geomSum a) =
          (1 + X) * blockGeomSum ℓ j * geomSum L := by
        rw [show a = ℓ * j from rfl, geomSum_mul_eq, show L = ℓ * (k + 1) from rfl, geomSum_mul_eq]
        ring
      simpa [Polynomial.map_mul, Polynomial.map_add] using map_int_eq_real hZ
    rw [hfac, map_mul, Module.End.mul_apply, aeval_geomSum_e0_onesVec]
    have h1X : Polynomial.aeval (signedCycleR (by omega : 1 ≤ L) 1 (Or.inl rfl)).toLinearMap
        ((1 + X) * (blockGeomSum ℓ j).map (Int.castRingHom ℝ)) (onesVec L) =
        ((2 * j : ℕ) : ℝ) • onesVec L := by
      have hZ : ((1 + X : ℤ[X]) * blockGeomSum ℓ j).map (Int.castRingHom ℝ) =
          (1 + X) * (blockGeomSum ℓ j).map (Int.castRingHom ℝ) := by simp
      rw [← hZ, aeval_signedCycleR_onesVec]
      simp [eval_one_blockGeomSum]
    rw [h1X, smul_smul, ← sub_smul]
    have hcoeff : ((2 * j : ℕ) : ℝ) - (2 * (a : ℝ) / (L : ℝ)) * (((k + 1 : ℕ) : ℤ) : ℝ) = 0 := by
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have haR : (a : ℝ) = (ℓ : ℝ) * (j : ℝ) := Nat.cast_mul ℓ j
      have hLR : (L : ℝ) = (ℓ : ℝ) * ((k + 1 : ℕ) : ℝ) := Nat.cast_mul ℓ (k + 1)
      field_simp [hL_ne]; rw [haR, hLR]; push_cast; ring
    rw [hcoeff, zero_smul]
  -- For `Td`, `-Td.f(-X) = T.g` and `Td.delta = -T.f`!
  have hTd_f : -(Td.f.comp (-X)) = T.g := by
    have hκ1_d : Td.kappa1 = 3 := by
      have h1 : Td.kappa1 = T.kappa2 := by
        dsimp only [Td, HGM.Triple.kappa1, HGM.Triple.kappa2, HGM.Triple.dual]
        change T.d - (T.q.poly.comp (-X)).natDegree = T.d - T.q.poly.natDegree
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
      rw [h1]; exact FMSParam.toTriple_kappa2 h
    change -(((X - 1) ^ Td.kappa1 * T.q.poly.comp (-X)).comp (-X)) = (X + 1) ^ T.kappa2 * T.q.poly
    rw [hκ1_d, FMSParam.toTriple_kappa2 h]
    dsimp only [FMSParam.kappa2]
    rw [Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.comp_assoc,
      Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]
    ring
  have hTd_del : Td.delta = -T.f := by
    change ((X + 1) ^ Td.kappa2 * T.p.poly.comp (-X)).comp (-X) = -((X - 1) ^ T.kappa1 * T.p.poly)
    rw [hκ2_d, FMSParam.toTriple_kappa1 h]
    dsimp only [FMSParam.kappa1]
    rw [pow_one, pow_one, Polynomial.mul_comp,
      Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.comp_assoc,
      Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]
    ring
  have hpoly_W : ((1 - X) ^ 2 * (1 - C (1 : ℝ) * X ^ L) : ℝ[X]) * (-(Td.f.comp (-X))) =
      ((1 + X) ^ 2 * (1 - X ^ a) * (1 - C (1 : ℝ) * X ^ (L - a))) * Td.delta := by
    rw [hTd_f, hTd_del, FMSParam.toTriple_f_eq_map h, FMSParam.toTriple_g_eq_map h]
    have h1ℓ_ne : (X ^ ℓ - 1 : ℤ[X]) ≠ 0 := by
      intro h0; have := congrArg (fun P => P.coeff 0) h0; simp [show (0 : ℕ) ≠ ℓ by omega] at this
    have hcombZ : (1 - X : ℤ[X]) ^ 2 * (1 - X ^ L) * (FMSParam.N2 j k n).gInt =
        (1 + X) ^ 2 * (1 - X ^ a) * (1 - X ^ (L - a)) * (-(FMSParam.N2 j k n).fInt) := by
      apply mul_left_cancel₀ h1ℓ_ne
      have hf := FMSParam.N2_fInt_mul j k n
      have hg := FMSParam.N2_gInt_mul h
      dsimp only at hf hg
      rw [← hLa] at hg
      calc (X ^ ℓ - 1) * ((1 - X) ^ 2 * (1 - X ^ L) * (FMSParam.N2 j k n).gInt)
          = ((1 - X) * (1 - X ^ L)) * (-((X - 1) * (X ^ ℓ - 1) * (FMSParam.N2 j k n).gInt)) := by ring
        _ = ((1 - X) * (1 - X ^ L)) * (-((X + 1) ^ 2 * (X ^ a - 1) * (X ^ (L - a) - 1))) := by rw [hg]
        _ = ((X - 1) * (X ^ L - 1)) * (-((1 + X) ^ 2 * (1 - X ^ a) * (1 - X ^ (L - a)))) := by ring
        _ = ((X ^ ℓ - 1) * (FMSParam.N2 j k n).fInt) *
              (-((1 + X) ^ 2 * (1 - X ^ a) * (1 - X ^ (L - a)))) := by rw [← hf]
        _ = _ := by ring
    have hR := map_int_eq_real hcombZ
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_neg, Polynomial.map_X, Polynomial.map_one] at hR
    simpa only [map_one, one_mul] using hR
  obtain ⟨⟨hLd, hδd, _⟩, hThind⟩ := hemisphere_model_results hL3 1 (Or.inl rfl) a ha1 haL Td
    hTd_adm hn_odd hn5 hTd_uc
    ((FMSParam.N2 j k n).qInt.comp (-X)) ((FMSParam.N2 j k n).pInt.comp (-X))
    (T.dual_p_map_int hT_adm _ (FMSParam.toTriple_q_map h))
    (T.dual_q_map_int hT_adm _ (FMSParam.toTriple_p_map h))
    (Td.q.poly.comp (-X)) hqX_ne (le_of_eq hqX_deg) (Or.inl hdel) hqz hpoly_W
  refine ⟨lorentzian_zariski_of_dual T hT_adm hn_odd hLd hδd, fun hn11 => ?_⟩
  exact (T.dual_thin_iff hT_adm _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)).mpr (hThind hn11)

/-- **Signed-cycle case 6 (`N3(j, k, n)` with `ℓ` odd and `j` even)** (`N = L`, `σ = -1`, `a = ℓ j` even, `ε = -1`). -/
private theorem N3_high_rank_odd_ell_even_j {j k n : ℕ} (h : (FMSParam.N3 j k n).Admissible)
    (hℓ_odd : Odd ((n - 1) / k)) (hj_ev : Even j) :
    ((FMSParam.toTriple h).Lorentzian ∧
      2 < |(FMSParam.toTriple h).traceDifference| ∧
      HGM.Zariski.linearClosure (FMSParam.toTriple h).modelComplexBasis
        (FMSParam.toTriple h).complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup (FMSParam.toTriple h).complexQ) ∧
    (11 ≤ n → HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N3 j k n).pInt (FMSParam.N3 j k n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) := by
  have ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, _⟩ := h
  set ℓ := (n - 1) / k
  have hℓk : ℓ * k = n - 1 := Nat.div_mul_cancel hk_dvd
  have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hℓk; omega
  have hk_ev : Even k := by
    rcases Nat.even_or_odd k with hev | hod
    · exact hev
    · exfalso
      have h1 : Odd (n - 1) := hℓk ▸ hℓ_odd.mul hod
      have h2 : Even (n - 1) := by obtain ⟨r, rfl⟩ := hn_odd; exact ⟨r, by omega⟩
      exact Nat.not_even_iff_odd.mpr h1 h2
  let L := ℓ * (k + 1)
  have hL_odd : Odd L := hℓ_odd.mul (by obtain ⟨r, rfl⟩ := hk_ev; exact ⟨r, by omega⟩)
  have hL3 : 3 ≤ L := by
    dsimp [L]
    have hlk : 4 ≤ ℓ * k := by omega
    nlinarith
  let a := ℓ * j
  have ha1 : 1 ≤ a := Nat.mul_pos hℓ_pos hj1
  have haL : a < L := by dsimp [a, L]; exact Nat.mul_lt_mul_of_pos_left (by omega) hℓ_pos
  have hLa : L - a = ℓ * (k + 1 - j) := by dsimp [L, a]; rw [← Nat.mul_sub_left_distrib]
  have ha_ev : Even a := hj_ev.mul_left ℓ
  have hb_odd : Odd (L - a) := by
    rw [hLa]; exact hℓ_odd.mul (by obtain ⟨r, rfl⟩ := hk_ev; obtain ⟨s, rfl⟩ := hj_ev; exact ⟨r - s, by omega⟩)
  let T := FMSParam.toTriple h
  have hκ2 : T.kappa2 = 1 := FMSParam.toTriple_kappa2 h
  obtain ⟨hqX_ne, hqX_deg, hdel⟩ := triple_delta_factor_odd_kappa2 T (by rw [hκ2]; exact odd_one)
  rw [hκ2] at hqX_deg hdel
  rw [pow_one] at hdel
  -- `qZ = (blockGeomSum ℓ (k + 1))(-X)` satisfies `(X^ℓ + 1) * qZ = X^L + 1`!
  let qZ : ℤ[X] := (FMSParam.N3 j k n).qInt.comp (-X)
  have hqX_eq : T.q.poly.comp (-X) = qZ.map (Int.castRingHom ℝ) := by
    rw [← FMSParam.toTriple_q_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
  have hqZ_mul : (X ^ ℓ + 1 : ℤ[X]) * qZ = X ^ L + 1 := by
    have h1 := congrArg (fun P => P.comp (-X)) (X_pow_sub_one_mul_blockGeomSum ℓ (k + 1))
    change ((X ^ ℓ - 1 : ℤ[X]) * blockGeomSum ℓ (k + 1)).comp (-X) = (X ^ L - 1 : ℤ[X]).comp (-X) at h1
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.one_comp, neg_X_pow_odd hℓ_odd, neg_X_pow_odd hL_odd] at h1
    dsimp only [qZ, FMSParam.qInt]
    linear_combination -h1
  have hqz : Polynomial.aeval (signedCycleR (by omega : 1 ≤ L) (-1) (Or.inr rfl)).toLinearMap
      (T.q.poly.comp (-X)) (hemisphereCenter hL3 (-1) (Or.inr rfl) a) = 0 := by
    rw [hqX_eq, hemisphereCenter, if_neg (by norm_num), hemisphereRawZ_eq_aeval]
    rw [← Module.End.mul_apply, ← map_mul]
    obtain ⟨m, hm⟩ := hj_ev
    have ha_eq : a = ℓ * (2 * m) := by dsimp [a]; rw [hm]; ring
    have hZ : qZ * ((1 + X) * geomSum a) =
        (X ^ L + 1) * ((1 + X) * geomSum ℓ * blockGeomSum (2 * ℓ) m) := by
      rw [ha_eq, geomSum_even_mul]
      calc qZ * ((1 + X) * ((X ^ ℓ + 1) * geomSum ℓ * blockGeomSum (2 * ℓ) m))
          = ((X ^ ℓ + 1) * qZ) * ((1 + X) * geomSum ℓ * blockGeomSum (2 * ℓ) m) := by ring
        _ = _ := by rw [hqZ_mul]
    have hR_poly := map_int_eq_real hZ
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] at hR_poly
    rw [hR_poly, map_mul, Module.End.mul_apply, map_add, map_one, LinearMap.add_apply,
      Module.End.one_apply, aeval_linearEquiv_pow, signedCycleR_pow_N]
    simp only [neg_one_smul, neg_add_cancel]
  have hpoly_W : ((1 - X) ^ 2 * (1 - C (-1 : ℝ) * X ^ L) : ℝ[X]) * (-(T.f.comp (-X))) =
      ((1 + X) ^ 2 * (1 - X ^ a) * (1 - C (-1 : ℝ) * X ^ (L - a))) * T.delta := by
    have hfZ : (1 - X : ℤ[X]) * (1 + X ^ ℓ) * (-(FMSParam.N3 j k n).fInt.comp (-X)) =
        (1 + X) ^ 2 * (1 - X ^ a) * (1 + X ^ (L - a)) := by
      have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.N3_fInt_mul h)
      dsimp only at h1
      rw [← hLa] at h1
      change ((X + 1 : ℤ[X]) * (X ^ ℓ - 1) * (FMSParam.N3 j k n).fInt).comp (-X) =
        ((X - 1 : ℤ[X]) ^ 2 * (X ^ a - 1) * (X ^ (L - a) - 1)).comp (-X) at h1
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_odd hℓ_odd, neg_X_pow_even ha_ev,
        neg_X_pow_odd hb_odd] at h1
      linear_combination h1
    have hgZ : (1 + X ^ ℓ : ℤ[X]) * (FMSParam.N3 j k n).gInt.comp (-X) = (1 - X) * (1 + X ^ L) := by
      have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.N3_gInt_mul j k n)
      dsimp only at h1
      change ((X ^ ℓ - 1 : ℤ[X]) * (FMSParam.N3 j k n).gInt).comp (-X) =
        ((X + 1 : ℤ[X]) * (X ^ L - 1)).comp (-X) at h1
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_odd hℓ_odd, neg_X_pow_odd hL_odd] at h1
      linear_combination -h1
    have h1ℓ_ne : (1 + X ^ ℓ : ℤ[X]) ≠ 0 := by
      intro h0; have := congrArg (fun P => P.coeff 0) h0; simp [show (0 : ℕ) ≠ ℓ by omega] at this
    have hcombZ : (1 - X : ℤ[X]) ^ 2 * (1 + X ^ L) * (-(FMSParam.N3 j k n).fInt.comp (-X)) =
        (1 + X) ^ 2 * (1 - X ^ a) * (1 + X ^ (L - a)) * (FMSParam.N3 j k n).gInt.comp (-X) := by
      apply mul_left_cancel₀ h1ℓ_ne
      calc (1 + X ^ ℓ) * ((1 - X) ^ 2 * (1 + X ^ L) * (-(FMSParam.N3 j k n).fInt.comp (-X)))
          = ((1 - X) * (1 + X ^ L)) * ((1 - X) * (1 + X ^ ℓ) * (-(FMSParam.N3 j k n).fInt.comp (-X))) := by ring
        _ = ((1 + X ^ ℓ) * (FMSParam.N3 j k n).gInt.comp (-X)) *
              ((1 + X) ^ 2 * (1 - X ^ a) * (1 + X ^ (L - a))) := by rw [← hgZ, hfZ]
        _ = _ := by ring
    have hR := map_int_eq_real hcombZ
    have hfR : T.f.comp (-X) = ((FMSParam.N3 j k n).fInt.comp (-X)).map (Int.castRingHom ℝ) := by
      rw [FMSParam.toTriple_f_eq_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    have hgR : T.delta = ((FMSParam.N3 j k n).gInt.comp (-X)).map (Int.castRingHom ℝ) := by
      change T.g.comp (-X) = _
      rw [FMSParam.toTriple_g_eq_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    rw [hfR, hgR]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_neg, Polynomial.map_X, Polynomial.map_one] at hR
    simpa only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add] using hR
  exact hemisphere_model_results hL3 (-1) (Or.inr rfl) a ha1 haL T
    (FMSParam.toTriple_admissible h) hn_odd hn5 (FMSParam.toTriple_unitCircle h)
    _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)
    (T.q.poly.comp (-X)) hqX_ne (le_of_eq hqX_deg) (Or.inl hdel) hqz hpoly_W

/-- **Signed-cycle cases 5–6 (all `N3(j, k, n)`)**: reduces `ℓ` even (case 5) to `N2^∨`, and `ℓ` odd (case 6) to `j` even via `N3_symm`. -/
private theorem N3_high_rank {j k n : ℕ} (h : (FMSParam.N3 j k n).Admissible) :
    ((FMSParam.toTriple h).Lorentzian ∧
      2 < |(FMSParam.toTriple h).traceDifference| ∧
      HGM.Zariski.linearClosure (FMSParam.toTriple h).modelComplexBasis
        (FMSParam.toTriple h).complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup (FMSParam.toTriple h).complexQ) ∧
    (11 ≤ n → HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N3 j k n).pInt (FMSParam.N3 j k n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) := by
  rcases Nat.even_or_odd ((n - 1) / k) with hℓ_ev | hℓ_odd
  · -- `N3(j, k, n) = N2(j, k, n)^∨`!
    have h2 : (FMSParam.N2 j k n).Admissible := h
    obtain ⟨hp, hq⟩ := FMSParam.N3_eq_N2_dual_of_even_ell h hℓ_ev
    have hTeq : FMSParam.toTriple h = (FMSParam.toTriple h2).dual (FMSParam.toTriple_admissible h2) := by
      apply HGM.Triple.ext
      · apply HGM.CorePoly.ext
        change (FMSParam.N3 j k n).pInt.map (Int.castRingHom ℝ) =
          ((FMSParam.N2 j k n).qInt.map (Int.castRingHom ℝ)).comp (-X)
        rw [hp, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
      · apply HGM.CorePoly.ext
        change (FMSParam.N3 j k n).qInt.map (Int.castRingHom ℝ) =
          ((FMSParam.N2 j k n).pInt.map (Int.castRingHom ℝ)).comp (-X)
        rw [hq, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
      · rfl
    obtain ⟨⟨hL2, hδ2, _⟩, hThin2⟩ := N2_high_rank h2
    refine ⟨?_, fun hn11 =>
      (FMSParam.thin_iff_of_dual h h2 rfl hp hq).mpr (hThin2 hn11)⟩
    have hL3 : (FMSParam.toTriple h).Lorentzian := by
      rw [hTeq]; exact (dual_lorentzian_iff _ _ h2.1).mpr hL2
    have hδ3 : 2 < |(FMSParam.toTriple h).traceDifference| := by
      rw [hTeq, dual_traceDifference _ _ h2.1]; exact hδ2
    exact ⟨hL3, hδ3, zariski_dense_of_abs_delta_gt_two _ h.1 hδ3⟩
  · rcases Nat.even_or_odd j with hj_ev | hj_odd
    · exact N3_high_rank_odd_ell_even_j h hℓ_odd hj_ev
    · -- Swap `j ↔ k + 1 - j` (which is even since `k` is even and `j` is odd)!
      have ⟨hn_odd, _, _, hk_dvd, _, hjk, hcop⟩ := h
      have hk_ev : Even k := by
        rcases Nat.even_or_odd k with hev | hod
        · exact hev
        · exfalso
          have h1 : Odd (n - 1) := (Nat.div_mul_cancel hk_dvd) ▸ hℓ_odd.mul hod
          have h2 : Even (n - 1) := by obtain ⟨r, rfl⟩ := hn_odd; exact ⟨r, by omega⟩
          exact Nat.not_even_iff_odd.mpr h1 h2
      have hkj_ev : Even (k + 1 - j) := by
        obtain ⟨r, rfl⟩ := hk_ev; obtain ⟨s, rfl⟩ := hj_odd; exact ⟨r - s, by omega⟩
      have hsymm_adm : (FMSParam.N3 (k + 1 - j) k n).Admissible := by
        refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by omega, by omega, ?_⟩
        exact Nat.coprime_self_sub_left (by omega : j ≤ k + 1) |>.mpr hcop
      obtain ⟨_, hp, hq⟩ := FMSParam.N3_symm h
      have hTeq : FMSParam.toTriple h = FMSParam.toTriple hsymm_adm :=
        FMSParam.toTriple_eq_of_pInt_qInt_eq h hsymm_adm rfl hp.symm hq.symm
      obtain ⟨hLZ, hThin⟩ := N3_high_rank_odd_ell_even_j hsymm_adm hℓ_odd hkj_ev
      refine ⟨by rw [hTeq]; exact hLZ, fun hn11 =>
        (FMSParam.thin_iff_of_eq h hsymm_adm rfl hp.symm hq.symm).mpr (hThin hn11)⟩

/-- **Signed-cycle case 7: `M3(j, n)` (proper `j < n - 2`)** (`N = n - 2`, `σ = ε = +1`, `a = j`). -/
private theorem M3_high_rank_proper {j n : ℕ} (h : (FMSParam.M3 j n).Admissible) (hlt : j < n - 2) :
    ((FMSParam.toTriple h).Lorentzian ∧
      2 < |(FMSParam.toTriple h).traceDifference| ∧
      HGM.Zariski.linearClosure (FMSParam.toTriple h).modelComplexBasis
        (FMSParam.toTriple h).complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup (FMSParam.toTriple h).complexQ) ∧
    (11 ≤ n → HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M3 j n).pInt (FMSParam.M3 j n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) := by
  have ⟨hn_odd, hn5, hj1, _, hj_odd⟩ := h
  set m := n - 2
  have hm_odd : Odd m := by obtain ⟨r, rfl⟩ := hn_odd; exact ⟨r - 1, by omega⟩
  have hm3 : 3 ≤ m := by omega
  have hmj_ev : Even (m - j) := by
    obtain ⟨r, hr⟩ := hm_odd; obtain ⟨s, rfl⟩ := hj_odd; exact ⟨r - s, by omega⟩
  let T := FMSParam.toTriple h
  have hκ2 : T.kappa2 = 3 := FMSParam.toTriple_kappa2 h
  obtain ⟨hqX_ne, hqX_deg, hdel⟩ := triple_delta_factor_odd_kappa2 T (by rw [hκ2]; exact ⟨1, rfl⟩)
  rw [hκ2] at hqX_deg hdel
  -- `qX = (altSum m)(-X) = geomSum m`, so `qX(R) β' = ⟨β', 1_m⟩ • 1_m = 0`!
  have hqX_eq : T.q.poly.comp (-X) = (geomSum m).map (Int.castRingHom ℝ) := by
    have hneg : (-X : ℝ[X]) = (-X : ℤ[X]).map (Int.castRingHom ℝ) := by simp
    rw [← FMSParam.toTriple_q_map h, hneg, ← Polynomial.map_comp]
    congr 1; dsimp only [FMSParam.qInt]
    simp only [altSum, geomSum, Polynomial.sum_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    apply Finset.sum_congr rfl; intro i _
    rw [neg_pow (X : ℤ[X]) i, ← mul_assoc]
    have h1 : (C ((-1 : ℤ) ^ i)) * (-1 : ℤ[X]) ^ i = 1 := by
      rw [show (-1 : ℤ[X]) = C (-1) by simp, ← map_pow, ← map_mul, ← mul_pow]; norm_num
    rw [h1, one_mul]
  have hqβ' : Polynomial.aeval (signedCycleR (by omega : 1 ≤ m) 1 (Or.inl rfl)).toLinearMap
      (T.q.poly.comp (-X)) (verticalBetaPrime hm3 j) = 0 := by
    rw [hqX_eq]
    have hg : (geomSum m).map (Int.castRingHom ℝ) = ∑ i ∈ Finset.range m, (X : ℝ[X]) ^ i := by
      simp [geomSum, Polynomial.map_sum]
    rw [hg, map_sum, LinearMap.sum_apply]
    have h1 : ∀ i ∈ Finset.range m,
        Polynomial.aeval (signedCycleR (by omega : 1 ≤ m) 1 (Or.inl rfl)).toLinearMap
          (X ^ i : ℝ[X]) (verticalBetaPrime hm3 j) =
        ((signedCycleR (by omega : 1 ≤ m) 1 (Or.inl rfl)) ^ i) (verticalBetaPrime hm3 j) :=
      fun i _ => aeval_linearEquiv_pow _ i _
    rw [Finset.sum_congr rfl h1, signedCycleR_sum_orbit_eq_inner_onesVec,
      inner_verticalBetaPrime_onesVec, zero_smul]
  have hpoly_W : ((1 - X) ^ 2 * (1 - X ^ m) : ℝ[X]) * (-(T.f.comp (-X))) =
      ((1 + X) ^ 2 * (1 + X ^ j) * (1 + X ^ (m - j))) * T.delta := by
    have hfZ : -(FMSParam.M3 j n).fInt.comp (-X) = (1 + X) ^ 2 * (1 + X ^ j) * (1 + X ^ (m - j)) := by
      have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.M3_fInt_eq_proper hlt)
      change (FMSParam.M3 j n).fInt.comp (-X) =
        ((X - 1 : ℤ[X]) ^ 2 * (X ^ j - 1) * (X ^ (m - j) + 1)).comp (-X) at h1
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_odd hj_odd, neg_X_pow_even hmj_ev] at h1
      linear_combination -h1
    have hgZ : (FMSParam.M3 j n).gInt.comp (-X) = (1 - X) ^ 2 * (1 - X ^ m) := by
      have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.M3_gInt_eq (j := j) hn_odd hn5)
      change (FMSParam.M3 j n).gInt.comp (-X) = ((X + 1 : ℤ[X]) ^ 2 * (X ^ m + 1)).comp (-X) at h1
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_odd hm_odd] at h1
      linear_combination h1
    have hcombZ : (1 - X : ℤ[X]) ^ 2 * (1 - X ^ m) * (-(FMSParam.M3 j n).fInt.comp (-X)) =
        (1 + X) ^ 2 * (1 + X ^ j) * (1 + X ^ (m - j)) * (FMSParam.M3 j n).gInt.comp (-X) := by
      rw [hfZ, hgZ]; ring
    have hR := map_int_eq_real hcombZ
    have hfR : T.f.comp (-X) = ((FMSParam.M3 j n).fInt.comp (-X)).map (Int.castRingHom ℝ) := by
      rw [FMSParam.toTriple_f_eq_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    have hgR : T.delta = ((FMSParam.M3 j n).gInt.comp (-X)).map (Int.castRingHom ℝ) := by
      change T.g.comp (-X) = _
      rw [FMSParam.toTriple_g_eq_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    rw [hfR, hgR]
    simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_neg, Polynomial.map_X, Polynomial.map_one] using hR
  exact vertical_model_results hm3 j hj1 hlt T
    (FMSParam.toTriple_admissible h) hn_odd hn5 (FMSParam.toTriple_unitCircle h)
    _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)
    (T.q.poly.comp (-X)) hqX_ne (le_of_eq hqX_deg) (Or.inl hdel) hqβ' hpoly_W

/-- **Signed-cycle case 8: `N4(j, k, n)`** (`N = L = ℓ(k+1)`, `σ = ε = +1`, `a = ℓ j`). -/
private theorem N4_high_rank {j k n : ℕ} (h : (FMSParam.N4 j k n).Admissible) :
    ((FMSParam.toTriple h).Lorentzian ∧
      2 < |(FMSParam.toTriple h).traceDifference| ∧
      HGM.Zariski.linearClosure (FMSParam.toTriple h).modelComplexBasis
        (FMSParam.toTriple h).complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup (FMSParam.toTriple h).complexQ) ∧
    (11 ≤ n → HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N4 j k n).pInt (FMSParam.N4 j k n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) := by
  have ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
  set ℓ := (n - 2) / k
  have hℓk : ℓ * k = n - 2 := Nat.div_mul_cancel hk_dvd
  have hn2_odd : Odd (n - 2) := by obtain ⟨r, rfl⟩ := hn_odd; exact ⟨r - 1, by omega⟩
  have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hℓk; omega
  have hℓ_odd : Odd ℓ := by
    rcases Nat.even_or_odd ℓ with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hn2_odd) (hℓk ▸ hev.mul_right k)
    · exact hod
  have hk_odd : Odd k := by
    rcases Nat.even_or_odd k with hev | hod
    · exfalso; exact (Nat.not_even_iff_odd.mpr hn2_odd) (hℓk ▸ hev.mul_left ℓ)
    · exact hod
  have hj_odd : Odd j := by
    rcases Nat.even_or_odd j with hev | hod
    · exfalso
      have h2d : 2 ∣ Nat.gcd j (k + 1) := Nat.dvd_gcd (even_iff_two_dvd.mp hev)
        (even_iff_two_dvd.mp (by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m + 1, by omega⟩))
      rw [hcop.gcd_eq_one] at h2d; omega
    · exact hod
  let L := ℓ * (k + 1)
  have hL_ev : Even L := (by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m + 1, by omega⟩ : Even (k + 1)).mul_left ℓ
  have hL3 : 3 ≤ L := by
    dsimp [L]
    have hlk : 3 ≤ ℓ * k := by omega
    nlinarith
  let a := ℓ * j
  have ha1 : 1 ≤ a := Nat.mul_pos hℓ_pos hj1
  have haL : a < L := by dsimp [a, L]; exact Nat.mul_lt_mul_of_pos_left (by omega) hℓ_pos
  have hLa : L - a = ℓ * (k + 1 - j) := by dsimp [L, a]; rw [← Nat.mul_sub_left_distrib]
  have ha_odd : Odd a := hℓ_odd.mul hj_odd
  have hb_odd : Odd (L - a) := by
    rw [hLa]; exact hℓ_odd.mul (by obtain ⟨r, rfl⟩ := hk_odd; obtain ⟨s, rfl⟩ := hj_odd; exact ⟨r - s, by omega⟩)
  let T := FMSParam.toTriple h
  have hκ2 : T.kappa2 = 3 := FMSParam.toTriple_kappa2 h
  obtain ⟨hqX_ne, hqX_deg, hdel⟩ := triple_delta_factor_odd_kappa2 T (by rw [hκ2]; exact ⟨1, rfl⟩)
  rw [hκ2] at hqX_deg hdel
  -- `qZ = (N4.qInt)(-X)` satisfies `(X^ℓ + 1) * qZ = geomSum L` and `qZ(1) = L / 2`!
  let qZ : ℤ[X] := (FMSParam.N4 j k n).qInt.comp (-X)
  have hqX_eq : T.q.poly.comp (-X) = qZ.map (Int.castRingHom ℝ) := by
    rw [← FMSParam.toTriple_q_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
  have hqZ_mul : (X ^ ℓ + 1 : ℤ[X]) * qZ = geomSum L := by
    have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.N4_gInt_mul h)
    change ((X ^ ℓ - 1 : ℤ[X]) * ((X + 1) ^ 3 * (FMSParam.N4 j k n).qInt)).comp (-X) =
      ((X + 1 : ℤ[X]) ^ 2 * (X ^ L - 1)).comp (-X) at h1
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_odd hℓ_odd, neg_X_pow_even hL_ev] at h1
    have h2 : (1 - X : ℤ[X]) ^ 2 * ((X - 1) * ((X ^ ℓ + 1) * qZ)) =
        (1 - X) ^ 2 * ((X - 1) * geomSum L) := by
      rw [X_sub_one_mul_geomSum]
      linear_combination h1
    have hne1 : ((1 - X : ℤ[X]) ^ 2) ≠ 0 := by
      intro h0; have := congrArg (fun P => P.eval 0) h0; norm_num at this
    have hne2 : (X - 1 : ℤ[X]) ≠ 0 := by
      intro h0; have := congrArg (fun P => P.eval 0) h0; norm_num at this
    exact mul_left_cancel₀ hne2 (mul_left_cancel₀ hne1 h2)
  have hqZ_eval1 : 2 * qZ.eval 1 = (L : ℤ) := by
    have h := congrArg (fun P => P.eval 1) hqZ_mul
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, one_pow, geomSum_eval_one] at h
    linarith
  have hqβ' : Polynomial.aeval (signedCycleR (by omega : 1 ≤ L) 1 (Or.inl rfl)).toLinearMap
      (T.q.poly.comp (-X)) (verticalBetaPrime hL3 a) = 0 := by
    rw [hqX_eq, verticalBetaPrime, map_sub, map_smul, aeval_signedCycleR_onesVec]
    have hβ_aeval : betaCycle hL3 1 (Or.inl rfl) a 1 =
        Polynomial.aeval (signedCycleR (by omega : 1 ≤ L) 1 (Or.inl rfl)).toLinearMap
          (((1 + X) * (1 + X ^ a) : ℤ[X]).map (Int.castRingHom ℝ)) (eucBasis ⟨0, by omega⟩) := by
      simp only [betaCycle, one_smul, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, map_mul, map_add, map_one, Polynomial.aeval_X,
        Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, aeval_linearEquiv_pow,
        LinearEquiv.coe_coe, map_add, pow_succ', LinearEquiv.mul_apply]
    rw [hβ_aeval, ← Module.End.mul_apply, ← map_mul, ← Polynomial.map_mul]
    have hZ : qZ * ((1 + X) * (1 + X ^ a)) = ((1 + X) * blockAltSum ℓ j) * geomSum L := by
      rw [show a = ℓ * j from rfl, add_comm (1 : ℤ[X]) (X ^ (ℓ * j)),
        ← X_pow_add_one_mul_blockAltSum hj_odd]
      calc qZ * ((1 + X) * ((X ^ ℓ + 1) * blockAltSum ℓ j))
          = ((1 + X) * blockAltSum ℓ j) * ((X ^ ℓ + 1) * qZ) := by ring
        _ = _ := by rw [hqZ_mul]
    rw [hZ, Polynomial.map_mul, map_mul, Module.End.mul_apply, aeval_geomSum_e0_onesVec,
      aeval_signedCycleR_onesVec, smul_smul, ← sub_smul]
    have hev1 : (((1 + X : ℤ[X]) * blockAltSum ℓ j).eval 1) = 2 := by
      simp [Polynomial.eval_mul, eval_one_blockAltSum hj_odd]
    rw [hev1]
    have hcoeff : ((2 : ℤ) : ℝ) - (4 / (L : ℝ)) * ((qZ.eval 1 : ℤ) : ℝ) = 0 := by
      have hq1R : 2 * ((qZ.eval 1 : ℤ) : ℝ) = (L : ℝ) := by exact_mod_cast hqZ_eval1
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hL_ne]; push_cast; linarith
    rw [hcoeff, zero_smul]
  have hpoly_W : ((1 - X) ^ 2 * (1 - X ^ L) : ℝ[X]) * (-(T.f.comp (-X))) =
      ((1 + X) ^ 2 * (1 + X ^ a) * (1 + X ^ (L - a))) * T.delta := by
    have hfZ : (1 + X ^ ℓ : ℤ[X]) * (-(FMSParam.N4 j k n).fInt.comp (-X)) =
        (1 + X) ^ 2 * (1 + X ^ a) * (1 + X ^ (L - a)) := by
      have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.N4_fInt_mul j k n)
      dsimp only at h1
      rw [← hLa] at h1
      change ((X ^ ℓ - 1 : ℤ[X]) * (FMSParam.N4 j k n).fInt).comp (-X) =
        ((X - 1 : ℤ[X]) ^ 2 * (X ^ a - 1) * (X ^ (L - a) - 1)).comp (-X) at h1
      simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_odd hℓ_odd, neg_X_pow_odd ha_odd,
        neg_X_pow_odd hb_odd] at h1
      linear_combination h1
    have hgZ : (1 + X ^ ℓ : ℤ[X]) * (FMSParam.N4 j k n).gInt.comp (-X) = (1 - X) ^ 2 * (1 - X ^ L) := by
      have h1 := congrArg (fun P => P.comp (-X)) (FMSParam.N4_gInt_mul h)
      change ((X ^ ℓ - 1 : ℤ[X]) * (FMSParam.N4 j k n).gInt).comp (-X) =
        ((X + 1 : ℤ[X]) ^ 2 * (X ^ L - 1)).comp (-X) at h1
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp, neg_X_pow_odd hℓ_odd, neg_X_pow_even hL_ev] at h1
      linear_combination -h1
    have h1ℓ_ne : (1 + X ^ ℓ : ℤ[X]) ≠ 0 := by
      intro h0; have := congrArg (fun P => P.coeff 0) h0; simp [show (0 : ℕ) ≠ ℓ by omega] at this
    have hcombZ : (1 - X : ℤ[X]) ^ 2 * (1 - X ^ L) * (-(FMSParam.N4 j k n).fInt.comp (-X)) =
        (1 + X) ^ 2 * (1 + X ^ a) * (1 + X ^ (L - a)) * (FMSParam.N4 j k n).gInt.comp (-X) := by
      apply mul_left_cancel₀ h1ℓ_ne
      calc (1 + X ^ ℓ) * ((1 - X) ^ 2 * (1 - X ^ L) * (-(FMSParam.N4 j k n).fInt.comp (-X)))
          = ((1 - X) ^ 2 * (1 - X ^ L)) * ((1 + X ^ ℓ) * (-(FMSParam.N4 j k n).fInt.comp (-X))) := by ring
        _ = ((1 + X ^ ℓ) * (FMSParam.N4 j k n).gInt.comp (-X)) *
              ((1 + X) ^ 2 * (1 + X ^ a) * (1 + X ^ (L - a))) := by rw [← hgZ, hfZ]
        _ = _ := by ring
    have hR := map_int_eq_real hcombZ
    have hfR : T.f.comp (-X) = ((FMSParam.N4 j k n).fInt.comp (-X)).map (Int.castRingHom ℝ) := by
      rw [FMSParam.toTriple_f_eq_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    have hgR : T.delta = ((FMSParam.N4 j k n).gInt.comp (-X)).map (Int.castRingHom ℝ) := by
      change T.g.comp (-X) = _
      rw [FMSParam.toTriple_g_eq_map h, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X]
    rw [hfR, hgR]
    simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_neg, Polynomial.map_X, Polynomial.map_one] using hR
  exact vertical_model_results hL3 a ha1 haL T
    (FMSParam.toTriple_admissible h) hn_odd hn5 (FMSParam.toTriple_unitCircle h)
    _ _ (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)
    (T.q.poly.comp (-X)) hqX_ne (le_of_eq hqX_deg) (Or.inl hdel) hqβ' hpoly_W

/-- **Signed-cycle cases 7–8 (all `M3(j, n)`)**: proper `j < n - 2` plus endpoint `M3(n - 2, n) = N4(1, 1, n)`. -/
private theorem M3_high_rank {j n : ℕ} (h : (FMSParam.M3 j n).Admissible) :
    ((FMSParam.toTriple h).Lorentzian ∧
      2 < |(FMSParam.toTriple h).traceDifference| ∧
      HGM.Zariski.linearClosure (FMSParam.toTriple h).modelComplexBasis
        (FMSParam.toTriple h).complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup (FMSParam.toTriple h).complexQ) ∧
    (11 ≤ n → HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M3 j n).pInt (FMSParam.M3 j n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) := by
  by_cases hlt : j < n - 2
  · exact M3_high_rank_proper h hlt
  · have ⟨hn_odd, hn5, _, hjle, _⟩ := h
    have hjeq : j = n - 2 := by omega
    subst hjeq
    have hN4 : (FMSParam.N4 1 1 n).Admissible :=
      ⟨hn_odd, hn5, le_rfl, one_dvd _, le_rfl, le_rfl, Nat.coprime_one_left _⟩
    obtain ⟨hp, hq⟩ := FMSParam.N4_one_one_eq_M3_end hn_odd hn5
    have hTeq : FMSParam.toTriple h = FMSParam.toTriple hN4 :=
      FMSParam.toTriple_eq_of_pInt_qInt_eq h hN4 rfl hp.symm hq.symm
    obtain ⟨hLZ, hThin⟩ := N4_high_rank hN4
    exact ⟨by rw [hTeq]; exact hLZ, fun hn11 =>
      (FMSParam.thin_iff_of_eq h hN4 rfl hp.symm hq.symm).mpr (hThin hn11)⟩

/-- **Theorem 3.6 (`thm:uniform-ade`, Table 1 seven-family specialization)**:
Every admissible group in the seven FMS families (Table 1) is Lorentzian with `|δ| > 2` and
Zariski dense in `O(Q)` for every odd `n ≥ 5`, and is thin for every odd `n ≥ 11`! -/
theorem uniform_ade_high_rank {F : FMSParam} (h : F.Admissible) :
    ((FMSParam.toTriple h).Lorentzian ∧
      2 < |(FMSParam.toTriple h).traceDifference| ∧
      HGM.Zariski.linearClosure (FMSParam.toTriple h).modelComplexBasis
        (FMSParam.toTriple h).complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup (FMSParam.toTriple h).complexQ) ∧
    (11 ≤ F.dim → HGM.CompanionCoordinates.Thin (FMSParam.toTriple h) F.pInt F.qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) := by
  cases F with
  | M1 j n => exact M1_high_rank h
  | M2 j n => exact M2_high_rank h
  | M3 j n => exact M3_high_rank h
  | N1 j k n => exact N1_high_rank h
  | N2 j k n => exact N2_high_rank h
  | N3 j k n => exact N3_high_rank h
  | N4 j k n => exact N4_high_rank h

/-- Corollary of Theorem 3.6: every admissible FMS parameter (`n ≥ 5` odd) is Lorentzian
with `2 < |δ|` and Zariski dense in `O(Q)`. -/
theorem FMSParam.lorentzian_and_zariski_dense {F : FMSParam} (h : F.Admissible) :
    (FMSParam.toTriple h).Lorentzian ∧
    2 < |(FMSParam.toTriple h).traceDifference| ∧
    HGM.Zariski.linearClosure (FMSParam.toTriple h).modelComplexBasis
      (FMSParam.toTriple h).complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup (FMSParam.toTriple h).complexQ :=
  (uniform_ade_high_rank h).1

/-- Corollary of Theorem 3.6: every admissible FMS parameter in odd degree `n ≥ 11` is thin. -/
theorem FMSParam.thin_of_eleven_le {F : FMSParam} (h : F.Admissible) (hn11 : 11 ≤ F.dim) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h) F.pInt F.qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) :=
  (uniform_ade_high_rank h).2 hn11

end HGM.Lorentzian
