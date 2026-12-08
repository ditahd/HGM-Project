import HGM.Lorentzian.IntrinsicADE.CoxeterStar
import HGM.Lorentzian.OriginInterlace.Basic
import HGM.Lorentzian.UniversalADE.Cases
import HGM.Lorentzian.Separators.SeparatorCert
import HGM.Lorentzian.Classification.ScalarShiftRigidity
import HGM.Lorentzian.Classification.Families

/-!
# Intrinsic Star Witnesses & Proposition 8.7 (`prop:star-witnesses`) on `RationalCore.Model`

This module transports all **28 star-witness classes** of **Proposition 8.7 (`prop:star-witnesses`)**
directly onto the intrinsic Euclidean orbit space `M.space` of `RationalCore.Model` and proves their
Lorentzian signature, Zariski density, and thinness directly via **Corollary 8.4**
(`RationalCore.Model.intrinsic_vertical` / `RationalCore.Model.intrinsic_hemisphere`):

1. **Universal even-dilation minuscule star engine (`Model.even_dilated_minuscule_star_witness`)**:
   - `Model.add_R_mem_vertical_S` & `Model.sum_even_R_pow_mem_vertical_S`: for ANY even dilation
     `ℓ = 2k`, the diagonal repetition `y = ∑ r < 2k, (M.space.R ^ r) u₀` lies in `M.space.vertical.S`,
     has `‖y‖² = 2k · ‖u₀‖²`, and lies in `M.alcoveStar` whenever `u₀` lies in the single-block alcove
     star.
   - Exact all-rank `A_m` fundamental weight star theorem (`aCartan_minuscule_weight`, `‖ω_j‖² = j(m+1-j)/(m+1)`),
     plus Bourbaki minuscule weights for `E_6` (`‖w_6‖² = 4/3`) and `E_7` (`‖w_7‖² = 3/2`).
2. **Proposition 8.7(i)**:
   - `star_witness_origins_intrinsic`: universal intrinsic star-witness thinness over ALL 20 doubled-`E_6`
     (`n = 13`, `‖y‖² = 8/3`) and doubled-`E_7` (`n = 15`, `‖y‖² = 3`) origins (seeds `B`–`K`, both signs, `ℓ = 2`).
   - `star_witness_cyc20_intrinsic`: explicit intrinsic star witnesses `y ∈ M.space.vertical.S ∩ M.alcoveStar`
     on the dual `RationalCore.Model` for all 20 explicit `mkCycTriple` classes in `doubledE6E7List`.
3. **Proposition 8.7(ii)**:
   - `star_witness_generic_deg9_intrinsic`: explicit intrinsic star witnesses for `A1.1.1.4.12_B2.20` (`A_4^2`, `12/5`),
     `A1.1.1.4.8_B2.20` (`A_4^2`, `12/5`), and `A1.1.1.4.8_B2.24` (`A_2^4`, `8/3`) directly via `interlacingPair_pureAD` +
     `even_dilated_minuscule_star_witness`.
4. **Proposition 8.7(iii)**:
   - `prop_8_7_iii_M3_intrinsic`: for EVERY odd `m ≥ 5` (including `M_3(5, 7)` with `5/2` and `M_3(7, 9)`
     with `7/2`), intrinsic `A_1^m` star witness `y = (1/2) ∑ e_r ∈ M.space.vertical.S ∩ M.alcoveStar`
     (`S = ⊤`, `‖y‖² = m/2 > 2`), proving thinness directly via `Model.intrinsic_vertical`.
   - `prop_8_7_iii_hemisphere_intrinsic`: exact printed hemisphere witnesses `y_9` (`20/9`), `y_{10}` (`12/5`),
     `y_{12}` (`8/3`) transported by cyclic isometry directly onto `M.space.vertical.S ∩ z₀^⊥ ∩ M.alcoveStar`
     for `N_3(4, 8, 9)`, `N_2(2, 4, 9)` (via dual `N_3(2, 4, 9)`), and `N_2(1, 2, 9)` (via dual `N_3(1, 2, 9)`),
     proving thinness directly via `Model.intrinsic_hemisphere` (+ `dual_thin_iff`).
-/

noncomputable section

namespace HGM.Lorentzian.IntrinsicStarWitness

open Polynomial Matrix Finset
open HGM.Core.RootLatticeADE
open HGM.Lorentzian HGM.Lorentzian.RationalCore
open HGM.Lorentzian.Classification HGM.Lorentzian.ClassificationBridge
open HGM.Lorentzian.McKeeSmyth HGM.Lorentzian.CyclotomicTable
open HGM.Lorentzian.OrbitBridge HGM.Lorentzian.UniversalADE
open HGM.Lorentzian.UniversalADECases HGM.Lorentzian.UniformADEEngineData
open HGM.Lorentzian.IntrinsicCoxeterStar
open scoped BigOperators

/-! ### 1. Universal Vertical Subspace Lemma & Even-Dilation Star Engine on `RationalCore.Model` -/

/-- Any `RationalCore.Model D b a` automatically has `a ≠ 0` (since `M.form a a = 2`). -/
theorem _root_.HGM.Lorentzian.RationalCore.Model.ha {P Q : ℤ[X]} {D : InterlacingData P Q}
    {b : Bool} {a : E D} (M : Model D b a) : a ≠ 0 := by
  intro h0
  let F := M.form
  have h2 : F a a = 2 := M.normalized.norm
  rw [h0, map_zero] at h2
  norm_num at h2

/-- Any `RationalCore.Model D b a` automatically has `∃ x, x - S D (!b) ((S D b).symm x) = a`
(namely `x = (1/2) • a`, since `M.reflection` gives `x - S D (!b) ((S D b).symm x) = M.form a x • a`). -/
theorem _root_.HGM.Lorentzian.RationalCore.Model.he {P Q : ℤ[X]} {D : InterlacingData P Q}
    {b : Bool} {a : E D} (M : Model D b a) : ∃ x, x - S D (!b) ((S D b).symm x) = a := by
  refine ⟨(1 / 2 : ℚ) • a, ?_⟩
  rw [M.reflection ((1 / 2 : ℚ) • a), map_smul, M.normalized.norm]
  norm_num

/-- The `M.space.R`-orbit of `M.space.emb a` spans all of `ℝ^{D.m}`. -/
theorem _root_.HGM.Lorentzian.RationalCore.Model.orbit_R_spanning {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D}
    (M : Model D b a) :
    Submodule.span ℝ (Set.range fun k : ℕ => (M.space.R ^ k) (M.space.emb a)) = ⊤ := by
  have hS : ∀ k : ℕ, M.space.emb ((R D b ^ k) a) = (M.space.R ^ k) (M.space.emb a) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply,
        R_apply, map_neg, M.space.map₀, neg_neg, ih]
  apply top_unique
  rw [← M.space.spanning, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Submodule.span ℚ (Set.range fun i : Fin D.m => (R D b ^ i.val) a) := by
    rw [(signed_initial_basis D b a M.ha M.he).2]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [hS i.val]
    exact Submodule.subset_span ⟨i.val, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu =>
    rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    exact Submodule.smul_mem _ _ hu

/-- For EVERY `x ∈ ℝ^{D.m}`, `x + M.space.R x ∈ M.space.vertical.S`. -/
theorem _root_.HGM.Lorentzian.RationalCore.Model.add_R_mem_vertical_S {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D}
    (M : Model D b a) (x : EuclideanSpace ℝ (Fin D.m)) :
    x + M.space.R x ∈ M.space.vertical.S := by
  have hx : x ∈ Submodule.span ℝ (Set.range fun k : ℕ => (M.space.R ^ k) (M.space.emb a)) := by
    rw [M.orbit_R_spanning]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    have hcomm : M.space.R ((M.space.R ^ k) (M.space.emb a)) =
        (M.space.R ^ k) (M.space.R (M.space.emb a)) := by
      rw [← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← pow_succ', ← pow_succ]
    rw [hcomm, ← map_add]
    change (M.space.R ^ k) M.space.vertical.β ∈ VerticalRealization.rotationSpan M.space.R M.space.vertical.β
    rw [← zpow_natCast]
    exact Submodule.subset_span ⟨(k : ℤ), rfl⟩
  | zero => rw [map_zero, add_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    rw [map_add, show u + v + (M.space.R u + M.space.R v) = (u + M.space.R u) + (v + M.space.R v) by abel]
    exact Submodule.add_mem _ hu hv
  | smul c u _ hu =>
    rw [map_smul, ← smul_add]; exact Submodule.smul_mem _ c hu

/-- For ANY even dilation `2 * k` and ANY vector `u₀`, the diagonal sum
`∑ r : Fin (2 * k), (M.space.R ^ r.val) u₀` automatically lies in `M.space.vertical.S`! -/
theorem _root_.HGM.Lorentzian.RationalCore.Model.sum_even_R_pow_mem_vertical_S {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool}
    {a : E D} (M : Model D b a) (k : ℕ) (u₀ : EuclideanSpace ℝ (Fin D.m)) :
    ∑ r : Fin (2 * k), (M.space.R ^ r.val) u₀ ∈ M.space.vertical.S := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    let e : Fin (2 * (k + 1)) ≃ Fin (2 * k + 2) := finCongr h2
    have hsum : ∑ r : Fin (2 * (k + 1)), (M.space.R ^ r.val) u₀ =
        ∑ r : Fin (2 * k + 2), (M.space.R ^ r.val) u₀ :=
      Equiv.sum_comp e (fun r : Fin (2 * k + 2) => (M.space.R ^ r.val) u₀)
    rw [hsum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
    refine Submodule.add_mem _ ih ?_
    have hpair : (M.space.R ^ (2 * k)) u₀ + (M.space.R ^ (2 * k + 1)) u₀ =
        (M.space.R ^ (2 * k)) u₀ + M.space.R ((M.space.R ^ (2 * k)) u₀) := by
      rw [pow_succ', LinearEquiv.mul_apply]
    simpa [hpair] using M.add_R_mem_vertical_S ((M.space.R ^ (2 * k)) u₀)

/-- Helper: `S D b ^ k` maps `M.space.emb` by `(-M.space.R) ^ k`. -/
private theorem Model.emb_S_pow {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D}
    (M : Model D b a) (k : ℕ) (x : E D) :
    M.space.emb ((S D b ^ k) x) = ((-1 : ℝ) ^ k) • (M.space.R ^ k) (M.space.emb x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply, M.space.map₀, ih, map_smul, pow_succ', neg_one_mul,
      neg_smul, ← LinearEquiv.mul_apply, ← pow_succ']

/-- Helper: `M.space.R ^ k` is an isometry preserving `M.realRoots`. -/
private theorem Model.R_pow_isom {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D}
    (M : Model D b a) (k : ℕ) (u v : EuclideanSpace ℝ (Fin D.m)) :
    inner ℝ ((M.space.R ^ k) u) ((M.space.R ^ k) v) = inner ℝ u v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, M.space.hR, ih]

private theorem Model.R_pow_mem_realRoots {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool}
    {a : E D} (M : Model D b a) (k : ℕ) {α : EuclideanSpace ℝ (Fin D.m)} (hα : α ∈ M.realRoots) :
    (M.space.R ^ k) α ∈ M.realRoots := by
  induction k with
  | zero => simpa using hα
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply]
    exact (M.rotation_mem_realRoots _).mpr ih

private theorem Model.R_pow_symm_mem_realRoots {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool}
    {a : E D} (M : Model D b a) (k : ℕ) {α : EuclideanSpace ℝ (Fin D.m)} (hα : α ∈ M.realRoots) :
    (M.space.R ^ k).symm α ∈ M.realRoots := by
  induction k generalizing α with
  | zero => simpa using hα
  | succ k ih =>
    have h1 : M.space.R.symm α ∈ M.realRoots := by
      have := (M.rotation_mem_realRoots (M.space.R.symm α)).mp (by simpa using hα)
      exact this
    have heq : (M.space.R ^ (k + 1)).symm α = (M.space.R ^ k).symm (M.space.R.symm α) := by
      apply (M.space.R ^ (k + 1)).injective
      rw [(M.space.R ^ (k + 1)).apply_symm_apply, pow_succ', LinearEquiv.mul_apply,
        (M.space.R ^ k).apply_symm_apply, M.space.R.apply_symm_apply]
    rw [heq]; exact ih h1

/-- Helper: `BZ K` is positive definite and even for any `IsADECartan m K` (`m ≥ 1`). -/
private theorem isADECartan_BZ_ge_two {m : ℕ} {K : Matrix (Fin m) (Fin m) ℤ}
    (hADE : IsADECartan m K) {v : Fin m → ℤ} (hv : v ≠ 0) : 2 ≤ BZ K v v := by
  by_cases hm1 : m = 1
  · subst hm1
    have hK : K = aCartan 1 := by
      rcases hADE with ⟨_, rfl⟩ | ⟨h4, _⟩ | ⟨hE, _⟩ <;> first | rfl | omega
    subst hK
    have h0 : v 0 ≠ 0 := fun h => hv (by ext i; fin_cases i; exact h)
    have hpos : 0 < v 0 * v 0 := mul_self_pos.mpr h0
    have hbz : BZ (aCartan 1) v v = 2 * (v 0 * v 0) := by
      simp [BZ, dotProduct, Matrix.mulVec, aCartan]; ring
    omega
  · have hm2 : 2 ≤ m := by
      rcases hADE with ⟨h1, _⟩ | ⟨h4, _⟩ | ⟨hE, _⟩ <;> omega
    exact (cartanRootData_of_isADECartan hADE hm2).BZ_ge_two_of_ne_zero hv

private theorem isADECartan_BZ_nonneg {m : ℕ} {K : Matrix (Fin m) (Fin m) ℤ}
    (hADE : IsADECartan m K) (v : Fin m → ℤ) : 0 ≤ BZ K v v := by
  by_cases hv : v = 0
  · rw [hv, BZ_zero_left]
  · linarith [isADECartan_BZ_ge_two hADE hv]

/-- Helper: `BZ K (Pi.single i 1) v = ∑ j, K i j * v j`. -/
private theorem BZ_single_left {m : ℕ} (K : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) (v : Fin m → ℤ) :
    BZ K (Pi.single i 1) v = ∑ j : Fin m, K i j * v j := by
  simp only [BZ, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem add_mul_lt_mul {a b m ℓ : ℕ} (ha : a < ℓ) (hb : b < m) : a + ℓ * b < m * ℓ := by
  have h1 : a + ℓ * b < ℓ + ℓ * b := Nat.add_lt_add_right ha (ℓ * b)
  have h2 : ℓ + ℓ * b = ℓ * (b + 1) := by ring
  have h3 : ℓ * (b + 1) ≤ ℓ * m := Nat.mul_le_mul_left ℓ hb
  have h4 : ℓ * m = m * ℓ := Nat.mul_comm ℓ m
  omega

/-- Helper 1 for `even_dilated_minuscule_star_witness`: residue-block subspaces `B t` of `M.space`
for an evenly dilated core `(P, Q) = (pair.1(X^ℓ), pair.2(X^ℓ))`, pairwise orthogonal, cyclically
permuted by `M.space.R`, and containing the `S D (!b)` orbit. -/
private theorem even_dilated_residue_blocks {P Q : ℤ[X]} {D : InterlacingData P Q}
    {b : Bool} {a : E D} (M : Model D b a)
    {pair : ℤ[X] × ℤ[X]} {m ℓ : ℕ}
    (hℓ : 0 < ℓ) (hm_pos : 0 < m)
    (hP : P = pair.1.comp (X ^ ℓ)) (hQ : Q = pair.2.comp (X ^ ℓ))
    (hm : D.m = m * ℓ)
    (hpm : pair.1.Monic) (hqm : pair.2.Monic) (hpd : pair.1.natDegree = m) (hqd : pair.2.natDegree = m) :
    let B : Fin ℓ → Submodule ℝ (EuclideanSpace ℝ (Fin D.m)) :=
      fun t => Submodule.span ℝ (Set.range fun i : Fin m => M.space.emb ((S D b ^ (t.val + ℓ * i.val)) a))
    (∀ (t s : Fin ℓ), t ≠ s → ∀ u ∈ B t, ∀ v ∈ B s, inner ℝ u v = 0) ∧
    (∀ (t : Fin ℓ) (u : EuclideanSpace ℝ (Fin D.m)), u ∈ B ⟨0, hℓ⟩ → (M.space.R ^ t.val) u ∈ B t) ∧
    (∀ n : ℕ, M.space.emb ((S D (!b) ^ n) a) ∈ B ⟨n % ℓ, Nat.mod_lt _ hℓ⟩) := by
  intro B
  let seedPoly : Bool → ℤ[X] := fun c => if c then pair.1 else pair.2
  have hpoly_dil : ∀ c : Bool, poly D c = (seedPoly c).comp (X ^ ℓ) := fun c => by
    cases c <;> simp [poly, seedPoly, hP, hQ]
  have hseed_mon : ∀ c : Bool, (seedPoly c).Monic := fun c => by
    cases c <;> simpa [seedPoly] using (by first | exact hpm | exact hqm)
  have hseed_deg : ∀ c : Bool, (seedPoly c).natDegree = m := fun c => by
    cases c <;> simpa [seedPoly] using (by first | exact hpd | exact hqd)
  have hB_orth : ∀ (t s : Fin ℓ), t ≠ s → ∀ u ∈ B t, ∀ v ∈ B s, inner ℝ u v = 0 := by
    intro t s hts u hu v hv
    have hgen : ∀ (i j : Fin m),
        inner ℝ (M.space.emb ((S D b ^ (t.val + ℓ * i.val)) a))
                (M.space.emb ((S D b ^ (s.val + ℓ * j.val)) a)) = 0 := by
      intro i j
      rw [M.space.pairing]
      have hidx_i : t.val + ℓ * i.val < D.m := hm ▸ add_mul_lt_mul t.isLt i.isLt
      have hidx_j : s.val + ℓ * j.val < D.m := hm ▸ add_mul_lt_mul s.isLt j.isLt
      let ki : Fin D.m := ⟨t.val + ℓ * i.val, hidx_i⟩
      let kj : Fin D.m := ⟨s.val + ℓ * j.val, hidx_j⟩
      have hki : (orbitEquiv D b a M.ha M.he (Pi.single ki 1) : E D) = (S D b ^ (t.val + ℓ * i.val)) a :=
        orbitEquiv_single D b a M.ha M.he ki
      have hkj : (orbitEquiv D b a M.ha M.he (Pi.single kj 1) : E D) = (S D b ^ (s.val + ℓ * j.val)) a :=
        orbitEquiv_single D b a M.ha M.he kj
      rw [← hki, ← hkj, orbitEquiv_pairing D b a M.ha M.he M.normalized]
      rw [BZ_single_single, hpoly_dil (!b), hpoly_dil b]
      have hgram : momentGram ((seedPoly (!b)).comp (X ^ ℓ)) ((seedPoly b).comp (X ^ ℓ)) D.m ki kj = 0 := by
        have hdg := dilated_gram (seedPoly (!b)) (seedPoly b) m ℓ hℓ i j t s
        rw [if_neg hts] at hdg
        have heq_m : momentGram ((seedPoly (!b)).comp (X ^ ℓ)) ((seedPoly b).comp (X ^ ℓ)) D.m ki kj =
            momentGram ((seedPoly (!b)).comp (X ^ ℓ)) ((seedPoly b).comp (X ^ ℓ)) (m * ℓ)
              (finProdFinEquiv (i, t)) (finProdFinEquiv (j, s)) := by
          unfold momentGram
          have hki_v : ki.val = (finProdFinEquiv (i, t)).val := rfl
          have hkj_v : kj.val = (finProdFinEquiv (j, s)).val := rfl
          rw [hki_v, hkj_v, hm]
        rw [heq_m, hdg]
      rw [hgram]; simp
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hv using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hgen i j
      | zero => simp
      | add y₁ y₂ _ _ hy₁ hy₂ => rw [inner_add_right, hy₁, hy₂, add_zero]
      | smul c y _ hy => rw [real_inner_smul_right, hy, mul_zero]
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ => rw [inner_add_left, hx₁, hx₂, add_zero]
    | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have hS_pow_B0 : M.space.emb ((S D b ^ (ℓ * m)) a) ∈ B ⟨0, hℓ⟩ := by
    have hann : Polynomial.aeval (S D b).toLinearMap ((poly D b).map (Int.castRingHom ℚ)) a = 0 := by
      rw [← S_charpoly D b]; exact LinearMap.aeval_self_charpoly (S D b).toLinearMap ▸ rfl
    rw [hpoly_dil b, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X] at hann
    let fQ : ℚ[X] := (seedPoly b).map (Int.castRingHom ℚ)
    have hfQ_mon : fQ.Monic := (hseed_mon b).map _
    have hfQ_deg : fQ.natDegree = m := by
      dsimp only [fQ]; rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; exact hseed_deg b
    have hfQ_eq : fQ = X ^ m + ∑ j : Fin m, C (fQ.coeff j.val) * X ^ j.val := by
      ext d
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finset_sum_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hdm : d < m
      · rw [if_neg (by omega), zero_add, Finset.sum_eq_single ⟨d, hdm⟩]
        · simp
        · intro j _ hj; rw [if_neg]; intro h; exact hj (Fin.ext h.symm)
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have h0 : ∑ j : Fin m, (if d = j.val then fQ.coeff j.val else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => if_neg (by omega)
        rw [h0, add_zero]
        by_cases hdeq : d = m
        · subst hdeq; rw [if_pos rfl, ← hfQ_deg]; exact hfQ_mon.leadingCoeff
        · rw [if_neg hdeq]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hann' : Polynomial.aeval ((S D b).toLinearMap ^ ℓ) fQ a = 0 := by
      simpa [fQ, Polynomial.aeval_comp] using hann
    rw [hfQ_eq, map_add, map_pow, Polynomial.aeval_X, map_sum] at hann'
    have hpow_lm : ∀ n : ℕ, (((S D b).toLinearMap ^ ℓ) ^ n) a = (S D b ^ (ℓ * n)) a := fun n => by
      rw [← pow_mul, linearEquiv_toLinearMap_pow_apply]
    have hmain : (S D b ^ (ℓ * m)) a =
        -∑ j : Fin m, fQ.coeff j.val • (S D b ^ (ℓ * j.val)) a := by
      have hsum_eval : (∑ j : Fin m, Polynomial.aeval ((S D b).toLinearMap ^ ℓ)
            (C (fQ.coeff j.val) * X ^ j.val)) a =
          ∑ j : Fin m, fQ.coeff j.val • (S D b ^ (ℓ * j.val)) a := by
        simp only [LinearMap.sum_apply, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, Module.End.mul_apply, LinearMap.smul_apply,
          Module.End.one_apply, hpow_lm]
      have h1 : (S D b ^ (ℓ * m)) a + ∑ j : Fin m, fQ.coeff j.val • (S D b ^ (ℓ * j.val)) a = 0 := by
        rw [← hpow_lm m, ← hsum_eval]; exact hann'
      exact eq_neg_of_add_eq_zero_left h1
    rw [hmain, map_neg, map_sum]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => ?_)
    rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by simp⟩)
  have hR_step : ∀ (t : Fin ℓ) (u : EuclideanSpace ℝ (Fin D.m)), u ∈ B t →
      M.space.R u ∈ B ⟨(t.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := by
    intro t u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have hR_emb : M.space.R (M.space.emb ((S D b ^ (t.val + ℓ * i.val)) a)) =
          -M.space.emb ((S D b ^ (t.val + 1 + ℓ * i.val)) a) := by
        have hstep := M.space.map₀ ((S D b ^ (t.val + ℓ * i.val)) a)
        have hpow : S D b ((S D b ^ (t.val + ℓ * i.val)) a) = (S D b ^ (t.val + 1 + ℓ * i.val)) a := by
          rw [show t.val + 1 + ℓ * i.val = (t.val + ℓ * i.val) + 1 by omega, pow_succ', LinearEquiv.mul_apply]
        rw [hpow] at hstep
        exact neg_eq_iff_eq_neg.mp hstep.symm
      rw [hR_emb]
      refine Submodule.neg_mem _ ?_
      by_cases hlt : t.val + 1 < ℓ
      · rw [show (⟨(t.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = ⟨t.val + 1, hlt⟩ from
          Fin.ext (Nat.mod_eq_of_lt hlt)]
        exact Submodule.subset_span ⟨i, rfl⟩
      · have ht_eq : t.val + 1 = ℓ := by omega
        have hmod : (⟨(t.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = ⟨0, hℓ⟩ :=
          Fin.ext (by simp [ht_eq])
        rw [hmod]
        by_cases hi : i.val + 1 < m
        · have heq : t.val + 1 + ℓ * i.val = 0 + ℓ * (i.val + 1) := by rw [ht_eq]; ring
          rw [heq]; exact Submodule.subset_span ⟨⟨i.val + 1, hi⟩, rfl⟩
        · have him : i.val + 1 = m := by omega
          have heq : t.val + 1 + ℓ * i.val = ℓ * m :=
            calc t.val + 1 + ℓ * i.val = ℓ + ℓ * i.val := by rw [ht_eq]
              _ = ℓ * (i.val + 1) := by ring
              _ = ℓ * m := by rw [him]
          rw [heq]; exact hS_pow_B0
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  have hR_pow_B0 : ∀ (t : Fin ℓ) (u : EuclideanSpace ℝ (Fin D.m)), u ∈ B ⟨0, hℓ⟩ →
      (M.space.R ^ t.val) u ∈ B t := by
    intro t u hu
    have hgo : ∀ n : ℕ, (M.space.R ^ n) u ∈ B ⟨n % ℓ, Nat.mod_lt _ hℓ⟩ := by
      intro n; induction n with
      | zero => simpa using hu
      | succ n ih =>
        rw [pow_succ', LinearEquiv.mul_apply]
        have hnext := hR_step ⟨n % ℓ, Nat.mod_lt _ hℓ⟩ _ ih
        have hmod : (⟨(n % ℓ + 1) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = ⟨(n + 1) % ℓ, Nat.mod_lt _ hℓ⟩ :=
          Fin.ext (by simp [Nat.add_mod])
        exact hmod ▸ hnext
    have h := hgo t.val
    have hfin : (⟨t.val % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
    rwa [hfin] at h
  have hS_other_B : ∀ n : ℕ, M.space.emb ((S D (!b) ^ n) a) ∈ B ⟨n % ℓ, Nat.mod_lt _ hℓ⟩ := by
    intro n; induction n with
    | zero => exact Submodule.subset_span ⟨⟨0, hm_pos⟩, by simp⟩
    | succ n ih =>
      rw [pow_succ', LinearEquiv.mul_apply]
      have hrefl : S D (!b) ((S D (!b) ^ n) a) =
          S D b ((S D (!b) ^ n) a) - M.form a (S D b ((S D (!b) ^ n) a)) • a := by
        have h := M.reflection (S D b ((S D (!b) ^ n) a))
        change S D (!b) ((S D b).symm (S D b ((S D (!b) ^ n) a))) =
          S D b ((S D (!b) ^ n) a) - M.form a (S D b ((S D (!b) ^ n) a)) • a at h
        rwa [(S D b).symm_apply_apply] at h
      rw [hrefl, map_sub, map_smul, ← Rat.cast_smul_eq_qsmul ℝ, M.space.map₀]
      have hR_mem : M.space.R (M.space.emb ((S D (!b) ^ n) a)) ∈ B ⟨(n + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := by
        have h1 := hR_step ⟨n % ℓ, Nat.mod_lt _ hℓ⟩ _ ih
        have hmod : (⟨(n % ℓ + 1) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = ⟨(n + 1) % ℓ, Nat.mod_lt _ hℓ⟩ :=
          Fin.ext (by simp [Nat.add_mod])
        exact hmod ▸ h1
      by_cases h0 : (n + 1) % ℓ = 0
      · have ha0 : M.space.emb a ∈ B ⟨(n + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := by
          have hfin : (⟨(n + 1) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = ⟨0, hℓ⟩ := Fin.ext h0
          rw [hfin]; exact Submodule.subset_span ⟨⟨0, hm_pos⟩, by simp⟩
        exact Submodule.sub_mem _ (Submodule.neg_mem _ hR_mem) (Submodule.smul_mem _ _ ha0)
      · have hne : (⟨0, hℓ⟩ : Fin ℓ) ≠ ⟨(n + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := Fin.ne_of_val_ne (Ne.symm h0)
        have ha0 : M.space.emb a ∈ B ⟨0, hℓ⟩ := Submodule.subset_span ⟨⟨0, hm_pos⟩, by simp⟩
        have horth : inner ℝ (M.space.emb a) (M.space.emb (S D b ((S D (!b) ^ n) a))) = 0 := by
          rw [M.space.map₀, inner_neg_right, hB_orth _ _ hne _ ha0 _ hR_mem, neg_zero]
        rw [M.space.pairing] at horth
        have hq0 : M.form a (S D b ((S D (!b) ^ n) a)) = 0 := by exact_mod_cast horth
        rw [hq0, Rat.cast_zero, zero_smul, sub_zero]
        exact Submodule.neg_mem _ hR_mem
  exact ⟨hB_orth, hR_pow_B0, hS_other_B⟩

/-- Helper 2 for `even_dilated_minuscule_star_witness`: block-aligned `CartanSum` isometry
`F : lattice D b a ≃ₗ[ℤ] (Fin ℓ → Fin m → ℤ)` whose `t`-th summand lands inside `B t`. -/
private theorem even_dilated_aligned_cartanSum {P Q : ℤ[X]} {D : InterlacingData P Q}
    {b : Bool} {a : E D} (M : Model D b a)
    {pair : ℤ[X] × ℤ[X]} {m ℓ : ℕ} {K : Matrix (Fin m) (Fin m) ℤ}
    (hℓ : 0 < ℓ) (hP : P = pair.1.comp (X ^ ℓ)) (hQ : Q = pair.2.comp (X ^ ℓ))
    (hm : D.m = m * ℓ) (hSeed : SeedCartan pair m K)
    (hS_other_B : ∀ n : ℕ, M.space.emb ((S D (!b) ^ n) a) ∈
      Submodule.span ℝ (Set.range fun i : Fin m =>
        M.space.emb ((S D b ^ ((n % ℓ) + ℓ * i.val)) a))) :
    ∃ F : lattice D b a ≃ₗ[ℤ] (Fin ℓ → Fin m → ℤ),
      (∀ x y : lattice D b a, M.form x.val y.val = ((∑ t, BZ K (F x t) (F y t) : ℤ) : ℚ)) ∧
      (∀ (t : Fin ℓ) (v : Fin m → ℤ),
        M.space.emb (F.symm (Pi.single t v)).val ∈
          Submodule.span ℝ (Set.range fun i : Fin m =>
            M.space.emb ((S D b ^ (t.val + ℓ * i.val)) a))) := by
  classical
  let B : Fin ℓ → Submodule ℝ (EuclideanSpace ℝ (Fin D.m)) :=
    fun t => Submodule.span ℝ (Set.range fun i : Fin m => M.space.emb ((S D b ^ (t.val + ℓ * i.val)) a))
  obtain ⟨p_s, q_s, hpq, f_seed, hf_seed⟩ := hSeed
  have hor_c : ∃ c : Bool, poly D (!c) = p_s.comp (X ^ ℓ) ∧ poly D c = q_s.comp (X ^ ℓ) := by
    rcases hpq with heq | heq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨false, hP, hQ⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨true, hQ, hP⟩
  obtain ⟨c, hc₁, hc₂⟩ := hor_c
  -- Step A: Opaque coordinate equivalence `g₀ : lattice D b a ≃ₗ[ℤ] (Fin D.m → ℤ)` (modeled on `IntrinsicAD.orbit_coordinates`)
  have hcoord_dm :
      ∃ F₀ : lattice D b a ≃ₗ[ℤ] (Fin D.m → ℤ),
        (∀ x y : lattice D b a,
          M.form x.val y.val = (BZ (momentGram (poly D (!c)) (poly D c) D.m) (F₀ x) (F₀ y) : ℚ)) ∧
        (∀ k : Fin D.m, (F₀.symm (Pi.single k 1)).val = (S D c ^ k.val) a) := by
    have hc : c = b ∨ c = !b := by cases b <;> cases c <;> simp
    rcases hc with rfl | rfl
    · let f := orbitEquiv D c a M.ha M.he
      refine ⟨f.symm, fun x y => ?_, fun k => ?_⟩
      · simpa only [f, LinearEquiv.apply_symm_apply] using
          orbitEquiv_pairing D c a M.ha M.he M.normalized (f.symm x) (f.symm y)
      · simpa only [f, LinearEquiv.symm_symm] using orbitEquiv_single D c a M.ha M.he k
    · rw [← lattice_switch D b a M.ha M.he M.normalized]
      have he' := exceptional_switch D b a M.he
      let f := orbitEquiv D (!b) a M.ha he'
      refine ⟨f.symm, fun x y => ?_, fun k => ?_⟩
      · simpa only [f, LinearEquiv.apply_symm_apply] using
          orbitEquiv_pairing D (!b) a M.ha he' (normalized_switch D b M.normalized) (f.symm x) (f.symm y)
      · simpa only [f, LinearEquiv.symm_symm] using orbitEquiv_single D (!b) a M.ha he' k
  rw [hc₁, hc₂] at hcoord_dm
  let Coords (n : ℕ) :=
    ∃ F₀ : lattice D b a ≃ₗ[ℤ] (Fin n → ℤ),
      (∀ x y : lattice D b a,
        M.form x.val y.val = (BZ (momentGram (p_s.comp (X ^ ℓ)) (q_s.comp (X ^ ℓ)) n) (F₀ x) (F₀ y) : ℚ)) ∧
      (∀ k : Fin n, (F₀.symm (Pi.single k 1)).val = (S D c ^ k.val) a)
  change Coords D.m at hcoord_dm
  have hcoord_ml : Coords (m * ℓ) := hm ▸ hcoord_dm
  obtain ⟨g₀, hg₀_pair, hg₀_single⟩ := hcoord_ml
  -- Step B: Residue-block splitting `g := g₀.trans (residueBlocks m ℓ)` and `F := g.trans (piCongrRight f_seed)`
  have hres_isom : ∀ u v : Fin (m * ℓ) → ℤ,
      BZ (momentGram (p_s.comp (X ^ ℓ)) (q_s.comp (X ^ ℓ)) (m * ℓ)) u v =
        ∑ t : Fin ℓ, BZ (momentGram p_s q_s m) (residueBlocks m ℓ u t) (residueBlocks m ℓ v t) := by
    intro u v
    simp only [BZ, Matrix.mulVec, dotProduct]
    have hsb : ∀ f : Fin (m * ℓ) → ℤ, ∑ k, f k = ∑ t : Fin ℓ, ∑ i : Fin m, f (finProdFinEquiv (i, t)) := by
      intro f; rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
    rw [hsb]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hsb, Finset.sum_comm]
    simp only [dilated_gram p_s q_s m ℓ hℓ, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rfl
  let g : lattice D b a ≃ₗ[ℤ] (Fin ℓ → Fin m → ℤ) := g₀.trans (residueBlocks m ℓ)
  let F : lattice D b a ≃ₗ[ℤ] (Fin ℓ → Fin m → ℤ) :=
    g.trans (LinearEquiv.piCongrRight fun _ : Fin ℓ => f_seed)
  have hF_pair : ∀ x y : lattice D b a, M.form x.val y.val = ((∑ t, BZ K (F x t) (F y t) : ℤ) : ℚ) := by
    intro x y
    rw [hg₀_pair x y, hres_isom (g₀ x) (g₀ y)]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [F, g, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, hf_seed]
  have hF_block : ∀ (t : Fin ℓ) (v : Fin m → ℤ),
      M.space.emb (F.symm (Pi.single t v)).val ∈ B t := by
    intro t v
    have hsingle : ∀ i : Fin m, M.space.emb (g.symm (Pi.single t (Pi.single i 1))).val ∈ B t := by
      intro i
      have h1 : (residueBlocks m ℓ).symm (Pi.single t (Pi.single i 1)) =
          Pi.single (finProdFinEquiv (i, t)) 1 := by
        ext idx
        simp only [residueBlocks, LinearEquiv.coe_symm_mk, Pi.single_apply]
        by_cases h : idx = finProdFinEquiv (i, t)
        · subst h
          rw [if_pos rfl, Equiv.symm_apply_apply, if_pos rfl, Pi.single_eq_same]
        · rw [if_neg h]
          have hne : finProdFinEquiv.symm idx ≠ (i, t) := fun heq =>
            h (by rw [← heq, Equiv.apply_symm_apply])
          by_cases h2 : (finProdFinEquiv.symm idx).2 = t
          · have h1 : (finProdFinEquiv.symm idx).1 ≠ i := fun h1 => hne (Prod.ext h1 h2)
            rw [if_pos h2, Pi.single_apply, if_neg h1]
          · rw [if_neg h2]; rfl
      have hval : (g.symm (Pi.single t (Pi.single i 1))).val = (S D c ^ (t.val + ℓ * i.val)) a := by
        have hgs : g.symm (Pi.single t (Pi.single i 1)) = g₀.symm (Pi.single (finProdFinEquiv (i, t)) 1) := by
          simp only [g, LinearEquiv.symm_trans_apply, h1]
        rw [hgs, hg₀_single (finProdFinEquiv (i, t))]
        rfl
      rw [hval]
      have hc : c = b ∨ c = !b := by cases b <;> cases c <;> simp
      rcases hc with rfl | rfl
      · exact Submodule.subset_span ⟨i, rfl⟩
      · have hmem := hS_other_B (t.val + ℓ * i.val)
        have hmod : (t.val + ℓ * i.val) % ℓ = t.val := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
        simpa only [B, hmod] using hmem
    have hPi : F.symm (Pi.single t v) = g.symm (Pi.single t (f_seed.symm v)) := by
      apply F.injective
      rw [LinearEquiv.apply_symm_apply]
      ext s j
      simp only [F, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
        LinearEquiv.apply_symm_apply, Pi.single_apply]
      by_cases hst : s = t
      · subst hst; simp
      · simp [hst]
    rw [hPi]
    have hpi_sum : Pi.single t (f_seed.symm v) =
        ∑ i : Fin m, (f_seed.symm v i) • (Pi.single t (Pi.single i (1 : ℤ)) : Fin ℓ → Fin m → ℤ) := by
      ext s j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hst : s = t
      · subst hst; simp [Pi.single_apply]
      · simp [hst]
    rw [hpi_sum, map_sum, Submodule.coe_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, Submodule.coe_smul, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (hsingle i)
  exact ⟨F, hF_pair, hF_block⟩

/-- **Universal Even-Dilation Minuscule Star Witness Theorem on `RationalCore.Model`**:
For ANY vertical (`1 ∈ spec M.space.R`) `M : RationalCore.Model D (firstCore r) a` whose core
polynomials are evenly dilated (`ℓ = 2 * k`, `k ≥ 1`, `P = pair.1(X^ℓ)`, `Q = pair.2(X^ℓ)`,
`D.m = m * ℓ`) from a seed with `SeedCartan pair m K` (`IsADECartan m K`), and ANY single-block
weight `w : Fin m → ℝ` satisfying `|⟨w, γ⟩_K| ≤ 1` for all roots `γ` of `K` and `2k · ‖w‖²_K > 2`:
1. Constructs an EXPLICIT witness `y ∈ M.space.vertical.S ∩ M.alcoveStar` with
   `inner ℝ y y = (2 * k : ℝ) * ∑ i, ∑ j, w i * w j * (K i j : ℝ) > 2`.
2. Deduces via **Corollary 8.4 (`Model.intrinsic_vertical`)** that `T` is Lorentzian, Zariski dense,
   and thin. -/
theorem _root_.HGM.Lorentzian.RationalCore.Model.even_dilated_minuscule_star_witness {P Q : ℤ[X]} {D : InterlacingData P Q}
    {r : EndpointSurgery} {a : E D} (M : Model D (firstCore r) a)
    {pair : ℤ[X] × ℤ[X]} {m k : ℕ} {K : Matrix (Fin m) (Fin m) ℤ}
    (hk : 0 < k) (hP : P = pair.1.comp (X ^ (2 * k))) (hQ : Q = pair.2.comp (X ^ (2 * k)))
    (hm : D.m = m * (2 * k))
    (hpm : pair.1.Monic) (hqm : pair.2.Monic) (hpd : pair.1.natDegree = m) (hqd : pair.2.natDegree = m)
    (hADE_K : IsADECartan m K) (hSeed : SeedCartan pair m K)
    (T : HGM.Triple) (hs : SurgeryRel P Q r T) (ho : Odd T.d) (hd : 5 ≤ T.d)
    (huc : T.UnitCircle)
    (p q : ℤ[X]) (hp : p.map (Int.castRingHom ℝ) = T.p.poly)
    (hq : q.map (Int.castRingHom ℝ) = T.q.poly)
    (h1 : Module.End.HasEigenvalue M.space.R.toLinearMap 1)
    (w : Fin m → ℝ)
    (hw_star : ∀ γ : Fin m → ℤ, BZ K γ γ = 2 →
      |∑ i : Fin m, ∑ j : Fin m, w i * (γ j : ℝ) * (K i j : ℝ)| ≤ 1)
    (hw_norm : 2 < ((2 * k : ℕ) : ℝ) * ∑ i : Fin m, ∑ j : Fin m, w i * w j * (K i j : ℝ)) :
    (∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧
      inner ℝ y y = ((2 * k : ℕ) : ℝ) * ∑ i : Fin m, ∑ j : Fin m, w i * w j * (K i j : ℝ)) ∧
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T p q hp hq := by
  classical
  let ℓ : ℕ := 2 * k
  have hℓ : 0 < ℓ := by omega
  have hm_pos : 0 < m := by
    rcases hADE_K with ⟨h1, _⟩ | ⟨h4, _⟩ | ⟨hE, _⟩ <;> omega
  let b := firstCore r
  let B : Fin ℓ → Submodule ℝ (EuclideanSpace ℝ (Fin D.m)) :=
    fun t => Submodule.span ℝ (Set.range fun i : Fin m => M.space.emb ((S D b ^ (t.val + ℓ * i.val)) a))
  obtain ⟨hB_orth, hR_pow_B0, hS_other_B⟩ :=
    even_dilated_residue_blocks M hℓ hm_pos hP hQ hm hpm hqm hpd hqd
  obtain ⟨F, hF_pair, hF_block⟩ :=
    even_dilated_aligned_cartanSum M hℓ hP hQ hm hSeed hS_other_B
  -- Step 3: Build `u₀ ∈ B 0` from `w` and `y = ∑ t : Fin ℓ, (M.space.R ^ t.val) u₀`!
  let embL : (Fin ℓ → Fin m → ℤ) → EuclideanSpace ℝ (Fin D.m) := fun u => M.space.emb (F.symm u).val
  have hembL_inner : ∀ u v, inner ℝ (embL u) (embL v) = ∑ t : Fin ℓ, (BZ K (u t) (v t) : ℝ) := fun u v => by
    simp only [embL, M.space.pairing, hF_pair, LinearEquiv.apply_symm_apply]
    push_cast; rfl
  let t0 : Fin ℓ := ⟨0, hℓ⟩
  let u₀ : EuclideanSpace ℝ (Fin D.m) := ∑ i : Fin m, w i • embL (Pi.single t0 (Pi.single i 1))
  have hu₀_B0 : u₀ ∈ B t0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hF_block t0 _)
  have hu₀_norm : inner ℝ u₀ u₀ = ∑ i : Fin m, ∑ j : Fin m, w i * w j * (K i j : ℝ) := by
    dsimp only [u₀]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, hembL_inner]
    rw [Finset.sum_eq_single t0]
    · simp only [Pi.single_eq_same, BZ_single_single]; ring
    · intro t _ ht; simp [ht, BZ_zero_left]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let y : EuclideanSpace ℝ (Fin D.m) := ∑ t : Fin ℓ, (M.space.R ^ t.val) u₀
  have hy_S : y ∈ M.space.vertical.S := M.sum_even_R_pow_mem_vertical_S k u₀
  have hy_norm : inner ℝ y y = ((2 * k : ℕ) : ℝ) * ∑ i : Fin m, ∑ j : Fin m, w i * w j * (K i j : ℝ) := by
    dsimp only [y]
    rw [sum_inner]
    have hdiag : ∀ t : Fin ℓ, inner ℝ ((M.space.R ^ t.val) u₀) (∑ s : Fin ℓ, (M.space.R ^ s.val) u₀) =
        inner ℝ u₀ u₀ := fun t => by
      rw [inner_sum, Finset.sum_eq_single t]
      · exact Model.R_pow_isom M t.val u₀ u₀
      · intro s _ hst
        exact hB_orth t s hst.symm _ (hR_pow_B0 t u₀ hu₀_B0) _ (hR_pow_B0 s u₀ hu₀_B0)
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hu₀_norm]
    rfl
  -- Step 4: Every root `α ∈ M.realRoots` lies in a single block `B t₁`, giving `|⟨y, α⟩| ≤ 1`!
  have hy_K : y ∈ M.alcoveStar := by
    intro α hα
    obtain ⟨x, hxL, hxe⟩ := hα.1
    let u := F ⟨x, hxL⟩
    have hu_eq : α = embL u := by
      rw [← hxe]; change M.space.emb x = M.space.emb (F.symm (F ⟨x, hxL⟩)).val
      rw [LinearEquiv.symm_apply_apply]
    have hu_norm : ∑ t : Fin ℓ, BZ K (u t) (u t) = 2 := by
      have h2 := hα.2
      rw [hu_eq, hembL_inner] at h2
      exact_mod_cast h2
    -- Extract the unique nonzero block `t₁ : Fin ℓ` of `u`!
    have hex : ∃ t₁ : Fin ℓ, u t₁ ≠ 0 := by
      by_contra! hall
      have h0 : ∑ t : Fin ℓ, BZ K (u t) (u t) = 0 := Finset.sum_eq_zero fun t _ => by rw [hall t, BZ_zero_left]
      omega
    obtain ⟨t₁, ht₁⟩ := hex
    have hother : ∀ t : Fin ℓ, t ≠ t₁ → u t = 0 := by
      intro t htt
      by_contra hnz
      have hge1 := isADECartan_BZ_ge_two hADE_K ht₁
      have hge2 := isADECartan_BZ_ge_two hADE_K hnz
      have hle : BZ K (u t₁) (u t₁) + BZ K (u t) (u t) ≤ ∑ s : Fin ℓ, BZ K (u s) (u s) := by
        have hp : BZ K (u t₁) (u t₁) + BZ K (u t) (u t) =
            ∑ s ∈ ({t₁, t} : Finset (Fin ℓ)), BZ K (u s) (u s) :=
          (Finset.sum_pair (f := fun s => BZ K (u s) (u s)) htt.symm).symm
        rw [hp]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => isADECartan_BZ_nonneg hADE_K _
      omega
    have hu_single : u = Pi.single t₁ (u t₁) := by
      ext t j; simp only [Pi.single_apply]
      by_cases htt : t = t₁
      · subst htt; simp
      · simp [htt, hother t htt]
    have hα_Bt1 : α ∈ B t₁ := by rw [hu_eq, hu_single]; exact hF_block t₁ (u t₁)
    -- So `inner ℝ y α = inner ℝ ((M.space.R ^ t₁.val) u₀) α = inner ℝ u₀ ((M.space.R ^ t₁.val).symm α)`!
    have hyα : inner ℝ y α = inner ℝ u₀ ((M.space.R ^ t₁.val).symm α) := by
      dsimp only [y]
      rw [sum_inner, Finset.sum_eq_single t₁]
      · rw [← Model.R_pow_isom M t₁.val u₀ ((M.space.R ^ t₁.val).symm α), (M.space.R ^ t₁.val).apply_symm_apply]
      · intro s _ hst
        exact hB_orth s t₁ hst _ (hR_pow_B0 s u₀ hu₀_B0) _ hα_Bt1
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hyα]
    -- Now `β := (M.space.R ^ t₁.val).symm α ∈ M.realRoots`, and `β ⊥ B t` for all `t ≠ t0`!
    let β := (M.space.R ^ t₁.val).symm α
    have hβ_root : β ∈ M.realRoots := Model.R_pow_symm_mem_realRoots M t₁.val hα
    obtain ⟨xβ, hxβL, hxβe⟩ := hβ_root.1
    let uβ := F ⟨xβ, hxβL⟩
    have huβ_eq : β = embL uβ := by
      rw [← hxβe]; change M.space.emb xβ = M.space.emb (F.symm (F ⟨xβ, hxβL⟩)).val
      rw [LinearEquiv.symm_apply_apply]
    have huβ_norm : ∑ t : Fin ℓ, BZ K (uβ t) (uβ t) = 2 := by
      have h2 := hβ_root.2; rw [huβ_eq, hembL_inner] at h2; exact_mod_cast h2
    have hexβ : ∃ t₂ : Fin ℓ, uβ t₂ ≠ 0 := by
      by_contra! hall
      have h0 : ∑ t : Fin ℓ, BZ K (uβ t) (uβ t) = 0 := Finset.sum_eq_zero fun t _ => by rw [hall t, BZ_zero_left]
      omega
    obtain ⟨t₂, ht₂⟩ := hexβ
    have hotherβ : ∀ t : Fin ℓ, t ≠ t₂ → uβ t = 0 := by
      intro t htt
      by_contra hnz
      have hge1 := isADECartan_BZ_ge_two hADE_K ht₂
      have hge2 := isADECartan_BZ_ge_two hADE_K hnz
      have hle : BZ K (uβ t₂) (uβ t₂) + BZ K (uβ t) (uβ t) ≤ ∑ s : Fin ℓ, BZ K (uβ s) (uβ s) := by
        have hp : BZ K (uβ t₂) (uβ t₂) + BZ K (uβ t) (uβ t) =
            ∑ s ∈ ({t₂, t} : Finset (Fin ℓ)), BZ K (uβ s) (uβ s) :=
          (Finset.sum_pair (f := fun s => BZ K (uβ s) (uβ s)) htt.symm).symm
        rw [hp]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => isADECartan_BZ_nonneg hADE_K _
      omega
    have huβ_single : uβ = Pi.single t₂ (uβ t₂) := by
      ext t j; simp only [Pi.single_apply]
      by_cases htt : t = t₂
      · subst htt; simp
      · simp [htt, hotherβ t htt]
    have hγ_norm : BZ K (uβ t₂) (uβ t₂) = 2 := by
      rw [Finset.sum_eq_single t₂ (fun t _ htt => by rw [hotherβ t htt, BZ_zero_left])
        (fun h => (h (Finset.mem_univ _)).elim)] at huβ_norm
      exact huβ_norm
    by_cases ht20 : t₂ = t0
    · subst ht20
      have hip : inner ℝ u₀ β = ∑ i : Fin m, ∑ j : Fin m, w i * (uβ t0 j : ℝ) * (K i j : ℝ) := by
        dsimp only [u₀]; rw [huβ_eq, huβ_single, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_left, hembL_inner, Finset.sum_eq_single t0]
        · rw [Pi.single_eq_same, Pi.single_eq_same, BZ_single_left, Int.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        · intro t _ ht; simp [ht, BZ_zero_left]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hip]; exact hw_star (uβ t0) hγ_norm
    · -- If `t₂ ≠ t0`, then `β ∈ B t₂ ⊥ B t0`, so `inner ℝ u₀ β = 0`!
      have hβ_Bt2 : β ∈ B t₂ := by rw [huβ_eq, huβ_single]; exact hF_block t₂ (uβ t₂)
      rw [hB_orth t0 t₂ (Ne.symm ht20) u₀ hu₀_B0 β hβ_Bt2, abs_zero]
      norm_num
  have hF_roots : F '' {x : lattice D (firstCore r) a | x.val ∈ RationalCore.roots D (firstCore r) a M.form} =
      {u : Fin ℓ → Fin m → ℤ | ∑ t : Fin ℓ, BZ K (u t) (u t) = 2} := by
    ext u
    simp only [Set.mem_image, Set.mem_setOf_eq, RationalCore.roots]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := hF_pair x x
      rw [hx.2] at h1
      exact_mod_cast h1.symm
    · intro hu
      refine ⟨F.symm u, ⟨(F.symm u).property, ?_⟩, F.apply_symm_apply u⟩
      rw [hF_pair, F.apply_symm_apply u, hu]; norm_num
  have hADE : ADEDecomposition D (firstCore r) a M.form :=
    ⟨m, ℓ, K, hℓ, hm, hADE_K, ⟨F, hF_pair, hF_roots⟩⟩
  have hthin := M.intrinsic_vertical hADE T hs ho hd huc p q hp hq h1 y hy_S hy_K (by linarith)
  exact ⟨⟨y, hy_S, hy_K, hy_norm⟩, hthin⟩

/-! ### 2. Exact Minuscule Weights for `A_m` (All `m ≥ 1`), `E_6`, and `E_7` -/

/-- Simple-root coordinates of the `j`-th fundamental weight `ω_{j+1}` of `A_m` (`0 ≤ j < m`). -/
def aWeight (m j : ℕ) (i : Fin m) : ℝ :=
  if i.val ≤ j then ((i.val + 1 : ℕ) : ℝ) * ((m - j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
  else ((j + 1 : ℕ) : ℝ) * ((m - i.val : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)

/-- Fundamental weight equation `∑ i, aWeight m j i * aCartan m i t = δ_{t, j}` for ALL `m ≥ 1, j < m`. -/
theorem aWeight_cartan_pairing (m j : ℕ) (hm : 1 ≤ m) (hj : j < m) (t : Fin m) :
    ∑ i : Fin m, aWeight m j i * (aCartan m i t : ℝ) = if t.val = j then 1 else 0 := by
  let w := aWeight m j
  have hterm : ∀ i : Fin m, w i * (aCartan m i t : ℝ) =
      (if i = t then 2 * w t else 0) +
      (if i.val + 1 = t.val then -w i else 0) +
      (if t.val + 1 = i.val then -w i else 0) := fun i => by
    by_cases hit : i = t
    · subst hit; simp [aCartan]; ring
    · by_cases h1 : i.val + 1 = t.val
      · have h2 : ¬ t.val + 1 = i.val := by omega
        simp [aCartan, hit, h1, h2]
      · by_cases h2 : t.val + 1 = i.val
        · simp [aCartan, hit, h1, h2]
        · simp [aCartan, hit, h1, h2]
  change ∑ i : Fin m, w i * (aCartan m i t : ℝ) = _
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin m, if i = t then 2 * w t else 0) = 2 * w t := by simp
  have hs2 : (∑ i : Fin m, if i.val + 1 = t.val then -w i else 0) =
      if h : 0 < t.val then -w ⟨t.val - 1, by omega⟩ else 0 := by
    split_ifs with ht
    · rw [Finset.sum_eq_single ⟨t.val - 1, by omega⟩]
      · rw [if_pos (by dsimp; omega)]
      · intro i _ hi; rw [if_neg]; intro h; apply hi; exact Fin.ext (by dsimp; omega)
      · intro h; exact (h (Finset.mem_univ _)).elim
    · apply Finset.sum_eq_zero; intro i _; rw [if_neg]; omega
  have hs3 : (∑ i : Fin m, if t.val + 1 = i.val then -w i else 0) =
      if h : t.val + 1 < m then -w ⟨t.val + 1, h⟩ else 0 := by
    split_ifs with ht
    · rw [Finset.sum_eq_single ⟨t.val + 1, ht⟩]
      · rw [if_pos rfl]
      · intro i _ hi; rw [if_neg]; intro h; apply hi; exact Fin.ext h.symm
      · intro h; exact (h (Finset.mem_univ _)).elim
    · apply Finset.sum_eq_zero; intro i _; rw [if_neg]; omega
  rw [hs1, hs2, hs3]
  have hden : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmj : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hj.le
  have hmt : ((m - t.val : ℕ) : ℝ) = (m : ℝ) - (t.val : ℝ) := Nat.cast_sub t.isLt.le
  have hle_val : ∀ (u : Fin m), u.val ≤ j → w u = ((u.val : ℝ) + 1) * ((m : ℝ) - (j : ℝ)) / ((m : ℝ) + 1) := by
    intro u hu; dsimp only [w, aWeight]; rw [if_pos hu, hmj]; push_cast; ring
  have hgt_val : ∀ (u : Fin m), ¬ u.val ≤ j → w u = ((j : ℝ) + 1) * ((m : ℝ) - (u.val : ℝ)) / ((m : ℝ) + 1) := by
    intro u hu; dsimp only [w, aWeight]; rw [if_neg hu, Nat.cast_sub u.isLt.le]; push_cast; ring
  have hden' : (m : ℝ) + 1 ≠ 0 := by positivity
  by_cases ht_eq : t.val = j
  · rw [if_pos ht_eq, hle_val t (by omega)]
    have htR : (t.val : ℝ) = (j : ℝ) := by exact_mod_cast ht_eq
    by_cases h0 : 0 < t.val <;> by_cases h1 : t.val + 1 < m
    · rw [dif_pos h0, dif_pos h1,
        hle_val ⟨t.val - 1, by omega⟩ (by dsimp; omega), hgt_val ⟨t.val + 1, h1⟩ (by dsimp; omega)]
      have h_1 : ((t.val - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [ht_eq, Nat.cast_sub (by omega : 1 ≤ j)]; norm_num
      have h_2 : ((t.val + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by exact_mod_cast (by omega : t.val + 1 = j + 1)
      dsimp only; rw [htR, h_1, h_2]; field_simp [hden']; ring
    · rw [dif_pos h0, dif_neg h1]
      have hj_last : j + 1 = m := by omega
      rw [hle_val ⟨t.val - 1, by omega⟩ (by dsimp; omega)]
      have h_1 : ((t.val - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [ht_eq, Nat.cast_sub (by omega : 1 ≤ j)]; norm_num
      have hmR : (m : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hj_last.symm
      dsimp only; rw [htR, h_1, hmR]; field_simp [hden']; ring
    · rw [dif_neg h0, dif_pos h1]
      have hj0 : j = 0 := by omega
      rw [hgt_val ⟨t.val + 1, h1⟩ (by dsimp; omega)]
      have h_2 : ((t.val + 1 : ℕ) : ℝ) = 1 := by exact_mod_cast (by omega : t.val + 1 = 1)
      have hjR : (j : ℝ) = 0 := by exact_mod_cast hj0
      dsimp only; rw [htR, hjR, h_2]; field_simp [hden']; ring
    · rw [dif_neg h0, dif_neg h1]
      have hj0 : j = 0 := by omega
      have hm1 : m = 1 := by omega
      have hjR : (j : ℝ) = 0 := by exact_mod_cast hj0
      have hmR : (m : ℝ) = 1 := by exact_mod_cast hm1
      rw [htR, hjR, hmR]; norm_num
  · rw [if_neg ht_eq]
    by_cases hlt : t.val < j
    · rw [hle_val t hlt.le]
      have h1 : t.val + 1 < m := by omega
      rw [dif_pos h1, hle_val ⟨t.val + 1, h1⟩ (by dsimp; omega)]
      have h_2 : ((t.val + 1 : ℕ) : ℝ) = (t.val : ℝ) + 1 := by push_cast; ring
      by_cases h0 : 0 < t.val
      · rw [dif_pos h0, hle_val ⟨t.val - 1, by omega⟩ (by dsimp; omega)]
        have h_1 : ((t.val - 1 : ℕ) : ℝ) = (t.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ t.val)]; norm_num
        dsimp only; rw [h_1, h_2]; field_simp [hden']; ring
      · rw [dif_neg h0]
        have ht0 : (t.val : ℝ) = 0 := by exact_mod_cast (by omega : t.val = 0)
        dsimp only; rw [h_2, ht0]; field_simp [hden']; ring
    · have hgt : j < t.val := by omega
      have h0 : 0 < t.val := by omega
      rw [dif_pos h0, hgt_val t (by omega)]
      have h_1 : ((t.val - 1 : ℕ) : ℝ) = (t.val : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ t.val)]; norm_num
      have hprev : w ⟨t.val - 1, by omega⟩ = ((j : ℝ) + 1) * ((m : ℝ) - ((t.val : ℝ) - 1)) / ((m : ℝ) + 1) := by
        by_cases hprev_eq : t.val - 1 = j
        · rw [hle_val ⟨t.val - 1, by omega⟩ (by dsimp; omega)]
          have hjR : ((t.val - 1 : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast hprev_eq
          dsimp only; rw [h_1] at hjR ⊢; rw [hjR]
        · rw [hgt_val ⟨t.val - 1, by omega⟩ (by dsimp; omega)]; dsimp only; rw [h_1]
      rw [hprev]
      by_cases h1 : t.val + 1 < m
      · rw [dif_pos h1, hgt_val ⟨t.val + 1, h1⟩ (by dsimp; omega)]
        have h_2 : ((t.val + 1 : ℕ) : ℝ) = (t.val : ℝ) + 1 := by push_cast; ring
        dsimp only; rw [h_2]; field_simp [hden']; ring
      · rw [dif_neg h1]
        have hmR : (m : ℝ) = (t.val : ℝ) + 1 := by exact_mod_cast (by omega : m = t.val + 1)
        rw [hmR]; field_simp [hden']; ring

/-- Helper: `AM_root_basis m` is an isometry from `BZ (aCartan m)` to `stdDot`. -/
private theorem AM_root_basis_dot (m : ℕ) (u v : Fin m → ℤ) :
    stdDot (AM_root_basis m u).val (AM_root_basis m v).val = BZ (aCartan m) u v := by
  have hlin : ∀ w : Fin m → ℤ, w = ∑ i : Fin m, w i • Pi.single i (1 : ℤ) := fun w => by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hlin u, hlin v, map_sum, map_sum, Submodule.coe_sum, Submodule.coe_sum]
  conv_rhs => rw [hlin u, hlin v]
  simp only [map_smul, stdDot_sum_left, stdDot_sum_right, Submodule.coe_smul, stdDot_smul_left,
    stdDot_smul_right, BZ_sum_left, BZ_sum_right, BZ_smul_left, BZ_smul_right,
    AM_root_basis_single, AM_root_dot, BZ_single_single, aCartan]

/-- **All-rank `A_m` minuscule weight star theorem (`X8-1089·01`)**:
For EVERY `m ≥ 1` and `0 ≤ j < m`, the fundamental weight `ω_{j+1}` satisfies `|⟨ω_{j+1}, γ⟩| ≤ 1`
for every `A_m` root `γ` and has exact squared norm `(j + 1)(m - j)/(m + 1)`. -/
theorem aCartan_minuscule_weight (m j : ℕ) (hm : 1 ≤ m) (hj : j < m) :
    (∀ γ : Fin m → ℤ, BZ (aCartan m) γ γ = 2 →
      |∑ i : Fin m, ∑ t : Fin m, aWeight m j i * (γ t : ℝ) * (aCartan m i t : ℝ)| ≤ 1) ∧
    ∑ i : Fin m, ∑ t : Fin m, aWeight m j i * aWeight m j t * (aCartan m i t : ℝ) =
      ((j + 1 : ℕ) : ℝ) * ((m - j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  constructor
  · intro γ hγ
    have hsum : ∑ i : Fin m, ∑ t : Fin m, aWeight m j i * (γ t : ℝ) * (aCartan m i t : ℝ) =
        (γ ⟨j, hj⟩ : ℝ) := by
      rw [Finset.sum_comm]
      have hinner : ∀ t : Fin m, ∑ i : Fin m, aWeight m j i * (γ t : ℝ) * (aCartan m i t : ℝ) =
          (γ t : ℝ) * (if t.val = j then 1 else 0) := fun t => by
        rw [← aWeight_cartan_pairing m j hm hj t, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hinner]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro t _ ht; rw [if_neg (fun h => ht (Fin.ext h)), mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum]
    -- `γ j` is the partial sum `∑_{r ≤ j} (AM_root_basis m γ).val r`, which lies in `{-1, 0, 1}`!
    have hdot : stdDot (AM_root_basis m γ).val (AM_root_basis m γ).val = 2 := by
      rw [AM_root_basis_dot, hγ]
    let v : Fin (m + 1) → ℤ := (AM_root_basis m γ).val
    have hps : ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ j), v r = γ ⟨j, hj⟩ := by
      have hv_eq : ∀ r : Fin (m + 1), v r =
          (if h : r.val < m then γ ⟨r.val, h⟩ else 0) -
          (if h : 0 < r.val then γ ⟨r.val - 1, by omega⟩ else 0) := by
        intro r
        dsimp only [v]
        simp only [AM_root_basis, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          AM_root, Pi.sub_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_ite,
          mul_one, mul_zero]
        congr 1
        · split_ifs with hr
          · rw [Finset.sum_eq_single ⟨r.val, hr⟩]
            · rw [if_pos (by ext; simp)]
            · intro i _ hi; rw [if_neg]; intro h; apply hi; exact Fin.ext (congrArg Fin.val h).symm
            · intro h; exact (h (Finset.mem_univ _)).elim
          · apply Finset.sum_eq_zero; intro i _; rw [if_neg]; intro h
            have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; omega
        · split_ifs with hr
          · rw [Finset.sum_eq_single ⟨r.val - 1, by omega⟩]
            · rw [if_pos (by ext; simp; omega)]
            · intro i _ hi; rw [if_neg]; intro h; apply hi
              have := congrArg Fin.val h; simp only [Fin.val_succ] at this; exact Fin.ext (by dsimp; omega)
            · intro h; exact (h (Finset.mem_univ _)).elim
          · apply Finset.sum_eq_zero; intro i _; rw [if_neg]; intro h
            have := congrArg Fin.val h; simp only [Fin.val_succ] at this; omega
      have htelescope : ∀ (k : ℕ) (hk : k < m),
          ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ k), v r = γ ⟨k, hk⟩ := by
        intro k; induction k with
        | zero =>
          intro hk
          have hfilt : Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ 0) = {(0 : Fin (m + 1))} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => Fin.ext (by simp only [Fin.val_zero]; omega), fun h => by rw [h]; simp⟩
          rw [hfilt, Finset.sum_singleton, hv_eq 0]; simp [hk]
        | succ k ih =>
          intro hk
          have hfilt : Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ k + 1) =
              insert (⟨k + 1, by omega⟩ : Fin (m + 1))
                (Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ k)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnot : (⟨k + 1, by omega⟩ : Fin (m + 1)) ∉
              Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ k) := by simp
          rw [hfilt, Finset.sum_insert hnot, ih (by omega), hv_eq ⟨k + 1, by omega⟩]
          simp [hk]
      exact htelescope j hj
    -- Since `stdDot v v = 2` and `∑ v = 0`, `v` is `e_a - e_b` (`a ≠ b`), so every partial sum is in `{-1, 0, 1}`!
    have hv_sum0 : ∑ r : Fin (m + 1), v r = 0 := (AM_root_basis m γ).property
    have hsq : ∀ r : Fin (m + 1), v r * v r ≤ 2 := fun r => by
      have hle : v r * v r ≤ ∑ t : Fin (m + 1), v t * v t :=
        Finset.single_le_sum (fun t _ => mul_self_nonneg (v t)) (Finset.mem_univ r)
      change ∑ t : Fin (m + 1), v t * v t = 2 at hdot; linarith
    have hval : ∀ r : Fin (m + 1), v r = 0 ∨ v r = 1 ∨ v r = -1 := fun r => by
      have hsq' := hsq r
      have h1 : v r ≤ 1 := by by_contra h; push_neg at h; nlinarith
      have h2 : -1 ≤ v r := by by_contra h; push_neg at h; nlinarith
      omega
    have hcard : (Finset.univ.filter fun r : Fin (m + 1) => v r ≠ 0).card = 2 := by
      have hsum2 : ∑ r : Fin (m + 1), v r * v r =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 1) => v r ≠ 0), (1 : ℤ) := by
        rw [← Finset.sum_filter_of_ne (p := fun r : Fin (m + 1) => v r ≠ 0)]
        · refine Finset.sum_congr rfl fun r hr => ?_
          rcases hval r with h | h | h
          · exact ((Finset.mem_filter.mp hr).2 h).elim
          · rw [h]; norm_num
          · rw [h]; norm_num
        · intro r _ hne h0; exact hne (by simp [h0])
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum2
      change ∑ r : Fin (m + 1), v r * v r = 2 at hdot; omega
    obtain ⟨a₀, b₀, hab, hset⟩ := Finset.card_eq_two.mp hcard
    have hzero : ∀ r : Fin (m + 1), r ≠ a₀ → r ≠ b₀ → v r = 0 := fun r hra hrb => by
      by_contra hnz
      have : r ∈ ({a₀, b₀} : Finset (Fin (m + 1))) := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
      simp [hra, hrb] at this
    have hv_ab : v a₀ + v b₀ = 0 := by
      have h1 : ∑ r : Fin (m + 1), v r = ∑ r ∈ ({a₀, b₀} : Finset (Fin (m + 1))), v r := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro r _ hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        exact hzero r hr.1 hr.2
      rw [h1, Finset.sum_pair hab] at hv_sum0; exact hv_sum0
    have hps_ab : γ ⟨j, hj⟩ = (if a₀.val ≤ j then v a₀ else 0) + (if b₀.val ≤ j then v b₀ else 0) := by
      rw [← hps]
      have hsub : (Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ j)) ∩ ({a₀, b₀} : Finset _) ⊆
          Finset.univ.filter (fun r : Fin (m + 1) => r.val ≤ j) := Finset.inter_subset_left
      rw [← Finset.sum_subset hsub (fun r hr hnot => by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, not_and, not_or] at hnot
        exact hzero r (hnot hr).1 (hnot hr).2)]
      have hinter : ∀ (S : Finset (Fin (m + 1))),
          ∑ r ∈ S ∩ ({a₀, b₀} : Finset _), v r = (if a₀ ∈ S then v a₀ else 0) + (if b₀ ∈ S then v b₀ else 0) := by
        intro S
        rw [Finset.inter_comm,
          show ({a₀, b₀} : Finset (Fin (m + 1))) ∩ S = ({a₀, b₀} : Finset (Fin (m + 1))).filter (· ∈ S) by
            ext r; simp,
          Finset.sum_filter, Finset.sum_pair hab]
      simpa using hinter (Finset.univ.filter fun r : Fin (m + 1) => r.val ≤ j)
    have hbound : -1 ≤ γ ⟨j, hj⟩ ∧ γ ⟨j, hj⟩ ≤ 1 := by
      rw [hps_ab]
      rcases hval a₀ with h | h | h <;> rcases hval b₀ with h' | h' | h' <;>
        split_ifs <;> omega
    rw [abs_le]; constructor <;> exact_mod_cast (by first | exact hbound.1 | exact hbound.2)
  · rw [Finset.sum_comm]
    have hinner : ∀ t : Fin m, ∑ i : Fin m, aWeight m j i * aWeight m j t * (aCartan m i t : ℝ) =
        aWeight m j t * (if t.val = j then 1 else 0) := fun t => by
      rw [← aWeight_cartan_pairing m j hm hj t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hinner]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp [aWeight]
    · intro t _ ht; rw [if_neg (fun h => ht (Fin.ext h)), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Minuscule weight `w_6` for `E_6` in Bourbaki `eCartan 6` coordinates (`‖w_6‖² = 4/3`). -/
def e6Weight : Fin 6 → ℝ := ![4/3, 1, 5/3, 2, 4/3, 2/3]

/-- Minuscule weight `w_7` for `E_7` in Bourbaki `eCartan 7` coordinates (`‖w_7‖² = 3/2`). -/
def e7Weight : Fin 7 → ℝ := ![1, 3/2, 2, 3, 5/2, 2, 3/2]

/-- Positive semidefiniteness of `eCartan m` over `ℝ` (`m ∈ {6, 7, 8}`) via `E8_simple` sum of squares. -/
private theorem eCartan_real_quad_nonneg (m : ℕ) (hm : m = 6 ∨ m = 7 ∨ m = 8) (v : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, v i * v j * (eCartan m i j : ℝ) := by
  have hgram : ∀ i j : Fin m,
      (∑ k : Fin 8, ((E8_simple.getD i.val []).getD k.val 0 : ℝ) *
        ((E8_simple.getD j.val []).getD k.val 0 : ℝ)) = 4 * (eCartan m i j : ℝ) := by
    have hint : ∀ i j : Fin m,
        (∑ k : Fin 8, (E8_simple.getD i.val []).getD k.val 0 *
          (E8_simple.getD j.val []).getD k.val 0) = 4 * eCartan m i j := by
      rcases hm with rfl | rfl | rfl <;> decide +kernel
    intro i j
    have hR : ((∑ k : Fin 8, (E8_simple.getD i.val []).getD k.val 0 *
        (E8_simple.getD j.val []).getD k.val 0 : ℤ) : ℝ) = ((4 * eCartan m i j : ℤ) : ℝ) := by
      exact_mod_cast hint i j
    simpa [Int.cast_sum, Int.cast_mul] using hR
  have hsq : 0 ≤ ∑ k : Fin 8,
      (∑ i : Fin m, v i * ((E8_simple.getD i.val []).getD k.val 0 : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have heq : ∑ k : Fin 8, (∑ i : Fin m, v i * ((E8_simple.getD i.val []).getD k.val 0 : ℝ)) ^ 2 =
      4 * ∑ i : Fin m, ∑ j : Fin m, v i * v j * (eCartan m i j : ℝ) := by
    have h1 : ∀ k : Fin 8,
        (∑ i : Fin m, v i * ((E8_simple.getD i.val []).getD k.val 0 : ℝ)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m,
          v i * v j * (((E8_simple.getD i.val []).getD k.val 0 : ℝ) *
            ((E8_simple.getD j.val []).getD k.val 0 : ℝ)) := by
      intro k; rw [sq]; simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    trans ∑ i : Fin m, ∑ j : Fin m,
        v i * v j * ∑ k : Fin 8, ((E8_simple.getD i.val []).getD k.val 0 : ℝ) *
          ((E8_simple.getD j.val []).getD k.val 0 : ℝ)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
    · simp_rw [hgram, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Exact `E_6` minuscule star & norm theorem (`‖w_6‖² = 4/3`). -/
theorem e6_minuscule_weight :
    (∀ γ : Fin 6 → ℤ, BZ (eCartan 6) γ γ = 2 →
      |∑ i : Fin 6, ∑ j : Fin 6, e6Weight i * (γ j : ℝ) * (eCartan 6 i j : ℝ)| ≤ 1) ∧
    ∑ i : Fin 6, ∑ j : Fin 6, e6Weight i * e6Weight j * (eCartan 6 i j : ℝ) = 4 / 3 := by
  have hcol : ∀ j : Fin 6, ∑ i : Fin 6, e6Weight i * (eCartan 6 i j : ℝ) = if j.val = 0 then 1 else 0 := by
    intro j; fin_cases j <;> simp [e6Weight, eCartan, Fin.sum_univ_six] <;> norm_num
  have hsymm : ∀ i j : Fin 6, eCartan 6 i j = eCartan 6 j i := by decide +kernel
  have hnorm : ∑ i : Fin 6, ∑ j : Fin 6, e6Weight i * e6Weight j * (eCartan 6 i j : ℝ) = 4 / 3 := by
    rw [Finset.sum_comm]
    have hi : ∀ j : Fin 6, ∑ i : Fin 6, e6Weight i * e6Weight j * (eCartan 6 i j : ℝ) =
        e6Weight j * (if j.val = 0 then 1 else 0) := fun j => by
      rw [← hcol j, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hi, Fin.sum_univ_six]; simp [e6Weight]
  refine ⟨fun γ hγ => ?_, hnorm⟩
  have hpair : ∑ i : Fin 6, ∑ j : Fin 6, e6Weight i * (γ j : ℝ) * (eCartan 6 i j : ℝ) = (γ 0 : ℝ) := by
    rw [Finset.sum_comm]
    have hi : ∀ j : Fin 6, ∑ i : Fin 6, e6Weight i * (γ j : ℝ) * (eCartan 6 i j : ℝ) =
        (γ j : ℝ) * (if j.val = 0 then 1 else 0) := fun j => by
      rw [← hcol j, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hi, Fin.sum_univ_six]; norm_num
  have hpair' : ∑ i : Fin 6, ∑ j : Fin 6, (γ i : ℝ) * e6Weight j * (eCartan 6 i j : ℝ) = (γ 0 : ℝ) := by
    rw [Finset.sum_comm]
    trans ∑ j : Fin 6, ∑ i : Fin 6, e6Weight j * (γ i : ℝ) * (eCartan 6 j i : ℝ)
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hsymm i j]; ring
    · exact hpair
  have hγ_real : ∑ i : Fin 6, ∑ j : Fin 6, (γ i : ℝ) * (γ j : ℝ) * (eCartan 6 i j : ℝ) = 2 := by
    have hR : ((BZ (eCartan 6) γ γ : ℤ) : ℝ) = 2 := by exact_mod_cast hγ
    simp only [BZ, dotProduct, Matrix.mulVec, Finset.mul_sum, Int.cast_sum, Int.cast_mul] at hR
    convert hR using 2 with i
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Cauchy–Schwarz via `0 ≤ Q_{E_6}(γ - (3/4 * γ 0) • w_6) = 2 - (3/4) * (γ 0)^2`!
  let c : ℝ := (3 / 4 : ℝ) * (γ 0 : ℝ)
  have hnn := eCartan_real_quad_nonneg 6 (Or.inl rfl) (fun i => (γ i : ℝ) - c * e6Weight i)
  have hexpand : ∑ i : Fin 6, ∑ j : Fin 6,
      ((γ i : ℝ) - c * e6Weight i) * ((γ j : ℝ) - c * e6Weight j) * (eCartan 6 i j : ℝ) =
      (∑ i : Fin 6, ∑ j : Fin 6, (γ i : ℝ) * (γ j : ℝ) * (eCartan 6 i j : ℝ)) -
      c * (∑ i : Fin 6, ∑ j : Fin 6, e6Weight i * (γ j : ℝ) * (eCartan 6 i j : ℝ)) -
      c * (∑ i : Fin 6, ∑ j : Fin 6, (γ i : ℝ) * e6Weight j * (eCartan 6 i j : ℝ)) +
      c * c * (∑ i : Fin 6, ∑ j : Fin 6, e6Weight i * e6Weight j * (eCartan 6 i j : ℝ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexpand, hγ_real, hpair, hpair', hnorm] at hnn
  have hsq_lt : (γ 0 : ℝ) ^ 2 < 4 := by dsimp only [c] at hnn; nlinarith
  have hsqZ : γ 0 * γ 0 < 4 := by
    have : ((γ 0 * γ 0 : ℤ) : ℝ) < (4 : ℤ) := by push_cast; nlinarith
    exact_mod_cast this
  have hbd : -1 ≤ γ 0 ∧ γ 0 ≤ 1 := by
    have h1 : γ 0 < 2 := by nlinarith
    have h2 : -2 < γ 0 := by nlinarith
    omega
  rw [hpair, abs_le]; constructor <;> exact_mod_cast (by first | exact hbd.1 | exact hbd.2)

/-- Exact `E_7` minuscule star & norm theorem (`‖w_7‖² = 3/2`). -/
theorem e7_minuscule_weight :
    (∀ γ : Fin 7 → ℤ, BZ (eCartan 7) γ γ = 2 →
      |∑ i : Fin 7, ∑ j : Fin 7, e7Weight i * (γ j : ℝ) * (eCartan 7 i j : ℝ)| ≤ 1) ∧
    ∑ i : Fin 7, ∑ j : Fin 7, e7Weight i * e7Weight j * (eCartan 7 i j : ℝ) = 3 / 2 := by
  have hcol : ∀ j : Fin 7, ∑ i : Fin 7, e7Weight i * (eCartan 7 i j : ℝ) = if j.val = 6 then 1 else 0 := by
    intro j; fin_cases j <;> simp [e7Weight, eCartan, Fin.sum_univ_seven] <;> norm_num
  have hsymm : ∀ i j : Fin 7, eCartan 7 i j = eCartan 7 j i := by decide +kernel
  have hnorm : ∑ i : Fin 7, ∑ j : Fin 7, e7Weight i * e7Weight j * (eCartan 7 i j : ℝ) = 3 / 2 := by
    rw [Finset.sum_comm]
    have hi : ∀ j : Fin 7, ∑ i : Fin 7, e7Weight i * e7Weight j * (eCartan 7 i j : ℝ) =
        e7Weight j * (if j.val = 6 then 1 else 0) := fun j => by
      rw [← hcol j, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hi, Fin.sum_univ_seven]; simp [e7Weight]
  refine ⟨fun γ hγ => ?_, hnorm⟩
  have hpair : ∑ i : Fin 7, ∑ j : Fin 7, e7Weight i * (γ j : ℝ) * (eCartan 7 i j : ℝ) = (γ 6 : ℝ) := by
    rw [Finset.sum_comm]
    have hi : ∀ j : Fin 7, ∑ i : Fin 7, e7Weight i * (γ j : ℝ) * (eCartan 7 i j : ℝ) =
        (γ j : ℝ) * (if j.val = 6 then 1 else 0) := fun j => by
      rw [← hcol j, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hi, Fin.sum_univ_seven]; norm_num
  have hpair' : ∑ i : Fin 7, ∑ j : Fin 7, (γ i : ℝ) * e7Weight j * (eCartan 7 i j : ℝ) = (γ 6 : ℝ) := by
    rw [Finset.sum_comm]
    trans ∑ j : Fin 7, ∑ i : Fin 7, e7Weight j * (γ i : ℝ) * (eCartan 7 j i : ℝ)
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hsymm i j]; ring
    · exact hpair
  have hγ_real : ∑ i : Fin 7, ∑ j : Fin 7, (γ i : ℝ) * (γ j : ℝ) * (eCartan 7 i j : ℝ) = 2 := by
    have hR : ((BZ (eCartan 7) γ γ : ℤ) : ℝ) = 2 := by exact_mod_cast hγ
    simp only [BZ, dotProduct, Matrix.mulVec, Finset.mul_sum, Int.cast_sum, Int.cast_mul] at hR
    convert hR using 2 with i
    refine Finset.sum_congr rfl fun j _ => by ring
  let c : ℝ := (2 / 3 : ℝ) * (γ 6 : ℝ)
  have hnn := eCartan_real_quad_nonneg 7 (Or.inr (Or.inl rfl)) (fun i => (γ i : ℝ) - c * e7Weight i)
  have hexpand : ∑ i : Fin 7, ∑ j : Fin 7,
      ((γ i : ℝ) - c * e7Weight i) * ((γ j : ℝ) - c * e7Weight j) * (eCartan 7 i j : ℝ) =
      (∑ i : Fin 7, ∑ j : Fin 7, (γ i : ℝ) * (γ j : ℝ) * (eCartan 7 i j : ℝ)) -
      c * (∑ i : Fin 7, ∑ j : Fin 7, e7Weight i * (γ j : ℝ) * (eCartan 7 i j : ℝ)) -
      c * (∑ i : Fin 7, ∑ j : Fin 7, (γ i : ℝ) * e7Weight j * (eCartan 7 i j : ℝ)) +
      c * c * (∑ i : Fin 7, ∑ j : Fin 7, e7Weight i * e7Weight j * (eCartan 7 i j : ℝ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexpand, hγ_real, hpair, hpair', hnorm] at hnn
  have hsq_lt : (γ 6 : ℝ) ^ 2 < 4 := by dsimp only [c] at hnn; nlinarith
  have hsqZ : γ 6 * γ 6 < 4 := by
    have : ((γ 6 * γ 6 : ℤ) : ℝ) < (4 : ℤ) := by push_cast; nlinarith
    exact_mod_cast this
  have hbd : -1 ≤ γ 6 ∧ γ 6 ≤ 1 := by
    have h1 : γ 6 < 2 := by nlinarith
    have h2 : -2 < γ 6 := by nlinarith
    omega
  rw [hpair, abs_le]; constructor <;> exact_mod_cast (by first | exact hbd.1 | exact hbd.2)

/-! ### 3. Proposition 8.7(i): All 20 Doubled-`E_6` (`n = 13`) and Doubled-`E_7` (`n = 15`) Classes -/

/-- **Proposition 8.7(i) — Universal Origin-Level Intrinsic Theorem**:
For EVERY sporadic seed `s ∈ {B, C, D, E, F}` (`E_6`, `R² = 8/3`) or `s ∈ {G, H, I, J, K}`
(`E_7`, `R² = 3`), BOTH pre-dilation signs `neg : Bool`, ANY `InterlacingData` of the doubled
core `(seedPolyPair (.inr s) neg)(X^2)`, and ANY vertical `Model D (firstCore r) a` realizing `T`,
there exists an explicit intrinsic witness `y ∈ M.space.vertical.S ∩ M.alcoveStar` with
`‖y‖² = 8/3` (`E_6`) or `3` (`E_7`), proving via **Corollary 8.4** that `T` is Lorentzian,
Zariski dense, and thin. -/
theorem star_witness_origins_intrinsic (s : SporadicSeed)
    (hs_range : s.rank = 6 ∨ s.rank = 7) (neg : Bool)
    {r : EndpointSurgery}
    (D : InterlacingData ((seedPolyPair (.inr s) neg).1.comp (X ^ 2))
                         ((seedPolyPair (.inr s) neg).2.comp (X ^ 2)))
    {a : E D} (M : Model D (firstCore r) a)
    (T : HGM.Triple)
    (hsurg : SurgeryRel ((seedPolyPair (.inr s) neg).1.comp (X ^ 2))
                        ((seedPolyPair (.inr s) neg).2.comp (X ^ 2)) r T)
    (ho : Odd T.d) (hd : 5 ≤ T.d) (huc : T.UnitCircle)
    (p q : ℤ[X]) (hp : p.map (Int.castRingHom ℝ) = T.p.poly)
    (hq : q.map (Int.castRingHom ℝ) = T.q.poly)
    (h1 : Module.End.HasEigenvalue M.space.R.toLinearMap 1) :
    (∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧
      inner ℝ y y = if s.rank = 6 then (8 / 3 : ℝ) else 3) ∧
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T p q hp hq := by
  have hs_neA : s ≠ .A := by intro h; subst h; simp [SporadicSeed.rank] at hs_range
  obtain ⟨hpm, hqm, hpd, hqd⟩ := seedPolyPair_monic_natDegree (.inr s) neg trivial
  obtain ⟨hADE_K, hSeed⟩ := seed_ade_cartan (.inr s) neg trivial
  have hK_eq : seedCartanMatrix (.inr s) = eCartan s.rank := by
    simp [seedCartanMatrix, hs_neA]
  rw [hK_eq] at hSeed
  have hSeed_cast : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂),
      SeedCartan (seedPolyPair (.inr s) neg) r₁ (eCartan r₁) →
      SeedCartan (seedPolyPair (.inr s) neg) r₂ (eCartan r₂) := by
    rintro _ _ rfl h; exact h
  have hm_eq : D.m = s.rank * (2 * 1) := by
    rw [← D.hPd, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, hpd]; dsimp [Sum.elim]
  rcases hs_range with hr6 | hr7
  · have hSeed6 : SeedCartan (seedPolyPair (.inr s) neg) 6 (eCartan 6) := hSeed_cast hr6 hSeed
    have hADE6 : IsADECartan 6 (eCartan 6) := Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)
    obtain ⟨⟨y, hyS, hyK, hy2⟩, hthin⟩ :=
      M.even_dilated_minuscule_star_witness (k := 1) (m := 6) (K := eCartan 6)
        one_pos rfl rfl (by omega) hpm hqm (by simpa [hr6] using hpd) (by simpa [hr6] using hqd)
        hADE6 hSeed6 T hsurg ho hd huc p q hp hq h1 e6Weight e6_minuscule_weight.1
        (by rw [e6_minuscule_weight.2]; norm_num)
    refine ⟨⟨y, hyS, hyK, ?_⟩, hthin⟩
    rw [if_pos hr6, hy2, e6_minuscule_weight.2]; norm_num
  · have hSeed7 : SeedCartan (seedPolyPair (.inr s) neg) 7 (eCartan 7) := hSeed_cast hr7 hSeed
    have hADE7 : IsADECartan 7 (eCartan 7) := Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), rfl⟩)
    obtain ⟨⟨y, hyS, hyK, hy2⟩, hthin⟩ :=
      M.even_dilated_minuscule_star_witness (k := 1) (m := 7) (K := eCartan 7)
        one_pos rfl rfl (by omega) hpm hqm (by simpa [hr7] using hpd) (by simpa [hr7] using hqd)
        hADE7 hSeed7 T hsurg ho hd huc p q hp hq h1 e7Weight e7_minuscule_weight.1
        (by rw [e7_minuscule_weight.2]; norm_num)
    refine ⟨⟨y, hyS, hyK, ?_⟩, hthin⟩
    rw [if_neg (by omega), hy2, e7_minuscule_weight.2]; norm_num

/-- Helper: transport `SurgeryRel` + `HasADEModel` on `T.dual` for any `(s, neg)` doubled `E_6`/`E_7`
`mkCycTriple` class, proving BOTH explicit intrinsic star witness existence on `RationalCore.Model`
and thinness via **Corollary 8.4** and spectral duality. -/
private theorem intrinsic_doubled_sporadic_cyc (s : SporadicSeed)
    (hs_range : s.rank = 6 ∨ s.rank = 7) (neg : Bool)
    (mp mq : List ℕ) (d : ℕ)
    (hp : ∀ k ∈ mp, 3 ≤ k) (hq : ∀ k ∈ mq, 3 ≤ k) (hdisj : ∀ k ∈ mp, k ∉ mq)
    (hdp : (mp.map Nat.totient).sum < d) (hdq : (mq.map Nat.totient).sum < d)
    (hd_eq : d = 2 * s.rank + 1)
    (hP_match : (cycProdZ mq).comp (-X) = (seedPolyPair (.inr s) neg).1.comp (X ^ 2))
    (hQ_match : (X ^ 2 - 1) * (cycProdZ mp).comp (-X) = (seedPolyPair (.inr s) neg).2.comp (X ^ 2))
    (hLor : (mkCycTriple mp mq d hp hq hdisj hdp hdq).Lorentzian) :
    let T := mkCycTriple mp mq d hp hq hdisj hdp hdq
    let hadm := mkCycTriple_admissible mp mq d hp hq hdisj hdp hdq
    let Td := T.dual hadm
    (∃ (D : InterlacingData ((seedPolyPair (.inr s) neg).1.comp (X ^ 2))
                            ((seedPolyPair (.inr s) neg).2.comp (X ^ 2)))
       (M : Model D (firstCore .Splus) (seed D (firstCore .Splus))),
       SurgeryRel ((seedPolyPair (.inr s) neg).1.comp (X ^ 2))
                  ((seedPolyPair (.inr s) neg).2.comp (X ^ 2)) .Splus Td ∧
       Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
       ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧
         inner ℝ y y = if s.rank = 6 then (8 / 3 : ℝ) else 3) ∧
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ mp) (cycProdZ mq)
      (mkCycTriple_p_map mp mq d hp hq hdisj hdp hdq)
      (mkCycTriple_q_map mp mq d hp hq hdisj hdp hdq) := by
  intro T hadm Td
  have hodd : Odd d := by rcases hs_range with h | h <;> rw [hd_eq, h] <;> decide
  have hd5 : 5 ≤ d := by omega
  have huc : T.UnitCircle := mkCycTriple_unitCircle mp mq d hp hq hdisj hdp hdq
  have hTd_uc : Td.UnitCircle := by
    constructor
    · intro z hz
      have h1 : Polynomial.aeval (-z) T.q.poly = 0 := by
        change Polynomial.aeval z (T.q.poly.comp (-X)) = 0 at hz
        simpa [Polynomial.aeval_comp] using hz
      simpa using huc.2 (-z) h1
    · intro z hz
      have h1 : Polynomial.aeval (-z) T.p.poly = 0 := by
        change Polynomial.aeval z (T.p.poly.comp (-X)) = 0 at hz
        simpa [Polynomial.aeval_comp] using hz
      simpa using huc.1 (-z) h1
  have hTd_lor : Td.Lorentzian := (HGM.Lorentzian.dual_lorentzian_iff T hadm hodd).mpr hLor
  have hp_map := mkCycTriple_p_map mp mq d hp hq hdisj hdp hdq
  have hq_map := mkCycTriple_q_map mp mq d hp hq hdisj hdp hdq
  have hTd_p_map : ((cycProdZ mq).comp (-X)).map (Int.castRingHom ℝ) = Td.p.poly :=
    T.dual_p_map_int hadm (cycProdZ mq) hq_map
  have hTd_q_map : ((cycProdZ mp).comp (-X)).map (Int.castRingHom ℝ) = Td.q.poly :=
    T.dual_q_map_int hadm (cycProdZ mp) hp_map
  -- Verify `SurgeryRel P₀ Q₀ .Splus Td`:
  let P₀ := (seedPolyPair (.inr s) neg).1.comp (X ^ 2)
  let Q₀ := (seedPolyPair (.inr s) neg).2.comp (X ^ 2)
  have hdeg_P0 : P₀.natDegree = 2 * s.rank := by
    obtain ⟨_, _, hpd, _⟩ := seedPolyPair_monic_natDegree (.inr s) neg trivial
    dsimp only [P₀]; rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, hpd]; dsimp [Sum.elim]; ring
  have hdeg_Q0 : Q₀.natDegree = 2 * s.rank := by
    obtain ⟨_, _, _, hqd⟩ := seedPolyPair_monic_natDegree (.inr s) neg trivial
    dsimp only [Q₀]; rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, hqd]; dsimp [Sum.elim]; ring
  have hdeg_q : (cycProdZ mq).natDegree = 2 * s.rank := by
    have h1 := congrArg Polynomial.natDegree hP_match
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one, hdeg_P0] at h1; exact h1
  have hdeg_p : (cycProdZ mp).natDegree = 2 * s.rank - 2 := by
    have h1 := congrArg Polynomial.natDegree hQ_match
    have hm1 : (X ^ 2 - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 (by decide)
    have hne : (cycProdZ mp).comp (-X) ≠ 0 := by
      intro h0
      have hmap := congrArg (Polynomial.map (Int.castRingHom ℝ)) h0
      rw [hTd_q_map, Polynomial.map_zero] at hmap
      exact Td.q.monic.ne_zero hmap
    have hdeg_x2 : (X ^ 2 - 1 : ℤ[X]).natDegree = 2 := by
      rw [show (X ^ 2 - 1 : ℤ[X]) = X ^ 2 - C 1 by simp]; exact natDegree_X_pow_sub_C
    rw [hm1.natDegree_mul' hne, hdeg_x2, Polynomial.natDegree_comp, Polynomial.natDegree_neg,
      Polynomial.natDegree_X, mul_one, hdeg_Q0] at h1
    omega
  have hk1_Td : Td.kappa1 = 1 := by
    have h1 := Td.kappa1_add_degree
    have hdeg_real : Td.p.poly.natDegree = 2 * s.rank := by
      rw [← hTd_p_map, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one, hdeg_q]
    change Td.kappa1 + Td.p.poly.natDegree = d at h1
    omega
  have hk2_Td : Td.kappa2 = 3 := by
    have h1 := Td.kappa2_add_degree
    have hdeg_real : Td.q.poly.natDegree = 2 * s.rank - 2 := by
      rw [← hTd_q_map, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one, hdeg_p]
    change Td.kappa2 + Td.q.poly.natDegree = d at h1
    omega
  have hsurg_Td : SurgeryRel P₀ Q₀ .Splus Td := by
    constructor
    · change (X - 1) ^ Td.kappa1 * Td.p.poly = (X - 1) * P₀.map (Int.castRingHom ℝ)
      rw [hk1_Td, pow_one, ← hTd_p_map, hP_match]
    · change (X - 1) * ((X + 1) ^ Td.kappa2 * Td.q.poly) = (X + 1) ^ 2 * Q₀.map (Int.castRingHom ℝ)
      dsimp only [Q₀]
      rw [hk2_Td, ← hTd_q_map, ← hQ_match, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one]
      ring
  -- Extract the canonical `InterlacingPair P₀ Q₀` via `realization_of_lorentzian Td`!
  obtain ⟨P', Q', r', hi', hsurg', D', M', _, hU'⟩ :=
    realization_of_lorentzian Td ((cycProdZ mq).comp (-X)) ((cycProdZ mp).comp (-X))
      hTd_lor hTd_uc hd5 hodd hTd_p_map hTd_q_map
  have hmult' := surgery_multiplicities D' hsurg' hodd
  have hr'_eq : r' = .Splus := by
    cases r' <;> simp [firstCore, hk1_Td, hk2_Td] at hmult' ⊢
  subst hr'_eq
  have hP'_eq : P' = P₀ := by
    have hR : (X - 1 : ℝ[X]) * P'.map (Int.castRingHom ℝ) = (X - 1) * P₀.map (Int.castRingHom ℝ) :=
      hsurg'.1.symm.trans hsurg_Td.1
    have hne : (X - 1 : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    exact Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (mul_left_cancel₀ hne hR)
  have hQ'_eq : Q' = Q₀ := by
    have hR : (X + 1 : ℝ[X]) ^ 2 * Q'.map (Int.castRingHom ℝ) = (X + 1) ^ 2 * Q₀.map (Int.castRingHom ℝ) :=
      hsurg'.2.symm.trans hsurg_Td.2
    have hne : ((X + 1 : ℝ[X]) ^ 2) ≠ 0 := pow_ne_zero 2 (by simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : ℝ))
    exact Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (mul_left_cancel₀ hne hR)
  subst hP'_eq; subst hQ'_eq
  have h1_eig : Module.End.HasEigenvalue M'.space.R.toLinearMap 1 :=
    hU'.shape.endpoint.mpr hk2_Td
  obtain ⟨⟨y, hyS, hyK, hy2⟩, _, hZd, hThd⟩ :=
    star_witness_origins_intrinsic s hs_range neg D' M' Td hsurg' hodd hd5 hTd_uc
      ((cycProdZ mq).comp (-X)) ((cycProdZ mp).comp (-X)) hTd_p_map hTd_q_map h1_eig
  have hTh : HGM.CompanionCoordinates.Thin T (cycProdZ mp) (cycProdZ mq) hp_map hq_map :=
    (T.dual_thin_iff hadm (cycProdZ mp) (cycProdZ mq) hp_map hq_map).mpr hThd
  have hZ : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ :=
    HGM.Lorentzian.zariski_dense_of_abs_delta_gt_two T hodd
      (lt_of_lt_of_le (HGM.Lorentzian.lorentzian_traceDifference_gt_two T hLor huc (by change 3 ≤ d; omega)) (le_abs_self _))
  exact ⟨⟨D', M', hsurg', h1_eig, y, hyS, hyK, hy2⟩, hLor, hZ, hTh⟩

/-- Helper: check polynomial equality via `polyOfList` / coefficient lists in `ℤ[X]`. -/
private theorem cycProdZ_comp_neg_eq_seed_comp_sq (s : SporadicSeed) (neg : Bool)
    (mp mq : List ℕ)
    (h1 : (cycProdZ mq).comp (-X) = (seedPolyPair (.inr s) neg).1.comp (X ^ 2))
    (h2 : (X ^ 2 - 1) * (cycProdZ mp).comp (-X) = (seedPolyPair (.inr s) neg).2.comp (X ^ 2)) :
    (cycProdZ mq).comp (-X) = (seedPolyPair (.inr s) neg).1.comp (X ^ 2) ∧
    (X ^ 2 - 1) * (cycProdZ mp).comp (-X) = (seedPolyPair (.inr s) neg).2.comp (X ^ 2) :=
  ⟨h1, h2⟩

/-- Compact list-level polynomial equality checker for `decide +kernel` on doubled sporadic seeds. -/
private def listNeg (L : List ℤ) : List ℤ :=
  L.zipIdx.map fun ⟨c, i⟩ => if i % 2 = 0 then c else -c

private def listDilate (k : ℕ) (L : List ℤ) : List ℤ :=
  match L with
  | [] => []
  | [c] => [c]
  | c :: cs => c :: (List.replicate (k - 1) 0 ++ listDilate k cs)

private theorem polyOfList_listNeg (L : List ℤ) :
    polyOfList (listNeg L) = (polyOfList L).comp (-X) := by
  have hgo : ∀ (L : List ℤ) (start : ℕ),
      polyOfList (L.zipIdx start |>.map fun ⟨c, i⟩ => if i % 2 = 0 then c else -c) =
        C (if start % 2 = 0 then (1 : ℤ) else -1) * (polyOfList L).comp (-X) := by
    intro L; induction L with
    | nil => intro start; simp [polyOfList]
    | cons a as ih =>
      intro start
      simp only [List.zipIdx_cons, List.map_cons, polyOfList, Polynomial.add_comp, Polynomial.C_comp,
        Polynomial.mul_comp, Polynomial.X_comp, ih (start + 1)]
      by_cases he : start % 2 = 0
      · have hne : ¬ (start + 1) % 2 = 0 := by omega
        simp only [he, hne, ↓reduceIte, map_one, one_mul, map_neg, neg_one_mul]; ring
      · have he1 : (start + 1) % 2 = 0 := by omega
        simp only [he, he1, ↓reduceIte, map_one, one_mul, map_neg, neg_one_mul]; ring
  simpa [listNeg] using hgo L 0

private theorem polyOfList_listDilate (k : ℕ) (hk : 1 ≤ k) (L : List ℤ) :
    polyOfList (listDilate k L) = (polyOfList L).comp (X ^ k) := by
  have hrep : ∀ (n : ℕ) (M : List ℤ), polyOfList (List.replicate n 0 ++ M) = X ^ n * polyOfList M := by
    intro n; induction n with
    | zero => intro M; simp
    | succ n ih =>
      intro M; simp only [List.replicate_succ, List.cons_append, polyOfList, map_zero, zero_add, ih,
        pow_succ', mul_assoc]
  induction L with
  | nil => simp [listDilate, polyOfList]
  | cons a as ih =>
    cases as with
    | nil => simp [listDilate, polyOfList]
    | cons b bs =>
      simp only [listDilate, polyOfList, hrep, ih]
      simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.X_comp]
      rw [← mul_assoc, ← pow_succ', show k - 1 + 1 = k by omega]

private def trimZero (L : List ℤ) : List ℤ :=
  L.reverse.dropWhile (· == 0) |>.reverse

private theorem polyOfList_trimZero (L : List ℤ) : polyOfList (trimZero L) = polyOfList L := by
  have hrev : ∀ R : List ℤ, polyOfList (R.dropWhile (· == 0)).reverse = polyOfList R.reverse := by
    intro R; induction R with
    | nil => rfl
    | cons a as ih =>
      by_cases ha : a = 0
      · subst ha
        simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte, ih, List.reverse_cons]
        have happ : ∀ (M : List ℤ), polyOfList (M ++ [0]) = polyOfList M := by
          intro M; induction M with
          | nil => simp [polyOfList]
          | cons c cs ihM => simp [polyOfList, ihM]
        rw [happ]
      · simp [ha]
  simpa [trimZero] using hrev L.reverse

private theorem poly_match_of_list_check (s : SporadicSeed) (neg : Bool) (mp mq : List ℕ)
    (hmp : ∀ m ∈ mp, isTableOrder m = true) (hmq : ∀ m ∈ mq, isTableOrder m = true)
    (h1 : trimZero (listNeg (listProd (mq.map cycList))) =
          trimZero (listDilate 2 (listProd ((s.orders neg).1.map cycList))))
    (h2 : trimZero (listMul [-1, 0, 1] (listNeg (listProd (mp.map cycList)))) =
          trimZero (listDilate 2 (listProd ((s.orders neg).2.map cycList)))) :
    (cycProdZ mq).comp (-X) = (seedPolyPair (.inr s) neg).1.comp (X ^ 2) ∧
    (X ^ 2 - 1) * (cycProdZ mp).comp (-X) = (seedPolyPair (.inr s) neg).2.comp (X ^ 2) := by
  have hp1 := congrArg polyOfList h1
  have hp2 := congrArg polyOfList h2
  rw [polyOfList_trimZero, polyOfList_trimZero, polyOfList_listNeg,
    polyOfList_listDilate 2 (by decide), ← cycProdZ_eq_polyOfList mq hmq] at hp1
  rw [polyOfList_trimZero, polyOfList_trimZero, polyOfList_listMul, polyOfList_listNeg,
    polyOfList_listDilate 2 (by decide), ← cycProdZ_eq_polyOfList mp hmp] at hp2
  have hxm : polyOfList [-1, 0, 1] = (X ^ 2 - 1 : ℤ[X]) := by simp [polyOfList]; ring
  rw [hxm] at hp2
  exact ⟨hp1, hp2⟩

private theorem htot_3 : Nat.totient 3 = 2 := by decide
private theorem htot_4 : Nat.totient 4 = 2 := by decide
private theorem htot_5 : Nat.totient 5 = 4 := by decide
private theorem htot_6 : Nat.totient 6 = 2 := by decide
private theorem htot_7 : Nat.totient 7 = 6 := by decide
private theorem htot_8 : Nat.totient 8 = 4 := by decide
private theorem htot_9 : Nat.totient 9 = 6 := by decide
private theorem htot_10 : Nat.totient 10 = 4 := by decide
private theorem htot_12 : Nat.totient 12 = 4 := by decide
private theorem htot_14 : Nat.totient 14 = 6 := by
  have : Nat.Coprime 2 7 := by decide
  rw [show (14 : ℕ) = 2 * 7 by rfl, Nat.totient_mul this, Nat.totient_prime Nat.prime_two,
    Nat.totient_prime (by decide)]
private theorem htot_16 : Nat.totient 16 = 8 := by
  rw [show (16 : ℕ) = 2 ^ 4 by rfl, Nat.totient_prime_pow Nat.prime_two (by decide)]; norm_num
private theorem htot_18 : Nat.totient 18 = 6 := by
  have : Nat.Coprime 2 9 := by decide
  rw [show (18 : ℕ) = 2 * 9 by rfl, Nat.totient_mul this, Nat.totient_prime Nat.prime_two, htot_9]
private theorem htot_20 : Nat.totient 20 = 8 := by
  have : Nat.Coprime 4 5 := by decide
  rw [show (20 : ℕ) = 4 * 5 by rfl, Nat.totient_mul this, htot_4, htot_5]
private theorem htot_24 : Nat.totient 24 = 8 := by
  have : Nat.Coprime 8 3 := by decide
  rw [show (24 : ℕ) = 8 * 3 by rfl, Nat.totient_mul this, htot_8, htot_3]
private theorem htot_28 : Nat.totient 28 = 12 := by
  have : Nat.Coprime 4 7 := by decide
  rw [show (28 : ℕ) = 4 * 7 by rfl, Nat.totient_mul this, htot_4, htot_7]
private theorem htot_36 : Nat.totient 36 = 12 := by
  have : Nat.Coprime 4 9 := by decide
  rw [show (36 : ℕ) = 4 * 9 by rfl, Nat.totient_mul this, htot_4, htot_9]

private def fastTotient36 : ℕ → ℕ
  | 3 => 2 | 4 => 2 | 5 => 4 | 6 => 2 | 7 => 6 | 8 => 4 | 9 => 6 | 10 => 4
  | 12 => 4 | 14 => 6 | 16 => 8 | 18 => 6 | 20 => 8 | 24 => 8 | 28 => 12 | 36 => 12
  | m => Nat.totient m

private theorem fastTotient36_eq :
    ∀ m ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 28, 36] : List ℕ),
      Nat.totient m = fastTotient36 m := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact htot_3
  · exact htot_4
  · exact htot_5
  · exact htot_6
  · exact htot_7
  · exact htot_8
  · exact htot_9
  · exact htot_10
  · exact htot_12
  · exact htot_14
  · exact htot_16
  · exact htot_18
  · exact htot_20
  · exact htot_24
  · exact htot_28
  · exact htot_36

private theorem cyc_sum_totient_lt {ms : List ℕ} {d : ℕ}
    (hm : ∀ m ∈ ms, m ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 28, 36] : List ℕ))
    (hlt : (ms.map fastTotient36).sum < d) : (ms.map Nat.totient).sum < d := by
  have heq : ms.map Nat.totient = ms.map fastTotient36 :=
    List.map_congr_left fun m h => fastTotient36_eq m (hm m h)
  rwa [heq]

/-- **Proposition 8.7(i) (`prop:star-witnesses`) — All 20 Explicit `mkCycTriple` Classes on `RationalCore.Model`**:
Every one of the 10 doubled-`E_6` (`n = 13`, `‖y‖² = 8/3`) and 10 doubled-`E_7` (`n = 15`, `‖y‖² = 3`)
classes in `doubledE6E7List` admits an explicit intrinsic star witness `y ∈ M.space.vertical.S ∩ M.alcoveStar`
on its dual `RationalCore.Model` and is proved Lorentzian, Zariski dense, and thin directly through
**Corollary 8.4 (`Model.intrinsic_vertical`)**! -/
theorem star_witness_cyc20_intrinsic :
    ∀ entry ∈
      ([((SporadicSeed.F, true), ([4, 20], [36], 13)),
        ((SporadicSeed.C, true), ([4, 20], [12, 24], 13)),
        ((SporadicSeed.E, true), ([4, 16], [36], 13)),
        ((SporadicSeed.B, true), ([4, 16], [12, 24], 13)),
        ((SporadicSeed.B, false), ([4, 16], [3, 6, 24], 13)),
        ((SporadicSeed.E, false), ([4, 16], [9, 18], 13)),
        ((SporadicSeed.D, false), ([4, 8, 12], [9, 18], 13)),
        ((SporadicSeed.C, false), ([4, 5, 10], [3, 6, 24], 13)),
        ((SporadicSeed.F, false), ([4, 5, 10], [9, 18], 13)),
        ((SporadicSeed.D, true), ([3, 4, 6, 8], [36], 13)),
        ((SporadicSeed.G, false), ([3, 6, 24], [4, 36], 15)),
        ((SporadicSeed.J, false), ([3, 6, 24], [4, 28], 15)),
        ((SporadicSeed.I, true), ([9, 18], [4, 28], 15)),
        ((SporadicSeed.G, true), ([9, 18], [4, 12, 24], 15)),
        ((SporadicSeed.H, true), ([9, 18], [4, 12, 20], 15)),
        ((SporadicSeed.I, false), ([7, 14], [4, 36], 15)),
        ((SporadicSeed.J, true), ([7, 14], [4, 12, 24], 15)),
        ((SporadicSeed.K, true), ([7, 14], [4, 12, 20], 15)),
        ((SporadicSeed.H, false), ([3, 5, 6, 10], [4, 36], 15)),
        ((SporadicSeed.K, false), ([3, 5, 6, 10], [4, 28], 15))] :
        List ((SporadicSeed × Bool) × (List ℕ × List ℕ × ℕ))),
      let s := entry.1.1
      let neg := entry.1.2
      let mp := entry.2.1
      let mq := entry.2.2.1
      let d := entry.2.2.2
      ∃ (hp : ∀ k ∈ mp, 3 ≤ k) (hq : ∀ k ∈ mq, 3 ≤ k) (hdisj : ∀ k ∈ mp, k ∉ mq)
        (hdp : (mp.map Nat.totient).sum < d) (hdq : (mq.map Nat.totient).sum < d)
        (hadm : (mkCycTriple mp mq d hp hq hdisj hdp hdq).Admissible),
        let T := mkCycTriple mp mq d hp hq hdisj hdp hdq
        (∃ (D : InterlacingData ((seedPolyPair (.inr s) neg).1.comp (X ^ 2))
                                ((seedPolyPair (.inr s) neg).2.comp (X ^ 2)))
           (M : Model D (firstCore .Splus) (seed D (firstCore .Splus))),
           SurgeryRel ((seedPolyPair (.inr s) neg).1.comp (X ^ 2))
                      ((seedPolyPair (.inr s) neg).2.comp (X ^ 2)) .Splus (T.dual hadm) ∧
           Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
           ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧
             inner ℝ y y = if s.rank = 6 then (8 / 3 : ℝ) else 3) ∧
        T.Lorentzian ∧
        HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
          HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
        HGM.CompanionCoordinates.Thin T (cycProdZ mp) (cycProdZ mq)
          (mkCycTriple_p_map mp mq d hp hq hdisj hdp hdq)
          (mkCycTriple_q_map mp mq d hp hq hdisj hdp hdq) := by
  have h20 := star_witness_doubled_E6_E7
  have hchk : ∀ entry ∈
      ([((SporadicSeed.F, true), ([4, 20], [36], 13)),
        ((SporadicSeed.C, true), ([4, 20], [12, 24], 13)),
        ((SporadicSeed.E, true), ([4, 16], [36], 13)),
        ((SporadicSeed.B, true), ([4, 16], [12, 24], 13)),
        ((SporadicSeed.B, false), ([4, 16], [3, 6, 24], 13)),
        ((SporadicSeed.E, false), ([4, 16], [9, 18], 13)),
        ((SporadicSeed.D, false), ([4, 8, 12], [9, 18], 13)),
        ((SporadicSeed.C, false), ([4, 5, 10], [3, 6, 24], 13)),
        ((SporadicSeed.F, false), ([4, 5, 10], [9, 18], 13)),
        ((SporadicSeed.D, true), ([3, 4, 6, 8], [36], 13)),
        ((SporadicSeed.G, false), ([3, 6, 24], [4, 36], 15)),
        ((SporadicSeed.J, false), ([3, 6, 24], [4, 28], 15)),
        ((SporadicSeed.I, true), ([9, 18], [4, 28], 15)),
        ((SporadicSeed.G, true), ([9, 18], [4, 12, 24], 15)),
        ((SporadicSeed.H, true), ([9, 18], [4, 12, 20], 15)),
        ((SporadicSeed.I, false), ([7, 14], [4, 36], 15)),
        ((SporadicSeed.J, true), ([7, 14], [4, 12, 24], 15)),
        ((SporadicSeed.K, true), ([7, 14], [4, 12, 20], 15)),
        ((SporadicSeed.H, false), ([3, 5, 6, 10], [4, 36], 15)),
        ((SporadicSeed.K, false), ([3, 5, 6, 10], [4, 28], 15))] :
        List ((SporadicSeed × Bool) × (List ℕ × List ℕ × ℕ))),
      (entry.1.1.rank = 6 ∨ entry.1.1.rank = 7) ∧
      entry.2.2.2 = 2 * entry.1.1.rank + 1 ∧
      (∀ k ∈ entry.2.1, 3 ≤ k) ∧
      (∀ k ∈ entry.2.2.1, 3 ≤ k) ∧
      (∀ k ∈ entry.2.1, k ∉ entry.2.2.1) ∧
      (∀ k ∈ entry.2.1, k ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 28, 36] : List ℕ)) ∧
      (∀ k ∈ entry.2.2.1, k ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 28, 36] : List ℕ)) ∧
      (entry.2.1.map fastTotient36).sum < entry.2.2.2 ∧
      (entry.2.2.1.map fastTotient36).sum < entry.2.2.2 ∧
      (∀ m ∈ entry.2.1, isTableOrder m = true) ∧
      (∀ m ∈ entry.2.2.1, isTableOrder m = true) ∧
      trimZero (listNeg (listProd (entry.2.2.1.map cycList))) =
        trimZero (listDilate 2 (listProd ((entry.1.1.orders entry.1.2).1.map cycList))) ∧
      trimZero (listMul [-1, 0, 1] (listNeg (listProd (entry.2.1.map cycList)))) =
        trimZero (listDilate 2 (listProd ((entry.1.1.orders entry.1.2).2.map cycList))) := by
    decide +kernel
  intro entry hentry
  obtain ⟨hrange, hdeq, hp3, hq3, hdisj, hmp_m, hmq_m, hdp_f, hdq_f, hmp_t, hmq_t, hc1, hc2⟩ := hchk entry hentry
  have hdp : (entry.2.1.map Nat.totient).sum < entry.2.2.2 := cyc_sum_totient_lt hmp_m hdp_f
  have hdq : (entry.2.2.1.map Nat.totient).sum < entry.2.2.2 := cyc_sum_totient_lt hmq_m hdq_f
  obtain ⟨hP, hQ⟩ := poly_match_of_list_check entry.1.1 entry.1.2 entry.2.1 entry.2.2.1 hmp_t hmq_t hc1 hc2
  rcases h20 with ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .F hrange true [4, 20] [36] 13 hp3 hq3 hdisj hdp hdq hdeq hP hQ l1.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .C hrange true [4, 20] [12, 24] 13 hp3 hq3 hdisj hdp hdq hdeq hP hQ l2.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .E hrange true [4, 16] [36] 13 hp3 hq3 hdisj hdp hdq hdeq hP hQ l3.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .B hrange true [4, 16] [12, 24] 13 hp3 hq3 hdisj hdp hdq hdeq hP hQ l4.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .B hrange false [4, 16] [3, 6, 24] 13 hp3 hq3 hdisj hdp hdq hdeq hP hQ l5.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .E hrange false [4, 16] [9, 18] 13 hp3 hq3 hdisj hdp hdq hdeq hP hQ l6.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .D hrange false [4, 8, 12] [9, 18] 13 hp3 hq3 hdisj hdp hdq hdeq hP hQ l7.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .C hrange false [4, 5, 10] [3, 6, 24] 13 hp3 hq3 hdisj hdp hdq hdeq hP hQ l8.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .F hrange false [4, 5, 10] [9, 18] 13 hp3 hq3 hdisj hdp hdq hdeq hP hQ l9.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .D hrange true [3, 4, 6, 8] [36] 13 hp3 hq3 hdisj hdp hdq hdeq hP hQ l10.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .G hrange false [3, 6, 24] [4, 36] 15 hp3 hq3 hdisj hdp hdq hdeq hP hQ l11.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .J hrange false [3, 6, 24] [4, 28] 15 hp3 hq3 hdisj hdp hdq hdeq hP hQ l12.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .I hrange true [9, 18] [4, 28] 15 hp3 hq3 hdisj hdp hdq hdeq hP hQ l13.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .G hrange true [9, 18] [4, 12, 24] 15 hp3 hq3 hdisj hdp hdq hdeq hP hQ l14.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .H hrange true [9, 18] [4, 12, 20] 15 hp3 hq3 hdisj hdp hdq hdeq hP hQ l15.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .I hrange false [7, 14] [4, 36] 15 hp3 hq3 hdisj hdp hdq hdeq hP hQ l16.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .J hrange true [7, 14] [4, 12, 24] 15 hp3 hq3 hdisj hdp hdq hdeq hP hQ l17.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .K hrange true [7, 14] [4, 12, 20] 15 hp3 hq3 hdisj hdp hdq hdeq hP hQ l18.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .H hrange false [3, 5, 6, 10] [4, 36] 15 hp3 hq3 hdisj hdp hdq hdeq hP hQ l19.1⟩
  · exact ⟨hp3, hq3, hdisj, hdp, hdq, mkCycTriple_admissible _ _ _ _ _ _ _ _,
      intrinsic_doubled_sporadic_cyc .K hrange false [3, 5, 6, 10] [4, 28] 15 hp3 hq3 hdisj hdp hdq hdeq hP hQ l20.1⟩

/-! ### 4. Proposition 8.7(ii): The Three Generic Degree-9 Classes (`A1.1.1.4.12_B2.20`, `A1.1.1.4.8_B2.20`, `A1.1.1.4.8_B2.24`) -/

private theorem intrinsic_generic_A_even_cyc (m j_seed k w_idx : ℕ)
    (hg : (GenericSeed.A m j_seed).Admissible) (hk : 0 < k) (hw_idx : w_idx < m)
    (hnorm2 : 2 < ((2 * k : ℕ) : ℝ) * (((w_idx + 1 : ℕ) : ℝ) * ((m - w_idx : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)))
    (mp mq : List ℕ)
    (hp : ∀ t ∈ mp, 3 ≤ t) (hq : ∀ t ∈ mq, 3 ≤ t) (hdisj : ∀ t ∈ mp, t ∉ mq)
    (hdp : (mp.map Nat.totient).sum < m * (2 * k) + 1) (hdq : (mq.map Nat.totient).sum < m * (2 * k) + 1)
    (hP_match : (cycProdZ mq).comp (-X) = (seedPolyPair (.inl (.A m j_seed)) true).1.comp (X ^ (2 * k)))
    (hQ_match : (X ^ 2 - 1) * (cycProdZ mp).comp (-X) =
      (seedPolyPair (.inl (.A m j_seed)) true).2.comp (X ^ (2 * k)))
    (hdeg_q : (cycProdZ mq).natDegree = m * (2 * k))
    (hdeg_p : (cycProdZ mp).natDegree = m * (2 * k) - 2)
    (hd5 : 5 ≤ m * (2 * k) + 1) :
    let d := m * (2 * k) + 1
    let T := mkCycTriple mp mq d hp hq hdisj hdp hdq
    let hadm := mkCycTriple_admissible mp mq d hp hq hdisj hdp hdq
    let Td := T.dual hadm
    (∃ (D : InterlacingData ((seedPolyPair (.inl (.A m j_seed)) true).1.comp (X ^ (2 * k)))
                            ((seedPolyPair (.inl (.A m j_seed)) true).2.comp (X ^ (2 * k))))
       (M : Model D (firstCore .Splus) (seed D (firstCore .Splus))),
       SurgeryRel ((seedPolyPair (.inl (.A m j_seed)) true).1.comp (X ^ (2 * k)))
                  ((seedPolyPair (.inl (.A m j_seed)) true).2.comp (X ^ (2 * k))) .Splus Td ∧
       Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
       ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧
         inner ℝ y y = ((2 * k : ℕ) : ℝ) * (((w_idx + 1 : ℕ) : ℝ) * ((m - w_idx : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) ∧
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ mp) (cycProdZ mq)
      (mkCycTriple_p_map mp mq d hp hq hdisj hdp hdq)
      (mkCycTriple_q_map mp mq d hp hq hdisj hdp hdq) := by
  intro d T hadm Td
  have hodd : Odd d := ⟨m * k, by dsimp [d]; ring⟩
  have huc : T.UnitCircle := mkCycTriple_unitCircle mp mq d hp hq hdisj hdp hdq
  have hTd_uc : Td.UnitCircle := by
    constructor
    · intro z hz
      have h1 : Polynomial.aeval (-z) T.q.poly = 0 := by
        change Polynomial.aeval z (T.q.poly.comp (-X)) = 0 at hz
        simpa [Polynomial.aeval_comp] using hz
      simpa using huc.2 (-z) h1
    · intro z hz
      have h1 : Polynomial.aeval (-z) T.p.poly = 0 := by
        change Polynomial.aeval z (T.p.poly.comp (-X)) = 0 at hz
        simpa [Polynomial.aeval_comp] using hz
      simpa using huc.1 (-z) h1
  let o : FiniteCoreOrigin := ⟨.inl (.A m j_seed), true, 2 * k, .Splus⟩
  have hi : InterlacingPair o.dilatedPair.1 o.dilatedPair.2 :=
    o.interlacingPair_pureAD hg (by dsimp [o]; omega) rfl
  obtain ⟨D⟩ := data_of_interlacing hi
  obtain ⟨M, _⟩ := universal_ade_decomposition D (firstCore .Splus) (seed D (firstCore .Splus))
    (seed_ne_zero D _) (seed_exceptional D _)
  have hp_map := mkCycTriple_p_map mp mq d hp hq hdisj hdp hdq
  have hq_map := mkCycTriple_q_map mp mq d hp hq hdisj hdp hdq
  have hTd_p_map : ((cycProdZ mq).comp (-X)).map (Int.castRingHom ℝ) = Td.p.poly :=
    T.dual_p_map_int hadm (cycProdZ mq) hq_map
  have hTd_q_map : ((cycProdZ mp).comp (-X)).map (Int.castRingHom ℝ) = Td.q.poly :=
    T.dual_q_map_int hadm (cycProdZ mp) hp_map
  have hk1_Td : Td.kappa1 = 1 := by
    have h1 := Td.kappa1_add_degree
    have hdeg_real : Td.p.poly.natDegree = m * (2 * k) := by
      rw [← hTd_p_map, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        natDegree_comp, natDegree_neg, natDegree_X, mul_one, hdeg_q]
    change Td.kappa1 + Td.p.poly.natDegree = d at h1; omega
  have hk2_Td : Td.kappa2 = 3 := by
    have h1 := Td.kappa2_add_degree
    have hdeg_real : Td.q.poly.natDegree = m * (2 * k) - 2 := by
      rw [← hTd_q_map, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        natDegree_comp, natDegree_neg, natDegree_X, mul_one, hdeg_p]
    change Td.kappa2 + Td.q.poly.natDegree = d at h1; omega
  have hsurg : SurgeryRel o.dilatedPair.1 o.dilatedPair.2 .Splus Td := by
    constructor
    · change (X - 1) ^ Td.kappa1 * Td.p.poly = (X - 1) * o.dilatedPair.1.map (Int.castRingHom ℝ)
      rw [hk1_Td, pow_one, ← hTd_p_map, hP_match]; rfl
    · change (X - 1) * ((X + 1) ^ Td.kappa2 * Td.q.poly) = (X + 1) ^ 2 * o.dilatedPair.2.map (Int.castRingHom ℝ)
      have ho2 : o.dilatedPair.2 = (seedPolyPair (.inl (.A m j_seed)) true).2.comp (X ^ (2 * k)) := rfl
      rw [ho2, hk2_Td, ← hTd_q_map, ← hQ_match, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one]; ring
  have hU := M.universal_conclusion hsurg hodd hd5
  have h1_eig : Module.End.HasEigenvalue M.space.R.toLinearMap 1 := hU.shape.endpoint.mpr hk2_Td
  obtain ⟨hpm, hqm, hpd, hqd⟩ := seedPolyPair_monic_natDegree (.inl (.A m j_seed)) true hg
  obtain ⟨hADE_K, hSeed⟩ := seed_ade_cartan (.inl (.A m j_seed)) true hg
  have hD_m : D.m = m * (2 * k) := by
    rw [← D.hPd]; change ((seedPolyPair (.inl (.A m j_seed)) true).1.comp (X ^ (2 * k))).natDegree = _
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, hpd]; dsimp [Sum.elim, GenericSeed.rank]
  have hm1 : 1 ≤ m := hg.1
  obtain ⟨hw_star, hw_sq⟩ := aCartan_minuscule_weight m w_idx hm1 hw_idx
  obtain ⟨⟨y, hyS, hyK, hy2⟩, hLor_d, _, hThd⟩ :=
    M.even_dilated_minuscule_star_witness (k := k) (m := m) (K := aCartan m)
      hk rfl rfl hD_m hpm hqm hpd hqd hADE_K hSeed Td hsurg hodd hd5 hTd_uc
      ((cycProdZ mq).comp (-X)) ((cycProdZ mp).comp (-X)) hTd_p_map hTd_q_map h1_eig
      (aWeight m w_idx) hw_star (by rw [hw_sq]; exact hnorm2)
  have hLor : T.Lorentzian := (HGM.Lorentzian.dual_lorentzian_iff T hadm hodd).mp hLor_d
  have hTh : HGM.CompanionCoordinates.Thin T (cycProdZ mp) (cycProdZ mq) hp_map hq_map :=
    (T.dual_thin_iff hadm (cycProdZ mp) (cycProdZ mq) hp_map hq_map).mpr hThd
  have hZ : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ :=
    HGM.Lorentzian.zariski_dense_of_abs_delta_gt_two T hodd
      (lt_of_lt_of_le (HGM.Lorentzian.lorentzian_traceDifference_gt_two T hLor huc (by change 3 ≤ d; omega)) (le_abs_self _))
  refine ⟨⟨D, M, hsurg, h1_eig, y, hyS, hyK, ?_⟩, hLor, hZ, hTh⟩
  rw [hy2, hw_sq]

/-- **Proposition 8.7(ii) (`prop:star-witnesses`) — All 3 Generic Degree-9 Classes on `RationalCore.Model`**:
`A1.1.1.4.12_B2.20` (`A_4^2`, `‖y‖² = 12/5`), `A1.1.1.4.8_B2.20` (`A_4^2`, `‖y‖² = 12/5`), and `A1.1.1.4.8_B2.24` (`A_2^4`, `‖y‖² = 8/3`)
all admit explicit intrinsic minuscule star witnesses `y ∈ M.space.vertical.S ∩ M.alcoveStar` directly
on `RationalCore.Model` (using `interlacingPair_pureAD`, zero dependence on `UniversalADECases`!)
and are Lorentzian, Zariski dense, and thin via **Corollary 8.4**! -/
theorem star_witness_generic_deg9_intrinsic :
    -- A1.1.1.4.12_B2.20: ([4, 12], [20], 9), A(4, 2) dilated by 2 (`A_4^2`, `‖y‖² = 12/5`)
    (let T := mkCycTriple [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     let hadm := mkCycTriple_admissible [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (∃ (D : InterlacingData ((seedPolyPair (.inl (.A 4 2)) true).1.comp (X ^ 2))
                             ((seedPolyPair (.inl (.A 4 2)) true).2.comp (X ^ 2)))
        (M : Model D (firstCore .Splus) (seed D (firstCore .Splus))),
        SurgeryRel ((seedPolyPair (.inl (.A 4 2)) true).1.comp (X ^ 2))
                   ((seedPolyPair (.inl (.A 4 2)) true).2.comp (X ^ 2)) .Splus (T.dual hadm) ∧
        Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
        ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧ inner ℝ y y = (12 / 5 : ℝ)) ∧
     T.Lorentzian ∧
     HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
       HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
     HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12]) (cycProdZ [20])
       (mkCycTriple_p_map [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
       (mkCycTriple_q_map [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    -- A1.1.1.4.8_B2.20: ([4, 8], [20], 9), A(4, 1) dilated by 2 (`A_4^2`, `‖y‖² = 12/5`)
    (let T := mkCycTriple [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     let hadm := mkCycTriple_admissible [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (∃ (D : InterlacingData ((seedPolyPair (.inl (.A 4 1)) true).1.comp (X ^ 2))
                             ((seedPolyPair (.inl (.A 4 1)) true).2.comp (X ^ 2)))
        (M : Model D (firstCore .Splus) (seed D (firstCore .Splus))),
        SurgeryRel ((seedPolyPair (.inl (.A 4 1)) true).1.comp (X ^ 2))
                   ((seedPolyPair (.inl (.A 4 1)) true).2.comp (X ^ 2)) .Splus (T.dual hadm) ∧
        Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
        ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧ inner ℝ y y = (12 / 5 : ℝ)) ∧
     T.Lorentzian ∧
     HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
       HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
     HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [20])
       (mkCycTriple_p_map [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
       (mkCycTriple_q_map [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
    -- A1.1.1.4.8_B2.24: ([4, 8], [24], 9), A(2, 1) dilated by 4 (`A_2^4`, `‖y‖² = 8/3`)
    (let T := mkCycTriple [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     let hadm := mkCycTriple_admissible [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (∃ (D : InterlacingData ((seedPolyPair (.inl (.A 2 1)) true).1.comp (X ^ 4))
                             ((seedPolyPair (.inl (.A 2 1)) true).2.comp (X ^ 4)))
        (M : Model D (firstCore .Splus) (seed D (firstCore .Splus))),
        SurgeryRel ((seedPolyPair (.inl (.A 2 1)) true).1.comp (X ^ 4))
                   ((seedPolyPair (.inl (.A 2 1)) true).2.comp (X ^ 4)) .Splus (T.dual hadm) ∧
        Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
        ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧ inner ℝ y y = (8 / 3 : ℝ)) ∧
     T.Lorentzian ∧
     HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
       HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
     HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [24])
       (mkCycTriple_p_map [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
       (mkCycTriple_q_map [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))) := by
  have hg42 : (GenericSeed.A 4 2).Admissible := ⟨by decide, by decide, by decide, by decide⟩
  have hg41 : (GenericSeed.A 4 1).Admissible := ⟨by decide, by decide, by decide, by decide⟩
  have hg21 : (GenericSeed.A 2 1).Admissible := ⟨by decide, by decide, by decide, by decide⟩
  have hpre_even : ∀ (m : ℕ) (P Q : ℤ[X]), Even m → (P.comp (-X)).eval 1 ≠ 0 →
      preSignPair m P Q = (P.comp (-X), Q.comp (-X)) := by
    intro m P Q hm hne
    unfold preSignPair
    simp only [hm, ↓reduceIte, map_one, one_mul, hne]
  have hA42 : seedPolyPair (.inl (.A 4 2)) true =
      (1 - X + X ^ 2 - X ^ 3 + X ^ 4, (X ^ 2 - 1) * (1 - X + X ^ 2)) := by
    change preSignPair 4 (geomSum 5) ((X ^ 2 - 1) * geomSum 3) = _
    have hP : (geomSum 5).comp (-X) = 1 - X + X ^ 2 - X ^ 3 + X ^ 4 := by
      simp [geomSum, Finset.sum_range_succ, Polynomial.add_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp]; ring
    have hQ : ((X ^ 2 - 1) * geomSum 3).comp (-X) = (X ^ 2 - 1) * (1 - X + X ^ 2) := by
      simp only [geomSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp]; ring
    rw [hpre_even 4 _ _ ⟨2, rfl⟩ (by rw [hP]; norm_num [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]), hP, hQ]
  have hA41 : seedPolyPair (.inl (.A 4 1)) true =
      (1 - X + X ^ 2 - X ^ 3 + X ^ 4, (-X - 1) * (1 - X + X ^ 2 - X ^ 3)) := by
    change preSignPair 4 (geomSum 5) ((X ^ 1 - 1) * geomSum 4) = _
    have hP : (geomSum 5).comp (-X) = 1 - X + X ^ 2 - X ^ 3 + X ^ 4 := by
      simp [geomSum, Finset.sum_range_succ, Polynomial.add_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp]; ring
    have hQ : ((X ^ 1 - 1) * geomSum 4).comp (-X) = (-X - 1) * (1 - X + X ^ 2 - X ^ 3) := by
      simp only [geomSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp]; ring
    rw [hpre_even 4 _ _ ⟨2, rfl⟩ (by rw [hP]; norm_num [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]), hP, hQ]
  have hA21 : seedPolyPair (.inl (.A 2 1)) true =
      (1 - X + X ^ 2, (-X - 1) * (1 - X)) := by
    change preSignPair 2 (geomSum 3) ((X ^ 1 - 1) * geomSum 2) = _
    have hP : (geomSum 3).comp (-X) = 1 - X + X ^ 2 := by
      simp [geomSum, Finset.sum_range_succ, Polynomial.add_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp]; ring
    have hQ : ((X ^ 1 - 1) * geomSum 2).comp (-X) = (-X - 1) * (1 - X) := by
      simp only [geomSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.one_comp]; ring
    rw [hpre_even 2 _ _ ⟨1, rfl⟩ (by rw [hP]; norm_num [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]), hP, hQ]
  have h13_P : (cycProdZ [20]).comp (-X) = (seedPolyPair (.inl (.A 4 2)) true).1.comp (X ^ 2) := by
    rw [cycProdZ_eq_polyOfList [20] (by decide), ← polyOfList_listNeg, hA42]
    have hL : trimZero (listNeg (listProd ([20].map cycList))) = [1, 0, -1, 0, 1, 0, -1, 0, 1] := by decide +kernel
    have hLp := congrArg polyOfList hL
    rw [polyOfList_trimZero] at hLp; rw [hLp]
    simp [polyOfList, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]; ring
  have h13_Q : (X ^ 2 - 1) * (cycProdZ [4, 12]).comp (-X) =
      (seedPolyPair (.inl (.A 4 2)) true).2.comp (X ^ 2) := by
    rw [cycProdZ_eq_polyOfList [4, 12] (by decide), ← polyOfList_listNeg, hA42]
    have hL : trimZero (listNeg (listProd ([4, 12].map cycList))) = [1, 0, 0, 0, 0, 0, 1] := by decide +kernel
    have hLp := congrArg polyOfList hL
    rw [polyOfList_trimZero] at hLp; rw [hLp]
    simp [polyOfList, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]; ring
  have h35_P : (cycProdZ [20]).comp (-X) = (seedPolyPair (.inl (.A 4 1)) true).1.comp (X ^ 2) := by
    rw [h13_P, hA42, hA41]
  have h35_Q : (X ^ 2 - 1) * (cycProdZ [4, 8]).comp (-X) =
      (seedPolyPair (.inl (.A 4 1)) true).2.comp (X ^ 2) := by
    rw [cycProdZ_eq_polyOfList [4, 8] (by decide), ← polyOfList_listNeg, hA41]
    have hL : trimZero (listNeg (listProd ([4, 8].map cycList))) = [1, 0, 1, 0, 1, 0, 1] := by decide +kernel
    have hLp := congrArg polyOfList hL
    rw [polyOfList_trimZero] at hLp; rw [hLp]
    simp [polyOfList, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.neg_comp,
      Polynomial.X_comp, Polynomial.one_comp]; ring
  have h34_P : (cycProdZ [24]).comp (-X) = (seedPolyPair (.inl (.A 2 1)) true).1.comp (X ^ 4) := by
    rw [cycProdZ_eq_polyOfList [24] (by decide), ← polyOfList_listNeg, hA21]
    have hL : trimZero (listNeg (listProd ([24].map cycList))) = [1, 0, 0, 0, -1, 0, 0, 0, 1] := by decide +kernel
    have hLp := congrArg polyOfList hL
    rw [polyOfList_trimZero] at hLp; rw [hLp]
    simp [polyOfList, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]; ring
  have h34_Q : (X ^ 2 - 1) * (cycProdZ [4, 8]).comp (-X) =
      (seedPolyPair (.inl (.A 2 1)) true).2.comp (X ^ 4) := by
    rw [cycProdZ_eq_polyOfList [4, 8] (by decide), ← polyOfList_listNeg, hA21]
    have hL : trimZero (listNeg (listProd ([4, 8].map cycList))) = [1, 0, 1, 0, 1, 0, 1] := by decide +kernel
    have hLp := congrArg polyOfList hL
    rw [polyOfList_trimZero] at hLp; rw [hLp]
    simp [polyOfList, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.neg_comp,
      Polynomial.X_comp, Polynomial.one_comp]; ring
  have hdeg_x2 : (X ^ 2 - 1 : ℤ[X]).natDegree = 2 := by
    rw [show (X ^ 2 - 1 : ℤ[X]) = X ^ 2 - C 1 by simp]; exact natDegree_X_pow_sub_C
  have hd20 : (cycProdZ [20]).natDegree = 8 := by
    have h1 := congrArg Polynomial.natDegree h13_P
    obtain ⟨_, _, hpd, _⟩ := seedPolyPair_monic_natDegree (.inl (.A 4 2)) true hg42
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one,
      Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, hpd] at h1
    exact h1
  have hd24 : (cycProdZ [24]).natDegree = 8 := by
    have h1 := congrArg Polynomial.natDegree h34_P
    obtain ⟨_, _, hpd, _⟩ := seedPolyPair_monic_natDegree (.inl (.A 2 1)) true hg21
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one,
      Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, hpd] at h1
    exact h1
  have hd412 : (cycProdZ [4, 12]).natDegree = 6 := by
    have h1 := congrArg Polynomial.natDegree h13_Q
    obtain ⟨_, _, _, hqd⟩ := seedPolyPair_monic_natDegree (.inl (.A 4 2)) true hg42
    have hne : (cycProdZ [4, 12]).comp (-X) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h13_Q
      have hmon : ((seedPolyPair (.inl (.A 4 2)) true).2.comp (X ^ 2)).Monic :=
        (seedPolyPair_monic_natDegree (.inl (.A 4 2)) true hg42).2.1.comp (monic_X_pow 2) (by simp)
      exact hmon.ne_zero h13_Q.symm
    have hm1 : (X ^ 2 - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 (by decide)
    rw [hm1.natDegree_mul' hne, hdeg_x2,
      Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one,
      Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, hqd] at h1
    dsimp [Sum.elim, GenericSeed.rank] at h1; omega
  have hd48 : (cycProdZ [4, 8]).natDegree = 6 := by
    have h1 := congrArg Polynomial.natDegree h35_Q
    obtain ⟨_, _, _, hqd⟩ := seedPolyPair_monic_natDegree (.inl (.A 4 1)) true hg41
    have hne : (cycProdZ [4, 8]).comp (-X) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h35_Q
      have hmon : ((seedPolyPair (.inl (.A 4 1)) true).2.comp (X ^ 2)).Monic :=
        (seedPolyPair_monic_natDegree (.inl (.A 4 1)) true hg41).2.1.comp (monic_X_pow 2) (by simp)
      exact hmon.ne_zero h35_Q.symm
    have hm1 : (X ^ 2 - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 (by decide)
    rw [hm1.natDegree_mul' hne, hdeg_x2,
      Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one,
      Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, hqd] at h1
    dsimp [Sum.elim, GenericSeed.rank] at h1; omega
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨⟨D, M, hs, h1, y, hyS, hyK, hy2⟩, hL, hZ, hT⟩ :=
      intrinsic_generic_A_even_cyc 4 2 1 1 hg42 one_pos (by decide) (by norm_num)
        [4, 12] [20] (by decide) (by decide) (by decide)
        (cyc_sum_totient_lt (by decide) (by decide)) (cyc_sum_totient_lt (by decide) (by decide))
        h13_P h13_Q hd20 hd412 (by decide)
    exact ⟨⟨D, M, hs, h1, y, hyS, hyK, by rw [hy2]; norm_num⟩, hL, hZ, hT⟩
  · obtain ⟨⟨D, M, hs, h1, y, hyS, hyK, hy2⟩, hL, hZ, hT⟩ :=
      intrinsic_generic_A_even_cyc 4 1 1 1 hg41 one_pos (by decide) (by norm_num)
        [4, 8] [20] (by decide) (by decide) (by decide)
        (cyc_sum_totient_lt (by decide) (by decide)) (cyc_sum_totient_lt (by decide) (by decide))
        h35_P h35_Q hd20 hd48 (by decide)
    exact ⟨⟨D, M, hs, h1, y, hyS, hyK, by rw [hy2]; norm_num⟩, hL, hZ, hT⟩
  · obtain ⟨⟨D, M, hs, h1, y, hyS, hyK, hy2⟩, hL, hZ, hT⟩ :=
      intrinsic_generic_A_even_cyc 2 1 2 0 hg21 (by decide) (by decide) (by norm_num)
        [4, 8] [24] (by decide) (by decide) (by decide)
        (cyc_sum_totient_lt (by decide) (by decide)) (cyc_sum_totient_lt (by decide) (by decide))
        h34_P h34_Q hd24 hd48 (by decide)
    exact ⟨⟨D, M, hs, h1, y, hyS, hyK, by rw [hy2]; norm_num⟩, hL, hZ, hT⟩

/-! ### 5. Proposition 8.7(iii): Low-Rank Named Classes (`M_3(5,7)`, `M_3(7,9)`, `N_3(4,8,9)`, `N_2(2,4,9)`, `N_2(1,2,9)`) -/

/-- **Proposition 8.7(iii) — Endpoint `M_3(m, m + 2)` (`A_1^m`, `S = ⊤`, `‖y‖² = m/2`) for EVERY odd `m ≥ 5`**:
Directly on `RationalCore.Model` (covering `M_3(5, 7)` with `5/2`, `M_3(7, 9)` with `7/2`, and all
odd `m ≥ 5` with `A_1^m` core `(X^m + 1, X^m - 1)`), proves `S = ⊤`, exhibits `y = (1/2) ∑ e_r ∈ S ∩ K_Λ`
with `‖y‖² = m / 2 > 2`, and concludes Lorentzian signature, Zariski density, and thinness via
**Corollary 8.4 (`Model.intrinsic_vertical`)**! -/
theorem star_witness_M3_endpoint_intrinsic {m : ℕ} (hm_odd : Odd m) (hm5 : 5 ≤ m)
    (h : (FMSParam.M3 m (m + 2)).Admissible) :
    let T := FMSParam.toTriple h
    (∃ (D : InterlacingData (X ^ m + 1 : ℤ[X]) (X ^ m - 1 : ℤ[X]))
       (M : Model D (firstCore .S2) (seed D (firstCore .S2))),
       SurgeryRel (X ^ m + 1 : ℤ[X]) (X ^ m - 1 : ℤ[X]) .S2 T ∧
       Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
       M.space.vertical.S = ⊤ ∧
       ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧ inner ℝ y y = (m : ℝ) / 2) ∧
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (FMSParam.M3 m (m + 2)).pInt (FMSParam.M3 m (m + 2)).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  intro T
  let o : FiniteCoreOrigin := ⟨.inl (.A 1 1), false, m, .S2⟩
  have hA1 : (GenericSeed.A 1 1).Admissible := ⟨by decide, by decide, by decide, by decide⟩
  have hdil_eq : o.dilatedPair.1 = X ^ m + 1 ∧ o.dilatedPair.2 = X ^ m - 1 := by
    constructor
    · change (geomSum 2).comp (X ^ m) = X ^ m + 1
      simp [geomSum, Finset.sum_range_succ]; ring
    · change ((X ^ 1 - 1) * geomSum 1).comp (X ^ m) = X ^ m - 1
      simp [geomSum]
  have hi : InterlacingPair (X ^ m + 1 : ℤ[X]) (X ^ m - 1 : ℤ[X]) := by
    have h0 := o.interlacingPair_pureAD hA1 (by dsimp [o]; omega) rfl
    rwa [hdil_eq.1, hdil_eq.2] at h0
  obtain ⟨D⟩ := data_of_interlacing hi
  obtain ⟨M, _⟩ := universal_ade_decomposition D (firstCore .S2) (seed D (firstCore .S2))
    (seed_ne_zero D _) (seed_exceptional D _)
  have hD_m : D.m = m := by
    rw [← D.hPd]; exact natDegree_X_pow_add_C
  -- Verify `SurgeryRel (X^m + 1) (X^m - 1) .S2 T`:
  have hsurg : SurgeryRel (X ^ m + 1 : ℤ[X]) (X ^ m - 1 : ℤ[X]) .S2 T := by
    have hfZ : (FMSParam.M3 m (m + 2)).fInt = (X - 1) ^ 2 * (X ^ m - 1) := by
      have h1 := FMSParam.M3_fInt_eq_endpoint (m + 2)
      have hsub : m + 2 - 2 = m := by omega
      simpa [hsub] using h1
    have hgZ : (FMSParam.M3 m (m + 2)).gInt = (X + 1) ^ 2 * (X ^ m + 1) := by
      have hm_sub : m + 2 - 2 = m := by omega
      change (X + 1) ^ 3 * altSum (m + 2 - 2) = _
      rw [hm_sub, show (X + 1 : ℤ[X]) ^ 3 * altSum m = (X + 1) ^ 2 * ((X + 1) * altSum m) by ring,
        X_add_one_mul_altSum hm_odd]
    constructor
    · rw [FMSParam.toTriple_f_eq_map h, hfZ]
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
    · rw [FMSParam.toTriple_g_eq_map h, hgZ]
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  have hodd_T : Odd T.d := h.odd_dim
  have hd5_T : 5 ≤ T.d := h.five_le_dim
  have huc_T : T.UnitCircle := FMSParam.toTriple_unitCircle h
  have hU := M.universal_conclusion hsurg hodd_T hd5_T
  have hk2_T : T.kappa2 = 3 := (surgery_multiplicities D hsurg hodd_T).2
  have h1_eig : Module.End.HasEigenvalue M.space.R.toLinearMap 1 := hU.shape.endpoint.mpr hk2_T
  -- `dim M.space.vertical.S = T.d - 2 = m = D.m`, so `M.space.vertical.S = ⊤`!
  have hS_top : M.space.vertical.S = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hdim := (hU.sections.vertical h1_eig).1
    have hTd : T.d = m + 2 := rfl
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin D.m)) = D.m := finrank_euclideanSpace_fin
    omega
  -- Explicit `A_1^m` decomposition and star witness `y = (1/2) • ∑ r, e r`!
  obtain ⟨hADE_K, hSeed⟩ := seed_ade_cartan (.inl (.A 1 1)) false hA1
  have hCS : CartanSum D (firstCore .S2) (seed D (firstCore .S2)) M.form 1 m (aCartan 1) :=
    cartanSum_of_seed (pair := seedPolyPair (.inl (.A 1 1)) false) D _ _ M.ha M.he M.normalized
      hdil_eq.1.symm hdil_eq.2.symm (by omega) (by omega) hSeed
  have hADE : ADEDecomposition D (firstCore .S2) (seed D (firstCore .S2)) M.form :=
    ⟨1, m, aCartan 1, by omega, by omega, hADE_K, hCS⟩
  let F : lattice D (firstCore .S2) (seed D (firstCore .S2)) ≃ₗ[ℤ] (Fin m → Fin 1 → ℤ) :=
    Classical.choose hCS
  have hF_pair : ∀ x y, M.form x.val y.val = ((∑ r, BZ (aCartan 1) (F x r) (F y r) : ℤ) : ℚ) :=
    (Classical.choose_spec hCS).1
  have hBZ1 : ∀ u v : Fin 1 → ℤ, BZ (aCartan 1) u v = 2 * u 0 * v 0 := fun u v => by
    simp [BZ, dotProduct, Matrix.mulVec, aCartan]; ring
  let embL : (Fin m → Fin 1 → ℤ) → EuclideanSpace ℝ (Fin D.m) := fun u => M.space.emb (F.symm u).val
  have hembL_inner : ∀ u v, inner ℝ (embL u) (embL v) = ∑ r : Fin m, 2 * (u r 0 : ℝ) * (v r 0 : ℝ) := fun u v => by
    simp only [embL, M.space.pairing, hF_pair, LinearEquiv.apply_symm_apply, hBZ1]; push_cast; rfl
  let eVec : Fin m → EuclideanSpace ℝ (Fin D.m) := fun r => embL (Pi.single r (fun _ => 1))
  have heVec_inner : ∀ r s : Fin m, inner ℝ (eVec r) (eVec s) = if r = s then 2 else 0 := fun r s => by
    dsimp only [eVec]; rw [hembL_inner]
    by_cases hrs : r = s
    · subst hrs; rw [if_pos rfl, Finset.sum_eq_single r]
      · simp
      · intro t _ ht; simp [ht]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · rw [if_neg hrs]; apply Finset.sum_eq_zero; intro t _
      by_cases ht : t = r
      · subst ht; simp [Ne.symm hrs]
      · simp [ht]
  let y : EuclideanSpace ℝ (Fin D.m) := ((1 / 2 : ℝ) • ∑ r : Fin m, eVec r)
  have hy_S : y ∈ M.space.vertical.S := by rw [hS_top]; trivial
  have hy_norm : inner ℝ y y = (m : ℝ) / 2 := by
    dsimp only [y]
    rw [real_inner_smul_left, real_inner_smul_right, sum_inner]
    have hterm : ∀ r : Fin m, inner ℝ (eVec r) (∑ s : Fin m, eVec s) = 2 := fun r => by
      rw [inner_sum, Finset.sum_eq_single r]
      · rw [heVec_inner, if_pos rfl]
      · intro s _ hs; rw [heVec_inner, if_neg hs.symm]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hy_K : y ∈ M.alcoveStar := by
    intro α hα
    obtain ⟨x, hxL, hxe⟩ := hα.1
    let u := F ⟨x, hxL⟩
    have hu_eq : α = embL u := by
      rw [← hxe]; change M.space.emb x = M.space.emb (F.symm (F ⟨x, hxL⟩)).val
      rw [LinearEquiv.symm_apply_apply]
    have hu_sq : ∑ r : Fin m, u r 0 * u r 0 = 1 := by
      have h2 := hα.2; rw [hu_eq, hembL_inner] at h2
      have h2Z : ∑ r : Fin m, 2 * u r 0 * u r 0 = 2 := by exact_mod_cast h2
      have hfac : 2 * ∑ r : Fin m, u r 0 * u r 0 = 2 := by
        rw [Finset.mul_sum]; convert h2Z using 2 with r; ring
      omega
    have hip : inner ℝ y α = ∑ r : Fin m, (u r 0 : ℝ) := by
      dsimp only [y]; rw [hu_eq, real_inner_smul_left, sum_inner]
      have hterm : ∀ r : Fin m, inner ℝ (eVec r) (embL u) = 2 * (u r 0 : ℝ) := fun r => by
        dsimp only [eVec]; rw [hembL_inner, Finset.sum_eq_single r]
        · simp
        · intro t _ ht; simp [ht]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      simp_rw [hterm, ← Finset.mul_sum]; ring
    rw [hip]
    -- Since `∑ (u r 0)^2 = 1`, `u r 0 ∈ {±1}` at one index and `0` elsewhere, so `|∑ u r 0| = 1 ≤ 1`!
    have hex : ∃ r₀ : Fin m, u r₀ 0 ≠ 0 := by
      by_contra! hall
      have : ∑ r : Fin m, u r 0 * u r 0 = 0 := Finset.sum_eq_zero fun r _ => by simp [hall r]
      omega
    obtain ⟨r₀, hr₀⟩ := hex
    have hge : 1 ≤ u r₀ 0 * u r₀ 0 := by have := mul_self_pos.mpr hr₀; omega
    have hle : u r₀ 0 * u r₀ 0 ≤ 1 := by
      rw [← hu_sq]; exact Finset.single_le_sum (f := fun r : Fin m => u r 0 * u r 0)
        (fun r _ => mul_self_nonneg _) (Finset.mem_univ r₀)
    have hother : ∀ r : Fin m, r ≠ r₀ → u r 0 = 0 := by
      intro r hr; by_contra hnz
      have hge2 : 1 ≤ u r 0 * u r 0 := by have := mul_self_pos.mpr hnz; omega
      have hpair : u r₀ 0 * u r₀ 0 + u r 0 * u r 0 ≤ 1 := by
        have hp : u r₀ 0 * u r₀ 0 + u r 0 * u r 0 =
            ∑ t ∈ ({r₀, r} : Finset (Fin m)), u t 0 * u t 0 :=
          (Finset.sum_pair (f := fun t => u t 0 * u t 0) hr.symm).symm
        rw [← hu_sq, hp]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => mul_self_nonneg _
      omega
    rw [Finset.sum_eq_single r₀ (fun r _ hr => by simp [hother r hr]) (fun h0 => (h0 (Finset.mem_univ _)).elim)]
    have hpm : u r₀ 0 = 1 ∨ u r₀ 0 = -1 := by
      have : (u r₀ 0 - 1) * (u r₀ 0 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1 <;> [left; right] <;> omega
    rcases hpm with h1 | h1 <;> simp [h1]
  have hy_gt2 : 2 < inner ℝ y y := by
    rw [hy_norm]; have hmR : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    linarith
  have hthin := M.intrinsic_vertical hADE T hsurg hodd_T hd5_T huc_T
    (FMSParam.M3 m (m + 2)).pInt (FMSParam.M3 m (m + 2)).qInt
    (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) h1_eig y hy_S hy_K hy_gt2
  exact ⟨⟨D, M, hsurg, h1_eig, hS_top, y, hy_S, hy_K, hy_norm⟩, hthin⟩

set_option maxHeartbeats 600000 in
/-- Helper: cyclic-isometry hemisphere transport for `N_3(j, k, 9)` (`(q, ℓ) ∈ {(9, 1), (5, 2), (3, 4)}`).
Transports the exact printed witness `y_c ∈ E ∩ z₀_c^⊥ ∩ Ablock_K q ℓ` directly onto
`M.space.vertical.S ∩ z₀^⊥ ∩ M.alcoveStar` via the unique cyclic isometry `M.space ≃ₗ[ℝ] E`
and invokes **Corollary 8.4 (`Model.intrinsic_hemisphere`)**! -/
private theorem intrinsic_hemisphere_Ablock (q ℓ j_seed : ℕ)
    (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) (h8 : (q - 1) * ℓ = 8) (h4 : j_seed * ℓ = 4)
    (hg : (GenericSeed.A (q - 1) j_seed).Admissible)
    (hN3 : (FMSParam.N3 j_seed (q - 1) 9).Admissible)
    (y_c : EuclideanSpace ℝ (Fin (q * ℓ)))
    (hy_E : ∀ r : Fin ℓ, ∑ t : Fin q, y_c.ofLp ⟨r.val + ℓ * t.val, add_mul_lt_mul r.isLt t.isLt⟩ = 0)
    (hy_lin : y_c.ofLp ⟨0, by have := Nat.mul_le_mul hq hℓ; omega⟩ -
      2 * y_c.ofLp ⟨1, by have := Nat.mul_le_mul hq hℓ; omega⟩ +
      2 * y_c.ofLp ⟨2, by have := Nat.mul_le_mul hq hℓ; omega⟩ -
      2 * y_c.ofLp ⟨3, by zify [show 1 ≤ q by omega] at h8 ⊢; linarith⟩ +
      y_c.ofLp ⟨4, by zify [show 1 ≤ q by omega] at h8 ⊢; linarith⟩ = 0)
    (hy_K : ∀ (r : Fin ℓ) (t₁ t₂ : Fin q),
      |y_c.ofLp ⟨r.val + ℓ * t₁.val, add_mul_lt_mul r.isLt t₁.isLt⟩ -
       y_c.ofLp ⟨r.val + ℓ * t₂.val, add_mul_lt_mul r.isLt t₂.isLt⟩| ≤ 1)
    (normVal : ℝ) (hy_sq : inner ℝ y_c y_c = normVal) (hgt2 : 2 < normVal)
    (hmom_match : ∀ k : Fin 8,
      InterlacingData.momentSeq ((GenericSeed.A (q - 1) j_seed).rawPair.2.comp (X ^ ℓ))
                                ((GenericSeed.A (q - 1) j_seed).rawPair.1.comp (X ^ ℓ)) 8 k.val =
      (if k.val = 0 then (1 : ℤ) else 0) - (if (k.val + 4) % (q * ℓ) = 0 then 1 else 0) -
      (if k.val = 4 then 1 else 0) + (if (k.val + 4) % (q * ℓ) = 4 then 1 else 0)) :
    let o : FiniteCoreOrigin := ⟨.inl (.A (q - 1) j_seed), false, ℓ, .Sminus⟩
    let T := FMSParam.toTriple hN3
    (∃ (D : InterlacingData o.dilatedPair.1 o.dilatedPair.2)
       (M : Model D (firstCore .Sminus) (seed D (firstCore .Sminus))),
       SurgeryRel o.dilatedPair.1 o.dilatedPair.2 .Sminus T ∧
       ¬ Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
       ∃ z₀, z₀ - M.space.R z₀ = M.space.vertical.β ∧
         ∃ y ∈ M.space.vertical.S, inner ℝ z₀ y = 0 ∧ y ∈ M.alcoveStar ∧
           inner ℝ y y = normVal) ∧
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (FMSParam.N3 j_seed (q - 1) 9).pInt (FMSParam.N3 j_seed (q - 1) 9).qInt
      (FMSParam.toTriple_p_map hN3) (FMSParam.toTriple_q_map hN3) := by
  intro o T
  have hN_eq8 : q * ℓ = 8 + ℓ := by zify [show 1 ≤ q by omega] at h8 ⊢; linarith
  have hN_pos : 0 < q * ℓ := by omega
  have hN_gt4 : 4 < q * ℓ := by omega
  have hi : InterlacingPair o.dilatedPair.1 o.dilatedPair.2 :=
    o.interlacingPair_pureAD hg (by dsimp [o]; omega) rfl
  obtain ⟨D⟩ := data_of_interlacing hi
  obtain ⟨M, hADE⟩ := universal_ade_decomposition D (firstCore .Sminus) (seed D (firstCore .Sminus))
    (seed_ne_zero D _) (seed_exceptional D _)
  have hD_m : D.m = 8 := by
    rw [← D.hPd]
    have hdeg := o.dilatedPair_natDegree hg
    rw [hdeg.1]; simp [o, FiniteCoreOrigin.coreRank, h8]
  -- Verify `SurgeryRel o.dilatedPair.1 o.dilatedPair.2 .Sminus T`:
  have hsurg : SurgeryRel o.dilatedPair.1 o.dilatedPair.2 .Sminus T := by
    have hdiv : 8 / (q - 1) = ℓ := by
      rw [← h8, Nat.mul_div_cancel_left ℓ (by omega)]
    have hne_xell : (X ^ ℓ - 1 : ℤ[X]) ≠ 0 := (monic_X_pow_sub_C 1 (by omega : ℓ ≠ 0)).ne_zero
    have hfZ : (X + 1 : ℤ[X]) * (FMSParam.N3 j_seed (q - 1) 9).fInt =
        (X - 1) ^ 2 * o.dilatedPair.2 := by
      apply mul_left_cancel₀ hne_xell
      have hmul := FMSParam.N3_fInt_mul hN3
      dsimp only at hmul
      rw [show (9 - 1) / (q - 1) = ℓ from hdiv, show q - 1 + 1 - j_seed = q - j_seed by omega] at hmul
      have hP2 : (X ^ ℓ - 1 : ℤ[X]) * o.dilatedPair.2 =
          (X ^ (ℓ * j_seed) - 1) * (X ^ (ℓ * (q - j_seed)) - 1) := by
        change (X ^ ℓ - 1 : ℤ[X]) * ((X ^ j_seed - 1) * geomSum (q - 1 + 1 - j_seed)).comp (X ^ ℓ) = _
        rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.one_comp, ← pow_mul, show q - 1 + 1 - j_seed = q - j_seed by omega]
        have hgs : (X ^ ℓ - 1 : ℤ[X]) * (geomSum (q - j_seed)).comp (X ^ ℓ) = X ^ (ℓ * (q - j_seed)) - 1 := by
          have hc := congrArg (fun P : ℤ[X] => P.comp (X ^ ℓ)) (X_sub_one_mul_geomSum (q - j_seed))
          simpa only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
            Polynomial.one_comp, ← pow_mul] using hc
        calc (X ^ ℓ - 1 : ℤ[X]) * ((X ^ (ℓ * j_seed) - 1) * (geomSum (q - j_seed)).comp (X ^ ℓ))
            = (X ^ (ℓ * j_seed) - 1) * ((X ^ ℓ - 1) * (geomSum (q - j_seed)).comp (X ^ ℓ)) := by ring
          _ = (X ^ (ℓ * j_seed) - 1) * (X ^ (ℓ * (q - j_seed)) - 1) := by rw [hgs]
      calc (X ^ ℓ - 1 : ℤ[X]) * ((X + 1) * (FMSParam.N3 j_seed (q - 1) 9).fInt)
          = (X + 1) * (X ^ ℓ - 1) * (FMSParam.N3 j_seed (q - 1) 9).fInt := by ring
        _ = (X - 1) ^ 2 * (X ^ (ℓ * j_seed) - 1) * (X ^ (ℓ * (q - j_seed)) - 1) := hmul
        _ = (X - 1) ^ 2 * ((X ^ ℓ - 1) * o.dilatedPair.2) := by rw [hP2]; ring
        _ = (X ^ ℓ - 1) * ((X - 1) ^ 2 * o.dilatedPair.2) := by ring
    have hgZ : (FMSParam.N3 j_seed (q - 1) 9).gInt = (X + 1) * o.dilatedPair.1 := by
      apply mul_left_cancel₀ hne_xell
      have hmul := FMSParam.N3_gInt_mul j_seed (q - 1) 9
      dsimp only at hmul
      rw [show (9 - 1) / (q - 1) = ℓ from hdiv, show q - 1 + 1 = q by omega] at hmul
      have hP1 : (X ^ ℓ - 1 : ℤ[X]) * o.dilatedPair.1 = X ^ (ℓ * q) - 1 := by
        change (X ^ ℓ - 1 : ℤ[X]) * (geomSum (q - 1 + 1)).comp (X ^ ℓ) = _
        rw [show q - 1 + 1 = q by omega]
        have hc := congrArg (fun P : ℤ[X] => P.comp (X ^ ℓ)) (X_sub_one_mul_geomSum q)
        simpa only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.one_comp, ← pow_mul] using hc
      calc (X ^ ℓ - 1 : ℤ[X]) * (FMSParam.N3 j_seed (q - 1) 9).gInt
          = (X + 1) * (X ^ (ℓ * q) - 1) := hmul
        _ = (X ^ ℓ - 1) * ((X + 1) * o.dilatedPair.1) := by rw [← hP1]; ring
    constructor
    · rw [FMSParam.toTriple_f_eq_map hN3]
      have hR := congrArg (Polynomial.map (Int.castRingHom ℝ)) hfZ
      simpa [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one] using hR
    · rw [FMSParam.toTriple_g_eq_map hN3]
      have hR := congrArg (Polynomial.map (Int.castRingHom ℝ)) hgZ
      simpa [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one] using hR
  have hodd_T : Odd T.d := hN3.odd_dim
  have hd5_T : 5 ≤ T.d := hN3.five_le_dim
  have huc_T : T.UnitCircle := FMSParam.toTriple_unitCircle hN3
  have hU := M.universal_conclusion hsurg hodd_T hd5_T
  have hk2_T : T.kappa2 = 1 := (surgery_multiplicities D hsurg hodd_T).2
  have hno1 : ¬ Module.End.HasEigenvalue M.space.R.toLinearMap 1 := by
    rw [hU.shape.endpoint, hk2_T]; decide
  obtain ⟨z₀, hz₀Shape, _, _⟩ := hU.sections.hemisphere hno1
  have hS_top : M.space.vertical.S = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hdim := hz₀Shape.dimension
    have hTd : T.d = 9 := rfl
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin D.m)) = D.m := finrank_euclideanSpace_fin
    omega
  -- Concrete model in `ℝ^{q*ℓ}`: cyclic shift `P_N (e_i) = e_{(i+1) mod N}`, `a_c = e_0 - e_4`,
  -- `R_c = -P_N`, subspace `E_c` of zero block-sums!
  let N : ℕ := q * ℓ
  let cycPerm : Equiv.Perm (Fin N) :=
    { toFun := fun i => ⟨(i.val + 1) % N, Nat.mod_lt _ hN_pos⟩
      invFun := fun i => ⟨(i.val + N - 1) % N, Nat.mod_lt _ hN_pos⟩
      left_inv := fun i => Fin.ext (by
        dsimp only
        by_cases h : i.val + 1 < N
        · rw [Nat.mod_eq_of_lt h, show i.val + 1 + N - 1 = i.val + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have hi : i.val + 1 = N := by omega
          rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N)]; omega)
      right_inv := fun i => Fin.ext (by
        dsimp only
        by_cases h0 : i.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N),
            show N - 1 + 1 = N by omega, Nat.mod_self]
        · rw [show i.val + N - 1 = (i.val - 1) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.val - 1 < N), show i.val - 1 + 1 = i.val by omega,
            Nat.mod_eq_of_lt i.isLt]) }
  let PN : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun u => WithLp.toLp 2 fun k => u.ofLp (cycPerm.symm k)
      invFun := fun u => WithLp.toLp 2 fun k => u.ofLp (cycPerm k)
      left_inv := fun u => by ext k; simp
      right_inv := fun u => by ext k; simp
      map_add' := fun u v => by ext k; rfl
      map_smul' := fun c u => by ext k; rfl }
  have hPN_isom : ∀ u v, inner ℝ (PN u) (PN v) = inner ℝ u v := fun u v => by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Equiv.sum_comp cycPerm.symm (fun k => v.ofLp k * u.ofLp k)
  have hPN_eucBasis : ∀ (i : Fin N), PN (eucBasis i) = eucBasis (cycPerm i) := fun i => by
    ext k; simp only [PN, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, eucBasis_ofLp]
    by_cases h : cycPerm.symm k = i
    · rw [if_pos h, if_pos (by rw [← h, cycPerm.apply_symm_apply])]
    · rw [if_neg h, if_neg (fun heq => h (by rw [heq, cycPerm.symm_apply_apply]))]
  have hPN_pow_eucBasis : ∀ (k : ℕ) (i : Fin N),
      (PN ^ k) (eucBasis i) = eucBasis ⟨(i.val + k) % N, Nat.mod_lt _ hN_pos⟩ := by
    intro k; induction k with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ k ih =>
      intro i
      rw [pow_succ', LinearEquiv.mul_apply, ih, hPN_eucBasis]
      congr 1; apply Fin.ext; dsimp [cycPerm]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  let a_c : EuclideanSpace ℝ (Fin N) := eucBasis ⟨0, hN_pos⟩ - eucBasis ⟨4, hN_gt4⟩
  have hPN_pow_ac : ∀ k : ℕ,
      (PN ^ k) a_c = eucBasis ⟨k % N, Nat.mod_lt _ hN_pos⟩ - eucBasis ⟨(4 + k) % N, Nat.mod_lt _ hN_pos⟩ := fun k => by
    simp only [a_c, map_sub, hPN_pow_eucBasis, zero_add]
  have hac_gram : ∀ (k₁ k₂ : Fin 8),
      inner ℝ ((PN ^ k₁.val) a_c) ((PN ^ k₂.val) a_c) =
        (momentGram o.dilatedPair.2 o.dilatedPair.1 8 k₁ k₂ : ℝ) := by
    intro k₁ k₂
    have hdiff : ∀ (d : Fin 8), inner ℝ a_c ((PN ^ d.val) a_c) =
        (InterlacingData.momentSeq o.dilatedPair.2 o.dilatedPair.1 8 d.val : ℝ) := fun d => by
      have hm := hmom_match d
      change InterlacingData.momentSeq o.dilatedPair.2 o.dilatedPair.1 8 d.val = _ at hm
      rw [hm, hPN_pow_ac]
      simp only [a_c, inner_sub_left, inner_sub_right, inner_eucBasis_eucBasis]
      have hd_lt : d.val < N := by dsimp [N]; omega
      have h0 : (⟨0, hN_pos⟩ : Fin N) = ⟨d.val % N, Nat.mod_lt _ hN_pos⟩ ↔ d.val = 0 := by
        rw [Fin.ext_iff]; dsimp only; rw [Nat.mod_eq_of_lt hd_lt]; exact eq_comm
      have h1 : (⟨0, hN_pos⟩ : Fin N) = ⟨(4 + d.val) % N, Nat.mod_lt _ hN_pos⟩ ↔ (d.val + 4) % N = 0 := by
        rw [Fin.ext_iff]; dsimp only; rw [add_comm 4 d.val]; exact eq_comm
      have h2 : (⟨4, hN_gt4⟩ : Fin N) = ⟨d.val % N, Nat.mod_lt _ hN_pos⟩ ↔ d.val = 4 := by
        rw [Fin.ext_iff]; dsimp only; rw [Nat.mod_eq_of_lt hd_lt]; exact eq_comm
      have h3 : (⟨4, hN_gt4⟩ : Fin N) = ⟨(4 + d.val) % N, Nat.mod_lt _ hN_pos⟩ ↔ (d.val + 4) % N = 4 := by
        rw [Fin.ext_iff]; dsimp only; rw [add_comm 4 d.val]; exact eq_comm
      simp only [h0, h1, h2, h3]; push_cast; ring
    have hisom_pow : ∀ (t : ℕ) (u v : EuclideanSpace ℝ (Fin N)),
        inner ℝ ((PN ^ t) u) ((PN ^ t) v) = inner ℝ u v := by
      intro t; induction t with
      | zero => intro _ _; rfl
      | succ t ih => intro u v; rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, hPN_isom, ih]
    rcases le_total k₁.val k₂.val with hle | hle
    · have hsub : k₂.val = k₁.val + (k₂.val - k₁.val) := by omega
      have habs : Int.natAbs ((k₁.val : ℤ) - k₂.val) = k₂.val - k₁.val := by omega
      unfold momentGram; rw [habs]
      conv_lhs => rw [hsub, pow_add, LinearEquiv.mul_apply, hisom_pow]
      exact hdiff ⟨k₂.val - k₁.val, by omega⟩
    · have hsub : k₁.val = k₂.val + (k₁.val - k₂.val) := by omega
      have habs : Int.natAbs ((k₁.val : ℤ) - k₂.val) = k₁.val - k₂.val := by omega
      unfold momentGram; rw [habs, real_inner_comm]
      conv_lhs => rw [hsub, pow_add, LinearEquiv.mul_apply, hisom_pow]
      exact hdiff ⟨k₁.val - k₂.val, by omega⟩
  -- Build the isometric linear map `Ψ : EuclideanSpace ℝ (Fin D.m) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)`
  -- sending `M.space.emb ((S D true ^ k) a) ↦ (PN ^ k) a_c` (`k : Fin 8`)!
  let e_rat : Module.Basis (Fin D.m) ℚ (E D) :=
    (Companion.cyclicBasis (S D true).toLinearMap (seed D true)
      (core_cyclic D true (seed D true) (seed_ne_zero D true) (seed_exceptional D true)).1).reindex
      (finCongr (by rw [Module.finrank_pi, Fintype.card_fin, Nat.sub_add_cancel D.hm]))
  have he_rat_apply : ∀ k : Fin D.m, e_rat k = (S D true ^ k.val) (seed D true) := fun k => by
    simp [e_rat, Companion.cyclicBasis_apply, LinearEquiv.pow_apply, Module.End.pow_apply]
  have hB_li : LinearIndependent ℝ (fun k : Fin 8 => M.space.emb ((S D true ^ k.val) (seed D true))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : inner ℝ (∑ k : Fin 8, c k • M.space.emb ((S D true ^ k.val) (seed D true)))
                      (∑ k : Fin 8, c k • M.space.emb ((S D true ^ k.val) (seed D true))) = 0 := by
      rw [hc, inner_zero_left]
    -- Use `M.space.emb (e_rat k)` is a real basis because `M.space.spanning` and `finrank = D.m = 8`!
    have hspan : Submodule.span ℝ (Set.range fun k : Fin 8 => M.space.emb ((S D true ^ k.val) (seed D true))) = ⊤ := by
      apply top_unique; rw [← M.space.spanning, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ Submodule.span ℚ (Set.range e_rat) := by rw [e_rat.span_eq]; trivial
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        rw [he_rat_apply k]
        exact Submodule.subset_span ⟨⟨k.val, hD_m ▸ k.isLt⟩, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
      | smul r u _ hu => rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ]; exact Submodule.smul_mem _ _ hu
    have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin, hD_m])
    exact Fintype.linearIndependent_iff.mp hli c hc
  have hB_span : Submodule.span ℝ (Set.range fun k : Fin 8 => M.space.emb ((S D true ^ k.val) (seed D true))) = ⊤ := by
    apply top_unique; rw [← M.space.spanning, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Submodule.span ℚ (Set.range e_rat) := by rw [e_rat.span_eq]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      rw [he_rat_apply k]
      exact Submodule.subset_span ⟨⟨k.val, hD_m ▸ k.isLt⟩, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul r u _ hu => rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ]; exact Submodule.smul_mem _ _ hu
  let B_M : Module.Basis (Fin 8) ℝ (EuclideanSpace ℝ (Fin D.m)) := Module.Basis.mk hB_li hB_span.ge
  have hB_M_apply : ∀ k : Fin 8, B_M k = M.space.emb ((S D true ^ k.val) (seed D true)) := fun k => by
    simp [B_M]
  let Ψ : EuclideanSpace ℝ (Fin D.m) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    B_M.constr ℝ (fun k : Fin 8 => (PN ^ k.val) a_c)
  have hΨ_basis : ∀ k : Fin 8, Ψ (B_M k) = (PN ^ k.val) a_c := fun k => B_M.constr_basis ℝ _ k
  -- `Ψ` is an isometry!
  have hΨ_isom : ∀ u v, inner ℝ (Ψ u) (Ψ v) = inner ℝ u v := by
    have hbasis_inner : ∀ k₁ k₂ : Fin 8, inner ℝ (Ψ (B_M k₁)) (Ψ (B_M k₂)) = inner ℝ (B_M k₁) (B_M k₂) := by
      intro k₁ k₂
      rw [hΨ_basis, hΨ_basis, hac_gram, hB_M_apply, hB_M_apply, M.space.pairing]
      let i₁ : Fin D.m := finCongr hD_m.symm k₁
      let i₂ : Fin D.m := finCongr hD_m.symm k₂
      have h1 := orbitEquiv_pairing D true (seed D true) (seed_ne_zero D true) (seed_exceptional D true)
        M.normalized (Pi.single i₁ 1) (Pi.single i₂ 1)
      simp only [orbitEquiv_single, BZ_single_single, poly] at h1
      have hgr : momentGram o.dilatedPair.2 o.dilatedPair.1 D.m i₁ i₂ =
          momentGram o.dilatedPair.2 o.dilatedPair.1 8 k₁ k₂ := by
        unfold momentGram
        have hi₁ : i₁.val = k₁.val := rfl
        have hi₂ : i₂.val = k₂.val := rfl
        rw [hi₁, hi₂, hD_m]
      have h1' : M.form ((S D true ^ k₁.val) (seed D true)) ((S D true ^ k₂.val) (seed D true)) =
          (momentGram o.dilatedPair.2 o.dilatedPair.1 8 k₁ k₂ : ℚ) := by
        rw [← hgr]; exact h1
      rw [h1']; push_cast; rfl
    intro u v
    rw [← B_M.sum_repr u, ← B_M.sum_repr v, map_sum, map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, hbasis_inner]
  -- `Ψ` intertwines `M.space.R` with `-PN` (i.e. `Ψ (M.space.R u) = -PN (Ψ u)`)!
  have hΨ_S : ∀ u, Ψ (-M.space.R u) = PN (Ψ u) := by
    have hP_ann_M : (S D true ^ 8) (seed D true) =
        -∑ t : Fin (q - 1), (S D true ^ (ℓ * t.val)) (seed D true) := by
      have hann : Polynomial.aeval (S D true).toLinearMap ((o.dilatedPair.1).map (Int.castRingHom ℚ))
          (seed D true) = 0 := by
        change Polynomial.aeval (S D true).toLinearMap ((poly D true).map (Int.castRingHom ℚ)) (seed D true) = 0
        rw [← S_charpoly D true]; exact LinearMap.aeval_self_charpoly (S D true).toLinearMap ▸ rfl
      have hP1 : o.dilatedPair.1 = X ^ 8 + ∑ t : Fin (q - 1), X ^ (ℓ * t.val) := by
        change (geomSum (q - 1 + 1)).comp (X ^ ℓ) = _
        rw [show q - 1 + 1 = (q - 1) + 1 by omega, geomSum, Finset.sum_range_succ,
          Polynomial.add_comp, Polynomial.sum_comp, Polynomial.pow_comp, Polynomial.X_comp,
          ← pow_mul, mul_comm ℓ (q - 1), h8, add_comm]
        congr 1; rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ => by
          rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
      have hann1 : Polynomial.aeval (S D true).toLinearMap
          (((X ^ 8 + ∑ t : Fin (q - 1), X ^ (ℓ * t.val) : ℤ[X])).map (Int.castRingHom ℚ))
          (seed D true) = 0 := by
        rw [← hP1]; exact hann
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
        map_add, map_pow, Polynomial.aeval_X, map_sum] at hann1
      have hsum : (∑ t : Fin (q - 1), Polynomial.aeval (S D true).toLinearMap
            ((X ^ (ℓ * t.val) : ℤ[X]).map (Int.castRingHom ℚ))) (seed D true) =
          ∑ t : Fin (q - 1), (S D true ^ (ℓ * t.val)) (seed D true) := by
        simp only [LinearMap.sum_apply, Polynomial.map_pow, Polynomial.map_X, map_pow,
          Polynomial.aeval_X, linearEquiv_toLinearMap_pow_apply]
      have h1 : (S D true ^ 8) (seed D true) + ∑ t : Fin (q - 1), (S D true ^ (ℓ * t.val)) (seed D true) = 0 := by
        have hann' : ((S D true).toLinearMap ^ 8) (seed D true) +
            (∑ t : Fin (q - 1), Polynomial.aeval (S D true).toLinearMap
              ((X ^ (ℓ * t.val) : ℤ[X]).map (Int.castRingHom ℚ))) (seed D true) = 0 := hann1
        rwa [linearEquiv_toLinearMap_pow_apply, hsum] at hann'
      exact eq_neg_of_add_eq_zero_left h1
    have hP_ann_c : (PN ^ 8) a_c = -∑ t : Fin (q - 1), (PN ^ (ℓ * t.val)) a_c := by
      -- Since `a_c = e_0 - e_4` has `0 ≡ 4 (mod ℓ)`, `∑_{t < q} (PN^(ℓ*t)) a_c = 0`!
      have hsum0 : ∑ t : Fin q, (PN ^ (ℓ * t.val)) a_c = 0 := by
        ext idx
        simp only [PiLp.zero_apply]
        have hval : (∑ t : Fin q, (PN ^ (ℓ * t.val)) a_c).ofLp idx =
            ∑ t : Fin q, ((PN ^ (ℓ * t.val)) a_c).ofLp idx := by
          clear hP_ann_M; induction (Finset.univ : Finset (Fin q)) using Finset.induction_on with
          | empty => simp
          | insert x s hx ih => simp [Finset.sum_insert hx, ih]
        rw [hval]
        simp_rw [hPN_pow_ac, PiLp.sub_apply, eucBasis_ofLp, Finset.sum_sub_distrib]
        have hcnt : ∀ (off : ℕ), off % ℓ = 0 →
            (∑ t : Fin q, if idx = ⟨(off + ℓ * t.val) % N, Nat.mod_lt _ hN_pos⟩ then (1 : ℝ) else 0) =
            if idx.val % ℓ = 0 then 1 else 0 := by
          intro off hoff
          by_cases hmod0 : idx.val % ℓ = 0
          · rw [if_pos hmod0]
            have hq_idx : idx.val / ℓ < q := by
              have hlt : idx.val < q * ℓ := idx.isLt
              exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
            have hoff_q : off = ℓ * (off / ℓ) := by
              have h1 := Nat.div_add_mod off ℓ; omega
            have hidx_q : idx.val = ℓ * (idx.val / ℓ) := by
              have h1 := Nat.div_add_mod idx.val ℓ; omega
            let t₀ : Fin q := ⟨(idx.val / ℓ + q - (off / ℓ) % q) % q, Nat.mod_lt _ (by omega)⟩
            rw [Finset.sum_eq_single t₀]
            · rw [if_pos]; apply Fin.ext; dsimp only [t₀, N]
              have hcong : (off + ℓ * ((idx.val / ℓ + q - (off / ℓ) % q) % q)) % (q * ℓ) = idx.val := by
                have h1 : off + ℓ * ((idx.val / ℓ + q - (off / ℓ) % q) % q) =
                    ℓ * (off / ℓ + ((idx.val / ℓ + q - (off / ℓ) % q) % q)) := by
                  rw [mul_add, ← hoff_q]
                rw [h1, mul_comm q ℓ, Nat.mul_mod_mul_left]
                have h2 : (off / ℓ + (idx.val / ℓ + q - off / ℓ % q) % q) % q = idx.val / ℓ := by
                  have hltq : off / ℓ % q < q := Nat.mod_lt _ (by omega)
                  have hadd : off / ℓ % q + (idx.val / ℓ + q - off / ℓ % q) = idx.val / ℓ + q :=
                    Nat.add_sub_of_le (le_trans hltq.le (Nat.le_add_left q (idx.val / ℓ)))
                  calc (off / ℓ + (idx.val / ℓ + q - off / ℓ % q) % q) % q
                      = (off / ℓ % q + (idx.val / ℓ + q - off / ℓ % q) % q % q) % q := Nat.add_mod _ _ _
                    _ = (off / ℓ % q + (idx.val / ℓ + q - off / ℓ % q) % q) % q := by rw [Nat.mod_mod]
                    _ = (off / ℓ % q % q + (idx.val / ℓ + q - off / ℓ % q) % q) % q := by rw [Nat.mod_mod]
                    _ = (off / ℓ % q + (idx.val / ℓ + q - off / ℓ % q)) % q := (Nat.add_mod _ _ _).symm
                    _ = (idx.val / ℓ + q) % q := by rw [hadd]
                    _ = idx.val / ℓ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hq_idx]
                rw [h2, ← hidx_q]
              exact hcong.symm
            · intro t _ ht; rw [if_neg]; intro heq; apply ht
              have hveq := congrArg Fin.val heq
              have hdiv_eq : (off + ℓ * t.val) % (q * ℓ) = ℓ * ((off / ℓ + t.val) % q) := by
                rw [show off + ℓ * t.val = ℓ * (off / ℓ + t.val) by rw [mul_add, ← hoff_q],
                  mul_comm q ℓ, Nat.mul_mod_mul_left]
              dsimp only [N] at hveq; rw [hdiv_eq, hidx_q] at hveq
              have ht_mod : (off / ℓ + t.val) % q = idx.val / ℓ :=
                (Nat.mul_right_inj (by omega : ℓ ≠ 0)).mp hveq.symm
              apply Fin.ext; dsimp only [t₀]
              have hltq : off / ℓ % q < q := Nat.mod_lt _ (by omega)
              have ht_lt : t.val < q := t.isLt
              have hstep : (off / ℓ % q + t.val) % q = idx.val / ℓ := by
                rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              by_cases hlt : off / ℓ % q + t.val < q
              · rw [Nat.mod_eq_of_lt hlt] at hstep
                rw [show idx.val / ℓ + q - off / ℓ % q = t.val + q by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]
              · have hmod' : (off / ℓ % q + t.val) % q = off / ℓ % q + t.val - q := by
                  have hsplit : off / ℓ % q + t.val = (off / ℓ % q + t.val - q) + q := by omega
                  conv_lhs => rw [hsplit]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hmod'] at hstep
                rw [show idx.val / ℓ + q - off / ℓ % q = t.val by omega, Nat.mod_eq_of_lt ht_lt]
            · intro h0; exact (h0 (Finset.mem_univ _)).elim
          · rw [if_neg hmod0]; apply Finset.sum_eq_zero; intro t _; rw [if_neg]; intro heq
            have hveq := congrArg Fin.val heq
            dsimp only [N] at hveq
            have h1 : (off + ℓ * t.val) % (q * ℓ) % ℓ = 0 := by
              rw [Nat.mod_mul_left_mod, Nat.add_mul_mod_self_left, hoff]
            rw [← hveq] at h1; exact hmod0 h1
        have h0 := hcnt 0 (by simp)
        have h4m : 4 % ℓ = 0 := by rw [← h4, mul_comm, Nat.mul_mod_right]
        have h4c := hcnt 4 h4m
        have h0' : (∑ t : Fin q, if idx = ⟨ℓ * t.val % N, Nat.mod_lt _ hN_pos⟩ then (1 : ℝ) else 0) =
            if idx.val % ℓ = 0 then 1 else 0 := by simpa only [zero_add] using h0
        rw [h0', h4c, sub_self]
      have hsplit : ∑ t : Fin q, (PN ^ (ℓ * t.val)) a_c =
          (∑ t : Fin (q - 1), (PN ^ (ℓ * t.val)) a_c) + (PN ^ 8) a_c := by
        have hq1 : q = (q - 1) + 1 := by omega
        have heq := Equiv.sum_comp (finCongr hq1.symm) (fun t : Fin q => (PN ^ (ℓ * t.val)) a_c)
        rw [← heq, Fin.sum_univ_castSucc]
        congr 1; simp [mul_comm ℓ (q - 1), h8]
      rw [hsplit] at hsum0
      exact eq_neg_of_add_eq_zero_right hsum0
    have hbasis_S : ∀ k : Fin 8, Ψ (-M.space.R (B_M k)) = PN (Ψ (B_M k)) := by
      intro k
      have hS_eq : -M.space.R (B_M k) = M.space.emb ((S D true ^ (k.val + 1)) (seed D true)) := by
        rw [hB_M_apply, pow_succ', LinearEquiv.mul_apply]
        exact (M.space.map₀ ((S D true ^ k.val) (seed D true))).symm
      rw [hS_eq, hΨ_basis]
      by_cases hlt : k.val + 1 < 8
      · have h1 := hΨ_basis ⟨k.val + 1, hlt⟩
        rw [hB_M_apply] at h1
        rw [h1, pow_succ', LinearEquiv.mul_apply]
      · have hk7 : k.val = 7 := by omega
        rw [hk7, show 7 + 1 = 8 by decide, hP_ann_M, map_neg, map_sum, map_neg, map_sum]
        have hterm : ∀ t : Fin (q - 1), Ψ (M.space.emb ((S D true ^ (ℓ * t.val)) (seed D true))) =
            (PN ^ (ℓ * t.val)) a_c := fun t => by
          have hlt8 : ℓ * t.val < 8 := by
            rw [← h8, mul_comm]; exact Nat.mul_lt_mul_of_pos_right t.isLt (by omega)
          have h1 := hΨ_basis ⟨ℓ * t.val, hlt8⟩
          rwa [hB_M_apply] at h1
        simp_rw [hterm, ← hP_ann_c, pow_succ', LinearEquiv.mul_apply]
    intro u
    rw [← B_M.sum_repr u, map_sum, map_sum, map_neg, map_sum, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul, ← smul_neg, ← map_neg, hbasis_S k]
  have hΨ_R : ∀ u, Ψ (M.space.R u) = -PN (Ψ u) := fun u => by
    have h := hΨ_S u; rw [map_neg] at h; exact neg_eq_iff_eq_neg.mp h
  -- `Ψ` lands in `E_c := {u : ℝ^N | ∀ r : Fin ℓ, ∑ t : Fin q, u (r + ℓ*t) = 0}` and `finrank E_c = 8`!
  have hblk_lt : ∀ (r : Fin ℓ) (t : Fin q), r.val + ℓ * t.val < N := fun r t =>
    add_mul_lt_mul r.isLt t.isLt
  let E_c : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    { carrier := {u | ∀ r : Fin ℓ, ∑ t : Fin q, u.ofLp ⟨r.val + ℓ * t.val, hblk_lt r t⟩ = 0}
      add_mem' := fun hu hv r => by simp [Finset.sum_add_distrib, hu r, hv r]
      zero_mem' := fun r => by simp
      smul_mem' := fun c _ hu r => by simp [← Finset.mul_sum, hu r] }
  have hΨ_range_le : Ψ.range ≤ E_c := by
    rintro _ ⟨u, rfl⟩
    rw [← B_M.sum_repr u, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul, hΨ_basis]
    refine Submodule.smul_mem _ _ ?_
    intro r
    rw [hPN_pow_ac]
    simp only [PiLp.sub_apply, eucBasis_ofLp, Finset.sum_sub_distrib]
    have hsame : (k.val % N) % ℓ = ((4 + k.val) % N) % ℓ := by
      dsimp only [N]
      rw [Nat.mod_mul_left_mod, Nat.mod_mul_left_mod, Nat.add_mod,
        show 4 % ℓ = 0 by rw [← h4, mul_comm, Nat.mul_mod_right], zero_add, Nat.mod_mod]
    have hsum_single : ∀ (p : Fin N),
        (∑ t : Fin q, if (⟨r.val + ℓ * t.val, hblk_lt r t⟩ : Fin N) = p then (1 : ℝ) else 0) =
        if p.val % ℓ = r.val then 1 else 0 := by
      intro p
      by_cases hpr : p.val % ℓ = r.val
      · rw [if_pos hpr]
        have hp_div : p.val / ℓ < q := by
          have hlt : p.val < q * ℓ := p.isLt
          exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
        have hp_eq : p.val % ℓ + ℓ * (p.val / ℓ) = p.val := by
          rw [add_comm]; exact Nat.div_add_mod p.val ℓ
        rw [Finset.sum_eq_single ⟨p.val / ℓ, hp_div⟩]
        · rw [if_pos (Fin.ext (by dsimp; rw [← hpr, hp_eq]))]
        · intro t _ ht; rw [if_neg]; intro heq; apply ht
          have hv := congrArg Fin.val heq; dsimp at hv
          have h1 : ℓ * t.val = ℓ * (p.val / ℓ) := by omega
          exact Fin.ext ((Nat.mul_right_inj (by omega : ℓ ≠ 0)).mp h1)
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · rw [if_neg hpr]; apply Finset.sum_eq_zero; intro t _; rw [if_neg]; intro heq
        have hv := congrArg Fin.val heq
        have hmod : (r.val + ℓ * t.val) % ℓ = r.val := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
        dsimp only at hv; rw [hv] at hmod; exact hpr hmod
    rw [hsum_single, hsum_single, hsame, sub_self]
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]; intro u hu
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp; rw [← hΨ_isom, hu, inner_zero_left]
  -- `finrank E_c ≤ 8` because `E_c` is orthogonal to the `ℓ` linearly independent block indicators!
  have hEc_dim : Module.finrank ℝ E_c ≤ 8 := by
    let ind : Fin ℓ → EuclideanSpace ℝ (Fin N) := fun r =>
      ∑ t : Fin q, eucBasis ⟨r.val + ℓ * t.val, hblk_lt r t⟩
    have hr_lt_N : ∀ r : Fin ℓ, r.val < N := fun r => by
      have := hblk_lt r ⟨0, by omega⟩; simpa using this
    have hind_li : LinearIndependent ℝ ind := by
      rw [Fintype.linearIndependent_iff]; intro c hc r
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin N) => v.ofLp ⟨r.val, hr_lt_N r⟩) hc
      have hval : (∑ s : Fin ℓ, c s • ind s).ofLp ⟨r.val, hr_lt_N r⟩ = c r := by
        have hsum_of : ∀ (S : Finset (Fin ℓ)),
            (∑ s ∈ S, c s • ind s).ofLp ⟨r.val, hr_lt_N r⟩ =
            ∑ s ∈ S, c s * (ind s).ofLp ⟨r.val, hr_lt_N r⟩ := by
          intro S; induction S using Finset.induction_on with
          | empty => simp
          | insert x s hx ih => simp [Finset.sum_insert hx, ih]
        rw [hsum_of Finset.univ, Finset.sum_eq_single r]
        · have h1 : (ind r).ofLp ⟨r.val, hr_lt_N r⟩ = 1 := by
            dsimp only [ind]
            have hs : ∀ (T : Finset (Fin q)),
                (∑ t ∈ T, (eucBasis ⟨r.val + ℓ * t.val, hblk_lt r t⟩ :
                  EuclideanSpace ℝ (Fin N))).ofLp ⟨r.val, hr_lt_N r⟩ =
                ∑ t ∈ T, if (⟨r.val, hr_lt_N r⟩ : Fin N) =
                  ⟨r.val + ℓ * t.val, hblk_lt r t⟩ then 1 else 0 := by
              intro T; induction T using Finset.induction_on with
              | empty => simp
              | insert x s hx ih => simp [Finset.sum_insert hx, ih, eucBasis_ofLp]
            rw [hs Finset.univ, Finset.sum_eq_single ⟨0, by omega⟩]
            · simp
            · intro t _ ht; rw [if_neg]; intro heq
              have hv := congrArg Fin.val heq; dsimp at hv
              have hmul0 : ℓ * t.val = 0 := by omega
              rcases Nat.mul_eq_zero.mp hmul0 with hℓ0 | ht0
              · omega
              · exact ht (Fin.ext ht0)
            · intro h0; exact (h0 (Finset.mem_univ _)).elim
          rw [h1, mul_one]
        · intro s _ hs
          have h0 : (ind s).ofLp ⟨r.val, hr_lt_N r⟩ = 0 := by
            dsimp only [ind]
            have hs' : ∀ (T : Finset (Fin q)),
                (∑ t ∈ T, (eucBasis ⟨s.val + ℓ * t.val, hblk_lt s t⟩ :
                  EuclideanSpace ℝ (Fin N))).ofLp ⟨r.val, hr_lt_N r⟩ =
                ∑ t ∈ T, if (⟨r.val, hr_lt_N r⟩ : Fin N) =
                  ⟨s.val + ℓ * t.val, hblk_lt s t⟩ then 1 else 0 := by
              intro T; induction T using Finset.induction_on with
              | empty => simp
              | insert x s' hx ih => simp [Finset.sum_insert hx, ih, eucBasis_ofLp]
            rw [hs' Finset.univ]; apply Finset.sum_eq_zero; intro t _; rw [if_neg]; intro heq
            have hv := congrArg Fin.val heq; dsimp at hv
            have hmod : r.val % ℓ = s.val % ℓ := by
              rw [hv, Nat.add_mul_mod_self_left]
            rw [Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt s.isLt] at hmod
            exact hs (Fin.ext hmod.symm)
          rw [h0, mul_zero]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      simpa only [PiLp.zero_apply] using hval.symm.trans h0
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range ind)
    have hdisj_EK : Disjoint E_c K := by
      rw [Submodule.disjoint_def]
      intro u huE huK
      have horth : ∀ w ∈ K, inner ℝ u w = 0 := by
        intro w hw; induction hw using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨r, rfl⟩ := hx; dsimp only [ind]; rw [inner_sum]
          simp_rw [inner_eucBasis_right]; exact huE r
        | zero => simp
        | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
        | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]
      exact (inner_self_eq_zero (𝕜 := ℝ)).mp (horth u huK)
    have hsum_le := Submodule.finrank_sup_add_finrank_inf_eq E_c K
    rw [hdisj_EK.eq_bot, finrank_bot, add_zero] at hsum_le
    have hK_dim : Module.finrank ℝ K = ℓ := by
      rw [finrank_span_eq_card hind_li, Fintype.card_fin]
    have htop_le : Module.finrank ℝ ↥(E_c ⊔ K) ≤ N := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (E_c ⊔ K)
    have hN_eq : N = 8 + ℓ := by dsimp [N]; zify [show 1 ≤ q by omega] at h8 ⊢; linarith
    omega
  have hΨ_range_eq : Ψ.range = E_c := by
    apply Submodule.eq_of_le_of_finrank_le hΨ_range_le
    rw [LinearMap.finrank_range_of_inj hΨ_inj, finrank_euclideanSpace_fin, hD_m]
    exact hEc_dim
  -- Pull back `y_c ∈ E_c` via `Ψ`!
  have hy_mem_range : y_c ∈ Ψ.range := hΨ_range_eq.symm ▸ hy_E
  obtain ⟨y, hy_eq⟩ := hy_mem_range
  have hy_S : y ∈ M.space.vertical.S := by rw [hS_top]; trivial
  have hy_norm : inner ℝ y y = normVal := by rw [← hΨ_isom, hy_eq, hy_sq]
  -- Orthogonality `inner ℝ z₀ y = 0`:
  -- Show `(I + PN) (Ψ z₀) = Ψ β = a_c - PN a_c = (I + PN) v_c`, where `v_c = e_0 - 2e_1 + 2e_2 - 2e_3 + e_4`,
  -- and `inner ℝ (Ψ z₀) y_c = inner ℝ v_c y_c = hy_lin = 0`!
  have hy_ort : inner ℝ z₀ y = 0 := by
    let v_c : EuclideanSpace ℝ (Fin N) :=
      eucBasis ⟨0, hN_pos⟩ - (2 : ℝ) • eucBasis ⟨1, by omega⟩ +
      (2 : ℝ) • eucBasis ⟨2, by omega⟩ - (2 : ℝ) • eucBasis ⟨3, by omega⟩ +
      eucBasis ⟨4, hN_gt4⟩
    have hv_eq : v_c + PN v_c = a_c - PN a_c := by
      have hp0 : PN (eucBasis ⟨0, hN_pos⟩) = eucBasis ⟨1, by omega⟩ := by
        rw [hPN_eucBasis]; congr 1; apply Fin.ext; simp [cycPerm, Nat.mod_eq_of_lt (by omega : 1 < N)]
      have hp1 : PN (eucBasis ⟨1, by omega⟩) = eucBasis ⟨2, by omega⟩ := by
        rw [hPN_eucBasis]; congr 1; apply Fin.ext; simp [cycPerm, Nat.mod_eq_of_lt (by omega : 2 < N)]
      have hp2 : PN (eucBasis ⟨2, by omega⟩) = eucBasis ⟨3, by omega⟩ := by
        rw [hPN_eucBasis]; congr 1; apply Fin.ext; simp [cycPerm, Nat.mod_eq_of_lt (by omega : 3 < N)]
      have hp3 : PN (eucBasis ⟨3, by omega⟩) = eucBasis ⟨4, hN_gt4⟩ := by
        rw [hPN_eucBasis]; congr 1; apply Fin.ext; simp [cycPerm, Nat.mod_eq_of_lt (by omega : 4 < N)]
      have hN_gt5 : 5 < N := by dsimp [N]; omega
      have hp4 : PN (eucBasis ⟨4, hN_gt4⟩) = eucBasis ⟨5, hN_gt5⟩ := by
        rw [hPN_eucBasis]; congr 1; apply Fin.ext; simp [cycPerm, Nat.mod_eq_of_lt hN_gt5]
      simp only [v_c, a_c, map_add, map_sub, map_smul, hp0, hp1, hp2, hp3, hp4]; module
    have hΨ_β : Ψ M.space.vertical.β = a_c - PN a_c := by
      have ha_eq : M.space.emb (seed D true) = B_M 0 := by rw [hB_M_apply]; simp
      have hΨa : Ψ (M.space.emb (seed D true)) = a_c := by rw [ha_eq, hΨ_basis]; simp
      change Ψ (M.space.emb (seed D true) + M.space.R (M.space.emb (seed D true))) = _
      rw [map_add, hΨ_R, hΨa, sub_eq_add_neg]
    have hz_diff : Ψ z₀ + PN (Ψ z₀) = v_c + PN v_c := by
      have hc := congrArg Ψ hz₀Shape.center
      rw [map_sub, hΨ_R, sub_neg_eq_add, hΨ_β, ← hv_eq] at hc
      exact hc
    -- Since `PN w = -w`, `w_k = (-1)^k w_0` vanishes for odd `N = 9` and is constant on each
    -- residue class mod `ℓ` for even `ℓ ∈ {2, 4}`, so `w ∈ E_c^⊥` and `inner ℝ w y_c = 0`.
    let w : EuclideanSpace ℝ (Fin N) := Ψ z₀ - v_c
    have hw_PN : PN w = -w := by
      dsimp only [w]; rw [map_sub]
      apply eq_neg_iff_add_eq_zero.mpr
      have h1 : PN (Ψ z₀) - PN v_c + (Ψ z₀ - v_c) = (Ψ z₀ + PN (Ψ z₀)) - (v_c + PN v_c) := by abel
      rw [h1, hz_diff, sub_self]
    have hw_coord : ∀ k : ℕ, w.ofLp ⟨k % N, Nat.mod_lt _ hN_pos⟩ = ((-1 : ℝ) ^ k) * w.ofLp ⟨0, hN_pos⟩ := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hstep := congrArg (fun u : EuclideanSpace ℝ (Fin N) =>
          u.ofLp ⟨(k + 1) % N, Nat.mod_lt _ hN_pos⟩) hw_PN
        have hsymm : cycPerm.symm ⟨(k + 1) % N, Nat.mod_lt _ hN_pos⟩ = ⟨k % N, Nat.mod_lt _ hN_pos⟩ := by
          apply cycPerm.injective; rw [cycPerm.apply_symm_apply]
          apply Fin.ext; dsimp [cycPerm]
          rw [Nat.add_mod (k % N) 1 N, Nat.mod_mod, ← Nat.add_mod]
        simp only [PN, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.neg_apply, hsymm] at hstep
        have hneg : w.ofLp ⟨(k + 1) % N, Nat.mod_lt _ hN_pos⟩ = -w.ofLp ⟨k % N, Nat.mod_lt _ hN_pos⟩ :=
          neg_eq_iff_eq_neg.mp hstep.symm
        rw [hneg, ih, pow_succ']; ring
    have hw_orth : inner ℝ w y_c = 0 := by
      rcases Nat.even_or_odd ℓ with ⟨kℓ, hkℓ⟩ | hℓ_odd
      · -- Even `ℓ`: `w (r + ℓ*t) = (-1)^r * w 0` is constant on each block `r`, so `inner w y_c = 0`!
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
        have hsplit : ∑ i : Fin N, y_c.ofLp i * w.ofLp i =
            ∑ r : Fin ℓ, ∑ t : Fin q,
              y_c.ofLp ⟨r.val + ℓ * t.val, hblk_lt r t⟩ *
              w.ofLp ⟨r.val + ℓ * t.val, hblk_lt r t⟩ := by
          let e : Fin q × Fin ℓ ≃ Fin N :=
            { toFun := fun p => ⟨p.2.val + ℓ * p.1.val, hblk_lt p.2 p.1⟩
              invFun := fun i =>
                (⟨i.val / ℓ, (Nat.div_lt_iff_lt_mul (by omega)).mpr i.isLt⟩,
                 ⟨i.val % ℓ, Nat.mod_lt _ (by omega)⟩)
              left_inv := fun ⟨t, r⟩ => Prod.ext
                (Fin.ext (by
                  dsimp only
                  rw [Nat.add_mul_div_left _ _ (by omega : 0 < ℓ), Nat.div_eq_of_lt r.isLt, zero_add]))
                (Fin.ext (by
                  dsimp only
                  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]))
              right_inv := fun i => Fin.ext (by
                dsimp only; rw [add_comm]; exact Nat.div_add_mod i.val ℓ) }
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
          rfl
        rw [hsplit]; apply Finset.sum_eq_zero; intro r _
        have hconst : ∀ t : Fin q,
            w.ofLp ⟨r.val + ℓ * t.val, hblk_lt r t⟩ =
              ((-1 : ℝ) ^ r.val) * w.ofLp ⟨0, hN_pos⟩ := fun t => by
          have h := hw_coord (r.val + ℓ * t.val)
          have hmod_eq : (⟨(r.val + ℓ * t.val) % N, Nat.mod_lt _ hN_pos⟩ : Fin N) =
              ⟨r.val + ℓ * t.val, hblk_lt r t⟩ := Fin.ext (Nat.mod_eq_of_lt (hblk_lt r t))
          rw [hmod_eq] at h
          have hneg1 : (-1 : ℝ) ^ (ℓ * t.val) = 1 := by
            rw [show ℓ * t.val = 2 * (kℓ * t.val) by rw [hkℓ]; ring, pow_mul]; norm_num
          rw [h, pow_add, hneg1, mul_one]
        simp_rw [hconst, ← Finset.sum_mul, hy_E r, zero_mul]
      · -- Odd `ℓ`: since `(q - 1) * ℓ = 8`, `ℓ = 1` and `N = q = 9` (odd!), so `w 0 = (-1)^N w 0 = -w 0`, `w = 0`!
        have hN_odd : Odd N := by
          have hdvd : ℓ ∣ 8 := ⟨q - 1, by rw [mul_comm, h8]⟩
          have hle8 : ℓ ≤ 8 := Nat.le_of_dvd (by decide) hdvd
          have h1 : ℓ = 1 := by
            rcases hℓ_odd with ⟨t, ht⟩
            have hdiv : 2 * t + 1 ∣ 8 := ht ▸ hdvd
            obtain ⟨c, hc⟩ := hdiv
            have ht0 : t = 0 := by
              have hlt4 : t < 4 := by
                rcases c with _ | c
                · simp at hc
                · nlinarith
              rcases t with _ | _ | _ | _ | t <;> omega
            omega
          have hq9 : q = 9 := by rw [h1, mul_one] at h8; omega
          exact ⟨4, by dsimp [N]; rw [hq9, h1]⟩
        have hw0 : w.ofLp ⟨0, hN_pos⟩ = 0 := by
          have hN := hw_coord N
          have hmod0 : (⟨N % N, Nat.mod_lt _ hN_pos⟩ : Fin N) = ⟨0, hN_pos⟩ := Fin.ext (Nat.mod_self N)
          rw [hmod0, hN_odd.neg_one_pow] at hN; linarith
        have hw_zero : w = 0 := by
          ext i
          have hi := hw_coord i.val
          have hmodi : (⟨i.val % N, Nat.mod_lt _ hN_pos⟩ : Fin N) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
          rw [hmodi, hw0, mul_zero] at hi; exact hi
        rw [hw_zero, inner_zero_left]
    rw [← hΨ_isom, hy_eq]
    have hsplit : Ψ z₀ = w + v_c := by dsimp [w]; abel
    rw [hsplit, inner_add_left, hw_orth, zero_add, real_inner_comm]
    simp only [v_c, inner_add_right, inner_sub_right, real_inner_smul_right, inner_eucBasis_right]
    linarith [hy_lin]
  -- Star membership `y ∈ M.alcoveStar`: `Ψ(M.realRoots)` lands in norm-2 integer vectors of `E_c`!
  have hy_K : y ∈ M.alcoveStar := by
    intro α hα
    rw [← hΨ_isom, hy_eq]
    -- Every `α ∈ M.realLattice` maps under `Ψ` to an INTEGER vector in `E_c`!
    obtain ⟨x, hxL, hxe⟩ := hα.1
    let u := (orbitEquiv D true (seed D true) (seed_ne_zero D true) (seed_exceptional D true)).symm ⟨x, hxL⟩
    have hx_eq : x = ∑ k : Fin D.m, (u k : ℚ) • (S D true ^ k.val) (seed D true) := by
      have h1 := orbitEquiv_apply D true (seed D true) (seed_ne_zero D true) (seed_exceptional D true) u
      have h2 : (orbitEquiv D true (seed D true) (seed_ne_zero D true) (seed_exceptional D true) u).val = x := by
        dsimp only [u]; rw [LinearEquiv.apply_symm_apply]
      rw [h2] at h1; exact h1
    have hΨα_int : ∃ v : Fin N → ℤ,
        (∀ i : Fin N, (Ψ α).ofLp i = (v i : ℝ)) ∧
        (∀ r : Fin ℓ, ∑ t : Fin q, v ⟨r.val + ℓ * t.val, hblk_lt r t⟩ = 0) := by
      let v : Fin N → ℤ := fun i =>
        ∑ k : Fin 8, u ⟨k.val, hD_m.symm ▸ k.isLt⟩ *
          ((if i = ⟨k.val % N, Nat.mod_lt _ hN_pos⟩ then 1 else 0) -
           (if i = ⟨(4 + k.val) % N, Nat.mod_lt _ hN_pos⟩ then 1 else 0))
      have hv_real : ∀ i : Fin N, (Ψ α).ofLp i = (v i : ℝ) := by
        intro i
        have hα_exp : α = ∑ k : Fin 8, (u ⟨k.val, hD_m.symm ▸ k.isLt⟩ : ℝ) • B_M k := by
          rw [← hxe]; change M.space.emb x = _
          rw [hx_eq, map_sum, ← Equiv.sum_comp (finCongr hD_m)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ, hB_M_apply]; simp [finCongr]
        rw [hα_exp, map_sum]
        have hsum_of : ∀ (S : Finset (Fin 8)),
            (∑ k ∈ S, Ψ ((u ⟨k.val, hD_m.symm ▸ k.isLt⟩ : ℝ) • B_M k)).ofLp i =
            ∑ k ∈ S, (u ⟨k.val, hD_m.symm ▸ k.isLt⟩ : ℝ) * ((PN ^ k.val) a_c).ofLp i := by
          intro S; induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, map_smul, hΨ_basis]
        rw [hsum_of Finset.univ]
        simp only [v, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hPN_pow_ac]; simp [eucBasis_ofLp]
      refine ⟨v, hv_real, fun r => ?_⟩
      have h0 := hΨ_range_le ⟨α, rfl⟩ r
      simp_rw [hv_real] at h0
      exact_mod_cast h0
    obtain ⟨v, hv_real, hv_E⟩ := hΨα_int
    have hv_dot : stdDot v v = 2 := by
      have h2 := hα.2
      rw [← hΨ_isom, PiLp.inner_apply] at h2
      simp_rw [hv_real] at h2
      have hR : ((∑ i : Fin N, v i * v i : ℤ) : ℝ) = 2 := by simpa [Int.cast_sum, Int.cast_mul, sq] using h2
      exact_mod_cast hR
    -- `stdDot v v = 2` and `hv_E`: `v = e_a - e_b` with `a ≡ b (mod ℓ)`!
    have hsq : ∀ i : Fin N, v i * v i ≤ 2 := fun i => by
      have hle : v i * v i ≤ ∑ t : Fin N, v t * v t :=
        Finset.single_le_sum (fun t _ => mul_self_nonneg (v t)) (Finset.mem_univ i)
      change ∑ t : Fin N, v t * v t = 2 at hv_dot; linarith
    have hval : ∀ i : Fin N, v i = 0 ∨ v i = 1 ∨ v i = -1 := fun i => by
      have := hsq i
      have h1 : v i ≤ 1 := by nlinarith
      have h2 : -1 ≤ v i := by nlinarith
      omega
    have hcard : (Finset.univ.filter fun i : Fin N => v i ≠ 0).card = 2 := by
      have hsum2 : ∑ i : Fin N, v i * v i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N => v i ≠ 0), (1 : ℤ) := by
        rw [← Finset.sum_filter_of_ne (p := fun i : Fin N => v i ≠ 0)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          rcases hval i with h | h | h
          · exact ((Finset.mem_filter.mp hi).2 h).elim
          · rw [h]; norm_num
          · rw [h]; norm_num
        · intro i _ hne h0; exact hne (by simp [h0])
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum2
      change ∑ i : Fin N, v i * v i = 2 at hv_dot; omega
    obtain ⟨i₁, i₂, hi12, hset⟩ := Finset.card_eq_two.mp hcard
    have hzero : ∀ i : Fin N, i ≠ i₁ → i ≠ i₂ → v i = 0 := fun i h1 h2 => by
      by_contra hnz
      have : i ∈ ({i₁, i₂} : Finset (Fin N)) := hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
      simp [h1, h2] at this
    have hi1_ne : v i₁ ≠ 0 := by
      have hm : i₁ ∈ Finset.univ.filter (fun i : Fin N => v i ≠ 0) := by rw [hset]; simp
      exact (Finset.mem_filter.mp hm).2
    have hi2_ne : v i₂ ≠ 0 := by
      have hm : i₂ ∈ Finset.univ.filter (fun i : Fin N => v i ≠ 0) := by rw [hset]; simp
      exact (Finset.mem_filter.mp hm).2
    -- `i₁` and `i₂` MUST lie in the same residue class mod `ℓ` with opposite signs!
    let r₁ : Fin ℓ := ⟨i₁.val % ℓ, Nat.mod_lt _ (by omega)⟩
    have hdiv_lt : ∀ i : Fin N, i.val / ℓ < q := fun i =>
      (Nat.div_lt_iff_lt_mul (by omega)).mpr i.isLt
    have hdiv_eq : ∀ (i : Fin N), i.val % ℓ + ℓ * (i.val / ℓ) = i.val := fun i => by
      rw [add_comm]; exact Nat.div_add_mod i.val ℓ
    have hsame_mod : i₂.val % ℓ = i₁.val % ℓ := by
      by_contra hne
      have hsum_r1 := hv_E r₁
      have hdiv1 : i₁.val / ℓ < q := hdiv_lt i₁
      rw [Finset.sum_eq_single ⟨i₁.val / ℓ, hdiv1⟩] at hsum_r1
      · have hidx : (⟨r₁.val + ℓ * (i₁.val / ℓ), hblk_lt r₁ ⟨i₁.val / ℓ, hdiv1⟩⟩ : Fin N) = i₁ :=
          Fin.ext (hdiv_eq i₁)
        rw [hidx] at hsum_r1; exact hi1_ne hsum_r1
      · intro t _ ht
        apply hzero
        · intro heq; apply ht
          have hv := congrArg Fin.val heq; dsimp only [r₁] at hv
          have hmul : ℓ * t.val = ℓ * (i₁.val / ℓ) := by linarith [hdiv_eq i₁]
          exact Fin.ext (Nat.mul_left_cancel (by omega : 0 < ℓ) hmul)
        · intro heq; apply hne
          have hv := congrArg Fin.val heq; dsimp [r₁] at hv
          rw [← hv, Nat.add_mul_mod_self_left, Nat.mod_mod]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hsum_ab : v i₁ + v i₂ = 0 := by
      have hsum_r1 := hv_E r₁
      have hdiv1 : i₁.val / ℓ < q := hdiv_lt i₁
      have hdiv2 : i₂.val / ℓ < q := hdiv_lt i₂
      let t₁ : Fin q := ⟨i₁.val / ℓ, hdiv1⟩
      let t₂ : Fin q := ⟨i₂.val / ℓ, hdiv2⟩
      have hidx1_val : r₁.val + ℓ * t₁.val = i₁.val := hdiv_eq i₁
      have hidx2_val : r₁.val + ℓ * t₂.val = i₂.val := by
        dsimp only [r₁, t₂]; rw [← hsame_mod]; exact hdiv_eq i₂
      have ht12 : t₁ ≠ t₂ := fun h => hi12 (Fin.ext (by
        have htv : t₁.val = t₂.val := congrArg Fin.val h
        rw [← hidx1_val, ← hidx2_val, htv]))
      have hsub : ({t₁, t₂} : Finset (Fin q)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun t _ hnt => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
        apply hzero
        · intro heq; apply hnt.1
          have hv := congrArg Fin.val heq; dsimp only at hv
          have hmul : ℓ * t.val = ℓ * t₁.val := by linarith
          exact Fin.ext (Nat.mul_left_cancel (by omega : 0 < ℓ) hmul)
        · intro heq; apply hnt.2
          have hv := congrArg Fin.val heq; dsimp only at hv
          have hmul : ℓ * t.val = ℓ * t₂.val := by linarith
          exact Fin.ext (Nat.mul_left_cancel (by omega : 0 < ℓ) hmul))] at hsum_r1
      rw [Finset.sum_pair ht12] at hsum_r1
      have hidx1 : (⟨r₁.val + ℓ * t₁.val, hblk_lt r₁ t₁⟩ : Fin N) = i₁ := Fin.ext hidx1_val
      have hidx2 : (⟨r₁.val + ℓ * t₂.val, hblk_lt r₁ t₂⟩ : Fin N) = i₂ := Fin.ext hidx2_val
      rwa [hidx1, hidx2] at hsum_r1
    have hip : inner ℝ y_c (Ψ α) = (v i₁ : ℝ) * (y_c.ofLp i₁ - y_c.ofLp i₂) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      have hsub : ({i₁, i₂} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun i _ hni => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
        rw [hv_real i, hzero i hni.1 hni.2]; simp)]
      rw [Finset.sum_pair hi12, hv_real i₁, hv_real i₂]
      have hv2 : (v i₂ : ℝ) = -(v i₁ : ℝ) := by
        have : (v i₁ : ℝ) + (v i₂ : ℝ) = 0 := by exact_mod_cast hsum_ab
        linarith
      rw [hv2]; ring
    rw [hip, abs_mul]
    have hv1_abs : |(v i₁ : ℝ)| = 1 := by
      rcases hval i₁ with h | h | h
      · exact (hi1_ne h).elim
      · simp [h]
      · simp [h]
    rw [hv1_abs, one_mul]
    have hdiv1 : i₁.val / ℓ < q := hdiv_lt i₁
    have hdiv2 : i₂.val / ℓ < q := hdiv_lt i₂
    have hK := hy_K r₁ ⟨i₁.val / ℓ, hdiv1⟩ ⟨i₂.val / ℓ, hdiv2⟩
    have hidx1 : (⟨r₁.val + ℓ * (i₁.val / ℓ), add_mul_lt_mul r₁.isLt hdiv1⟩ : Fin N) = i₁ :=
      Fin.ext (hdiv_eq i₁)
    have hidx2 : (⟨r₁.val + ℓ * (i₂.val / ℓ), add_mul_lt_mul r₁.isLt hdiv2⟩ : Fin N) = i₂ :=
      Fin.ext (by dsimp only [r₁]; rw [← hsame_mod]; exact hdiv_eq i₂)
    simpa only [hidx1, hidx2] using hK
  have hy_gt2 : 2 < inner ℝ y y := by rw [hy_norm]; exact hgt2
  have hthin := M.intrinsic_hemisphere hADE T hsurg hodd_T hd5_T huc_T
    (FMSParam.N3 j_seed (q - 1) 9).pInt (FMSParam.N3 j_seed (q - 1) 9).qInt
    (FMSParam.toTriple_p_map hN3) (FMSParam.toTriple_q_map hN3) hno1 z₀ hz₀Shape.center y hy_S hy_ort hy_K hy_gt2
  exact ⟨⟨D, M, hsurg, hno1, z₀, hz₀Shape.center, y, hy_S, hy_ort, hy_K, hy_norm⟩, hthin⟩

private theorem hmom9_helper : ∀ k : Fin 8,
    InterlacingData.momentSeq ((GenericSeed.A 8 4).rawPair.2.comp (X ^ 1))
                              ((GenericSeed.A 8 4).rawPair.1.comp (X ^ 1)) 8 k.val =
    (if k.val = 0 then (1 : ℤ) else 0) - (if (k.val + 4) % 9 = 0 then 1 else 0) -
    (if k.val = 4 then 1 else 0) + (if (k.val + 4) % 9 = 4 then 1 else 0) := by
  have hP : (GenericSeed.A 8 4).rawPair.1.comp (X ^ 1) =
      polyOfList [1, 1, 1, 1, 1, 1, 1, 1, 1] := by
    simp [GenericSeed.rawPair, geomSum, Finset.sum_range_succ, polyOfList]; ring
  have hQ : (GenericSeed.A 8 4).rawPair.2.comp (X ^ 1) =
      polyOfList [-1, -1, -1, -1, 0, 1, 1, 1, 1] := by
    simp [GenericSeed.rawPair, geomSum, Finset.sum_range_succ, polyOfList]; ring
  rw [hP, hQ]
  let Qp := polyOfList [-1, -1, -1, -1, 0, 1, 1, 1, 1]
  let Pp := polyOfList [1, 1, 1, 1, 1, 1, 1, 1, 1]
  have hPp : ∀ j : ℕ, Pp.coeff j = listCoeff [1, 1, 1, 1, 1, 1, 1, 1, 1] j := polyOfList_coeff _
  have hdiff : Qp - Pp = polyOfList [-2, -2, -2, -2, -1] := by
    simp only [Qp, Pp, polyOfList, map_neg, map_ofNat, map_one, map_zero]; ring
  have hdiff_c : ∀ j : ℕ, (Qp - Pp).coeff j = listCoeff [-2, -2, -2, -2, -1] j := fun j => by
    rw [hdiff, polyOfList_coeff]
  have hm0 : InterlacingData.momentSeq Qp Pp 8 0 = 2 := by rw [InterlacingData.momentSeq]
  have hm1 : InterlacingData.momentSeq Qp Pp 8 1 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 0 (by decide)]; simp [hdiff_c, listCoeff]
  have hm2 : InterlacingData.momentSeq Qp Pp 8 2 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 1 (by decide), Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, listCoeff]
  have hm3 : InterlacingData.momentSeq Qp Pp 8 3 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 2 (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, hm2, listCoeff]
  have hm4 : InterlacingData.momentSeq Qp Pp 8 4 = -1 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 3 (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, hm2, hm3, listCoeff]
  have hm5 : InterlacingData.momentSeq Qp Pp 8 5 = -1 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 4 (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, hm2, hm3, hm4, listCoeff]
  have hm6 : InterlacingData.momentSeq Qp Pp 8 6 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 5 (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, hm2, hm3, hm4, hm5, listCoeff]
  have hm7 : InterlacingData.momentSeq Qp Pp 8 7 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 6 (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, hm2, hm3, hm4, hm5, hm6, listCoeff]
  intro k; fin_cases k
  · exact hm0
  · exact hm1
  · exact hm2
  · exact hm3
  · exact hm4
  · exact hm5
  · exact hm6
  · exact hm7

private theorem hmom10_helper : ∀ k : Fin 8,
    InterlacingData.momentSeq ((GenericSeed.A 4 2).rawPair.2.comp (X ^ 2))
                              ((GenericSeed.A 4 2).rawPair.1.comp (X ^ 2)) 8 k.val =
    (if k.val = 0 then (1 : ℤ) else 0) - (if (k.val + 4) % 10 = 0 then 1 else 0) -
    (if k.val = 4 then 1 else 0) + (if (k.val + 4) % 10 = 4 then 1 else 0) := by
  have hP : (GenericSeed.A 4 2).rawPair.1.comp (X ^ 2) =
      polyOfList [1, 0, 1, 0, 1, 0, 1, 0, 1] := by
    simp [GenericSeed.rawPair, geomSum, Finset.sum_range_succ, Polynomial.add_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, polyOfList]; ring
  have hQ : (GenericSeed.A 4 2).rawPair.2.comp (X ^ 2) =
      polyOfList [-1, 0, -1, 0, 0, 0, 1, 0, 1] := by
    simp [GenericSeed.rawPair, geomSum, Finset.sum_range_succ, Polynomial.mul_comp,
      Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.one_comp, polyOfList]; ring
  rw [hP, hQ]
  let Qp := polyOfList [-1, 0, -1, 0, 0, 0, 1, 0, 1]
  let Pp := polyOfList [1, 0, 1, 0, 1, 0, 1, 0, 1]
  have hPp : ∀ j : ℕ, Pp.coeff j = listCoeff [1, 0, 1, 0, 1, 0, 1, 0, 1] j := polyOfList_coeff _
  have hdiff : Qp - Pp = polyOfList [-2, 0, -2, 0, -1] := by
    simp only [Qp, Pp, polyOfList, map_neg, map_ofNat, map_one, map_zero]; ring
  have hdiff_c : ∀ j : ℕ, (Qp - Pp).coeff j = listCoeff [-2, 0, -2, 0, -1] j := fun j => by
    rw [hdiff, polyOfList_coeff]
  have hm0 : InterlacingData.momentSeq Qp Pp 8 0 = 2 := by rw [InterlacingData.momentSeq]
  have hm1 : InterlacingData.momentSeq Qp Pp 8 1 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 0 (by decide)]; simp [hdiff_c, listCoeff]
  have hm2 : InterlacingData.momentSeq Qp Pp 8 2 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 1 (by decide), Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, listCoeff]
  have hm3 : InterlacingData.momentSeq Qp Pp 8 3 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 2 (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, hm2, listCoeff]
  have hm4 : InterlacingData.momentSeq Qp Pp 8 4 = -1 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 3 (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, hm2, hm3, listCoeff]
  have hm5 : InterlacingData.momentSeq Qp Pp 8 5 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 4 (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, hm2, hm3, hm4, listCoeff]
  have hm6 : InterlacingData.momentSeq Qp Pp 8 6 = -1 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 5 (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, hm2, hm3, hm4, hm5, listCoeff]
  have hm7 : InterlacingData.momentSeq Qp Pp 8 7 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 6 (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, hm2, hm3, hm4, hm5, hm6, listCoeff]
  intro k; fin_cases k
  · exact hm0
  · exact hm1
  · exact hm2
  · exact hm3
  · exact hm4
  · exact hm5
  · exact hm6
  · exact hm7

private theorem hmom12_helper : ∀ k : Fin 8,
    InterlacingData.momentSeq ((GenericSeed.A 2 1).rawPair.2.comp (X ^ 4))
                              ((GenericSeed.A 2 1).rawPair.1.comp (X ^ 4)) 8 k.val =
    (if k.val = 0 then (1 : ℤ) else 0) - (if (k.val + 4) % 12 = 0 then 1 else 0) -
    (if k.val = 4 then 1 else 0) + (if (k.val + 4) % 12 = 4 then 1 else 0) := by
  have hP : (GenericSeed.A 2 1).rawPair.1.comp (X ^ 4) =
      polyOfList [1, 0, 0, 0, 1, 0, 0, 0, 1] := by
    simp [GenericSeed.rawPair, geomSum, Finset.sum_range_succ, Polynomial.add_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, polyOfList]; ring
  have hQ : (GenericSeed.A 2 1).rawPair.2.comp (X ^ 4) =
      polyOfList [-1, 0, 0, 0, 0, 0, 0, 0, 1] := by
    simp [GenericSeed.rawPair, geomSum, Finset.sum_range_succ, Polynomial.mul_comp,
      Polynomial.add_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, polyOfList]; ring
  rw [hP, hQ]
  let Qp := polyOfList [-1, 0, 0, 0, 0, 0, 0, 0, 1]
  let Pp := polyOfList [1, 0, 0, 0, 1, 0, 0, 0, 1]
  have hPp : ∀ j : ℕ, Pp.coeff j = listCoeff [1, 0, 0, 0, 1, 0, 0, 0, 1] j := polyOfList_coeff _
  have hdiff : Qp - Pp = polyOfList [-2, 0, 0, 0, -1] := by
    simp only [Qp, Pp, polyOfList, map_neg, map_ofNat, map_one, map_zero]; ring
  have hdiff_c : ∀ j : ℕ, (Qp - Pp).coeff j = listCoeff [-2, 0, 0, 0, -1] j := fun j => by
    rw [hdiff, polyOfList_coeff]
  have hm0 : InterlacingData.momentSeq Qp Pp 8 0 = 2 := by rw [InterlacingData.momentSeq]
  have hm1 : InterlacingData.momentSeq Qp Pp 8 1 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 0 (by decide)]; simp [hdiff_c, listCoeff]
  have hm2 : InterlacingData.momentSeq Qp Pp 8 2 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 1 (by decide), Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, listCoeff]
  have hm3 : InterlacingData.momentSeq Qp Pp 8 3 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 2 (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, hm2, listCoeff]
  have hm4 : InterlacingData.momentSeq Qp Pp 8 4 = -1 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 3 (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, hm2, hm3, listCoeff]
  have hm5 : InterlacingData.momentSeq Qp Pp 8 5 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 4 (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, hm2, hm3, hm4, listCoeff]
  have hm6 : InterlacingData.momentSeq Qp Pp 8 6 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 5 (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, hm2, hm3, hm4, hm5, listCoeff]
  have hm7 : InterlacingData.momentSeq Qp Pp 8 7 = 0 := by
    rw [InterlacingData.momentSeq_succ_le _ _ 8 6 (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide), Finset.sum_Ico_succ_top (by decide),
      Finset.sum_Ico_succ_top (by decide)]
    simp [hdiff_c, hPp, hm1, hm2, hm3, hm4, hm5, hm6, listCoeff]
  intro k; fin_cases k
  · exact hm0
  · exact hm1
  · exact hm2
  · exact hm3
  · exact hm4
  · exact hm5
  · exact hm6
  · exact hm7

/-- **Proposition 8.7(iii) (`prop:star-witnesses`) — All 5 Low-Rank Named Classes on `RationalCore.Model`**:
1. `M_3(5, 7)` (`A_1^5`, `‖y‖² = 5/2`) and `M_3(7, 9)` (`A_1^7`, `‖y‖² = 7/2`) via vertical `A_1^m` star witness;
2. `N_3(4, 8, 9)` (`A_8`, `‖y‖² = 20/9`), `N_2(2, 4, 9)` (via dual `N_3(2, 4, 9)`, `A_4^2`, `‖y‖² = 12/5`),
   and `N_2(1, 2, 9)` (via dual `N_3(1, 2, 9)`, `A_2^4`, `‖y‖² = 8/3`) via exact printed hemisphere star
   witnesses transported directly onto `RationalCore.Model` and **Corollary 8.4 (`Model.intrinsic_hemisphere`)**! -/
theorem star_witness_low_rank_intrinsic :
    -- (1) M_3(5, 7): `‖y‖² = 5/2`
    (∀ h : (FMSParam.M3 5 7).Admissible,
      let T := FMSParam.toTriple h
      (∃ (D : InterlacingData (X ^ 5 + 1 : ℤ[X]) (X ^ 5 - 1 : ℤ[X]))
         (M : Model D (firstCore .S2) (seed D (firstCore .S2))),
         SurgeryRel (X ^ 5 + 1 : ℤ[X]) (X ^ 5 - 1 : ℤ[X]) .S2 T ∧
         Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧ M.space.vertical.S = ⊤ ∧
         ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧ inner ℝ y y = (5 / 2 : ℝ)) ∧
      T.Lorentzian ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T (FMSParam.M3 5 7).pInt (FMSParam.M3 5 7).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    -- (2) M_3(7, 9): `‖y‖² = 7/2`
    (∀ h : (FMSParam.M3 7 9).Admissible,
      let T := FMSParam.toTriple h
      (∃ (D : InterlacingData (X ^ 7 + 1 : ℤ[X]) (X ^ 7 - 1 : ℤ[X]))
         (M : Model D (firstCore .S2) (seed D (firstCore .S2))),
         SurgeryRel (X ^ 7 + 1 : ℤ[X]) (X ^ 7 - 1 : ℤ[X]) .S2 T ∧
         Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧ M.space.vertical.S = ⊤ ∧
         ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧ inner ℝ y y = (7 / 2 : ℝ)) ∧
      T.Lorentzian ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T (FMSParam.M3 7 9).pInt (FMSParam.M3 7 9).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    -- (3) N_3(4, 8, 9): `‖y‖² = 20/9`
    (∀ h : (FMSParam.N3 4 8 9).Admissible,
      let o : FiniteCoreOrigin := ⟨.inl (.A 8 4), false, 1, .Sminus⟩
      let T := FMSParam.toTriple h
      (∃ (D : InterlacingData o.dilatedPair.1 o.dilatedPair.2)
         (M : Model D (firstCore .Sminus) (seed D (firstCore .Sminus))),
         SurgeryRel o.dilatedPair.1 o.dilatedPair.2 .Sminus T ∧
         ¬ Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
         ∃ z₀, z₀ - M.space.R z₀ = M.space.vertical.β ∧
           ∃ y ∈ M.space.vertical.S, inner ℝ z₀ y = 0 ∧ y ∈ M.alcoveStar ∧ inner ℝ y y = (20 / 9 : ℝ)) ∧
      T.Lorentzian ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T (FMSParam.N3 4 8 9).pInt (FMSParam.N3 4 8 9).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    -- (4) N_2(2, 4, 9) (dual = N_3(2, 4, 9)): `‖y‖² = 12/5`
    (∀ h : (FMSParam.N2 2 4 9).Admissible,
      let o : FiniteCoreOrigin := ⟨.inl (.A 4 2), false, 2, .Sminus⟩
      let T := FMSParam.toTriple h
      let hadm := FMSParam.toTriple_admissible h
      (∃ (D : InterlacingData o.dilatedPair.1 o.dilatedPair.2)
         (M : Model D (firstCore .Sminus) (seed D (firstCore .Sminus))),
         SurgeryRel o.dilatedPair.1 o.dilatedPair.2 .Sminus (T.dual hadm) ∧
         ¬ Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
         ∃ z₀, z₀ - M.space.R z₀ = M.space.vertical.β ∧
           ∃ y ∈ M.space.vertical.S, inner ℝ z₀ y = 0 ∧ y ∈ M.alcoveStar ∧ inner ℝ y y = (12 / 5 : ℝ)) ∧
      T.Lorentzian ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T (FMSParam.N2 2 4 9).pInt (FMSParam.N2 2 4 9).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    -- (5) N_2(1, 2, 9) (dual = N_3(1, 2, 9)): `‖y‖² = 8/3`
    (∀ h : (FMSParam.N2 1 2 9).Admissible,
      let o : FiniteCoreOrigin := ⟨.inl (.A 2 1), false, 4, .Sminus⟩
      let T := FMSParam.toTriple h
      let hadm := FMSParam.toTriple_admissible h
      (∃ (D : InterlacingData o.dilatedPair.1 o.dilatedPair.2)
         (M : Model D (firstCore .Sminus) (seed D (firstCore .Sminus))),
         SurgeryRel o.dilatedPair.1 o.dilatedPair.2 .Sminus (T.dual hadm) ∧
         ¬ Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
         ∃ z₀, z₀ - M.space.R z₀ = M.space.vertical.β ∧
           ∃ y ∈ M.space.vertical.S, inner ℝ z₀ y = 0 ∧ y ∈ M.alcoveStar ∧ inner ℝ y y = (8 / 3 : ℝ)) ∧
      T.Lorentzian ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T (FMSParam.N2 1 2 9).pInt (FMSParam.N2 1 2 9).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) := by
  refine ⟨fun h => star_witness_M3_endpoint_intrinsic ⟨2, rfl⟩ le_rfl h,
          fun h => star_witness_M3_endpoint_intrinsic ⟨3, rfl⟩ (by decide) h,
          ?_, ?_, ?_⟩
  · -- N_3(4, 8, 9), `y_9` with subset `{0, 1, 4, 5}`, `‖y_9‖² = 20/9`
    intro h
    let y9 : EuclideanSpace ℝ (Fin (9 * 1)) :=
      WithLp.toLp 2 ![5/9, 5/9, -4/9, -4/9, 5/9, 5/9, -4/9, -4/9, -4/9]
    have hy9_bd : ∀ i : Fin 9, (-4 / 9 : ℝ) ≤ y9.ofLp i ∧ y9.ofLp i ≤ 5 / 9 := fun i => by
      fin_cases i <;> simp [y9] <;> norm_num
    exact intrinsic_hemisphere_Ablock 9 1 4 (by decide) (by decide) (by decide) (by decide)
      ⟨by decide, by decide, by decide, by decide⟩ h y9
      (fun r => by fin_cases r; simp [y9, Fin.sum_univ_succ]; norm_num)
      (by simp [y9]; norm_num)
      (fun r t₁ t₂ => by
        have h1 := hy9_bd ⟨r.val + 1 * t₁.val, add_mul_lt_mul r.isLt t₁.isLt⟩
        have h2 := hy9_bd ⟨r.val + 1 * t₂.val, add_mul_lt_mul r.isLt t₂.isLt⟩
        rw [abs_le]; constructor <;> linarith)
      (20 / 9) (by rw [PiLp.inner_apply]; simp [y9, Fin.sum_univ_succ]; norm_num) (by norm_num) hmom9_helper
  · -- N_2(2, 4, 9), dual = N_3(2, 4, 9), `y_10` with subsets `{0, 4}` and `{1, 5}`, `‖y_10‖² = 12/5`
    intro h
    have hN3 : (FMSParam.N3 2 4 9).Admissible := ⟨⟨4, rfl⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩
    have he := FMSParam.N3_eq_N2_dual_of_even_ell h ⟨1, rfl⟩
    have hdual_eq : (FMSParam.toTriple h).dual (FMSParam.toTriple_admissible h) = FMSParam.toTriple hN3 := by
      apply HGM.Triple.ext
      · apply HGM.CorePoly.ext
        rw [← (FMSParam.toTriple h).dual_p_map_int (FMSParam.toTriple_admissible h) _ (FMSParam.toTriple_q_map h),
          ← he.1, FMSParam.toTriple_p_map hN3]
      · apply HGM.CorePoly.ext
        rw [← (FMSParam.toTriple h).dual_q_map_int (FMSParam.toTriple_admissible h) _ (FMSParam.toTriple_p_map h),
          ← he.2, FMSParam.toTriple_q_map hN3]
      · rfl
    let y10 : EuclideanSpace ℝ (Fin (5 * 2)) :=
      WithLp.toLp 2 ![3/5, 3/5, -2/5, -2/5, 3/5, 3/5, -2/5, -2/5, -2/5, -2/5]
    have hy10_bd : ∀ i : Fin (5 * 2), (-2 / 5 : ℝ) ≤ y10.ofLp i ∧ y10.ofLp i ≤ 3 / 5 := fun i => by
      fin_cases i <;> simp [y10] <;> norm_num
    obtain ⟨hwit, hLor_d, _, hThd⟩ :=
      intrinsic_hemisphere_Ablock 5 2 2 (by decide) (by decide) (by decide) (by decide)
        ⟨by decide, by decide, by decide, by decide⟩ hN3 y10
        (fun r => by fin_cases r <;> simp [y10, Fin.sum_univ_five] <;> norm_num)
        (by simp [y10]; norm_num)
        (fun r t₁ t₂ => by
          have h1 := hy10_bd ⟨r.val + 2 * t₁.val, add_mul_lt_mul r.isLt t₁.isLt⟩
          have h2 := hy10_bd ⟨r.val + 2 * t₂.val, add_mul_lt_mul r.isLt t₂.isLt⟩
          rw [abs_le]; constructor <;> linarith)
        (12 / 5) (by rw [PiLp.inner_apply]; simp [y10, Fin.sum_univ_succ]; norm_num) (by norm_num) hmom10_helper
    have hLor_d' : ((FMSParam.toTriple h).dual (FMSParam.toTriple_admissible h)).Lorentzian :=
      hdual_eq.symm ▸ hLor_d
    have hLor : (FMSParam.toTriple h).Lorentzian :=
      (HGM.Lorentzian.dual_lorentzian_iff (FMSParam.toTriple h) (FMSParam.toTriple_admissible h) h.odd_dim).mp hLor_d'
    have hThd' : HGM.CompanionCoordinates.Thin ((FMSParam.toTriple h).dual (FMSParam.toTriple_admissible h))
        ((FMSParam.N2 2 4 9).qInt.comp (-X)) ((FMSParam.N2 2 4 9).pInt.comp (-X))
        ((FMSParam.toTriple h).dual_p_map_int (FMSParam.toTriple_admissible h) _ (FMSParam.toTriple_q_map h))
        ((FMSParam.toTriple h).dual_q_map_int (FMSParam.toTriple_admissible h) _ (FMSParam.toTriple_p_map h)) := by
      simpa only [hdual_eq, he.1, he.2] using hThd
    have hTh := ((FMSParam.toTriple h).dual_thin_iff (FMSParam.toTriple_admissible h) _ _
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)).mpr hThd'
    have hZ := HGM.Lorentzian.zariski_dense_of_abs_delta_gt_two (FMSParam.toTriple h) h.odd_dim
      (lt_of_lt_of_le (HGM.Lorentzian.lorentzian_traceDifference_gt_two (FMSParam.toTriple h) hLor
        (FMSParam.toTriple_unitCircle h) (by change 3 ≤ 9; decide)) (le_abs_self _))
    exact ⟨hdual_eq.symm ▸ hwit, hLor, hZ, hTh⟩
  · -- N_2(1, 2, 9), dual = N_3(1, 2, 9), `y_12` with subsets `{8},{5},{2},{3}`, `‖y_12‖² = 8/3`
    intro h
    have hN3 : (FMSParam.N3 1 2 9).Admissible := ⟨⟨4, rfl⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩
    have he := FMSParam.N3_eq_N2_dual_of_even_ell h ⟨2, rfl⟩
    have hdual_eq : (FMSParam.toTriple h).dual (FMSParam.toTriple_admissible h) = FMSParam.toTriple hN3 := by
      apply HGM.Triple.ext
      · apply HGM.CorePoly.ext
        rw [← (FMSParam.toTriple h).dual_p_map_int (FMSParam.toTriple_admissible h) _ (FMSParam.toTriple_q_map h),
          ← he.1, FMSParam.toTriple_p_map hN3]
      · apply HGM.CorePoly.ext
        rw [← (FMSParam.toTriple h).dual_q_map_int (FMSParam.toTriple_admissible h) _ (FMSParam.toTriple_p_map h),
          ← he.2, FMSParam.toTriple_q_map hN3]
      · rfl
    let y12 : EuclideanSpace ℝ (Fin (3 * 4)) :=
      WithLp.toLp 2 ![-1/3, -1/3, 2/3, 2/3, -1/3, 2/3, -1/3, -1/3, 2/3, -1/3, -1/3, -1/3]
    have hy12_bd : ∀ i : Fin (3 * 4), (-1 / 3 : ℝ) ≤ y12.ofLp i ∧ y12.ofLp i ≤ 2 / 3 := fun i => by
      fin_cases i <;> simp [y12] <;> norm_num
    obtain ⟨hwit, hLor_d, _, hThd⟩ :=
      intrinsic_hemisphere_Ablock 3 4 1 (by decide) (by decide) (by decide) (by decide)
        ⟨by decide, by decide, by decide, by decide⟩ hN3 y12
        (fun r => by fin_cases r <;> simp [y12, Fin.sum_univ_three] <;> norm_num)
        (by simp [y12]; norm_num)
        (fun r t₁ t₂ => by
          have h1 := hy12_bd ⟨r.val + 4 * t₁.val, add_mul_lt_mul r.isLt t₁.isLt⟩
          have h2 := hy12_bd ⟨r.val + 4 * t₂.val, add_mul_lt_mul r.isLt t₂.isLt⟩
          rw [abs_le]; constructor <;> linarith)
        (8 / 3) (by rw [PiLp.inner_apply]; simp [y12, Fin.sum_univ_succ]; norm_num) (by norm_num) hmom12_helper
    have hLor_d' : ((FMSParam.toTriple h).dual (FMSParam.toTriple_admissible h)).Lorentzian :=
      hdual_eq.symm ▸ hLor_d
    have hLor : (FMSParam.toTriple h).Lorentzian :=
      (HGM.Lorentzian.dual_lorentzian_iff (FMSParam.toTriple h) (FMSParam.toTriple_admissible h) h.odd_dim).mp hLor_d'
    have hThd' : HGM.CompanionCoordinates.Thin ((FMSParam.toTriple h).dual (FMSParam.toTriple_admissible h))
        ((FMSParam.N2 1 2 9).qInt.comp (-X)) ((FMSParam.N2 1 2 9).pInt.comp (-X))
        ((FMSParam.toTriple h).dual_p_map_int (FMSParam.toTriple_admissible h) _ (FMSParam.toTriple_q_map h))
        ((FMSParam.toTriple h).dual_q_map_int (FMSParam.toTriple_admissible h) _ (FMSParam.toTriple_p_map h)) := by
      simpa only [hdual_eq, he.1, he.2] using hThd
    have hTh := ((FMSParam.toTriple h).dual_thin_iff (FMSParam.toTriple_admissible h) _ _
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)).mpr hThd'
    have hZ := HGM.Lorentzian.zariski_dense_of_abs_delta_gt_two (FMSParam.toTriple h) h.odd_dim
      (lt_of_lt_of_le (HGM.Lorentzian.lorentzian_traceDifference_gt_two (FMSParam.toTriple h) hLor
        (FMSParam.toTriple_unitCircle h) (by change 3 ≤ 9; decide)) (le_abs_self _))
    exact ⟨hdual_eq.symm ▸ hwit, hLor, hZ, hTh⟩

/-! ### 6. Unified Proposition 8.7 (`prop:star-witnesses`) Export -/

/-- **Proposition 8.7 (`prop:star-witnesses`, Complete Intrinsic Proof for All 28 Classes)**:
All 28 star-witness classes — (i) the 20 doubled `E_6`/`E_7` classes (`n = 13, 15`),
(ii) the 3 generic degree-9 classes (`A1.1.1.4.12_B2.20`, `A1.1.1.4.8_B2.20`, `A1.1.1.4.8_B2.24`), and (iii) the 5 low-rank
named classes (`M_3(5, 7)`, `M_3(7, 9)`, `N_3(4, 8, 9)`, `N_2(2, 4, 9)`, `N_2(1, 2, 9)`) — admit
explicit intrinsic star witnesses `y ∈ T_M ∩ M.alcoveStar` with `‖y‖² > 2` directly on
`RationalCore.Model` and are Lorentzian, Zariski dense, and thin via **Corollary 8.4**. -/
theorem star_witnesses_intrinsic :
    -- Part (i): all 20 doubled `E_6`/`E_7` classes (`n = 13, 15`)
    (∀ entry ∈
      ([((SporadicSeed.F, true), ([4, 20], [36], 13)),
        ((SporadicSeed.C, true), ([4, 20], [12, 24], 13)),
        ((SporadicSeed.E, true), ([4, 16], [36], 13)),
        ((SporadicSeed.B, true), ([4, 16], [12, 24], 13)),
        ((SporadicSeed.B, false), ([4, 16], [3, 6, 24], 13)),
        ((SporadicSeed.E, false), ([4, 16], [9, 18], 13)),
        ((SporadicSeed.D, false), ([4, 8, 12], [9, 18], 13)),
        ((SporadicSeed.C, false), ([4, 5, 10], [3, 6, 24], 13)),
        ((SporadicSeed.F, false), ([4, 5, 10], [9, 18], 13)),
        ((SporadicSeed.D, true), ([3, 4, 6, 8], [36], 13)),
        ((SporadicSeed.G, false), ([3, 6, 24], [4, 36], 15)),
        ((SporadicSeed.J, false), ([3, 6, 24], [4, 28], 15)),
        ((SporadicSeed.I, true), ([9, 18], [4, 28], 15)),
        ((SporadicSeed.G, true), ([9, 18], [4, 12, 24], 15)),
        ((SporadicSeed.H, true), ([9, 18], [4, 12, 20], 15)),
        ((SporadicSeed.I, false), ([7, 14], [4, 36], 15)),
        ((SporadicSeed.J, true), ([7, 14], [4, 12, 24], 15)),
        ((SporadicSeed.K, true), ([7, 14], [4, 12, 20], 15)),
        ((SporadicSeed.H, false), ([3, 5, 6, 10], [4, 36], 15)),
        ((SporadicSeed.K, false), ([3, 5, 6, 10], [4, 28], 15))] :
        List ((SporadicSeed × Bool) × (List ℕ × List ℕ × ℕ))),
      let s := entry.1.1; let neg := entry.1.2
      let mp := entry.2.1; let mq := entry.2.2.1; let d := entry.2.2.2
      ∃ (hp : ∀ k ∈ mp, 3 ≤ k) (hq : ∀ k ∈ mq, 3 ≤ k) (hdisj : ∀ k ∈ mp, k ∉ mq)
        (hdp : (mp.map Nat.totient).sum < d) (hdq : (mq.map Nat.totient).sum < d)
        (hadm : (mkCycTriple mp mq d hp hq hdisj hdp hdq).Admissible),
        let T := mkCycTriple mp mq d hp hq hdisj hdp hdq
        (∃ (D : InterlacingData ((seedPolyPair (.inr s) neg).1.comp (X ^ 2))
                                ((seedPolyPair (.inr s) neg).2.comp (X ^ 2)))
           (M : Model D (firstCore .Splus) (seed D (firstCore .Splus))),
           SurgeryRel ((seedPolyPair (.inr s) neg).1.comp (X ^ 2))
                      ((seedPolyPair (.inr s) neg).2.comp (X ^ 2)) .Splus (T.dual hadm) ∧
           Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
           ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧
             inner ℝ y y = if s.rank = 6 then (8 / 3 : ℝ) else 3) ∧
        T.Lorentzian ∧
        HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
          HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
        HGM.CompanionCoordinates.Thin T (cycProdZ mp) (cycProdZ mq)
          (mkCycTriple_p_map mp mq d hp hq hdisj hdp hdq)
          (mkCycTriple_q_map mp mq d hp hq hdisj hdp hdq)) ∧
    -- Part (ii): all 3 generic degree-9 classes (`A1.1.1.4.12_B2.20`, `A1.1.1.4.8_B2.20`, `A1.1.1.4.8_B2.24`)
    ((let T := mkCycTriple [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      let hadm := mkCycTriple_admissible [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (∃ (D : InterlacingData ((seedPolyPair (.inl (.A 4 2)) true).1.comp (X ^ 2))
                              ((seedPolyPair (.inl (.A 4 2)) true).2.comp (X ^ 2)))
         (M : Model D (firstCore .Splus) (seed D (firstCore .Splus))),
         SurgeryRel ((seedPolyPair (.inl (.A 4 2)) true).1.comp (X ^ 2))
                    ((seedPolyPair (.inl (.A 4 2)) true).2.comp (X ^ 2)) .Splus (T.dual hadm) ∧
         Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
         ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧ inner ℝ y y = (12 / 5 : ℝ)) ∧
      T.Lorentzian ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T (cycProdZ [4, 12]) (cycProdZ [20])
        (mkCycTriple_p_map [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
        (mkCycTriple_q_map [4, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
     (let T := mkCycTriple [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      let hadm := mkCycTriple_admissible [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (∃ (D : InterlacingData ((seedPolyPair (.inl (.A 4 1)) true).1.comp (X ^ 2))
                              ((seedPolyPair (.inl (.A 4 1)) true).2.comp (X ^ 2)))
         (M : Model D (firstCore .Splus) (seed D (firstCore .Splus))),
         SurgeryRel ((seedPolyPair (.inl (.A 4 1)) true).1.comp (X ^ 2))
                    ((seedPolyPair (.inl (.A 4 1)) true).2.comp (X ^ 2)) .Splus (T.dual hadm) ∧
         Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
         ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧ inner ℝ y y = (12 / 5 : ℝ)) ∧
      T.Lorentzian ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [20])
        (mkCycTriple_p_map [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
        (mkCycTriple_q_map [4, 8] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide))) ∧
     (let T := mkCycTriple [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      let hadm := mkCycTriple_admissible [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (∃ (D : InterlacingData ((seedPolyPair (.inl (.A 2 1)) true).1.comp (X ^ 4))
                              ((seedPolyPair (.inl (.A 2 1)) true).2.comp (X ^ 4)))
         (M : Model D (firstCore .Splus) (seed D (firstCore .Splus))),
         SurgeryRel ((seedPolyPair (.inl (.A 2 1)) true).1.comp (X ^ 4))
                    ((seedPolyPair (.inl (.A 2 1)) true).2.comp (X ^ 4)) .Splus (T.dual hadm) ∧
         Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
         ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧ inner ℝ y y = (8 / 3 : ℝ)) ∧
      T.Lorentzian ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T (cycProdZ [4, 8]) (cycProdZ [24])
        (mkCycTriple_p_map [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
        (mkCycTriple_q_map [4, 8] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)))) ∧
    -- Part (iii): all 5 low-rank named classes with full star witnesses, density, and thinness
    ((∀ h : (FMSParam.M3 5 7).Admissible,
      let T := FMSParam.toTriple h
      (∃ (D : InterlacingData (X ^ 5 + 1 : ℤ[X]) (X ^ 5 - 1 : ℤ[X]))
         (M : Model D (firstCore .S2) (seed D (firstCore .S2))),
         SurgeryRel (X ^ 5 + 1 : ℤ[X]) (X ^ 5 - 1 : ℤ[X]) .S2 T ∧
         Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧ M.space.vertical.S = ⊤ ∧
         ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧ inner ℝ y y = (5 / 2 : ℝ)) ∧
      T.Lorentzian ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T (FMSParam.M3 5 7).pInt (FMSParam.M3 5 7).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
     (∀ h : (FMSParam.M3 7 9).Admissible,
      let T := FMSParam.toTriple h
      (∃ (D : InterlacingData (X ^ 7 + 1 : ℤ[X]) (X ^ 7 - 1 : ℤ[X]))
         (M : Model D (firstCore .S2) (seed D (firstCore .S2))),
         SurgeryRel (X ^ 7 + 1 : ℤ[X]) (X ^ 7 - 1 : ℤ[X]) .S2 T ∧
         Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧ M.space.vertical.S = ⊤ ∧
         ∃ y ∈ M.space.vertical.S, y ∈ M.alcoveStar ∧ inner ℝ y y = (7 / 2 : ℝ)) ∧
      T.Lorentzian ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T (FMSParam.M3 7 9).pInt (FMSParam.M3 7 9).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
     (∀ h : (FMSParam.N3 4 8 9).Admissible,
      let o : FiniteCoreOrigin := ⟨.inl (.A 8 4), false, 1, .Sminus⟩
      let T := FMSParam.toTriple h
      (∃ (D : InterlacingData o.dilatedPair.1 o.dilatedPair.2)
         (M : Model D (firstCore .Sminus) (seed D (firstCore .Sminus))),
         SurgeryRel o.dilatedPair.1 o.dilatedPair.2 .Sminus T ∧
         ¬ Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
         ∃ z₀, z₀ - M.space.R z₀ = M.space.vertical.β ∧
           ∃ y ∈ M.space.vertical.S, inner ℝ z₀ y = 0 ∧ y ∈ M.alcoveStar ∧ inner ℝ y y = (20 / 9 : ℝ)) ∧
      T.Lorentzian ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T (FMSParam.N3 4 8 9).pInt (FMSParam.N3 4 8 9).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
     (∀ h : (FMSParam.N2 2 4 9).Admissible,
      let o : FiniteCoreOrigin := ⟨.inl (.A 4 2), false, 2, .Sminus⟩
      let T := FMSParam.toTriple h
      let hadm := FMSParam.toTriple_admissible h
      (∃ (D : InterlacingData o.dilatedPair.1 o.dilatedPair.2)
         (M : Model D (firstCore .Sminus) (seed D (firstCore .Sminus))),
         SurgeryRel o.dilatedPair.1 o.dilatedPair.2 .Sminus (T.dual hadm) ∧
         ¬ Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
         ∃ z₀, z₀ - M.space.R z₀ = M.space.vertical.β ∧
           ∃ y ∈ M.space.vertical.S, inner ℝ z₀ y = 0 ∧ y ∈ M.alcoveStar ∧ inner ℝ y y = (12 / 5 : ℝ)) ∧
      T.Lorentzian ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T (FMSParam.N2 2 4 9).pInt (FMSParam.N2 2 4 9).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
     (∀ h : (FMSParam.N2 1 2 9).Admissible,
      let o : FiniteCoreOrigin := ⟨.inl (.A 2 1), false, 4, .Sminus⟩
      let T := FMSParam.toTriple h
      let hadm := FMSParam.toTriple_admissible h
      (∃ (D : InterlacingData o.dilatedPair.1 o.dilatedPair.2)
         (M : Model D (firstCore .Sminus) (seed D (firstCore .Sminus))),
         SurgeryRel o.dilatedPair.1 o.dilatedPair.2 .Sminus (T.dual hadm) ∧
         ¬ Module.End.HasEigenvalue M.space.R.toLinearMap 1 ∧
         ∃ z₀, z₀ - M.space.R z₀ = M.space.vertical.β ∧
           ∃ y ∈ M.space.vertical.S, inner ℝ z₀ y = 0 ∧ y ∈ M.alcoveStar ∧ inner ℝ y y = (8 / 3 : ℝ)) ∧
      T.Lorentzian ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T (FMSParam.N2 1 2 9).pInt (FMSParam.N2 1 2 9).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h))) :=
  ⟨star_witness_cyc20_intrinsic, star_witness_generic_deg9_intrinsic, star_witness_low_rank_intrinsic⟩

end HGM.Lorentzian.IntrinsicStarWitness

