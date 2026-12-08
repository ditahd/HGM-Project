import HGM.Lorentzian.Poincare.CertFast

/-!
# Full Certificate Soundness Bridge for Pure-`Nat` `A1.1.1.3.5_B2.30` Verification

Completes the soundness proofs for the four large GMP-SIMD / `B128` / `B64` pure-`Nat` checkers
in `HGM.Lorentzian.PoincareCertCore`:
1. `checkGenuineRepsSIMD_sound` (genuine facet witnesses),
2. `checkPairingsSIMD_sound` (side-pairing inclusions via 19-slope SIMD caps + Farkas/exactCap),
3. `checkRidgesSIMD_sound` (exhaustive ridge classification via 21-ratio AM-GM + KKT + Farkas),
4. `checkCyclesRange_sound` & `checkCycleCoverageShard_sound` (single-winding `L = 3, 4` cycles),
and assembles `buildPoincareDirichletCertD2Core : PoincareDirichletCertD2Core`.
-/

noncomputable section

open Matrix
open HGM.Core.HoroballCusp
open HGM.Lorentzian.PolyhedralBarrier
open HGM.Lorentzian.PolyhedralCertFast
open HGM.Lorentzian.PoincareBarrier
open HGM.Lorentzian.PoincareGeometry
open HGM.Lorentzian.PoincareCertFast
open scoped BigOperators

namespace HGM.Lorentzian.PoincareCertBridge

/-! ### 0. Shared Pure-`Nat` & Packing Utilities -/

private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private theorem nat_shiftLeft_eq (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
private theorem nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
private theorem nat_lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl

private lemma nat_ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a := by
  have h1 : ¬ (a ≤ b) := fun hle => by rw [Nat.ble_eq.mpr hle] at h; exact Bool.noConfusion h
  omega

private lemma nat_blt_false {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  have h1 : ¬ (a < b) := fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; exact Bool.noConfusion h
  omega

private lemma nat_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq; rw [Nat.beq_eq.mpr heq] at h; exact Bool.noConfusion h

private lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b :=
  ⟨nat_beq_false, fun hne => by
    cases h : Nat.beq a b with
    | false => rfl
    | true => exact absurd (Nat.beq_eq.mp h) hne⟩

/-- Recover shard key membership from `shard.map Prod.fst = List.range' s c`. -/
lemma mem_of_map_fst_range' {α : Type} {l : List (ℕ × α)} {s c k : ℕ}
    (h : l.map Prod.fst = List.range' s c) (hge : s ≤ k) (hlt : k < s + c) :
    ∃ v : α, (k, v) ∈ l := by
  have hk : k ∈ l.map Prod.fst := by
    rw [h, List.mem_range']; exact ⟨k - s, by omega, by omega⟩
  rcases List.mem_map.mp hk with ⟨⟨k', v⟩, hmem, hfst⟩
  dsimp only at hfst
  subst hfst
  exact ⟨v, hmem⟩

lemma packTree64_eq (tree : BTree SVec9) :
    (packTree64 tree).1 =
      ∑ j ∈ Finset.range 4372,
        packNVec64 (match tree.get j with | some v => v.p | none => NVec9.zero) * 2 ^ (1088 * j) ∧
    (packTree64 tree).2 =
      ∑ j ∈ Finset.range 4372,
        packNVec64 (match tree.get j with | some v => v.m | none => NVec9.zero) * 2 ^ (1088 * j) := by
  have hzero : packNVec64 NVec9.zero = 0 := rfl
  unfold packTree64; dsimp only
  constructor
  · rw [packShiftRange_eq_sum 1088 _ 15 0 4372 (Or.inr ⟨by decide, by decide⟩)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zero_add]; cases tree.get j <;> simp [hzero]
  · rw [packShiftRange_eq_sum 1088 _ 15 0 4372 (Or.inr ⟨by decide, by decide⟩)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zero_add]; cases tree.get j <;> simp [hzero]

lemma packNatTree64_eq (tree : BTree ℕ) :
    packNatTree64 tree =
      ∑ j ∈ Finset.range 4372,
        ((match tree.get j with | some x => x | none => 0) * 2 ^ 512) * 2 ^ (1088 * j) := by
  have h1 := packShiftRange_eq_sum 1088 (fun j => match tree.get j with | some x => x | none => 0) 15 0 4372
    (Or.inr ⟨by decide, by decide⟩)
  change Nat.shiftLeft (packShiftRange 1088 (fun j => match tree.get j with | some x => x | none => 0) 15 0 4372) 512 = _
  rw [nat_shiftLeft_eq, h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by rw [zero_add, mul_right_comm]

lemma oneMask4372_sub_lowBit {target : ℕ} (ht : target < 4372) :
    Nat.sub oneMask4372 (lowBit4372 target) =
      ∑ j ∈ Finset.range 4372, ((if j = target then 0 else 1) * 2 ^ 512) * 2 ^ (1088 * j) := by
  rw [nat_sub_eq]
  apply Nat.sub_eq_of_eq_add
  have hlow : lowBit4372 target = 2 ^ 512 * 2 ^ (1088 * target) := by
    simp only [lowBit4372, nat_shiftLeft_eq, one_mul, nat_add_eq, nat_mul_eq, pow_add, mul_comm]
  rw [hlow, oneMask4372_eq]
  have hmem : target ∈ Finset.range 4372 := Finset.mem_range.mpr ht
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  simp only [↓reduceIte, zero_mul, zero_add]
  conv_lhs => rw [add_comm]
  apply congrFun (congrArg HAdd.hAdd ?_) _
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [if_neg (Finset.mem_erase.mp hj).1, one_mul]

lemma dotProduct_castR_eq (u v : Fin 9 → ℤ) :
    dotProduct (castR u) (castR v) = ((dotProduct u v : ℤ) : ℝ) := by
  simp only [dotProduct, castR]; push_cast; rfl

lemma B_R_castR_int (u v : Fin 9 → ℤ) : B_R (castR u) (castR v) = (B_Z u v : ℝ) :=
  B_R_cast u v

lemma d2_apply_inDirichletPoly (T : VerifiedTables) {m : ℕ} (hm : m < 4) {x : Fin 9 → ℝ}
    (hx : inDirichletPoly T.G_ret p_A1_1_1_3_5_B2_30 x) :
    inDirichletPoly T.G_ret p_A1_1_1_3_5_B2_30 (applyReal (d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m) x) := by
  set d := d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m
  have hdp : applyReal d (castR p_A1_1_1_3_5_B2_30) = castR p_A1_1_1_3_5_B2_30 := by
    rw [applyReal_castR, T.hd2_fix_p hm, castQ_castVec]
  refine ⟨?_, ?_, ?_⟩
  · rw [B_R_applyReal]; exact hx.1
  · rw [← hdp, B_R_applyReal]; exact hx.2.1
  · intro h hh
    rw [T.G_ret_mem_iff] at hh
    rcases hh with ⟨i, hi, rfl⟩
    have hbis : bisectorNormal (T.facetElem i hi) p_A1_1_1_3_5_B2_30 =
        applyReal d (bisectorNormal (T.facetElem (d2ActIdx m i) (d2ActIdx_lt hm hi)) p_A1_1_1_3_5_B2_30) := by
      rw [bisectorNormal_eq, bisectorNormal_eq, T.facetElem_d2 hi hm, applyReal_sub, applyReal_mul,
        applyReal_mul, hdp]
      dsimp only [d]
      rw [← applyReal_mul, T.hd2_sq hm, applyReal_one]
    rw [hbis, B_R_applyReal]
    exact hx.2.2 _ (T.G_ret_mem_iff.mpr ⟨d2ActIdx m i, d2ActIdx_lt hm hi, rfl⟩)

lemma posDefGram2_symm {r₁ r₂ : Fin 9 → ℝ} (h : posDefGram2 r₁ r₂) : posDefGram2 r₂ r₁ := by
  rcases h with ⟨h1, hdet⟩
  have h2 : 0 < B_R r₂ r₂ := by nlinarith [sq_nonneg (B_R r₁ r₂)]
  refine ⟨h2, ?_⟩
  rw [B_R_symm r₂ r₁, mul_comm]; exact hdet

lemma posDefGram2_applyReal {g : IntOrthGroup G_UA7} {r₁ r₂ : Fin 9 → ℝ}
    (h : posDefGram2 r₁ r₂) : posDefGram2 (applyReal g r₁) (applyReal g r₂) := by
  simpa only [posDefGram2, B_R_applyReal] using h

lemma bisectorNormal_d2 (T : VerifiedTables) {m i : ℕ} (hm : m < 4) (hi : i < 4372) :
    bisectorNormal (T.facetElem (d2ActIdx m i) (d2ActIdx_lt hm hi)) p_A1_1_1_3_5_B2_30 =
      applyReal (d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m) (bisectorNormal (T.facetElem i hi) p_A1_1_1_3_5_B2_30) := by
  have hdp : applyReal (d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m) (castR p_A1_1_1_3_5_B2_30) = castR p_A1_1_1_3_5_B2_30 := by
    rw [applyReal_castR, T.hd2_fix_p hm, castQ_castVec]
  rw [bisectorNormal_eq, bisectorNormal_eq, T.facetElem_d2 hi hm, applyReal_sub, applyReal_mul,
    applyReal_mul, hdp]

/-! ### 1. Soundness of `checkGenuineRepsSIMD` -/

lemma checkGenuineRepOne_sound (T : VerifiedTables) {k : ℕ} {w : SVec9}
    (h : checkGenuineRepOne T.fp_SV T.rfTree (packTree64 T.rfTree).1 (packTree64 T.rfTree).2
           slotMask4372 oneMask4372 highMask4372 k w = true) :
    ∃ hk : k < 1093,
      ∃ wQ : Fin 9 → ℚ,
        B_R (castQ wQ) (castQ wQ) < 0 ∧
        B_R (castQ wQ) (castR p_A1_1_1_3_5_B2_30) < 0 ∧
        B_R (castQ wQ) (bisectorNormal (T.facetElem (4 * k) (by omega)) p_A1_1_1_3_5_B2_30) = 0 ∧
        ∀ h ∈ T.G_ret, h ≠ T.facetElem (4 * k) (by omega) →
          B_R (castQ wQ) (bisectorNormal h p_A1_1_1_3_5_B2_30) < 0 := by
  unfold checkGenuineRepOne at h; dsimp only at h
  cases hcond : (Nat.blt k 1093 && w.ltBound B42 && w.BLtZero w && w.dotLtZero T.fp_SV) with
  | false => rw [hcond] at h; exact Bool.noConfusion h
  | true =>
    cases hrfT : T.rfTree.get (Nat.mul 4 k) with
    | none => rw [hcond, hrfT] at h; exact Bool.noConfusion h
    | some rfT =>
      rw [hcond, hrfT] at h; dsimp only at h
      cases hdot0 : rfT.dotEqZero w with
      | false => rw [hdot0] at h; exact Bool.noConfusion h
      | true =>
        rw [hdot0] at h; dsimp only at h
        simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
        rcases hcond with ⟨⟨⟨hk, hwlt⟩, hwB⟩, hwfp⟩
        have h4k : 4 * k < 4372 := by omega
        refine ⟨hk, castVec ℚ w.toFin9, ?_, ?_, ?_, ?_⟩
        · rw [castQ_castVec, B_R_cast]
          exact_mod_cast SVec9.B_lt_zero_of_check hwB
        · rw [castQ_castVec, B_R_cast, B_Z, ← T.hfp_SV]
          exact_mod_cast SVec9.dot_lt_zero_of_check hwfp
        · rw [castQ_castVec, T.facetElem_B_R_bisector h4k hrfT, dotProduct_comm, dotProduct_castR_eq]
          exact_mod_cast SVec9.dot_eq_zero_of_check hdot0
        · intro g hg hne
          rw [T.G_ret_mem_iff] at hg
          rcases hg with ⟨j, hj, rfl⟩
          have hjne : j ≠ 4 * k := fun heq => hne (by subst heq; rfl)
          let rfP_fn : ℕ → NVec9 := fun t => match T.rfTree.get t with | some v => v.p | none => NVec9.zero
          let rfM_fn : ℕ → NVec9 := fun t => match T.rfTree.get t with | some v => v.m | none => NVec9.zero
          have hrf_lt : ∀ t < 4372, (rfP_fn t).ltBound B16 = true ∧ (rfM_fn t).ltBound B16 = true := by
            intro t ht
            obtain ⟨_, _, _, _, rf, _, _, _, _, _, _, _, _, _, _, _, hrf, _, _, _,
              _, _, _, hrflt, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec ht
            simp only [rfP_fn, rfM_fn, hrf]
            exact Bool.and_eq_true _ _ |>.mp hrflt
          have hw_pm := Bool.and_eq_true _ _ |>.mp hwlt
          have hbd : 18 * (B16 * B42) ≤ 2 ^ 64 := by norm_num [B16_eq, B42_eq]
          have hpack := packTree64_eq T.rfTree
          have hPd := simd_dot_extract_4372 (by decide : 0 < B16) (by norm_num [B42_eq] : 0 < B42) hbd
            (fun t ht => (hrf_lt t ht).1) (fun t ht => (hrf_lt t ht).2) hw_pm.1 hw_pm.2
          have hNd := simd_dot_extract_4372 (by decide : 0 < B16) (by norm_num [B42_eq] : 0 < B42) hbd
            (fun t ht => (hrf_lt t ht).1) (fun t ht => (hrf_lt t ht).2) hw_pm.2 hw_pm.1
          rw [← hpack.1, ← hpack.2] at hPd hNd
          set pd : ℕ → ℕ := fun t => (rfP_fn t).dot w.p + (rfM_fn t).dot w.m
          set nd : ℕ → ℕ := fun t => (rfP_fn t).dot w.m + (rfM_fn t).dot w.p
          have hslot_lt : ∀ t < 4372, pd t + 1 < 2 ^ 63 ∧ nd t < 2 ^ 63 := by
            intro t ht
            have h1 := conv9_strict_lt (by decide : 0 < B16) (by norm_num [B42_eq] : 0 < B42) (hrf_lt t ht).1 hw_pm.1 8
            have h2 := conv9_strict_lt (by decide : 0 < B16) (by norm_num [B42_eq] : 0 < B42) (hrf_lt t ht).2 hw_pm.2 8
            have h3 := conv9_strict_lt (by decide : 0 < B16) (by norm_num [B42_eq] : 0 < B42) (hrf_lt t ht).1 hw_pm.2 8
            have h4 := conv9_strict_lt (by decide : 0 < B16) (by norm_num [B42_eq] : 0 < B42) (hrf_lt t ht).2 hw_pm.1 8
            rw [conv9_eight] at h1 h2 h3 h4
            have hbig : 18 * (B16 * B42) + 1 < 2 ^ 63 := by norm_num [B16_eq, B42_eq]
            dsimp only [pd, nd]; omega
          have hsub_mask := oneMask4372_sub_lowBit h4k
          have hPd_add :
              Nat.add (Nat.land (Nat.add (Nat.mul (packTree64 T.rfTree).1 (packNVec64Rev w.p))
                                         (Nat.mul (packTree64 T.rfTree).2 (packNVec64Rev w.m))) slotMask4372)
                      (Nat.sub oneMask4372 (lowBit4372 (Nat.mul 4 k))) =
              ∑ t ∈ Finset.range 4372, ((pd t + (if t = 4 * k then 0 else 1)) * 2 ^ 512) * 2 ^ (1088 * t) := by
            rw [nat_add_eq, hPd, nat_mul_eq, hsub_mask, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => by rw [← add_mul, ← add_mul]
          have hcmp := simd_cmp64_testBit
            (l := nd) (r := fun t => pd t + (if t = 4 * k then 0 else 1))
            (fun t ht => (hslot_lt t ht).2)
            (fun t ht => by dsimp only; have := (hslot_lt t ht).1; split_ifs <;> omega) hj
          have hbit := congrArg (fun x => Nat.testBit x (1088 * j + 575)) (Nat.beq_eq.mp h)
          dsimp only at hbit
          rw [hPd_add, hNd] at hbit
          dsimp only [nd] at hcmp
          rw [hcmp, highMask4372_testBit] at hbit
          have hdiv : (1088 * j + 575) / 1088 = j := by omega
          have hmod : (1088 * j + 575) % 1088 = 575 := by omega
          rw [hdiv, hmod, decide_eq_true hj, decide_eq_true rfl, Bool.and_true] at hbit
          have hle : pd j + (if j = 4 * k then 0 else 1) ≤ nd j := of_decide_eq_true hbit
          rw [if_neg hjne] at hle
          obtain ⟨_, _, _, _, rfj, _, _, _, _, _, _, _, _, _, _, _, hrfj, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec hj
          rw [castQ_castVec, T.facetElem_B_R_bisector hj hrfj, dotProduct_comm, dotProduct_castR_eq]
          have hdp := SVec9.dotPair_eq rfj w
          have hpdj : pd j = (rfj.dotPair w).1 := by simp [pd, rfP_fn, rfM_fn, hrfj, SVec9.dotPair]
          have hndj : nd j = (rfj.dotPair w).2 := by simp [nd, rfP_fn, rfM_fn, hrfj, SVec9.dotPair]
          rw [← hdp, ← hpdj, ← hndj]
          have hZ : (pd j : ℤ) + 1 ≤ (nd j : ℤ) := by exact_mod_cast hle
          have hltZ : (pd j : ℤ) - (nd j : ℤ) < 0 := by omega
          exact_mod_cast hltZ

lemma checkGenuineRepsSIMD_sound (T : VerifiedTables) {shard : List (ℕ × SVec9)}
    (h : checkGenuineRepsSIMD T.fp_SV T.rfTree shard = true) :
    ∀ p ∈ shard, ∃ hk : p.1 < 1093,
      ∃ wQ : Fin 9 → ℚ,
        B_R (castQ wQ) (castQ wQ) < 0 ∧
        B_R (castQ wQ) (castR p_A1_1_1_3_5_B2_30) < 0 ∧
        B_R (castQ wQ) (bisectorNormal (T.facetElem (4 * p.1) (by omega)) p_A1_1_1_3_5_B2_30) = 0 ∧
        ∀ h ∈ T.G_ret, h ≠ T.facetElem (4 * p.1) (by omega) →
          B_R (castQ wQ) (bisectorNormal h p_A1_1_1_3_5_B2_30) < 0 := by
  unfold checkGenuineRepsSIMD at h; dsimp only at h
  induction shard with
  | nil => intro _ hp; cases hp
  | cons hd rest ih =>
    rcases hd with ⟨k, w⟩
    unfold checkGenuineRepsLoop at h
    cases hone : checkGenuineRepOne T.fp_SV T.rfTree (packTree64 T.rfTree).1 (packTree64 T.rfTree).2
        slotMask4372 oneMask4372 highMask4372 k w with
    | false => rw [hone] at h; exact Bool.noConfusion h
    | true =>
      rw [hone] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact checkGenuineRepOne_sound T hone
      · exact ih h p hmem

/-! ### 2. Soundness of `checkPairingsSIMD` -/

private lemma Q_UA7_mulVec_ltBound {v : SVec9} (hv : v.ltBound B16 = true) :
    (SMat9.Q_UA7_M.mulVec v).ltBound (4 * B16) = true := by
  simp only [SVec9.ltBound, NVec9.ltBound, Bool.and_eq_true, Nat.blt_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨p0, p1⟩, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8⟩,
                  ⟨⟨⟨⟨⟨⟨⟨⟨m0, m1⟩, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, m7⟩, m8⟩⟩
  simp only [SVec9.ltBound, NVec9.ltBound, SMat9.mulVec, SMat9.Q_UA7_M, NMat9.mulVec, NVec9.add,
    NVec9.dot, Bool.and_eq_true, Nat.blt_eq, nat_add_eq, nat_mul_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩,
          ⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩⟩

private lemma NVec9_dot_lt {a b : NVec9} {Ba Bb : ℕ} (hBa : 0 < Ba) (hBb : 0 < Bb)
    (ha : a.ltBound Ba = true) (hb : b.ltBound Bb = true) :
    a.dot b < 9 * (Ba * Bb) := by
  have h := conv9_strict_lt hBa hBb ha hb 8
  rwa [conv9_eight] at h

private lemma SMat9_mulVec_sub_ltBound {M : SMat9} {v p : SVec9}
    (hM : M.ltBound B16 = true) (hv : v.ltBound B16 = true) (hp : p.ltBound B16 = true) :
    ((M.mulVec v).sub p).ltBound (19 * (B16 * B16)) = true := by
  simp only [SMat9.ltBound, NMat9.ltBound, Bool.and_eq_true] at hM
  simp only [SVec9.ltBound, Bool.and_eq_true] at hv hp
  have hrow : ∀ {r1 r2 : NVec9} {c : ℕ},
      r1.ltBound B16 = true → r2.ltBound B16 = true → c < B16 →
      r1.dot v.p + r2.dot v.m + c < 19 * (B16 * B16) := by
    intro r1 r2 c hr1 hr2 hc
    have h1 := NVec9_dot_lt (by decide) (by decide) hr1 hv.1
    have h2 := NVec9_dot_lt (by decide) (by decide) hr2 hv.2
    have h3 : B16 ≤ B16 * B16 := Nat.le_mul_self B16
    omega
  have hrow' : ∀ {r1 r2 : NVec9} {c : ℕ},
      r1.ltBound B16 = true → r2.ltBound B16 = true → c < B16 →
      r1.dot v.m + r2.dot v.p + c < 19 * (B16 * B16) := by
    intro r1 r2 c hr1 hr2 hc
    have h1 := NVec9_dot_lt (by decide) (by decide) hr1 hv.2
    have h2 := NVec9_dot_lt (by decide) (by decide) hr2 hv.1
    have h3 : B16 ≤ B16 * B16 := Nat.le_mul_self B16
    omega
  simp only [NVec9.ltBound, Bool.and_eq_true, Nat.blt_eq] at hp
  rcases hM with ⟨⟨⟨⟨⟨⟨⟨⟨⟨Mp0, Mp1⟩, Mp2⟩, Mp3⟩, Mp4⟩, Mp5⟩, Mp6⟩, Mp7⟩, Mp8⟩,
                  ⟨⟨⟨⟨⟨⟨⟨⟨Mm0, Mm1⟩, Mm2⟩, Mm3⟩, Mm4⟩, Mm5⟩, Mm6⟩, Mm7⟩, Mm8⟩⟩
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨pp0, pp1⟩, pp2⟩, pp3⟩, pp4⟩, pp5⟩, pp6⟩, pp7⟩, pp8⟩,
                  ⟨⟨⟨⟨⟨⟨⟨⟨pm0, pm1⟩, pm2⟩, pm3⟩, pm4⟩, pm5⟩, pm6⟩, pm7⟩, pm8⟩⟩
  simp only [SVec9.ltBound, NVec9.ltBound, SVec9.sub, SMat9.mulVec, NMat9.mulVec, NVec9.add,
    Bool.and_eq_true, Nat.blt_eq, nat_add_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrow Mp0 Mm0 pm0, hrow Mp1 Mm1 pm1⟩,
    hrow Mp2 Mm2 pm2⟩, hrow Mp3 Mm3 pm3⟩,
    hrow Mp4 Mm4 pm4⟩, hrow Mp5 Mm5 pm5⟩,
    hrow Mp6 Mm6 pm6⟩, hrow Mp7 Mm7 pm7⟩, hrow Mp8 Mm8 pm8⟩,
          ⟨⟨⟨⟨⟨⟨⟨⟨hrow' Mp0 Mm0 pp0, hrow' Mp1 Mm1 pp1⟩,
    hrow' Mp2 Mm2 pp2⟩, hrow' Mp3 Mm3 pp3⟩,
    hrow' Mp4 Mm4 pp4⟩, hrow' Mp5 Mm5 pp5⟩,
    hrow' Mp6 Mm6 pp6⟩, hrow' Mp7 Mm7 pp7⟩, hrow' Mp8 Mm8 pp8⟩⟩

/-- Universal 1-wall hyperbolic cap lemma: on the wall `B(x, r_r) = 0`, the exact discriminant
inequality `2 * aa * negPr ≤ ar^2` and future-sheet check `ar < 2 * negPr` certify
`B(g_r⁻¹ x, r_j) ≤ 0`. -/
private lemma one_wall_cap_sound (T : VerifiedTables) {r j : ℕ} (hr : r < 4372) (hj : j < 4372)
    {ptj : SVec9} (hptj : T.ptTree.get j = some ptj)
    {npp_r aa_r npp_j negPr : ℕ}
    (hnpp_r : T.negPpairTree.get r = some npp_r) (haa_r : T.normTree.get r = some aa_r)
    (hnpp_j : T.negPpairTree.get j = some npp_j)
    (_hnegPr_pos : 0 < negPr)
    (hB_p_gptj : B_R (castR p_A1_1_1_3_5_B2_30) (applyReal (T.facetElem r hr) (castR ptj.toFin9)) =
      -((negPr : ℝ) + 2))
    (hlin : (npp_r : ℝ) + (negPr : ℝ) - (npp_j : ℝ) < 2 * (negPr : ℝ))
    (hquad : 2 * (aa_r : ℝ) * (negPr : ℝ) ≤ ((npp_r : ℝ) + (negPr : ℝ) - (npp_j : ℝ)) ^ 2)
    {x : Fin 9 → ℝ} (hx : onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem r hr) x) :
    B_R (applyReal (T.facetElem r hr)⁻¹ x) (bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30) ≤ 0 := by
  set g := T.facetElem r hr
  set rr := bisectorNormal g p_A1_1_1_3_5_B2_30
  set u := applyReal g (castR ptj.toFin9) - castR p_A1_1_1_3_5_B2_30
  have htarget : B_R (applyReal g⁻¹ x) (bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30) = B_R x u := by
    have hbis_j : bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30 = castR ptj.toFin9 - castR p_A1_1_1_3_5_B2_30 := by
      rw [bisectorNormal_eq, applyReal_castR, T.facetElem_pt hj hptj, castQ_castVec]
    rw [B_R_applyReal_left, inv_inv, hbis_j, applyReal_sub, B_R_sub_right, B_R_sub_right]
    have hxr : B_R x (applyReal g (castR p_A1_1_1_3_5_B2_30)) = B_R x (castR p_A1_1_1_3_5_B2_30) := by
      have h0 : B_R x (applyReal g (castR p_A1_1_1_3_5_B2_30) - castR p_A1_1_1_3_5_B2_30) = 0 := by
        rw [← bisectorNormal_eq]; exact hx.2
      rw [B_R_sub_right] at h0; linarith
    rw [hxr]
  rw [htarget]
  obtain ⟨_, _, ptr, rr_sv, _, npp_r', aa_r', _, _, _, _, _, _, _, hptr, hrr_sv, _, hnpp_r', haa_r', _,
    _, _, _, _, hnpp_r2, _, _, _, _, _, _, hBptr, _, _, _, _⟩ := T.facet_spec hr
  have heq1 : npp_r' = npp_r := Option.some.inj (hnpp_r'.symm.trans hnpp_r)
  have heq2 : aa_r' = aa_r := Option.some.inj (haa_r'.symm.trans haa_r)
  subst heq1; subst heq2
  obtain ⟨_, _, ptj', _, _, npp_j', _, _, _, _, _, _, _, _, hptj', _, _, hnpp_j', _, _,
    _, _, _, _, _, _, _, _, _, _, _, hBptj, _, _, _, _⟩ := T.facet_spec hj
  have heq3 : ptj' = ptj := Option.some.inj (hptj'.symm.trans hptj)
  have heq4 : npp_j' = npp_j := Option.some.inj (hnpp_j'.symm.trans hnpp_j)
  subst heq3; subst heq4
  obtain ⟨hBrr_Z, haa_pos_nat⟩ := T.facetElem_B_Z_self hr hrr_sv haa_r'
  have haa_pos : (0 : ℝ) < (aa_r' : ℝ) := by exact_mod_cast haa_pos_nat
  have hBrr : B_R rr rr = (aa_r' : ℝ) := by
    rw [show rr = castR rr_sv.toFin9 from T.facetElem_bisector hr hrr_sv, B_R_cast, hBrr_Z]
    norm_cast
  have hB_gp_p : B_R (applyReal g (castR p_A1_1_1_3_5_B2_30)) (castR p_A1_1_1_3_5_B2_30) = -(npp_r' : ℝ) := by
    rw [applyReal_castR, T.facetElem_pt hr hptr, castQ_castVec, B_R_symm, B_R_cast, hBptr]
    push_cast; rfl
  have hB_ptj_p : B_R (castR ptj'.toFin9) (castR p_A1_1_1_3_5_B2_30) = -(npp_j' : ℝ) := by
    rw [B_R_symm, B_R_cast, hBptj]; push_cast; rfl
  have hB_ptj_self : B_R (castR ptj'.toFin9) (castR ptj'.toFin9) = -2 := by
    have h1 : castR ptj'.toFin9 = applyReal (T.facetElem j hj) (castR p_A1_1_1_3_5_B2_30) := by
      rw [applyReal_castR, T.facetElem_pt hj hptj', castQ_castVec]
    rw [h1, B_R_applyReal, VerifiedTables.hppR_eq]
  have hBrr_p : B_R rr (castR p_A1_1_1_3_5_B2_30) = -(aa_r' : ℝ) / 2 := by
    have hnm : (aa_r' : ℝ) = 2 * ((npp_r' : ℝ) - 2) := by
      have h1 : B_R rr rr = B_R (applyReal g (castR p_A1_1_1_3_5_B2_30)) (applyReal g (castR p_A1_1_1_3_5_B2_30)) -
          2 * B_R (applyReal g (castR p_A1_1_1_3_5_B2_30)) (castR p_A1_1_1_3_5_B2_30) + B_R (castR p_A1_1_1_3_5_B2_30) (castR p_A1_1_1_3_5_B2_30) := by
        dsimp only [rr]; rw [bisectorNormal_eq, B_R_sub_left, B_R_sub_right, B_R_sub_right,
          B_R_symm (castR p_A1_1_1_3_5_B2_30)]; ring
      rw [B_R_applyReal, VerifiedTables.hppR_eq, hB_gp_p] at h1
      linarith
    dsimp only [rr]; rw [bisectorNormal_eq, B_R_sub_left, hB_gp_p, VerifiedTables.hppR_eq]; linarith
  have hBu_p : B_R u (castR p_A1_1_1_3_5_B2_30) = -(negPr : ℝ) := by
    dsimp only [u]; rw [B_R_sub_left, B_R_symm _ (castR p_A1_1_1_3_5_B2_30), hB_p_gptj, VerifiedTables.hppR_eq]; ring
  have hBuu : B_R u u = 2 * (negPr : ℝ) := by
    dsimp only [u]
    rw [B_R_sub_left, B_R_sub_right, B_R_sub_right, B_R_applyReal, hB_ptj_self, VerifiedTables.hppR_eq,
      B_R_symm (applyReal g (castR ptj'.toFin9)) (castR p_A1_1_1_3_5_B2_30), hB_p_gptj]
    ring
  have hBrr_u : B_R rr u = (npp_r' : ℝ) + (negPr : ℝ) - (npp_j' : ℝ) := by
    dsimp only [rr, u]
    rw [bisectorNormal_eq, B_R_sub_left, B_R_sub_right, B_R_sub_right, B_R_applyReal,
      B_R_symm (castR p_A1_1_1_3_5_B2_30) (castR ptj'.toFin9), hB_ptj_p, hB_gp_p, hB_p_gptj, VerifiedTables.hppR_eq]
    ring
  set ar : ℝ := (npp_r' : ℝ) + (negPr : ℝ) - (npp_j' : ℝ)
  set c : Fin 9 → ℝ := u - (ar / (aa_r' : ℝ)) • rr
  have hcc : B_R c c ≤ 0 := by
    have hcexp : B_R c c = B_R u u - 2 * (ar / (aa_r' : ℝ)) * B_R rr u +
        (ar / (aa_r' : ℝ)) * (ar / (aa_r' : ℝ)) * B_R rr rr := by
      have hcdef : c = u - (ar / (aa_r' : ℝ)) • rr := rfl
      rw [hcdef, B_R_sub_left u _, B_R_sub_right u u _, B_R_sub_right _ u _,
        B_R_smul_left, B_R_smul_right, B_R_smul_left, B_R_smul_right, B_R_symm u rr]; ring
    rw [hcexp, hBuu, hBrr_u, hBrr]
    have hmul : (aa_r' : ℝ) * (2 * (negPr : ℝ) - 2 * (ar / (aa_r' : ℝ)) * ar +
        ar / (aa_r' : ℝ) * (ar / (aa_r' : ℝ)) * (aa_r' : ℝ)) =
        2 * (aa_r' : ℝ) * (negPr : ℝ) - ar ^ 2 := by
      field_simp [haa_pos.ne']; ring
    nlinarith
  have hcp : B_R c (castR p_A1_1_1_3_5_B2_30) < 0 := by
    have hcdef : c = u - (ar / (aa_r' : ℝ)) • rr := rfl
    rw [hcdef, B_R_sub_left, B_R_smul_left, hBu_p, hBrr_p]
    have hmul : (aa_r' : ℝ) * (-(negPr : ℝ) - ar / (aa_r' : ℝ) * (-(aa_r' : ℝ) / 2)) =
        (aa_r' : ℝ) * ((ar - 2 * (negPr : ℝ)) / 2) := by
      field_simp [haa_pos.ne']; ring
    nlinarith
  have hxc : B_R x c = B_R x u := by
    have hcdef : c = u - (ar / (aa_r' : ℝ)) • rr := rfl
    rw [hcdef, B_R_sub_right, B_R_smul_right, hx.2, mul_zero, sub_zero]
  have hlt := reverse_cauchy_schwarz VerifiedTables.hppR_neg hx.1.1 hx.1.2.1 hcc hcp
  linarith

private lemma capSlopes_bounds :
    ∀ p ∈ capSlopes, 0 < p.1 ∧ p.1 ≤ 340 ∧ 0 < p.2 ∧ p.2 ≤ 4 := by
  decide

private lemma capSlopeMask_sound
    {zp zm npp : ℕ → ℕ} {negPpi aa num den j : ℕ}
    (hzp : ∀ t < 4372, zp t < 72 * (B16 * B16)) (hzm : ∀ t < 4372, zm t < 72 * (B16 * B16))
    (hnpp : ∀ t < 4372, npp t < B16) (hnpp_i : negPpi < B16) (haa : aa < B16)
    (_hnum0 : 0 < num) (hnum : num ≤ 340) (hden0 : 0 < den) (hden : den ≤ 4)
    (hj : j < 4372) (hpr : zp j + 3 ≤ zm j)
    (hbit : Nat.testBit
      (capSlopeMask
        (∑ t ∈ Finset.range 4372, (zp t * 2 ^ 512) * 2 ^ (1088 * t))
        (∑ t ∈ Finset.range 4372, (zm t * 2 ^ 512) * 2 ^ (1088 * t))
        (∑ t ∈ Finset.range 4372, (npp t * 2 ^ 512) * 2 ^ (1088 * t))
        oneMask4372 highMask4372 negPpi aa num den)
      (1088 * j + 575) = true) :
    2 * (aa : ℝ) * ((zm j - zp j - 2 : ℕ) : ℝ) ≤
      ((negPpi : ℝ) + ((zm j - zp j - 2 : ℕ) : ℝ) - (npp j : ℝ)) ^ 2 := by
  set Zp := ∑ t ∈ Finset.range 4372, (zp t * 2 ^ 512) * 2 ^ (1088 * t)
  set Zm := ∑ t ∈ Finset.range 4372, (zm t * 2 ^ 512) * 2 ^ (1088 * t)
  set nppPack := ∑ t ∈ Finset.range 4372, (npp t * 2 ^ 512) * 2 ^ (1088 * t)
  set A := 2 * (num * den)
  set C := 2 * (den * den)
  have hA_le : A ≤ 2720 := by dsimp only [A]; nlinarith
  have hC_le : C ≤ 32 := by dsimp only [C]; nlinarith
  have hnum2_le : num * num ≤ 115600 := by nlinarith
  have h63 : 2720 * (72 * (B16 * B16)) + 2720 * B16 + 5440 + 115600 * B16 < 2 ^ 63 := by
    norm_num [B16_eq]
  have hmul_sum : ∀ (c : ℕ) (f : ℕ → ℕ),
      c * (∑ t ∈ Finset.range 4372, (f t * 2 ^ 512) * 2 ^ (1088 * t)) =
        ∑ t ∈ Finset.range 4372, ((c * f t) * 2 ^ 512) * 2 ^ (1088 * t) := fun c f => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by rw [← mul_assoc, ← mul_assoc]
  have hmul_one : ∀ (c : ℕ),
      c * oneMask4372 = ∑ t ∈ Finset.range 4372, (c * 2 ^ 512) * 2 ^ (1088 * t) := fun c => by
    rw [oneMask4372_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by rw [mul_assoc]
  have hineq :
      2 * (num : ℝ) * (den : ℝ) * ((negPpi : ℝ) + ((zm j - zp j - 2 : ℕ) : ℝ) - (npp j : ℝ)) ≥
        (num : ℝ) ^ 2 * (aa : ℝ) + 2 * (den : ℝ) ^ 2 * ((zm j - zp j - 2 : ℕ) : ℝ) := by
    unfold capSlopeMask at hbit; dsimp only at hbit
    simp only [nat_mul_eq, nat_add_eq, nat_sub_eq] at hbit
    cases hle : Nat.ble C A with
    | true =>
      rw [hle] at hbit; dsimp only at hbit
      have hCA : C ≤ A := Nat.ble_eq.mp hle
      set D := A - C
      have hL_eq :
          D * Zm + ((A * negPpi + 2 * C) * oneMask4372 + highMask4372) =
            (∑ t ∈ Finset.range 4372, ((D * zm t + (A * negPpi + 2 * C)) * 2 ^ 512) * 2 ^ (1088 * t)) +
              highMask4372 := by
        rw [← add_assoc, hmul_sum, hmul_one, ← Finset.sum_add_distrib]
        refine congrArg (· + highMask4372) (Finset.sum_congr rfl fun t _ => by rw [← add_mul, ← add_mul])
      have hR_eq :
          D * Zp + (A * nppPack + (2 * A + num * num * aa) * oneMask4372) =
            ∑ t ∈ Finset.range 4372,
              ((D * zp t + (A * npp t + (2 * A + num * num * aa))) * 2 ^ 512) * 2 ^ (1088 * t) := by
        rw [hmul_sum, hmul_sum, hmul_one, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => by rw [← add_mul, ← add_mul, ← add_mul, ← add_mul]
      rw [hL_eq, hR_eq] at hbit
      have hcmp := simd_cmp64_testBit
        (l := fun t => D * zm t + (A * negPpi + 2 * C))
        (r := fun t => D * zp t + (A * npp t + (2 * A + num * num * aa)))
        (fun t ht => by
          dsimp only
          have h1 := hzm t ht; have hD : D ≤ 2720 := by omega
          have h2 : D * zm t ≤ 2720 * (72 * (B16 * B16)) := Nat.mul_le_mul hD h1.le
          have h3 : A * negPpi ≤ 2720 * B16 := Nat.mul_le_mul hA_le hnpp_i.le
          omega)
        (fun t ht => by
          dsimp only
          have h1 := hzp t ht; have h2 := hnpp t ht; have hD : D ≤ 2720 := by omega
          have h3 : D * zp t ≤ 2720 * (72 * (B16 * B16)) := Nat.mul_le_mul hD h1.le
          have h4 : A * npp t ≤ 2720 * B16 := Nat.mul_le_mul hA_le h2.le
          have h5 : num * num * aa ≤ 115600 * B16 := Nat.mul_le_mul hnum2_le haa.le
          omega) hj
      simp only [nat_sub_eq, nat_add_eq] at hcmp
      rw [hcmp] at hbit
      have hnat : D * zp j + (A * npp j + (2 * A + num * num * aa)) ≤ D * zm j + (A * negPpi + 2 * C) :=
        of_decide_eq_true hbit
      have hnatR : ((D : ℝ) * (zp j : ℝ) + ((A : ℝ) * (npp j : ℝ) + (2 * (A : ℝ) + (num : ℝ) * (num : ℝ) * (aa : ℝ)))) ≤
          (D : ℝ) * (zm j : ℝ) + ((A : ℝ) * (negPpi : ℝ) + 2 * (C : ℝ)) := by exact_mod_cast hnat
      have hDR : (D : ℝ) = (A : ℝ) - (C : ℝ) := by dsimp only [D]; exact Nat.cast_sub hCA
      have hAR : (A : ℝ) = 2 * (num : ℝ) * (den : ℝ) := by dsimp only [A]; push_cast; ring
      have hCR : (C : ℝ) = 2 * (den : ℝ) ^ 2 := by dsimp only [C]; push_cast; ring
      have hprR : ((zm j - zp j - 2 : ℕ) : ℝ) = (zm j : ℝ) - (zp j : ℝ) - 2 := by
        have h1 : zm j - zp j - 2 + (zp j + 2) = zm j := by omega
        have h1R : ((zm j - zp j - 2 : ℕ) : ℝ) + ((zp j : ℝ) + 2) = (zm j : ℝ) := by exact_mod_cast h1
        linarith
      rw [hDR, hAR, hCR] at hnatR
      rw [hprR]; linarith
    | false =>
      rw [hle] at hbit; dsimp only at hbit
      have hAC : A ≤ C := (nat_ble_false hle).le
      set D := C - A
      have hL_eq :
          D * Zp + ((A * negPpi + 2 * C) * oneMask4372 + highMask4372) =
            (∑ t ∈ Finset.range 4372, ((D * zp t + (A * negPpi + 2 * C)) * 2 ^ 512) * 2 ^ (1088 * t)) +
              highMask4372 := by
        rw [← add_assoc, hmul_sum, hmul_one, ← Finset.sum_add_distrib]
        refine congrArg (· + highMask4372) (Finset.sum_congr rfl fun t _ => by rw [← add_mul, ← add_mul])
      have hR_eq :
          D * Zm + (A * nppPack + (2 * A + num * num * aa) * oneMask4372) =
            ∑ t ∈ Finset.range 4372,
              ((D * zm t + (A * npp t + (2 * A + num * num * aa))) * 2 ^ 512) * 2 ^ (1088 * t) := by
        rw [hmul_sum, hmul_sum, hmul_one, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => by rw [← add_mul, ← add_mul, ← add_mul, ← add_mul]
      rw [hL_eq, hR_eq] at hbit
      have hcmp := simd_cmp64_testBit
        (l := fun t => D * zp t + (A * negPpi + 2 * C))
        (r := fun t => D * zm t + (A * npp t + (2 * A + num * num * aa)))
        (fun t ht => by
          dsimp only
          have h1 := hzp t ht; have hD : D ≤ 2720 := by omega
          have h2 : D * zp t ≤ 2720 * (72 * (B16 * B16)) := Nat.mul_le_mul hD h1.le
          have h3 : A * negPpi ≤ 2720 * B16 := Nat.mul_le_mul hA_le hnpp_i.le
          omega)
        (fun t ht => by
          dsimp only
          have h1 := hzm t ht; have h2 := hnpp t ht; have hD : D ≤ 2720 := by omega
          have h3 : D * zm t ≤ 2720 * (72 * (B16 * B16)) := Nat.mul_le_mul hD h1.le
          have h4 : A * npp t ≤ 2720 * B16 := Nat.mul_le_mul hA_le h2.le
          have h5 : num * num * aa ≤ 115600 * B16 := Nat.mul_le_mul hnum2_le haa.le
          omega) hj
      simp only [nat_sub_eq, nat_add_eq] at hcmp
      rw [hcmp] at hbit
      have hnat : D * zm j + (A * npp j + (2 * A + num * num * aa)) ≤ D * zp j + (A * negPpi + 2 * C) :=
        of_decide_eq_true hbit
      have hnatR : ((D : ℝ) * (zm j : ℝ) + ((A : ℝ) * (npp j : ℝ) + (2 * (A : ℝ) + (num : ℝ) * (num : ℝ) * (aa : ℝ)))) ≤
          (D : ℝ) * (zp j : ℝ) + ((A : ℝ) * (negPpi : ℝ) + 2 * (C : ℝ)) := by exact_mod_cast hnat
      have hDR : (D : ℝ) = (C : ℝ) - (A : ℝ) := by dsimp only [D]; exact Nat.cast_sub hAC
      have hAR : (A : ℝ) = 2 * (num : ℝ) * (den : ℝ) := by dsimp only [A]; push_cast; ring
      have hCR : (C : ℝ) = 2 * (den : ℝ) ^ 2 := by dsimp only [C]; push_cast; ring
      have hprR : ((zm j - zp j - 2 : ℕ) : ℝ) = (zm j : ℝ) - (zp j : ℝ) - 2 := by
        have h1 : zm j - zp j - 2 + (zp j + 2) = zm j := by omega
        have h1R : ((zm j - zp j - 2 : ℕ) : ℝ) + ((zp j : ℝ) + 2) = (zm j : ℝ) := by exact_mod_cast h1
        linarith
      rw [hDR, hAR, hCR] at hnatR
      rw [hprR]; linarith
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden0
  have haaR : (0 : ℝ) ≤ (aa : ℝ) := Nat.cast_nonneg aa
  set ar : ℝ := (negPpi : ℝ) + ((zm j - zp j - 2 : ℕ) : ℝ) - (npp j : ℝ)
  set pr : ℝ := ((zm j - zp j - 2 : ℕ) : ℝ)
  have hid : (den : ℝ) ^ 2 * (ar ^ 2 - 2 * (aa : ℝ) * pr) =
      ((den : ℝ) * ar - (num : ℝ) * (aa : ℝ)) ^ 2 +
      (aa : ℝ) * (2 * (num : ℝ) * (den : ℝ) * ar - (num : ℝ) ^ 2 * (aa : ℝ) - 2 * (den : ℝ) ^ 2 * pr) := by
    ring
  have hnn : 0 ≤ (den : ℝ) ^ 2 * (ar ^ 2 - 2 * (aa : ℝ) * pr) := by
    rw [hid]; nlinarith [sq_nonneg ((den : ℝ) * ar - (num : ℝ) * (aa : ℝ))]
  have hden2 : 0 < (den : ℝ) ^ 2 := sq_pos_of_pos hdenR
  nlinarith

private lemma capSlopesMaskLoop_sound
    {zp zm npp : ℕ → ℕ} {negPpi aa j : ℕ}
    (hzp : ∀ t < 4372, zp t < 72 * (B16 * B16)) (hzm : ∀ t < 4372, zm t < 72 * (B16 * B16))
    (hnpp : ∀ t < 4372, npp t < B16) (hnpp_i : negPpi < B16) (haa : aa < B16)
    (hj : j < 4372) (hpr : zp j + 3 ≤ zm j)
    (slopes : List (ℕ × ℕ)) (acc : ℕ)
    (hbds : ∀ p ∈ slopes, 0 < p.1 ∧ p.1 ≤ 340 ∧ 0 < p.2 ∧ p.2 ≤ 4)
    (h : Nat.testBit (capSlopesMaskLoop
      (∑ t ∈ Finset.range 4372, (zp t * 2 ^ 512) * 2 ^ (1088 * t))
      (∑ t ∈ Finset.range 4372, (zm t * 2 ^ 512) * 2 ^ (1088 * t))
      (∑ t ∈ Finset.range 4372, (npp t * 2 ^ 512) * 2 ^ (1088 * t))
      oneMask4372 highMask4372 negPpi aa acc slopes) (1088 * j + 575) = true) :
    Nat.testBit acc (1088 * j + 575) = true ∨
    2 * (aa : ℝ) * ((zm j - zp j - 2 : ℕ) : ℝ) ≤
      ((negPpi : ℝ) + ((zm j - zp j - 2 : ℕ) : ℝ) - (npp j : ℝ)) ^ 2 := by
  induction slopes generalizing acc with
  | nil => exact Or.inl h
  | cons hd rest ih =>
    rcases hd with ⟨num, den⟩
    unfold capSlopesMaskLoop at h; dsimp only at h
    rcases ih _ (fun p hp => hbds p (List.mem_cons_of_mem _ hp)) h with hor | hquad
    · rw [nat_lor_eq, Nat.testBit_or, Bool.or_eq_true] at hor
      rcases hor with hacc | hm
      · exact Or.inl hacc
      · obtain ⟨h1, h2, h3, h4⟩ := hbds (num, den) (List.mem_cons_self ..)
        exact Or.inr (capSlopeMask_sound hzp hzm hnpp hnpp_i haa h1 h2 h3 h4 hj hpr hm)
    · exact Or.inr hquad

/-- Soundness of `sumTermsP128`: tracks `B128` packing bound, nonpositivity on the polyhedron,
and orthogonality to any vector orthogonal to all active walls in `terms`. -/
private lemma sumTermsP128_sound (T : VerifiedTables)
    (terms : List (ℕ × ℕ)) (fuel B0 : ℕ) (acc : PVec) (z0 : Fin 9 → ℤ) (sP : PVec)
    (hacc : PVec.Rep B0 acc z0)
    (h : sumTermsP128 T.rTree fuel acc terms = some sP) :
    ∃ zAdd : Fin 9 → ℤ,
      PVec.Rep (B0 + fuel * (B64 * B16)) sP (z0 + zAdd) ∧
      (∀ x : Fin 9 → ℝ, (∀ h ∈ T.G_ret, B_R x (bisectorNormal h p_A1_1_1_3_5_B2_30) ≤ 0) →
        B_R x (castR zAdd) ≤ 0) ∧
      (∀ z : Fin 9 → ℤ, (∀ p ∈ terms, ∀ r : SVec9, T.rTree.get p.1 = some r → B_Z z r.toFin9 = 0) →
        B_Z z zAdd = 0) := by
  induction terms generalizing fuel B0 acc z0 with
  | nil =>
    simp only [sumTermsP128, Option.some.injEq] at h; subst h
    have h0 : castR (0 : Fin 9 → ℤ) = 0 := by ext c; simp [castR]
    refine ⟨0, ?_, fun x _ => by rw [h0, B_R_zero_right], fun z _ => by simp [B_Z]⟩
    rw [add_zero]; exact PVec.rep_mono hacc (Nat.le_add_right _ _)
  | cons hd rest ih =>
    rcases hd with ⟨t, w⟩
    cases fuel with
    | zero => simp [sumTermsP128] at h
    | succ fuel' =>
      unfold sumTermsP128 at h; dsimp only at h
      cases hcond : (Nat.blt t 4372 && Nat.blt 0 w && Nat.blt w B64) with
      | false => simp [hcond] at h
      | true =>
        cases hrt : T.rTree.get t with
        | none => simp [hcond, hrt] at h
        | some rt =>
          simp only [hcond, hrt] at h
          simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
          rcases hcond with ⟨⟨ht, hw0⟩, hw64⟩
          obtain ⟨_, _, _, rt', _, _, _, _, _, _, _, _, _, _, _, hrt', _, _, _, _,
            _, _, hrtlt, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec ht
          have heq : rt' = rt := Option.some.inj (hrt'.symm.trans hrt)
          subst heq
          have hstep : PVec.Rep (B0 + B64 * B16) (PVec.add acc (PVec.smul w (packSVec128 rt')))
              (z0 + (w : ℤ) • rt'.toFin9) :=
            PVec.rep_add hacc (PVec.rep_smul hw64 (PVec.rep_pack hrtlt))
          obtain ⟨zRest, hrep, hle, horth⟩ := ih fuel' (B0 + B64 * B16) _ _ hstep h
          refine ⟨(w : ℤ) • rt'.toFin9 + zRest, ?_, ?_, ?_⟩
          · have hB : B0 + B64 * B16 + fuel' * (B64 * B16) = B0 + (fuel' + 1) * (B64 * B16) := by ring
            rw [hB, add_assoc] at hrep; exact hrep
          · intro x hx
            have hcast : castR ((w : ℤ) • rt'.toFin9 + zRest) = (w : ℝ) • castR rt'.toFin9 + castR zRest := by
              ext c; simp [castR]
            rw [hcast, B_R_add_right, B_R_smul_right, ← T.facetElem_bisector ht hrt']
            have h1 : B_R x (bisectorNormal (T.facetElem t ht) p_A1_1_1_3_5_B2_30) ≤ 0 :=
              hx _ (T.G_ret_mem_iff.mpr ⟨t, ht, rfl⟩)
            have h2 : B_R x (castR zRest) ≤ 0 := hle x hx
            have hwR : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
            nlinarith
          · intro z hz
            have h1 : B_Z z rt'.toFin9 = 0 := hz (t, w) (List.mem_cons_self ..) rt' hrt'
            have h2 : B_Z z zRest = 0 := horth z (fun p hp => hz p (List.mem_cons_of_mem _ hp))
            have hR : B_R (castR z) (castR ((w : ℤ) • rt'.toFin9 + zRest)) = 0 := by
              have hcast : castR ((w : ℤ) • rt'.toFin9 + zRest) = (w : ℝ) • castR rt'.toFin9 + castR zRest := by
                ext c; simp [castR]
              rw [hcast, B_R_add_right, B_R_smul_right, B_R_cast, B_R_cast, h1, h2]
              norm_num
            rw [B_R_cast] at hR; exact_mod_cast hR

private lemma checkPairCertOne_sound (T : VerifiedTables)
    {r j invR : ℕ} (hr : r < 4372) (_hinvR_lt : invR < 4372)
    {mr : SMat9} {r_r invP : SVec9} {negPpi aa : ℕ} {invK : Bool} {cert : PairCert}
    (hmr : T.allMats.get r = some mr) (hrr : T.rTree.get r = some r_r)
    (hnpp : T.negPpairTree.get r = some negPpi) (haa : T.normTree.get r = some aa)
    (hinv : T.invTree.get r = some (invR, invK)) (hinvP : T.ptTree.get invR = some invP)
    (hok : checkPairCertOne T.p_SV T.fp_SV T.ptTree T.rTree T.negPpairTree
             mr (packSVec128 r_r) (SMat9.Q_UA7_M.mulVec invP) negPpi aa j cert = true) :
    ∃ hj : j < 4372,
      ∀ x : Fin 9 → ℝ, onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem r hr) x →
        B_R (applyReal (T.facetElem r hr)⁻¹ x) (bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30) ≤ 0 := by
  unfold checkPairCertOne at hok
  cases hjlt : Nat.blt j 4372 with
  | false => rw [hjlt] at hok; exact Bool.noConfusion hok
  | true =>
    cases hqj : T.ptTree.get j with
    | none => rw [hjlt, hqj] at hok; exact Bool.noConfusion hok
    | some qj =>
      rw [hjlt, hqj] at hok
      have hj : j < 4372 := Nat.blt_eq.mp hjlt
      refine ⟨hj, fun x hx => ?_⟩
      set g := T.facetElem r hr
      have htarget : B_R (applyReal g⁻¹ x) (bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30) =
          B_R x (applyReal g (castR qj.toFin9) - castR p_A1_1_1_3_5_B2_30) := by
        have hbis_j : bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30 = castR qj.toFin9 - castR p_A1_1_1_3_5_B2_30 := by
          rw [bisectorNormal_eq, applyReal_castR, T.facetElem_pt hj hqj, castQ_castVec]
        rw [B_R_applyReal_left, inv_inv, hbis_j, applyReal_sub, B_R_sub_right, B_R_sub_right]
        have hxr : B_R x (applyReal g (castR p_A1_1_1_3_5_B2_30)) = B_R x (castR p_A1_1_1_3_5_B2_30) := by
          have h0 : B_R x (applyReal g (castR p_A1_1_1_3_5_B2_30) - castR p_A1_1_1_3_5_B2_30) = 0 := by
            rw [← bisectorNormal_eq]; exact hx.2
          rw [B_R_sub_right] at h0; linarith
        rw [hxr]
      have hinvP_eq : castR invP.toFin9 = applyReal g⁻¹ (castR p_A1_1_1_3_5_B2_30) := by
        obtain ⟨hinv_lt', hmul⟩ := T.facetElem_inv hr hinv
        have h1 : T.facetElem invR hinv_lt' = g⁻¹ * (if invK then T.J_g else 1) := by
          calc T.facetElem invR hinv_lt' = g⁻¹ * (g * T.facetElem invR hinv_lt') := by rw [← mul_assoc, inv_mul_cancel, one_mul]
            _ = g⁻¹ * (if invK then T.J_g else 1) := by rw [hmul]
        have hKp : applyReal (if invK then T.J_g else 1) (castR p_A1_1_1_3_5_B2_30) = castR p_A1_1_1_3_5_B2_30 := by
          cases invK
          · simp [applyReal_one]
          · have hJp : T.J_g.val (castVec ℚ p_A1_1_1_3_5_B2_30) = castVec ℚ p_A1_1_1_3_5_B2_30 := T.hd2_fix_p (by decide : 1 < 4)
            rw [if_pos rfl, applyReal_castR, hJp, castQ_castVec]
        rw [← castQ_castVec, ← T.facetElem_pt hinv_lt' hinvP, ← applyReal_castR, h1, applyReal_mul, hKp]
      have hvTgt_eq : castR ((mr.mulVec qj).sub T.p_SV).toFin9 = applyReal g (castR qj.toFin9) - castR p_A1_1_1_3_5_B2_30 := by
        rw [SVec9.sub_toFin9, SMat9.mulVec_toFin9, T.hp_SV, T.facetElem_applyReal hr hmr]
        ext c
        simp only [castR, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
        push_cast; rfl
      cases cert with
      | exist t =>
        dsimp only at hok
        cases htlt : Nat.blt t 4372 with
        | false => simp [htlt] at hok
        | true =>
          cases hpt : T.ptTree.get t with
          | none => simp [htlt, hpt] at hok
          | some pt =>
            simp only [htlt, hpt] at hok
            have ht : t < 4372 := Nat.blt_eq.mp htlt
            have heq := SVec9.eq_of_eqv hok
            rw [SMat9.mulVec_toFin9] at heq
            have hgpt : applyReal g (castR qj.toFin9) = castR pt.toFin9 := by
              rw [T.facetElem_applyReal hr hmr]
              ext c
              have hc := congrFun heq c
              simp only [castR, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom] at hc ⊢
              exact_mod_cast hc
            rw [htarget, hgpt]
            have hbis_t : castR pt.toFin9 - castR p_A1_1_1_3_5_B2_30 = bisectorNormal (T.facetElem t ht) p_A1_1_1_3_5_B2_30 := by
              rw [bisectorNormal_eq, applyReal_castR, T.facetElem_pt ht hpt, castQ_castVec]
            rw [hbis_t]
            exact hx.1.2.2 _ (T.G_ret_mem_iff.mpr ⟨t, ht, rfl⟩)
      | exactCap =>
        dsimp only at hok
        cases hnppj : T.negPpairTree.get j with
        | none => simp [hnppj] at hok
        | some negPpj =>
          simp only [hnppj] at hok
          unfold checkPairCapExact at hok; dsimp only at hok
          set invPm := SMat9.Q_UA7_M.mulVec invP
          set zp := invPm.dotPair qj
          cases hlt : Nat.blt (Nat.add zp.1 2) zp.2 with
          | false => simp [hlt] at hok
          | true =>
            simp only [hlt] at hok
            simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, nat_add_eq, nat_sub_eq, nat_mul_eq] at hlt hok
            set negPr := zp.2 - (zp.1 + 2)
            have hnegPr_pos : 0 < negPr := by omega
            have hB_p_gptj : B_R (castR p_A1_1_1_3_5_B2_30) (applyReal g (castR qj.toFin9)) = -((negPr : ℝ) + 2) := by
              rw [B_R_symm, B_R_applyReal_left, ← hinvP_eq, B_R_symm, B_R_cast]
              have hdp : ((zp.1 : ℤ) - (zp.2 : ℤ)) = B_Z invP.toFin9 qj.toFin9 := by
                have h1 := SVec9.dotPair_eq invPm qj
                rw [SMat9.mulVec_toFin9, SMat9.Q_UA7_M_toMatrix] at h1
                rw [B_Z_symm, B_Z, dotProduct_comm]; exact h1
              rw [← hdp]
              have hsum : zp.1 + (negPr + 2) = zp.2 := by omega
              have hsumR : (zp.1 : ℝ) + ((negPr : ℝ) + 2) = (zp.2 : ℝ) := by exact_mod_cast hsum
              push_cast; linarith
            have hlinR : (negPpi : ℝ) + (negPr : ℝ) - (negPpj : ℝ) < 2 * (negPr : ℝ) := by
              have h1 : ((negPpi : ℝ) + (negPr : ℝ)) < (negPpj : ℝ) + 2 * (negPr : ℝ) := by
                exact_mod_cast hok.1
              linarith
            have hquadR : 2 * (aa : ℝ) * (negPr : ℝ) ≤ ((negPpi : ℝ) + (negPr : ℝ) - (negPpj : ℝ)) ^ 2 := by
              have hqnat := hok.2
              by_cases hle : negPpj ≤ negPpi + negPr
              · rw [if_pos hle] at hqnat
                have hcast : ((2 * aa * negPr : ℕ) : ℝ) ≤
                    (((negPpi + negPr - negPpj) * (negPpi + negPr - negPpj) : ℕ) : ℝ) := by
                  exact_mod_cast hqnat
                have hsub : ((negPpi + negPr - negPpj : ℕ) : ℝ) = (negPpi : ℝ) + (negPr : ℝ) - (negPpj : ℝ) := by
                  rw [Nat.cast_sub hle]; push_cast; rfl
                push_cast at hcast
                rw [hsub, ← sq] at hcast
                exact hcast
              · rw [if_neg hle] at hqnat
                have hle' : negPpi + negPr ≤ negPpj := by omega
                have hcast : ((2 * aa * negPr : ℕ) : ℝ) ≤
                    (((negPpj - (negPpi + negPr)) * (negPpj - (negPpi + negPr)) : ℕ) : ℝ) := by
                  exact_mod_cast hqnat
                have hsub : ((negPpj - (negPpi + negPr) : ℕ) : ℝ) = -((negPpi : ℝ) + (negPr : ℝ) - (negPpj : ℝ)) := by
                  rw [Nat.cast_sub hle']; push_cast; ring
                push_cast at hcast
                rw [hsub, ← sq, neg_sq] at hcast
                exact hcast
            exact one_wall_cap_sound T hr hj hqj hnpp haa hnppj hnegPr_pos hB_p_gptj hlinR hquadR hx
      | farkas D muPos muAbs terms =>
        dsimp only at hok
        cases hcond : (Nat.blt 0 D && Nat.blt D B64 && Nat.blt muAbs B64) with
        | false => simp [hcond] at hok
        | true =>
          cases hsP : sumTermsP128 T.rTree 31 (0, 0) terms with
          | none => simp [hcond, hsP] at hok
          | some sP =>
            simp only [hcond, hsP] at hok
            simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
            rcases hcond with ⟨⟨hD0, hD64⟩, hmu64⟩
            obtain ⟨mr', _, _, r_r', _, _, _, _, _, _, _, _, _, hmr', _, hrr', _, _, _, _,
              hmrlt, _, hrrlt, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec hr
            have heq1 : mr' = mr := Option.some.inj (hmr'.symm.trans hmr)
            have heq2 : r_r' = r_r := Option.some.inj (hrr'.symm.trans hrr)
            subst heq1; subst heq2
            obtain ⟨_, _, qj', _, _, _, _, _, _, _, _, _, _, _, hqj', _, _, _, _, _,
              _, hqjlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec hj
            have heq3 : qj' = qj := Option.some.inj (hqj'.symm.trans hqj)
            subst heq3
            obtain ⟨zAdd, hsRep, hsLe, _⟩ := sumTermsP128_sound T terms 31 1 (0, 0) 0 sP PVec.rep_zero hsP
            rw [zero_add] at hsRep
            set vTgt := (mr'.mulVec qj').sub T.p_SV
            have hvTgt_lt := SMat9_mulVec_sub_ltBound hmrlt hqjlt T.hp_lt
            set cP := PVec.sub (PVec.sub (PVec.smul D (packSVec128 vTgt))
                        (PVec.signedSmul muPos muAbs (packSVec128 r_r'))) sP
            set zC : Fin 9 → ℤ := (D : ℤ) • vTgt.toFin9 -
              (if muPos then (muAbs : ℤ) else -(muAbs : ℤ)) • r_r'.toFin9 - zAdd
            have hcRep : PVec.Rep (B64 * (19 * (B16 * B16)) + B64 * B16 + (1 + 31 * (B64 * B16))) cP zC :=
              PVec.rep_sub (PVec.rep_sub (PVec.rep_smul hD64 (PVec.rep_pack hvTgt_lt))
                (PVec.rep_signedSmul muPos hmu64 (PVec.rep_pack hrrlt))) hsRep
            have hB128 : B64 * (19 * (B16 * B16)) + B64 * B16 + (1 + 31 * (B64 * B16)) ≤ B128 := by
              norm_num [B16_eq, B64_eq, B128_eq]
            have hB_zC : B_R x (castR zC) = (D : ℝ) * B_R x (castR vTgt.toFin9) - B_R x (castR zAdd) := by
              have hcast : castR zC = (D : ℝ) • castR vTgt.toFin9 -
                  ((if muPos then (muAbs : ℤ) else -(muAbs : ℤ) : ℤ) : ℝ) • castR r_r'.toFin9 - castR zAdd := by
                ext c; simp only [zC, castR, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl
              rw [hcast, B_R_sub_right, B_R_sub_right, B_R_smul_right, B_R_smul_right,
                ← T.facetElem_bisector hr hrr', hx.2, mul_zero, sub_zero]
            have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
            have hzAdd_le : B_R x (castR zAdd) ≤ 0 := hsLe x hx.1.2.2
            rw [htarget, ← hvTgt_eq]
            cases hz : PVec.isZero cP with
            | true =>
              have h0 : zC = 0 := PVec.eq_zero_of_isZero hcRep hB128 hz
              rw [h0, show castR (0 : Fin 9 → ℤ) = 0 by ext c; simp [castR], B_R_zero_right] at hB_zC
              nlinarith
            | false =>
              simp only [hz] at hok
              simp only [Bool.and_eq_true] at hok
              have hup := PVec.unpack_toFin9 hcRep hB128
              have hcc : B_R (castR zC) (castR zC) ≤ 0 := by
                rw [← hup, B_R_cast]; exact_mod_cast SVec9.B_self_le_zero_of_QLeZero hok.1
              have hcp : B_R (castR zC) (castR p_A1_1_1_3_5_B2_30) < 0 := by
                rw [← hup, B_R_cast, B_Z, ← T.hfp_SV]
                exact_mod_cast SVec9.dot_lt_zero_of_check hok.2
              have hlt := reverse_cauchy_schwarz VerifiedTables.hppR_neg hx.1.1 hx.1.2.1 hcc hcp
              nlinarith

private lemma checkPairCertsAccum_sound (T : VerifiedTables)
    {r invR : ℕ} (hr : r < 4372) (hinvR_lt : invR < 4372)
    {mr : SMat9} {r_r invP : SVec9} {negPpi aa : ℕ} {invK : Bool}
    (hmr : T.allMats.get r = some mr) (hrr : T.rTree.get r = some r_r)
    (hnpp : T.negPpairTree.get r = some negPpi) (haa : T.normTree.get r = some aa)
    (hinv : T.invTree.get r = some (invR, invK)) (hinvP : T.ptTree.get invR = some invP)
    (certs : List (ℕ × PairCert)) (maskAcc maskOut : ℕ)
    (h : checkPairCertsAccum T.p_SV T.fp_SV T.ptTree T.rTree T.negPpairTree
      mr (packSVec128 r_r) (SMat9.Q_UA7_M.mulVec invP) negPpi aa maskAcc certs = some maskOut) :
    ∀ (j : ℕ) (hj : j < 4372),
      Nat.testBit maskOut (1088 * j + 575) = true →
      Nat.testBit maskAcc (1088 * j + 575) = true ∨
      (∀ x : Fin 9 → ℝ, onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem r hr) x →
        B_R (applyReal (T.facetElem r hr)⁻¹ x) (bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30) ≤ 0) := by
  induction certs generalizing maskAcc with
  | nil =>
    simp only [checkPairCertsAccum, Option.some.injEq] at h; subst h
    intro _ _ hbit; exact Or.inl hbit
  | cons hd rest ih =>
    rcases hd with ⟨j0, cert⟩
    unfold checkPairCertsAccum at h
    cases hone : checkPairCertOne T.p_SV T.fp_SV T.ptTree T.rTree T.negPpairTree
        mr (packSVec128 r_r) (SMat9.Q_UA7_M.mulVec invP) negPpi aa j0 cert with
    | false => simp [hone] at h
    | true =>
      simp only [hone] at h
      intro j hj hbit
      rcases ih _ h j hj hbit with hor | hdone
      · rw [nat_lor_eq, Nat.testBit_or, Bool.or_eq_true] at hor
        rcases hor with hacc | hhb
        · exact Or.inl hacc
        · rw [highBit4372_testBit] at hhb
          have heq : j = j0 := by have := of_decide_eq_true hhb; omega
          subst heq
          obtain ⟨_, hproof⟩ := checkPairCertOne_sound T hr hinvR_lt hmr hrr hnpp haa hinv hinvP hone
          exact Or.inr hproof
      · exact Or.inr hdone

private lemma checkPairCertsChunks_sound (T : VerifiedTables)
    {r invR : ℕ} (hr : r < 4372) (hinvR_lt : invR < 4372)
    {mr : SMat9} {r_r invP : SVec9} {negPpi aa : ℕ} {invK : Bool}
    (hmr : T.allMats.get r = some mr) (hrr : T.rTree.get r = some r_r)
    (hnpp : T.negPpairTree.get r = some negPpi) (haa : T.normTree.get r = some aa)
    (hinv : T.invTree.get r = some (invR, invK)) (hinvP : T.ptTree.get invR = some invP)
    (chunks : List (List (ℕ × PairCert))) (maskAcc maskOut : ℕ)
    (h : checkPairCertsChunks T.p_SV T.fp_SV T.ptTree T.rTree T.negPpairTree
      mr (packSVec128 r_r) (SMat9.Q_UA7_M.mulVec invP) negPpi aa maskAcc chunks = some maskOut) :
    ∀ (j : ℕ) (hj : j < 4372),
      Nat.testBit maskOut (1088 * j + 575) = true →
      Nat.testBit maskAcc (1088 * j + 575) = true ∨
      (∀ x : Fin 9 → ℝ, onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem r hr) x →
        B_R (applyReal (T.facetElem r hr)⁻¹ x) (bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30) ≤ 0) := by
  induction chunks generalizing maskAcc with
  | nil =>
    simp only [checkPairCertsChunks, Option.some.injEq] at h; subst h
    intro _ _ hbit; exact Or.inl hbit
  | cons chunk rest ih =>
    unfold checkPairCertsChunks at h
    cases hmid : checkPairCertsAccum T.p_SV T.fp_SV T.ptTree T.rTree T.negPpairTree
        mr (packSVec128 r_r) (SMat9.Q_UA7_M.mulVec invP) negPpi aa maskAcc chunk with
    | none => simp [hmid] at h
    | some mask' =>
      simp only [hmid] at h
      intro j hj hbit
      rcases ih mask' h j hj hbit with hm | hdone
      · exact checkPairCertsAccum_sound T hr hinvR_lt hmr hrr hnpp haa hinv hinvP chunk maskAcc mask' hmid j hj hm
      · exact Or.inr hdone

lemma checkPairingOneRepSIMD_sound (T : VerifiedTables) {k : ℕ}
    {certChunks : List (List (ℕ × PairCert))}
    (h : checkPairingOneRepSIMD T.p_SV T.fp_SV T.allMats T.ptTree T.rTree T.negPpairTree T.normTree T.invTree
           (packTree64 T.ptTree).1 (packTree64 T.ptTree).2 (packNatTree64 T.negPpairTree)
           slotMask4372 oneMask4372 highMask4372 k certChunks = true) :
    ∃ hk : k < 1093,
      ∃ g' ∈ T.G_ret,
        (g'⁻¹ * (T.facetElem (4 * k) (by omega))⁻¹ = 1 ∨
         g'⁻¹ * (T.facetElem (4 * k) (by omega))⁻¹ = T.J_g) ∧
        ∀ x : Fin 9 → ℝ, onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem (4 * k) (by omega)) x →
          onFacet T.G_ret p_A1_1_1_3_5_B2_30 g' (applyReal (T.facetElem (4 * k) (by omega))⁻¹ x) := by
  unfold checkPairingOneRepSIMD at h; dsimp only at h
  cases hklt : Nat.blt k 1093 with
  | false => simp [hklt] at h
  | true =>
    have hk : k < 1093 := Nat.blt_eq.mp hklt
    have hr : 4 * k < 4372 := by omega
    simp only [hklt, nat_mul_eq] at h
    cases hmr : T.allMats.get (4 * k) with | none => simp only [hmr] at h; exact Bool.noConfusion h | some mr =>
    cases hrr : T.rTree.get (4 * k) with | none => simp only [hmr, hrr] at h; exact Bool.noConfusion h | some r_r =>
    cases hnpp : T.negPpairTree.get (4 * k) with | none => simp only [hmr, hrr, hnpp] at h; exact Bool.noConfusion h | some negPpi =>
    cases haa : T.normTree.get (4 * k) with | none => simp only [hmr, hrr, hnpp, haa] at h; exact Bool.noConfusion h | some aa =>
    cases hinv : T.invTree.get (4 * k) with
    | none => simp only [hmr, hrr, hnpp, haa, hinv] at h; exact Bool.noConfusion h
    | some pinv =>
      rcases pinv with ⟨invR, invK⟩
      simp only [hmr, hrr, hnpp, haa, hinv] at h
      cases hinvP : T.ptTree.get invR with
      | none => simp [hinvP] at h
      | some invP =>
        simp only [hinvP] at h
        obtain ⟨hinvR_lt, hmul⟩ := T.facetElem_inv hr hinv
        set g := T.facetElem (4 * k) hr
        set g' := T.facetElem invR hinvR_lt
        have hinv_eq : g'⁻¹ * g⁻¹ = (if invK then T.J_g else 1) := by
          have h1 := congrArg Inv.inv hmul
          rw [_root_.mul_inv_rev] at h1
          cases invK
          · simpa using h1
          · simp only [↓reduceIte] at h1 ⊢
            have hJinv : T.J_g⁻¹ = T.J_g := inv_eq_of_mul_eq_one_right T.hJ_sq
            rwa [hJinv] at h1
        have hinvP_eq : castR invP.toFin9 = applyReal g⁻¹ (castR p_A1_1_1_3_5_B2_30) := by
          have h1 : g' = g⁻¹ * (if invK then T.J_g else 1) := by
            calc g' = g⁻¹ * (g * g') := by rw [← mul_assoc, inv_mul_cancel, one_mul]
              _ = g⁻¹ * (if invK then T.J_g else 1) := by rw [hmul]
          have hKp : applyReal (if invK then T.J_g else 1) (castR p_A1_1_1_3_5_B2_30) = castR p_A1_1_1_3_5_B2_30 := by
            cases invK
            · simp [applyReal_one]
            · have hJp : T.J_g.val (castVec ℚ p_A1_1_1_3_5_B2_30) = castVec ℚ p_A1_1_1_3_5_B2_30 := T.hd2_fix_p (by decide : 1 < 4)
              rw [if_pos rfl, applyReal_castR, hJp, castQ_castVec]
          rw [← castQ_castVec, ← T.facetElem_pt hinvR_lt hinvP, ← applyReal_castR,
            show T.facetElem invR hinvR_lt = g' from rfl, h1, applyReal_mul, hKp]
        cases hchk : checkPairCertsChunks T.p_SV T.fp_SV T.ptTree T.rTree T.negPpairTree
            mr (packSVec128 r_r) (SMat9.Q_UA7_M.mulVec invP) negPpi aa (highBit4372 invR) certChunks with
        | none => rw [hchk] at h; exact Bool.noConfusion h
        | some certMask =>
          rw [hchk] at h; dsimp only at h
          have heq_mask := Nat.beq_eq.mp h
          refine ⟨hk, g', T.G_ret_mem_iff.mpr ⟨invR, hinvR_lt, rfl⟩, ?_, ?_⟩
          · cases invK
            · left; simpa using hinv_eq
            · right; simpa using hinv_eq
          · intro x hx
            have hxx : B_R (applyReal g⁻¹ x) (applyReal g⁻¹ x) < 0 := by
              rw [B_R_applyReal]; exact hx.1.1
            have hxr : B_R x (applyReal g (castR p_A1_1_1_3_5_B2_30)) = B_R x (castR p_A1_1_1_3_5_B2_30) := by
              have h0 : B_R x (applyReal g (castR p_A1_1_1_3_5_B2_30) - castR p_A1_1_1_3_5_B2_30) = 0 := by
                rw [← bisectorNormal_eq]; exact hx.2
              rw [B_R_sub_right] at h0; linarith
            have hxp : B_R (applyReal g⁻¹ x) (castR p_A1_1_1_3_5_B2_30) < 0 := by
              rw [B_R_applyReal_left, inv_inv, hxr]; exact hx.1.2.1
            have hwall_inv : B_R (applyReal g⁻¹ x) (bisectorNormal g' p_A1_1_1_3_5_B2_30) = 0 := by
              have hbis : bisectorNormal g' p_A1_1_1_3_5_B2_30 = applyReal g⁻¹ (castR p_A1_1_1_3_5_B2_30) - castR p_A1_1_1_3_5_B2_30 := by
                rw [bisectorNormal_eq, applyReal_castR, T.facetElem_pt hinvR_lt hinvP, castQ_castVec, hinvP_eq]
              rw [hbis, B_R_sub_right, B_R_applyReal, B_R_applyReal_left, inv_inv, hxr, sub_self]
            refine ⟨⟨hxx, hxp, ?_⟩, hwall_inv⟩
            intro f hf
            rw [T.G_ret_mem_iff] at hf
            rcases hf with ⟨j, hj, rfl⟩
            have hbit := congrArg (fun u => Nat.testBit u (1088 * j + 575)) heq_mask
            dsimp only at hbit
            rw [nat_lor_eq, Nat.testBit_or, highMask4372_testBit] at hbit
            have hdiv : (1088 * j + 575) / 1088 = j := by omega
            have hmod : (1088 * j + 575) % 1088 = 575 := by omega
            rw [hdiv, hmod, decide_eq_true hj, decide_eq_true rfl, Bool.and_true, Bool.or_eq_true] at hbit
            rcases hbit with hcap | hcert
            · -- Certified by SIMD 1-wall cap (`prMask &&& linMask &&& quadMask`)
              rw [nat_land_eq, Nat.testBit_and, nat_land_eq, Nat.testBit_and,
                Bool.and_eq_true, Bool.and_eq_true] at hcap
              rcases hcap with ⟨⟨hpr_bit, hlin_bit⟩, hquad_bit⟩
              let ptP_fn : ℕ → NVec9 := fun t => match T.ptTree.get t with | some v => v.p | none => NVec9.zero
              let ptM_fn : ℕ → NVec9 := fun t => match T.ptTree.get t with | some v => v.m | none => NVec9.zero
              let npp_fn : ℕ → ℕ := fun t => match T.negPpairTree.get t with | some v => v | none => 0
              have hpt_lt : ∀ t < 4372, (ptP_fn t).ltBound B16 = true ∧ (ptM_fn t).ltBound B16 = true := by
                intro t ht
                obtain ⟨_, _, pt, _, _, _, _, _, _, _, _, _, _, _, hpt, _, _, _, _, _,
                  _, hptlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec ht
                simp only [ptP_fn, ptM_fn, hpt]
                exact Bool.and_eq_true _ _ |>.mp hptlt
              have hnpp_lt : ∀ t < 4372, npp_fn t < B16 := by
                intro t ht
                obtain ⟨_, _, _, _, _, npp', _, _, _, _, _, _, _, _, _, _, _, hnpp', _, _,
                  _, _, _, _, _, hnpplt, _, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec ht
                simp only [npp_fn, hnpp']; exact hnpplt
              obtain ⟨_, _, _, _, _, npp_r', aa_r', _, _, _, _, _, _, _, _, _, _, hnpp_r', haa_r', _,
                _, _, _, _, _, hnppr_lt, haar_lt, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec hr
              have heq_npp : npp_r' = negPpi := Option.some.inj (hnpp_r'.symm.trans hnpp)
              have heq_aa : aa_r' = aa := Option.some.inj (haa_r'.symm.trans haa)
              subst heq_npp; subst heq_aa
              obtain ⟨_, _, invP', _, _, _, _, _, _, _, _, _, _, _, hinvP', _, _, _, _, _,
                _, hinvPlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec hinvR_lt
              have heq_invP : invP' = invP := Option.some.inj (hinvP'.symm.trans hinvP)
              subst heq_invP
              set invPm := SMat9.Q_UA7_M.mulVec invP'
              have hinvPm_lt := Bool.and_eq_true _ _ |>.mp (Q_UA7_mulVec_ltBound hinvPlt)
              have hbd : 18 * (B16 * (4 * B16)) ≤ 2 ^ 64 := by norm_num [B16_eq]
              have hpack := packTree64_eq T.ptTree
              have hZp := simd_dot_extract_4372 (by decide : 0 < B16) (by decide : 0 < 4 * B16) hbd
                (fun t ht => (hpt_lt t ht).1) (fun t ht => (hpt_lt t ht).2) hinvPm_lt.1 hinvPm_lt.2
              have hZm := simd_dot_extract_4372 (by decide : 0 < B16) (by decide : 0 < 4 * B16) hbd
                (fun t ht => (hpt_lt t ht).1) (fun t ht => (hpt_lt t ht).2) hinvPm_lt.2 hinvPm_lt.1
              rw [← hpack.1, ← hpack.2] at hZp hZm
              dsimp only at hZp hZm
              rw [nat_mul_eq, nat_mul_eq] at hZp hZm
              set zp : ℕ → ℕ := fun t => (ptP_fn t).dot invPm.p + (ptM_fn t).dot invPm.m
              set zm : ℕ → ℕ := fun t => (ptP_fn t).dot invPm.m + (ptM_fn t).dot invPm.p
              have h72 : 9 * (B16 * (4 * B16)) + 9 * (B16 * (4 * B16)) = 72 * (B16 * B16) := by ring
              have hzp_lt : ∀ t < 4372, zp t < 72 * (B16 * B16) := fun t ht => by
                have h1 := NVec9_dot_lt (by decide) (by decide) (hpt_lt t ht).1 hinvPm_lt.1
                have h2 := NVec9_dot_lt (by decide) (by decide) (hpt_lt t ht).2 hinvPm_lt.2
                rw [← h72]; exact Nat.add_lt_add h1 h2
              have hzm_lt : ∀ t < 4372, zm t < 72 * (B16 * B16) := fun t ht => by
                have h1 := NVec9_dot_lt (by decide) (by decide) (hpt_lt t ht).1 hinvPm_lt.2
                have h2 := NVec9_dot_lt (by decide) (by decide) (hpt_lt t ht).2 hinvPm_lt.1
                rw [← h72]; exact Nat.add_lt_add h1 h2
              have h63_big : 72 * (B16 * B16) + B16 + 3 < 2 ^ 63 := by norm_num [B16_eq]
              have hmul_one : ∀ c : ℕ, c * oneMask4372 = ∑ t ∈ Finset.range 4372, (c * 2 ^ 512) * 2 ^ (1088 * t) :=
                fun c => by rw [oneMask4372_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by rw [mul_assoc]
              -- Decode `prMask`: `zp j + 3 ≤ zm j`
              have hpr : zp j + 3 ≤ zm j := by
                rw [hZp, hZm] at hpr_bit
                simp only [nat_add_eq] at hpr_bit
                rw [hmul_one 3, ← Finset.sum_add_distrib] at hpr_bit
                have hsum : (∑ t ∈ Finset.range 4372, ((zp t * 2 ^ 512) * 2 ^ (1088 * t) + (3 * 2 ^ 512) * 2 ^ (1088 * t))) =
                    ∑ t ∈ Finset.range 4372, ((zp t + 3) * 2 ^ 512) * 2 ^ (1088 * t) :=
                  Finset.sum_congr rfl fun t _ => by rw [← add_mul, ← add_mul]
                have hcmp := simd_cmp64_testBit (l := zm) (r := fun t => zp t + 3)
                  (fun t ht => by have := hzm_lt t ht; omega)
                  (fun t ht => by dsimp only; have := hzp_lt t ht; omega) hj
                dsimp only at hcmp
                rw [nat_add_eq] at hcmp
                rw [hsum, hcmp] at hpr_bit
                exact of_decide_eq_true hpr_bit
              -- Decode `linMask`: `zp j + (npp_r' + 3) ≤ npp_fn j + zm j`
              have hlin_nat : zp j + (npp_r' + 3) ≤ npp_fn j + zm j := by
                rw [hZp, hZm, packNatTree64_eq] at hlin_bit
                simp only [nat_add_eq] at hlin_bit
                rw [hmul_one (npp_r' + 3), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hlin_bit
                have hL : (∑ t ∈ Finset.range 4372, ((npp_fn t * 2 ^ 512) * 2 ^ (1088 * t) + (zm t * 2 ^ 512) * 2 ^ (1088 * t))) =
                    ∑ t ∈ Finset.range 4372, ((npp_fn t + zm t) * 2 ^ 512) * 2 ^ (1088 * t) :=
                  Finset.sum_congr rfl fun t _ => by rw [← add_mul, ← add_mul]
                have hR : (∑ t ∈ Finset.range 4372, ((zp t * 2 ^ 512) * 2 ^ (1088 * t) + ((npp_r' + 3) * 2 ^ 512) * 2 ^ (1088 * t))) =
                    ∑ t ∈ Finset.range 4372, ((zp t + (npp_r' + 3)) * 2 ^ 512) * 2 ^ (1088 * t) :=
                  Finset.sum_congr rfl fun t _ => by rw [← add_mul, ← add_mul]
                have hcmp := simd_cmp64_testBit (l := fun t => npp_fn t + zm t) (r := fun t => zp t + (npp_r' + 3))
                  (fun t ht => by dsimp only; have := hnpp_lt t ht; have := hzm_lt t ht; omega)
                  (fun t ht => by dsimp only; have := hzp_lt t ht; omega) hj
                dsimp only at hcmp
                rw [nat_add_eq] at hcmp
                rw [hL, hR, hcmp] at hlin_bit
                exact of_decide_eq_true hlin_bit
              -- Decode `quadMask` via `capSlopesMaskLoop_sound`
              have hquad : 2 * (aa_r' : ℝ) * ((zm j - zp j - 2 : ℕ) : ℝ) ≤
                  ((npp_r' : ℝ) + ((zm j - zp j - 2 : ℕ) : ℝ) - (npp_fn j : ℝ)) ^ 2 := by
                rw [hZp, hZm, packNatTree64_eq] at hquad_bit
                rcases capSlopesMaskLoop_sound hzp_lt hzm_lt hnpp_lt hnppr_lt haar_lt hj hpr
                    capSlopes 0 capSlopes_bounds hquad_bit with h0 | hok_q
                · simp at h0
                · exact hok_q
              obtain ⟨_, _, ptj, _, _, nppj, _, _, _, _, _, _, _, _, hptj, _, _, hnppj, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec hj
              have hnppj_eq : npp_fn j = nppj := by simp [npp_fn, hnppj]
              rw [hnppj_eq] at hlin_nat hquad
              set negPr := zm j - zp j - 2
              have hnegPr_pos : 0 < negPr := by omega
              have hB_p_gptj : B_R (castR p_A1_1_1_3_5_B2_30) (applyReal g (castR ptj.toFin9)) = -((negPr : ℝ) + 2) := by
                rw [B_R_symm, B_R_applyReal_left, ← hinvP_eq, B_R_symm, B_R_cast]
                have hdp : ((zp j : ℤ) - (zm j : ℤ)) = B_Z invP'.toFin9 ptj.toFin9 := by
                  have h1 := SVec9.dotPair_eq invPm ptj
                  rw [SMat9.mulVec_toFin9, SMat9.Q_UA7_M_toMatrix] at h1
                  have hz1 : zp j = (invPm.dotPair ptj).1 := by
                    simp [zp, ptP_fn, ptM_fn, hptj, SVec9.dotPair]
                    have hc : ∀ a b : NVec9, a.dot b = b.dot a := fun a b => by
                      have := NVec9.dot_eq a b; have := NVec9.dot_eq b a
                      rw [dotProduct_comm] at this; exact_mod_cast (by linarith : (a.dot b : ℤ) = (b.dot a : ℤ))
                    rw [hc ptj.p invPm.p, hc ptj.m invPm.m]
                  have hz2 : zm j = (invPm.dotPair ptj).2 := by
                    simp [zm, ptP_fn, ptM_fn, hptj, SVec9.dotPair]
                    have hc : ∀ a b : NVec9, a.dot b = b.dot a := fun a b => by
                      have := NVec9.dot_eq a b; have := NVec9.dot_eq b a
                      rw [dotProduct_comm] at this; exact_mod_cast (by linarith : (a.dot b : ℤ) = (b.dot a : ℤ))
                    rw [hc ptj.p invPm.m, hc ptj.m invPm.p, add_comm]
                  rw [B_Z_symm, B_Z, dotProduct_comm, hz1, hz2]; exact h1
                rw [← hdp]
                have hsum : zp j + (negPr + 2) = zm j := by omega
                have hsumR : (zp j : ℝ) + ((negPr : ℝ) + 2) = (zm j : ℝ) := by exact_mod_cast hsum
                push_cast; linarith
              have hlinR : (npp_r' : ℝ) + (negPr : ℝ) - (nppj : ℝ) < 2 * (negPr : ℝ) := by
                have h1 : npp_r' + negPr < nppj + 2 * negPr := by omega
                have h1R : (npp_r' : ℝ) + (negPr : ℝ) < (nppj : ℝ) + 2 * (negPr : ℝ) := by exact_mod_cast h1
                linarith
              exact one_wall_cap_sound T hr hj hptj hnpp haa hnppj hnegPr_pos hB_p_gptj hlinR hquad hx
            · -- Certified by explicit cert chunk (or seed `highBit4372 invR`)
              rcases checkPairCertsChunks_sound T hr hinvR_lt hmr hrr hnpp haa hinv hinvP certChunks _ certMask
                  hchk j hj hcert with hseed | hproof
              · rw [highBit4372_testBit] at hseed
                have heq : j = invR := by have := of_decide_eq_true hseed; omega
                subst heq
                exact hwall_inv.le
              · exact hproof x hx

lemma checkPairingsSIMD_sound (T : VerifiedTables)
    {shard : List (ℕ × List (List (ℕ × PairCert)))}
    (h : checkPairingsSIMD T.p_SV T.fp_SV T.allMats T.ptTree T.rTree T.negPpairTree T.normTree T.invTree shard = true) :
    ∀ p ∈ shard, ∃ hk : p.1 < 1093,
      ∃ g' ∈ T.G_ret,
        (g'⁻¹ * (T.facetElem (4 * p.1) (by omega))⁻¹ = 1 ∨
         g'⁻¹ * (T.facetElem (4 * p.1) (by omega))⁻¹ = T.J_g) ∧
        ∀ x : Fin 9 → ℝ, onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem (4 * p.1) (by omega)) x →
          onFacet T.G_ret p_A1_1_1_3_5_B2_30 g' (applyReal (T.facetElem (4 * p.1) (by omega))⁻¹ x) := by
  unfold checkPairingsSIMD at h; dsimp only at h
  induction shard with
  | nil => intro _ hp; cases hp
  | cons hd rest ih =>
    rcases hd with ⟨k, chunks⟩
    unfold checkPairingsLoopSIMD at h
    cases hone : checkPairingOneRepSIMD T.p_SV T.fp_SV T.allMats T.ptTree T.rTree T.negPpairTree T.normTree T.invTree
        (packTree64 T.ptTree).1 (packTree64 T.ptTree).2 (packNatTree64 T.negPpairTree)
        slotMask4372 oneMask4372 highMask4372 k chunks with
    | false => rw [hone] at h; exact Bool.noConfusion h
    | true =>
      rw [hone] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact checkPairingOneRepSIMD_sound T hone
      · exact ih h p hmem

/-! ### 3. Soundness of `checkRidgesSIMD` -/

lemma canonD2Pair_four_mul {k j : ℕ} (hlt : 4 * k < j) :
    canonD2Pair (4 * k) j = (4 * k, j) := by
  have hlt_ord : ∀ a b : ℕ, 4 * k < a → 4 * k < b →
      minPair (4 * k, j) (sortPair a b) = (4 * k, j) := by
    intro a b ha hb
    have hs := sortPair_spec a b
    have h1 : 4 * k < (sortPair a b).1 := by
      rcases hs with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq] <;> assumption
    simp [minPair, Nat.blt_eq.mpr h1]
  have hsame : ∀ a b : ℕ, minPair (a, b) (a, b) = (a, b) := by
    intro a b; unfold minPair
    cases Nat.blt a a <;> cases (Nat.beq a a && Nat.blt b b) <;> rfl
  unfold canonD2Pair; dsimp only
  have hp0 : sortPair (4 * k) j = (4 * k, j) := by
    unfold sortPair; rw [Nat.ble_eq.mpr hlt.le]
  rw [hp0, d2ActIdx_four_mul (by decide : 1 < 4), d2ActIdx_four_mul (by decide : 2 < 4),
    d2ActIdx_four_mul (by decide : 3 < 4)]
  by_cases hj4 : 4 * k + 4 ≤ j
  · have hd : ∀ m < 4, 4 * k < d2ActIdx m j := fun m hm => by
      simp only [d2ActIdx, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]; omega
    have h12 := hlt_ord (4 * k + 1) (d2ActIdx 1 j) (by omega) (hd 1 (by decide))
    rw [h12]
    set p23 := minPair (sortPair (4 * k + 2) (d2ActIdx 2 j)) (sortPair (4 * k + 3) (d2ActIdx 3 j))
    have h23_gt : 4 * k < p23.1 := by
      have ha2 : 4 * k < (sortPair (4 * k + 2) (d2ActIdx 2 j)).1 := by
        rcases sortPair_spec (4 * k + 2) (d2ActIdx 2 j) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
          rw [heq] <;> [omega; exact hd 2 (by decide)]
      have ha3 : 4 * k < (sortPair (4 * k + 3) (d2ActIdx 3 j)).1 := by
        rcases sortPair_spec (4 * k + 3) (d2ActIdx 3 j) with ⟨heq, _⟩ | ⟨heq, _⟩ <;>
          rw [heq] <;> [omega; exact hd 3 (by decide)]
      dsimp only [p23]; unfold minPair
      cases hlt1 : Nat.blt _ _
      · cases h2 : (Nat.beq _ _ && Nat.blt _ _)
        · simpa [hlt1, h2] using ha3
        · simpa [hlt1, h2] using ha2
      · simpa [hlt1] using ha2
    show minPair (4 * k, j) p23 = (4 * k, j)
    unfold minPair
    rw [Nat.blt_eq.mpr h23_gt]
  · have hcases : j = 4 * k + 1 ∨ j = 4 * k + 2 ∨ j = 4 * k + 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hd1 : d2ActIdx 1 (4 * k + 1) = 4 * k := by
        rw [← d2ActIdx_four_mul (by decide : 1 < 4), d2ActIdx_invol (by decide : 1 < 4)]
      have hd2 : d2ActIdx 2 (4 * k + 1) = 4 * k + 3 := by
        rw [← d2ActIdx_four_mul (by decide : 1 < 4), d2ActIdx_comp (by decide) (by decide)]
        exact d2ActIdx_four_mul (by decide : 3 < 4)
      have hd3 : d2ActIdx 3 (4 * k + 1) = 4 * k + 2 := by
        rw [← d2ActIdx_four_mul (by decide : 1 < 4), d2ActIdx_comp (by decide) (by decide)]
        exact d2ActIdx_four_mul (by decide : 2 < 4)
      rw [hd1, hd2, hd3]
      have hs1 : sortPair (4 * k + 1) (4 * k) = (4 * k, 4 * k + 1) := by
        unfold sortPair; rw [show Nat.ble (4 * k + 1) (4 * k) = false by
          cases h : Nat.ble (4 * k + 1) (4 * k) with | false => rfl | true => have := Nat.ble_eq.mp h; omega]
      have hs2 : sortPair (4 * k + 2) (4 * k + 3) = (4 * k + 2, 4 * k + 3) := by
        unfold sortPair; rw [Nat.ble_eq.mpr (by omega)]
      have hs3 : sortPair (4 * k + 3) (4 * k + 2) = (4 * k + 2, 4 * k + 3) := by
        unfold sortPair; rw [show Nat.ble (4 * k + 3) (4 * k + 2) = false by
          cases h : Nat.ble (4 * k + 3) (4 * k + 2) with | false => rfl | true => have := Nat.ble_eq.mp h; omega]
      rw [hs1, hs2, hs3, hsame, hsame]
      simp [minPair, Nat.blt_eq.mpr (by omega : 4 * k < 4 * k + 2)]
    · have hd1 : d2ActIdx 1 (4 * k + 2) = 4 * k + 3 := by
        rw [← d2ActIdx_four_mul (by decide : 2 < 4), d2ActIdx_comp (by decide) (by decide)]
        exact d2ActIdx_four_mul (by decide : 3 < 4)
      have hd2 : d2ActIdx 2 (4 * k + 2) = 4 * k := by
        rw [← d2ActIdx_four_mul (by decide : 2 < 4), d2ActIdx_invol (by decide : 2 < 4)]
      have hd3 : d2ActIdx 3 (4 * k + 2) = 4 * k + 1 := by
        rw [← d2ActIdx_four_mul (by decide : 2 < 4), d2ActIdx_comp (by decide) (by decide)]
        exact d2ActIdx_four_mul (by decide : 1 < 4)
      rw [hd1, hd2, hd3]
      have hs1 : sortPair (4 * k + 1) (4 * k + 3) = (4 * k + 1, 4 * k + 3) := by
        unfold sortPair; rw [Nat.ble_eq.mpr (by omega)]
      have hs2 : sortPair (4 * k + 2) (4 * k) = (4 * k, 4 * k + 2) := by
        unfold sortPair; rw [show Nat.ble (4 * k + 2) (4 * k) = false by
          cases h : Nat.ble (4 * k + 2) (4 * k) with | false => rfl | true => have := Nat.ble_eq.mp h; omega]
      have hs3 : sortPair (4 * k + 3) (4 * k + 1) = (4 * k + 1, 4 * k + 3) := by
        unfold sortPair; rw [show Nat.ble (4 * k + 3) (4 * k + 1) = false by
          cases h : Nat.ble (4 * k + 3) (4 * k + 1) with | false => rfl | true => have := Nat.ble_eq.mp h; omega]
      rw [hs1, hs2, hs3]
      have hm1 : minPair (4 * k, 4 * k + 2) (4 * k + 1, 4 * k + 3) = (4 * k, 4 * k + 2) := by
        simp [minPair, Nat.blt_eq.mpr (by omega : 4 * k < 4 * k + 1)]
      rw [hm1, hsame]
    · have hd1 : d2ActIdx 1 (4 * k + 3) = 4 * k + 2 := by
        rw [← d2ActIdx_four_mul (by decide : 3 < 4), d2ActIdx_comp (by decide) (by decide)]
        exact d2ActIdx_four_mul (by decide : 2 < 4)
      have hd2 : d2ActIdx 2 (4 * k + 3) = 4 * k + 1 := by
        rw [← d2ActIdx_four_mul (by decide : 3 < 4), d2ActIdx_comp (by decide) (by decide)]
        exact d2ActIdx_four_mul (by decide : 1 < 4)
      have hd3 : d2ActIdx 3 (4 * k + 3) = 4 * k := by
        rw [← d2ActIdx_four_mul (by decide : 3 < 4), d2ActIdx_invol (by decide : 3 < 4)]
      rw [hd1, hd2, hd3]
      have hs1 : sortPair (4 * k + 1) (4 * k + 2) = (4 * k + 1, 4 * k + 2) := by
        unfold sortPair; rw [Nat.ble_eq.mpr (by omega)]
      have hs2 : sortPair (4 * k + 2) (4 * k + 1) = (4 * k + 1, 4 * k + 2) := by
        unfold sortPair; rw [show Nat.ble (4 * k + 2) (4 * k + 1) = false by
          cases h : Nat.ble (4 * k + 2) (4 * k + 1) with | false => rfl | true => have := Nat.ble_eq.mp h; omega]
      have hs3 : sortPair (4 * k + 3) (4 * k) = (4 * k, 4 * k + 3) := by
        unfold sortPair; rw [show Nat.ble (4 * k + 3) (4 * k) = false by
          cases h : Nat.ble (4 * k + 3) (4 * k) with | false => rfl | true => have := Nat.ble_eq.mp h; omega]
      rw [hs1, hs2, hs3]
      have hm1 : minPair (4 * k, 4 * k + 3) (4 * k + 1, 4 * k + 2) = (4 * k, 4 * k + 3) := by
        simp [minPair, Nat.blt_eq.mpr (by omega : 4 * k < 4 * k + 1)]
      have hm2 : minPair (4 * k + 1, 4 * k + 2) (4 * k, 4 * k + 3) = (4 * k, 4 * k + 3) := by
        have hf1 : Nat.blt (4 * k + 1) (4 * k) = false := by
          cases h : Nat.blt (4 * k + 1) (4 * k) with | false => rfl | true => have := Nat.blt_eq.mp h; omega
        have hf2 : Nat.beq (4 * k + 1) (4 * k) = false := nat_beq_false_iff.mpr (by omega)
        simp [minPair, hf1, hf2]
      rw [hm1, hm2, hsame]

/-- Classification outcome for a ridge candidate `(i, j)` (`i < j < 4372`). -/
def RidgeProp (T : VerifiedTables) (i j : ℕ) (hi : i < 4372) (hj : j < 4372) : Prop :=
  ¬ posDefGram2 (bisectorNormal (T.facetElem i hi) p_A1_1_1_3_5_B2_30)
                (bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30) ∨
  isGenuineD2 T.genuineAdj i j = true ∨
  (∀ x : Fin 9 → ℝ, inDirichletPoly T.G_ret p_A1_1_1_3_5_B2_30 x →
    B_R x (bisectorNormal (T.facetElem i hi) p_A1_1_1_3_5_B2_30) = 0 →
    B_R x (bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30) = 0 →
    ∃ h ∈ T.G_ret, h ≠ T.facetElem i hi ∧ h ≠ T.facetElem j hj ∧
      B_R x (bisectorNormal h p_A1_1_1_3_5_B2_30) = 0)

private lemma ridgeRatios_bounds :
    ∀ p ∈ ridgeRatios, 0 < p.1 ∧ p.1 ≤ 42 ∧ 0 < p.2 ∧ p.2 ≤ 42 := by
  decide

private lemma amgm_ratio_sq {m n a b gp gm : ℝ} (hm : 0 < m) (hn : 0 < n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : m ^ 2 * a + n ^ 2 * b ≤ 2 * m * n * (gm - gp)) :
    a * b ≤ (gp - gm) ^ 2 := by
  have hamgm : 4 * m ^ 2 * n ^ 2 * a * b ≤ (m ^ 2 * a + n ^ 2 * b) ^ 2 := by
    nlinarith [sq_nonneg (m ^ 2 * a - n ^ 2 * b)]
  have hnn : 0 ≤ m ^ 2 * a + n ^ 2 * b := by positivity
  have hsq : (m ^ 2 * a + n ^ 2 * b) ^ 2 ≤ (2 * m * n * (gm - gp)) ^ 2 := by nlinarith
  have h4pos : 0 < 4 * m ^ 2 * n ^ 2 := by positivity
  nlinarith [show (2 * m * n * (gm - gp)) ^ 2 = 4 * m ^ 2 * n ^ 2 * (gp - gm) ^ 2 by ring]

private lemma ridgeRatioMask_sound {gp gm nm : ℕ → ℕ} {norm_i m n j : ℕ}
    (hgp : ∀ t < 4372, gp t < 18 * (B16 * B16)) (hgm : ∀ t < 4372, gm t < 18 * (B16 * B16))
    (hnm : ∀ t < 4372, nm t < B16) (hnmi : norm_i < B16)
    (hm0 : 0 < m) (hm : m ≤ 42) (hn0 : 0 < n) (hn : n ≤ 42) (hj : j < 4372)
    (hbit : Nat.testBit
      (ridgeRatioMask
        (∑ t ∈ Finset.range 4372, (gp t * 2 ^ 512) * 2 ^ (1088 * t))
        (∑ t ∈ Finset.range 4372, (gm t * 2 ^ 512) * 2 ^ (1088 * t))
        (∑ t ∈ Finset.range 4372, (nm t * 2 ^ 512) * 2 ^ (1088 * t))
        oneMask4372 highMask4372 norm_i m n)
      (1088 * j + 575) = true) :
    (norm_i : ℝ) * (nm j : ℝ) ≤ ((gp j : ℝ) - (gm j : ℝ)) ^ 2 := by
  set c2 := 2 * (m * n)
  have hc2 : c2 ≤ 3528 := by dsimp only [c2]; nlinarith
  have hm2 : m * m ≤ 1764 := by nlinarith
  have hn2 : n * n ≤ 1764 := by nlinarith
  have h63 : 3528 * (18 * (B16 * B16)) + 1764 * B16 + 1764 * B16 < 2 ^ 63 := by
    norm_num [B16_eq]
  have hmul_sum : ∀ (c : ℕ) (f : ℕ → ℕ),
      c * (∑ t ∈ Finset.range 4372, (f t * 2 ^ 512) * 2 ^ (1088 * t)) =
        ∑ t ∈ Finset.range 4372, ((c * f t) * 2 ^ 512) * 2 ^ (1088 * t) := fun c f => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by rw [← mul_assoc, ← mul_assoc]
  have hmul_one : ∀ c : ℕ, c * oneMask4372 = ∑ t ∈ Finset.range 4372, (c * 2 ^ 512) * 2 ^ (1088 * t) :=
    fun c => by rw [oneMask4372_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by rw [mul_assoc]
  unfold ridgeRatioMask at hbit; dsimp only at hbit
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq] at hbit
  rw [hmul_sum, hmul_sum, hmul_one, hmul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hbit
  have hR : (∑ t ∈ Finset.range 4372,
      ((c2 * gp t * 2 ^ 512) * 2 ^ (1088 * t) +
       ((m * m * norm_i * 2 ^ 512) * 2 ^ (1088 * t) + (n * n * nm t * 2 ^ 512) * 2 ^ (1088 * t)))) =
      ∑ t ∈ Finset.range 4372, ((c2 * gp t + (m * m * norm_i + n * n * nm t)) * 2 ^ 512) * 2 ^ (1088 * t) :=
    Finset.sum_congr rfl fun t _ => by rw [← add_mul, ← add_mul, ← add_mul, ← add_mul]
  rw [hR] at hbit
  have hcmp := simd_cmp64_testBit
    (l := fun t => c2 * gm t)
    (r := fun t => c2 * gp t + (m * m * norm_i + n * n * nm t))
    (fun t ht => by
      dsimp only
      have h1 := hgm t ht
      have h2 : c2 * gm t ≤ 3528 * (18 * (B16 * B16)) := Nat.mul_le_mul hc2 h1.le
      omega)
    (fun t ht => by
      dsimp only
      have h1 := hgp t ht; have h2 := hnm t ht
      have h3 : c2 * gp t ≤ 3528 * (18 * (B16 * B16)) := Nat.mul_le_mul hc2 h1.le
      have h4 : m * m * norm_i ≤ 1764 * B16 := Nat.mul_le_mul hm2 hnmi.le
      have h5 : n * n * nm t ≤ 1764 * B16 := Nat.mul_le_mul hn2 h2.le
      omega) hj
  simp only [nat_sub_eq, nat_add_eq] at hcmp
  rw [hcmp] at hbit
  have hnat : c2 * gp j + (m * m * norm_i + n * n * nm j) ≤ c2 * gm j := of_decide_eq_true hbit
  have hR_ineq : 2 * (m : ℝ) * (n : ℝ) * ((gm j : ℝ) - (gp j : ℝ)) ≥
      (m : ℝ) ^ 2 * (norm_i : ℝ) + (n : ℝ) ^ 2 * (nm j : ℝ) := by
    have hcast : ((c2 * gp j + (m * m * norm_i + n * n * nm j) : ℕ) : ℝ) ≤ ((c2 * gm j : ℕ) : ℝ) := by
      exact_mod_cast hnat
    dsimp only [c2] at hcast; push_cast at hcast; linarith
  exact amgm_ratio_sq (by exact_mod_cast hm0) (by exact_mod_cast hn0)
    (Nat.cast_nonneg norm_i) (Nat.cast_nonneg (nm j)) hR_ineq

private lemma ridgeRatiosMaskLoop_sound {gp gm nm : ℕ → ℕ} {norm_i j : ℕ}
    (hgp : ∀ t < 4372, gp t < 18 * (B16 * B16)) (hgm : ∀ t < 4372, gm t < 18 * (B16 * B16))
    (hnm : ∀ t < 4372, nm t < B16) (hnmi : norm_i < B16) (hj : j < 4372)
    (ratios : List (ℕ × ℕ)) (acc : ℕ)
    (hbds : ∀ p ∈ ratios, 0 < p.1 ∧ p.1 ≤ 42 ∧ 0 < p.2 ∧ p.2 ≤ 42)
    (h : Nat.testBit (ridgeRatiosMaskLoop
      (∑ t ∈ Finset.range 4372, (gp t * 2 ^ 512) * 2 ^ (1088 * t))
      (∑ t ∈ Finset.range 4372, (gm t * 2 ^ 512) * 2 ^ (1088 * t))
      (∑ t ∈ Finset.range 4372, (nm t * 2 ^ 512) * 2 ^ (1088 * t))
      oneMask4372 highMask4372 norm_i acc ratios) (1088 * j + 575) = true) :
    Nat.testBit acc (1088 * j + 575) = true ∨
    (norm_i : ℝ) * (nm j : ℝ) ≤ ((gp j : ℝ) - (gm j : ℝ)) ^ 2 := by
  induction ratios generalizing acc with
  | nil => exact Or.inl h
  | cons hd rest ih =>
    rcases hd with ⟨m, n⟩
    unfold ridgeRatiosMaskLoop at h; dsimp only at h
    rcases ih _ (fun p hp => hbds p (List.mem_cons_of_mem _ hp)) h with hor | hnpd
    · rw [nat_lor_eq, Nat.testBit_or, Bool.or_eq_true] at hor
      rcases hor with hacc | hm
      · exact Or.inl hacc
      · obtain ⟨h1, h2, h3, h4⟩ := hbds (m, n) (List.mem_cons_self ..)
        exact Or.inr (ridgeRatioMask_sound hgp hgm hnm hnmi h1 h2 h3 h4 hj hm)
    · exact Or.inr hnpd

private lemma skipMask_testBit_false {i j : ℕ} (hlt : i < j) :
    Nat.testBit (Nat.land (Nat.sub (Nat.shiftLeft 1 (Nat.mul 1088 (Nat.add i 1))) 1) highMask4372)
      (1088 * j + 575) = false := by
  rw [nat_land_eq, Nat.testBit_and, nat_sub_eq, nat_shiftLeft_eq, one_mul, nat_mul_eq, nat_add_eq]
  have hlt_bit : 2 ^ (1088 * (i + 1)) - 1 < 2 ^ (1088 * j + 575) :=
    lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow hlt_bit, Bool.false_and]

private lemma checkKktOrthP128_sound (T : VerifiedTables) {Ba : ℕ} {zP : PVec} {z : Fin 9 → ℤ}
    (hBa : 0 < Ba) (hbd : 18 * (Ba * B16) ≤ B128) (hz : PVec.Rep Ba zP z)
    {act : List (ℕ × ℕ)} (h : checkKktOrthP128 T.rfTree zP act = true) :
    ∀ p ∈ act, ∀ r : SVec9, T.rTree.get p.1 = some r → B_Z z r.toFin9 = 0 := by
  induction act with
  | nil => intro _ hp; cases hp
  | cons hd rest ih =>
    rcases hd with ⟨t, w⟩
    unfold checkKktOrthP128 at h
    cases htlt : Nat.blt t 4372 with
    | false => simp [htlt] at h
    | true =>
      cases hrft : T.rfTree.get t with
      | none => simp [htlt, hrft] at h
      | some rft =>
        simp only [htlt, hrft] at h
        cases hdot : PVec.dotEqZeroRev zP (packSVec128Rev rft) with
        | false => simp [hdot] at h
        | true =>
          simp only [hdot] at h
          intro p hp r hr
          rcases List.mem_cons.mp hp with rfl | hmem
          · have ht : t < 4372 := Nat.blt_eq.mp htlt
            obtain ⟨_, _, _, r', rft', _, _, _, _, _, _, _, _, _, _, hr', hrft', _, _, _,
              _, _, _, hrftlt, _, _, _, _, _, _, hrft_eq, _, _, _, _, _⟩ := T.facet_spec ht
            have heq1 : r' = r := Option.some.inj (hr'.symm.trans hr)
            have heq2 : rft' = rft := Option.some.inj (hrft'.symm.trans hrft)
            subst heq1; subst heq2
            have h0 := PVec.dot_eq_zero_of_check hBa (by decide) hbd hz hrftlt hdot
            rw [hrft_eq] at h0; exact h0
          · exact ih h p hmem r hr

/-- 5-line KKT infeasibility proof: a spacelike/null vector `z` orthogonal to `r_i, r_j` and
all active walls with `B(z, p) < 0` and `z = cp•p + m1•r_i + m2•r_j - s` (`s ≥ 0`-weighted walls)
forces `B(y, y) ≥ 0` for the rescaled point `y = (B(z, p) / B(x, p)) • x`, contradicting `B(y, y) < 0`. -/
private lemma kkt_infeasible_sound {ri rj z s x : Fin 9 → ℝ}
    {cp m1 m2 : ℝ}
    (hz_eq : z = cp • castR p_A1_1_1_3_5_B2_30 + m1 • ri + m2 • rj - s)
    (hzp : B_R z (castR p_A1_1_1_3_5_B2_30) < 0)
    (hzri : B_R z ri = 0) (hzrj : B_R z rj = 0) (hzs : B_R z s = 0)
    (hzz : 0 ≤ B_R z z)
    (hxx : B_R x x < 0) (hxp : B_R x (castR p_A1_1_1_3_5_B2_30) < 0)
    (hxri : B_R x ri = 0) (hxrj : B_R x rj = 0) (hxs : B_R x s ≤ 0) : False := by
  set α : ℝ := B_R z (castR p_A1_1_1_3_5_B2_30) / B_R x (castR p_A1_1_1_3_5_B2_30)
  have hα : 0 < α := div_pos_of_neg_of_neg hzp hxp
  set y : Fin 9 → ℝ := α • x
  have hyy : B_R y y < 0 := by
    dsimp only [y]; rw [B_R_smul_left, B_R_smul_right]; nlinarith [sq_pos_of_pos hα]
  have hyp : B_R y (castR p_A1_1_1_3_5_B2_30) = B_R z (castR p_A1_1_1_3_5_B2_30) := by
    dsimp only [y, α]; rw [B_R_smul_left]; field_simp [hxp.ne]
  have hyri : B_R y ri = 0 := by dsimp only [y]; rw [B_R_smul_left, hxri, mul_zero]
  have hyrj : B_R y rj = 0 := by dsimp only [y]; rw [B_R_smul_left, hxrj, mul_zero]
  have hys : B_R y s ≤ 0 := by dsimp only [y]; rw [B_R_smul_left]; nlinarith
  have horth : B_R (castR p_A1_1_1_3_5_B2_30) (y - z) = 0 := by
    rw [B_R_sub_right, B_R_symm _ y, B_R_symm _ z, hyp, sub_self]
  have hdiff_nn : 0 ≤ B_R (y - z) (y - z) := B_R_nonneg_of_orth_timelike VerifiedTables.hppR_neg horth
  have hcross : B_R (y - z) z = -B_R y s := by
    rw [B_R_sub_left]
    have hyz : B_R y z = cp * B_R z (castR p_A1_1_1_3_5_B2_30) - B_R y s := by
      conv_lhs => arg 2; rw [hz_eq]
      rw [B_R_sub_right, B_R_add_right, B_R_add_right, B_R_smul_right, B_R_smul_right,
        B_R_smul_right, hyp, hyri, hyrj]; ring
    have hzz_exp : B_R z z = cp * B_R z (castR p_A1_1_1_3_5_B2_30) := by
      conv_lhs => arg 2; rw [hz_eq]
      rw [B_R_sub_right, B_R_add_right, B_R_add_right, B_R_smul_right, B_R_smul_right,
        B_R_smul_right, hzri, hzrj, hzs]; ring
    linarith
  have hyy_exp : B_R y y = B_R (y - z) (y - z) + 2 * B_R (y - z) z + B_R z z := by
    rw [B_R_sub_left y z (y - z), B_R_sub_right y y z, B_R_sub_right z y z,
      B_R_sub_left y z z, B_R_symm z y]; ring
  linarith

private lemma sumExtTermsP128_sound (T : VerifiedTables) {i j : ℕ}
    (ext : List (ℕ × ℕ)) (fuel B0 : ℕ) (acc : PVec) (z0 : Fin 9 → ℤ) (sP : PVec)
    (hacc : PVec.Rep B0 acc z0)
    (h : sumExtTermsP128 T.rTree i j fuel acc ext = some sP) :
    ∃ zAdd : Fin 9 → ℤ,
      PVec.Rep (B0 + fuel * (B64 * B16)) sP (z0 + zAdd) ∧
      (∀ x : Fin 9 → ℝ, (∀ h ∈ T.G_ret, B_R x (bisectorNormal h p_A1_1_1_3_5_B2_30) ≤ 0) →
        B_R x (castR zAdd) ≤ 0) ∧
      (ext ≠ [] → ∀ x : Fin 9 → ℝ, (∀ h ∈ T.G_ret, B_R x (bisectorNormal h p_A1_1_1_3_5_B2_30) ≤ 0) →
        B_R x (castR zAdd) = 0 →
        ∃ (t : ℕ) (ht : t < 4372), t ≠ i ∧ t ≠ j ∧
          B_R x (bisectorNormal (T.facetElem t ht) p_A1_1_1_3_5_B2_30) = 0) := by
  induction ext generalizing fuel B0 acc z0 with
  | nil =>
    simp only [sumExtTermsP128, Option.some.injEq] at h; subst h
    have h0 : castR (0 : Fin 9 → ℤ) = 0 := by ext c; simp [castR]
    refine ⟨0, ?_, fun x _ => by rw [h0, B_R_zero_right], fun hne => absurd rfl hne⟩
    rw [add_zero]; exact PVec.rep_mono hacc (Nat.le_add_right _ _)
  | cons hd rest ih =>
    rcases hd with ⟨t, w⟩
    cases fuel with
    | zero => simp [sumExtTermsP128] at h
    | succ fuel' =>
      unfold sumExtTermsP128 at h; dsimp only at h
      cases hcond : (Nat.blt t 4372 && Nat.blt 0 w && Nat.blt w B64 && !Nat.beq t i && !Nat.beq t j) with
      | false => simp [hcond] at h
      | true =>
        cases hrt : T.rTree.get t with
        | none => simp [hcond, hrt] at h
        | some rt =>
          simp only [hcond, hrt] at h
          simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', nat_beq_false_iff] at hcond
          rcases hcond with ⟨⟨⟨⟨ht, hw0⟩, hw64⟩, hti⟩, htj⟩
          obtain ⟨_, _, _, rt', _, _, _, _, _, _, _, _, _, _, _, hrt', _, _, _, _,
            _, _, hrtlt, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec ht
          have heq : rt' = rt := Option.some.inj (hrt'.symm.trans hrt)
          subst heq
          have hstep : PVec.Rep (B0 + B64 * B16) (PVec.add acc (PVec.smul w (packSVec128 rt')))
              (z0 + (w : ℤ) • rt'.toFin9) :=
            PVec.rep_add hacc (PVec.rep_smul hw64 (PVec.rep_pack hrtlt))
          obtain ⟨zRest, hrep, hle, _⟩ := ih fuel' (B0 + B64 * B16) _ _ hstep h
          refine ⟨(w : ℤ) • rt'.toFin9 + zRest, ?_, ?_, ?_⟩
          · have hB : B0 + B64 * B16 + fuel' * (B64 * B16) = B0 + (fuel' + 1) * (B64 * B16) := by ring
            rw [hB, add_assoc] at hrep; exact hrep
          · intro x hx
            have hcast : castR ((w : ℤ) • rt'.toFin9 + zRest) = (w : ℝ) • castR rt'.toFin9 + castR zRest := by
              ext c; simp [castR]
            rw [hcast, B_R_add_right, B_R_smul_right, ← T.facetElem_bisector ht hrt']
            have h1 : B_R x (bisectorNormal (T.facetElem t ht) p_A1_1_1_3_5_B2_30) ≤ 0 :=
              hx _ (T.G_ret_mem_iff.mpr ⟨t, ht, rfl⟩)
            have h2 : B_R x (castR zRest) ≤ 0 := hle x hx
            have hwR : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
            nlinarith
          · intro _ x hx hzero
            have hcast : castR ((w : ℤ) • rt'.toFin9 + zRest) = (w : ℝ) • castR rt'.toFin9 + castR zRest := by
              ext c; simp [castR]
            rw [hcast, B_R_add_right, B_R_smul_right, ← T.facetElem_bisector ht hrt'] at hzero
            have h1 : B_R x (bisectorNormal (T.facetElem t ht) p_A1_1_1_3_5_B2_30) ≤ 0 :=
              hx _ (T.G_ret_mem_iff.mpr ⟨t, ht, rfl⟩)
            have h2 : B_R x (castR zRest) ≤ 0 := hle x hx
            have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw0
            refine ⟨t, ht, hti, htj, by nlinarith⟩

private lemma checkRidgeCertsAccum_sound (T : VerifiedTables) {k : ℕ} (hk : k < 1093)
    {r_i rf_i : SVec9} {norm_i : ℕ} {allGenJs : List ℕ}
    (hri : T.rTree.get (4 * k) = some r_i) (hrfi : T.rfTree.get (4 * k) = some rf_i)
    (hnmi : T.normTree.get (4 * k) = some norm_i) (hgen : T.genuineAdj.get k = some allGenJs)
    (certs : List (ℕ × RidgeCert)) (maskAcc : ℕ) (genJs : List ℕ) (maskOut : ℕ) (genJsOut : List ℕ)
    (hsub : ∀ x ∈ genJs, x ∈ allGenJs)
    (h : checkRidgeCertsAccum (packSVec128 T.p_SV) (packSVec128Rev T.fp_SV) T.rTree T.rfTree T.normTree
      (4 * k) (packSVec128 r_i) (packSVec128Rev rf_i) rf_i norm_i maskAcc genJs certs = some (maskOut, genJsOut)) :
    (∀ x ∈ genJsOut, x ∈ allGenJs) ∧
    (∀ x ∈ genJs, x ∈ genJsOut ∨
      (4 * k < x ∧ ∃ hx : x < 4372,
        posDefGram2 (bisectorNormal (T.facetElem (4 * k) (by omega)) p_A1_1_1_3_5_B2_30)
                    (bisectorNormal (T.facetElem x hx) p_A1_1_1_3_5_B2_30))) ∧
    (∀ (j : ℕ) (hj : j < 4372), 4 * k < j →
      Nat.testBit maskOut (1088 * j + 575) = true →
      Nat.testBit maskAcc (1088 * j + 575) = true ∨ RidgeProp T (4 * k) j (by omega) hj) := by
  induction certs generalizing maskAcc genJs with
  | nil =>
    simp only [checkRidgeCertsAccum, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hsub, fun x hx => Or.inl hx, fun _ _ _ hb => Or.inl hb⟩
  | cons hd rest ih =>
    rcases hd with ⟨j0, cert⟩
    have hi : 4 * k < 4372 := by omega
    unfold checkRidgeCertsAccum at h; dsimp only at h
    cases hcond : (Nat.blt (4 * k) j0 && Nat.blt j0 4372) with
    | false => simp [hcond] at h
    | true =>
      cases hrj : T.rTree.get j0 with
      | none => simp [hcond, hrj] at h
      | some r_j =>
        cases hnmj : T.normTree.get j0 with
        | none => simp [hcond, hrj, hnmj] at h
        | some norm_j =>
          simp only [hcond, hrj, hnmj] at h
          simp only [Bool.and_eq_true, Nat.blt_eq] at hcond
          rcases hcond with ⟨hij, hj0⟩
          obtain ⟨_, _, _, r_i', rf_i', _, nm_i', _, _, _, _, _, _, _, _, hri', hrfi', _, hnmi', _,
            _, _, hri_lt, hrfi_lt, _, _, _, _, _, _, hrfi_eq, _, _, _, _, _⟩ := T.facet_spec hi
          have heq1 : r_i' = r_i := Option.some.inj (hri'.symm.trans hri)
          have heq2 : rf_i' = rf_i := Option.some.inj (hrfi'.symm.trans hrfi)
          have heq3 : nm_i' = norm_i := Option.some.inj (hnmi'.symm.trans hnmi)
          subst heq1; subst heq2; subst heq3
          obtain ⟨_, _, _, r_j', _, _, nm_j', _, _, _, _, _, _, _, _, hrj', _, _, hnmj', _,
            _, _, hrj_lt, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec hj0
          have heq4 : r_j' = r_j := Option.some.inj (hrj'.symm.trans hrj)
          have heq5 : nm_j' = norm_j := Option.some.inj (hnmj'.symm.trans hnmj)
          subst heq4; subst heq5
          obtain ⟨hBi_Z, hnmi_pos⟩ := T.facetElem_B_Z_self hi hri' hnmi'
          obtain ⟨hBj_Z, _⟩ := T.facetElem_B_Z_self hj0 hrj' hnmj'
          have hBi_R : B_R (bisectorNormal (T.facetElem (4 * k) hi) p_A1_1_1_3_5_B2_30)
                           (bisectorNormal (T.facetElem (4 * k) hi) p_A1_1_1_3_5_B2_30) = (nm_i' : ℝ) := by
            rw [T.facetElem_bisector hi hri', B_R_cast, hBi_Z]; norm_cast
          have hBj_R : B_R (bisectorNormal (T.facetElem j0 hj0) p_A1_1_1_3_5_B2_30)
                           (bisectorNormal (T.facetElem j0 hj0) p_A1_1_1_3_5_B2_30) = (nm_j' : ℝ) := by
            rw [T.facetElem_bisector hj0 hrj', B_R_cast, hBj_Z]; norm_cast
          have hBij_R : B_R (bisectorNormal (T.facetElem (4 * k) hi) p_A1_1_1_3_5_B2_30)
                            (bisectorNormal (T.facetElem j0 hj0) p_A1_1_1_3_5_B2_30) =
              ((rf_i'.dotPair r_j').1 : ℝ) - ((rf_i'.dotPair r_j').2 : ℝ) := by
            rw [T.facetElem_bisector hi hri', T.facetElem_bisector hj0 hrj', B_R_cast]
            have h1 := SVec9.dotPair_eq rf_i' r_j'
            rw [hrfi_eq] at h1
            have h2 : B_Z r_i'.toFin9 r_j'.toFin9 = dotProduct (Q_UA7.mulVec r_i'.toFin9) r_j'.toFin9 := by
              rw [B_Z_symm, B_Z, dotProduct_comm]
            rw [h2, ← h1]; push_cast; rfl
          cases cert with
          | genuine =>
            dsimp only at h
            cases genJs with
            | nil => simp at h
            | cons jg restG =>
              dsimp only at h
              set gp := rf_i'.dotPair r_j'
              set gAbs := if Nat.ble gp.2 gp.1 then Nat.sub gp.1 gp.2 else Nat.sub gp.2 gp.1
              cases hchk : (Nat.beq jg j0 && Nat.blt (Nat.mul gAbs gAbs) (Nat.mul nm_i' nm_j')) with
              | false => rw [hchk] at h; dsimp only at h; cases h
              | true =>
                rw [hchk] at h; dsimp only at h
                simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, nat_mul_eq] at hchk
                rcases hchk with ⟨rfl, hpd_nat⟩
                have hpd : posDefGram2 (bisectorNormal (T.facetElem (4 * k) hi) p_A1_1_1_3_5_B2_30)
                                       (bisectorNormal (T.facetElem jg hj0) p_A1_1_1_3_5_B2_30) := by
                  refine ⟨by rw [hBi_R]; exact_mod_cast hnmi_pos, ?_⟩
                  rw [hBi_R, hBj_R, hBij_R]
                  have hltR : ((gAbs : ℝ) ^ 2) < (nm_i' : ℝ) * (nm_j' : ℝ) := by
                    have hcast : ((gAbs * gAbs : ℕ) : ℝ) < ((nm_i' * nm_j' : ℕ) : ℝ) := by exact_mod_cast hpd_nat
                    simpa [sq] using hcast
                  have hsq : ((gp.1 : ℝ) - (gp.2 : ℝ)) ^ 2 = (gAbs : ℝ) ^ 2 := by
                    dsimp only [gAbs]
                    cases hle : Nat.ble gp.2 gp.1 with
                    | true =>
                      rw [if_pos rfl, nat_sub_eq, Nat.cast_sub (Nat.ble_eq.mp hle)]
                    | false =>
                      rw [if_neg Bool.false_ne_true, nat_sub_eq, Nat.cast_sub (nat_ble_false hle).le]
                      ring
                  linarith
                have hjg_mem : jg ∈ allGenJs := hsub jg (List.mem_cons_self ..)
                have hgen_d2 : isGenuineD2 T.genuineAdj (4 * k) jg = true := by
                  simp only [isGenuineD2, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true',
                    nat_beq_false_iff, canonD2Pair_four_mul hij]
                  refine ⟨⟨⟨hi, hj0⟩, by omega⟩, ?_⟩
                  have hmod0 : Nat.mod (4 * k) 4 = 0 := by rw [nat_mod_eq]; omega
                  have hdivk : Nat.div (4 * k) 4 = k := by rw [nat_div_eq]; omega
                  rw [hmod0, hdivk, hgen]
                  exact memNat_iff.mpr hjg_mem
                obtain ⟨ih_sub, ih_gen, ih_mask⟩ := ih _ restG
                  (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) h
                refine ⟨ih_sub, ?_, ?_⟩
                · intro x hx
                  rcases List.mem_cons.mp hx with rfl | hrest
                  · exact Or.inr ⟨hij, hj0, hpd⟩
                  · exact ih_gen x hrest
                · intro j hj hlt_j hbit
                  rcases ih_mask j hj hlt_j hbit with hor | hdone
                  · rw [nat_lor_eq, Nat.testBit_or, Bool.or_eq_true] at hor
                    rcases hor with hacc | hhb
                    · exact Or.inl hacc
                    · rw [highBit4372_testBit] at hhb
                      have heq : j = jg := by have := of_decide_eq_true hhb; omega
                      subst heq; exact Or.inr (Or.inr (Or.inl hgen_d2))
                  · exact Or.inr hdone
          | exactNonPd =>
            dsimp only at h
            set gp := rf_i'.dotPair r_j'
            set gAbs := if Nat.ble gp.2 gp.1 then Nat.sub gp.1 gp.2 else Nat.sub gp.2 gp.1
            cases hchk : Nat.ble (Nat.mul nm_i' nm_j') (Nat.mul gAbs gAbs) with
            | false => rw [hchk] at h; dsimp only at h; cases h
            | true =>
              rw [hchk] at h; dsimp only at h
              simp only [Nat.ble_eq, nat_mul_eq] at hchk
              have hnpd : ¬ posDefGram2 (bisectorNormal (T.facetElem (4 * k) hi) p_A1_1_1_3_5_B2_30)
                                        (bisectorNormal (T.facetElem j0 hj0) p_A1_1_1_3_5_B2_30) := by
                intro hpd
                have hdet := hpd.2
                rw [hBi_R, hBj_R, hBij_R] at hdet
                have hleR : (nm_i' : ℝ) * (nm_j' : ℝ) ≤ (gAbs : ℝ) ^ 2 := by
                  have hcast : ((nm_i' * nm_j' : ℕ) : ℝ) ≤ ((gAbs * gAbs : ℕ) : ℝ) := by exact_mod_cast hchk
                  simpa [sq] using hcast
                have hsq : ((gp.1 : ℝ) - (gp.2 : ℝ)) ^ 2 = (gAbs : ℝ) ^ 2 := by
                  dsimp only [gAbs]
                  cases hle : Nat.ble gp.2 gp.1 with
                  | true => rw [if_pos rfl, nat_sub_eq, Nat.cast_sub (Nat.ble_eq.mp hle)]
                  | false => rw [if_neg Bool.false_ne_true, nat_sub_eq, Nat.cast_sub (nat_ble_false hle).le]; ring
                linarith
              obtain ⟨ih_sub, ih_gen, ih_mask⟩ := ih _ genJs hsub h
              refine ⟨ih_sub, ih_gen, fun j hj hlt_j hbit => ?_⟩
              rcases ih_mask j hj hlt_j hbit with hor | hdone
              · rw [nat_lor_eq, Nat.testBit_or, Bool.or_eq_true] at hor
                rcases hor with hacc | hhb
                · exact Or.inl hacc
                · rw [highBit4372_testBit] at hhb
                  have heq : j = j0 := by have := of_decide_eq_true hhb; omega
                  subst heq; exact Or.inr (Or.inl hnpd)
              · exact Or.inr hdone
          | kkt cpPos cpAbs m1Pos m1Abs m2Pos m2Abs act =>
            dsimp only at h
            cases hbd : (Nat.blt cpAbs B64 && Nat.blt m1Abs B64 && Nat.blt m2Abs B64) with
            | false => simp [hbd] at h
            | true =>
              cases hrfj : T.rfTree.get j0 with
              | none => simp [hbd, hrfj] at h
              | some rf_j =>
                cases hsP : sumTermsP128 T.rTree 31 (0, 0) act with
                | none => simp [hbd, hrfj, hsP] at h
                | some sP =>
                  simp only [hbd, hrfj, hsP] at h
                  set zP := PVec.sub (PVec.add (PVec.add (PVec.signedSmul cpPos cpAbs (packSVec128 T.p_SV))
                                                         (PVec.signedSmul m1Pos m1Abs (packSVec128 r_i')))
                                               (PVec.signedSmul m2Pos m2Abs (packSVec128 r_j'))) sP
                  cases hok : (PVec.dotLtZeroRev zP (packSVec128Rev T.fp_SV) &&
                               PVec.dotEqZeroRev zP (packSVec128Rev rf_i') &&
                               PVec.dotEqZeroRev zP (packSVec128Rev rf_j) &&
                               checkKktOrthP128 T.rfTree zP act &&
                               (unpackSVec128 zP).QGeZero) with
                  | false => simp [hok] at h
                  | true =>
                    simp only [hok] at h
                    simp only [Bool.and_eq_true, Nat.blt_eq] at hbd hok
                    rcases hbd with ⟨⟨hcp64, hm164⟩, hm264⟩
                    rcases hok with ⟨⟨⟨⟨hzfp, hzri⟩, hzrj⟩, hzact⟩, hzz⟩
                    obtain ⟨_, _, _, r_j'', rf_j', _, _, _, _, _, _, _, _, _, _, hrj'', hrfj', _, _, _,
                      _, _, _, hrfj_lt, _, _, _, _, _, _, hrfj_eq, _, _, _, _, _⟩ := T.facet_spec hj0
                    have heq_rj : r_j'' = r_j' := Option.some.inj (hrj''.symm.trans hrj')
                    have heq_rfj : rf_j' = rf_j := Option.some.inj (hrfj'.symm.trans hrfj)
                    subst heq_rj; subst heq_rfj
                    obtain ⟨zAdd, hsRep, hsLe, hsOrth⟩ := sumTermsP128_sound T act 31 1 (0, 0) 0 sP PVec.rep_zero hsP
                    rw [zero_add] at hsRep
                    set cpZ : ℤ := if cpPos then (cpAbs : ℤ) else -(cpAbs : ℤ)
                    set m1Z : ℤ := if m1Pos then (m1Abs : ℤ) else -(m1Abs : ℤ)
                    set m2Z : ℤ := if m2Pos then (m2Abs : ℤ) else -(m2Abs : ℤ)
                    set zZ : Fin 9 → ℤ := cpZ • p_A1_1_1_3_5_B2_30 + m1Z • r_i'.toFin9 + m2Z • r_j''.toFin9 - zAdd
                    set Bz : ℕ := B64 * B16 + B64 * B16 + B64 * B16 + (1 + 31 * (B64 * B16))
                    have hzRep : PVec.Rep Bz zP zZ := by
                      have hpRep := PVec.rep_signedSmul cpPos hcp64 (PVec.rep_pack T.hp_lt)
                      rw [T.hp_SV] at hpRep
                      exact PVec.rep_sub (PVec.rep_add (PVec.rep_add hpRep
                        (PVec.rep_signedSmul m1Pos hm164 (PVec.rep_pack hri_lt)))
                        (PVec.rep_signedSmul m2Pos hm264 (PVec.rep_pack hrj_lt))) hsRep
                    have hBz_pos : 0 < Bz := by dsimp only [Bz]; norm_num [B16_eq, B64_eq]
                    have hBz_128 : Bz ≤ B128 := by dsimp only [Bz]; norm_num [B16_eq, B64_eq, B128_eq]
                    have hBz_dot : 18 * (Bz * B16) ≤ B128 := by dsimp only [Bz]; norm_num [B16_eq, B64_eq, B128_eq]
                    have hzp_R : B_R (castR zZ) (castR p_A1_1_1_3_5_B2_30) < 0 := by
                      rw [B_R_cast, B_Z, ← T.hfp_SV]
                      exact_mod_cast PVec.dot_lt_zero_of_check hBz_pos (by decide) hBz_dot hzRep T.hfp_lt hzfp
                    have hzri_R : B_R (castR zZ) (bisectorNormal (T.facetElem (4 * k) hi) p_A1_1_1_3_5_B2_30) = 0 := by
                      rw [T.facetElem_bisector hi hri', B_R_cast, B_Z, ← hrfi_eq]
                      exact_mod_cast PVec.dot_eq_zero_of_check hBz_pos (by decide) hBz_dot hzRep hrfi_lt hzri
                    have hzrj_R : B_R (castR zZ) (bisectorNormal (T.facetElem j0 hj0) p_A1_1_1_3_5_B2_30) = 0 := by
                      rw [T.facetElem_bisector hj0 hrj'', B_R_cast, B_Z, ← hrfj_eq]
                      exact_mod_cast PVec.dot_eq_zero_of_check hBz_pos (by decide) hBz_dot hzRep hrfj_lt hzrj
                    have hzs_R : B_R (castR zZ) (castR zAdd) = 0 := by
                      rw [B_R_cast]
                      exact_mod_cast hsOrth zZ (checkKktOrthP128_sound T hBz_pos hBz_dot hzRep hzact)
                    have hzz_R : 0 ≤ B_R (castR zZ) (castR zZ) := by
                      rw [← PVec.unpack_toFin9 hzRep hBz_128, B_R_cast]
                      exact_mod_cast SVec9.B_self_ge_zero_of_QGeZero hzz
                    have hz_eq_R : castR zZ = (cpZ : ℝ) • castR p_A1_1_1_3_5_B2_30 +
                        (m1Z : ℝ) • bisectorNormal (T.facetElem (4 * k) hi) p_A1_1_1_3_5_B2_30 +
                        (m2Z : ℝ) • bisectorNormal (T.facetElem j0 hj0) p_A1_1_1_3_5_B2_30 - castR zAdd := by
                      rw [T.facetElem_bisector hi hri', T.facetElem_bisector hj0 hrj'']
                      ext c; simp only [zZ, castR, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                      push_cast; rfl
                    have hforce : ∀ x : Fin 9 → ℝ, inDirichletPoly T.G_ret p_A1_1_1_3_5_B2_30 x →
                        B_R x (bisectorNormal (T.facetElem (4 * k) hi) p_A1_1_1_3_5_B2_30) = 0 →
                        B_R x (bisectorNormal (T.facetElem j0 hj0) p_A1_1_1_3_5_B2_30) = 0 →
                        ∃ h ∈ T.G_ret, h ≠ T.facetElem (4 * k) hi ∧ h ≠ T.facetElem j0 hj0 ∧
                          B_R x (bisectorNormal h p_A1_1_1_3_5_B2_30) = 0 := fun x hx hxi hxj =>
                      False.elim (kkt_infeasible_sound hz_eq_R hzp_R hzri_R hzrj_R hzs_R hzz_R
                        hx.1 hx.2.1 hxi hxj (hsLe x hx.2.2))
                    obtain ⟨ih_sub, ih_gen, ih_mask⟩ := ih _ genJs hsub h
                    refine ⟨ih_sub, ih_gen, fun j hj hlt_j hbit => ?_⟩
                    rcases ih_mask j hj hlt_j hbit with hor | hdone
                    · rw [nat_lor_eq, Nat.testBit_or, Bool.or_eq_true] at hor
                      rcases hor with hacc | hhb
                      · exact Or.inl hacc
                      · rw [highBit4372_testBit] at hhb
                        have heq : j = j0 := by have := of_decide_eq_true hhb; omega
                        subst heq; exact Or.inr (Or.inr (Or.inr hforce))
                    · exact Or.inr hdone
          | farkas m1Pos m1Abs m2Pos m2Abs ext =>
            dsimp only at h
            cases ext with
            | nil => simp at h
            | cons e0 restE =>
              dsimp only at h
              cases hbd : (Nat.blt m1Abs B64 && Nat.blt m2Abs B64) with
              | false => simp [hbd] at h
              | true =>
                cases hsP : sumExtTermsP128 T.rTree (4 * k) j0 31 (0, 0) (e0 :: restE) with
                | none => simp [hbd, hsP] at h
                | some sP =>
                  simp only [hbd, hsP] at h
                  set vP := PVec.add (PVec.add (PVec.signedSmul m1Pos m1Abs (packSVec128 r_i'))
                                               (PVec.signedSmul m2Pos m2Abs (packSVec128 r_j'))) sP
                  cases hzero : PVec.isZero vP with
                  | false => simp [hzero] at h
                  | true =>
                    simp only [hzero] at h
                    simp only [Bool.and_eq_true, Nat.blt_eq] at hbd
                    rcases hbd with ⟨hm164, hm264⟩
                    obtain ⟨zAdd, hsRep, _, hsForce⟩ := sumExtTermsP128_sound T (e0 :: restE) 31 1 (0, 0) 0 sP
                      PVec.rep_zero hsP
                    rw [zero_add] at hsRep
                    set m1Z : ℤ := if m1Pos then (m1Abs : ℤ) else -(m1Abs : ℤ)
                    set m2Z : ℤ := if m2Pos then (m2Abs : ℤ) else -(m2Abs : ℤ)
                    set vZ : Fin 9 → ℤ := m1Z • r_i'.toFin9 + m2Z • r_j'.toFin9 + zAdd
                    have hvRep : PVec.Rep (B64 * B16 + B64 * B16 + (1 + 31 * (B64 * B16))) vP vZ :=
                      PVec.rep_add (PVec.rep_add
                        (PVec.rep_signedSmul m1Pos hm164 (PVec.rep_pack hri_lt))
                        (PVec.rep_signedSmul m2Pos hm264 (PVec.rep_pack hrj_lt))) hsRep
                    have hB128 : B64 * B16 + B64 * B16 + (1 + 31 * (B64 * B16)) ≤ B128 := by
                      norm_num [B16_eq, B64_eq, B128_eq]
                    have hv0 : vZ = 0 := PVec.eq_zero_of_isZero hvRep hB128 hzero
                    have hforce : ∀ x : Fin 9 → ℝ, inDirichletPoly T.G_ret p_A1_1_1_3_5_B2_30 x →
                        B_R x (bisectorNormal (T.facetElem (4 * k) hi) p_A1_1_1_3_5_B2_30) = 0 →
                        B_R x (bisectorNormal (T.facetElem j0 hj0) p_A1_1_1_3_5_B2_30) = 0 →
                        ∃ h ∈ T.G_ret, h ≠ T.facetElem (4 * k) hi ∧ h ≠ T.facetElem j0 hj0 ∧
                          B_R x (bisectorNormal h p_A1_1_1_3_5_B2_30) = 0 := by
                      intro x hx hxi hxj
                      have hzAdd0 : B_R x (castR zAdd) = 0 := by
                        have hcast : (m1Z : ℝ) • bisectorNormal (T.facetElem (4 * k) hi) p_A1_1_1_3_5_B2_30 +
                            (m2Z : ℝ) • bisectorNormal (T.facetElem j0 hj0) p_A1_1_1_3_5_B2_30 + castR zAdd = 0 := by
                          rw [T.facetElem_bisector hi hri', T.facetElem_bisector hj0 hrj']
                          ext c
                          have hc := congrFun hv0 c
                          simp only [vZ, castR, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc ⊢
                          exact_mod_cast hc
                        have h0 := congrArg (B_R x) hcast
                        rw [B_R_add_right, B_R_add_right, B_R_smul_right, B_R_smul_right, hxi, hxj,
                          B_R_zero_right] at h0
                        linarith
                      obtain ⟨t, ht, hti, htj, hxt⟩ := hsForce (List.cons_ne_nil _ _) x hx.2.2 hzAdd0
                      exact ⟨T.facetElem t ht, T.G_ret_mem_iff.mpr ⟨t, ht, rfl⟩,
                        T.facetElem_inj ht hi hti, T.facetElem_inj ht hj0 htj, hxt⟩
                    obtain ⟨ih_sub, ih_gen, ih_mask⟩ := ih _ genJs hsub h
                    refine ⟨ih_sub, ih_gen, fun j hj hlt_j hbit => ?_⟩
                    rcases ih_mask j hj hlt_j hbit with hor | hdone
                    · rw [nat_lor_eq, Nat.testBit_or, Bool.or_eq_true] at hor
                      rcases hor with hacc | hhb
                      · exact Or.inl hacc
                      · rw [highBit4372_testBit] at hhb
                        have heq : j = j0 := by have := of_decide_eq_true hhb; omega
                        subst heq; exact Or.inr (Or.inr (Or.inr hforce))
                    · exact Or.inr hdone

private lemma checkRidgeCertsChunks_sound (T : VerifiedTables) {k : ℕ} (hk : k < 1093)
    {r_i rf_i : SVec9} {norm_i : ℕ} {allGenJs : List ℕ}
    (hri : T.rTree.get (4 * k) = some r_i) (hrfi : T.rfTree.get (4 * k) = some rf_i)
    (hnmi : T.normTree.get (4 * k) = some norm_i) (hgen : T.genuineAdj.get k = some allGenJs)
    (chunks : List (List (ℕ × RidgeCert))) (maskAcc : ℕ) (genJs : List ℕ) (maskOut : ℕ)
    (hsub : ∀ x ∈ genJs, x ∈ allGenJs)
    (h : checkRidgeCertsChunks (packSVec128 T.p_SV) (packSVec128Rev T.fp_SV) T.rTree T.rfTree T.normTree
      (4 * k) (packSVec128 r_i) (packSVec128Rev rf_i) rf_i norm_i maskAcc genJs chunks = some maskOut) :
    (∀ x ∈ genJs,
      4 * k < x ∧ ∃ hx : x < 4372,
        posDefGram2 (bisectorNormal (T.facetElem (4 * k) (by omega)) p_A1_1_1_3_5_B2_30)
                    (bisectorNormal (T.facetElem x hx) p_A1_1_1_3_5_B2_30)) ∧
    (∀ (j : ℕ) (hj : j < 4372), 4 * k < j →
      Nat.testBit maskOut (1088 * j + 575) = true →
      Nat.testBit maskAcc (1088 * j + 575) = true ∨ RidgeProp T (4 * k) j (by omega) hj) := by
  induction chunks generalizing maskAcc genJs with
  | nil =>
    unfold checkRidgeCertsChunks at h
    cases genJs with
    | nil =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨fun _ hx => (by cases hx), fun _ _ _ hb => Or.inl hb⟩
    | cons _ _ => simp at h
  | cons chunk rest ih =>
    unfold checkRidgeCertsChunks at h
    cases hmid : checkRidgeCertsAccum (packSVec128 T.p_SV) (packSVec128Rev T.fp_SV) T.rTree T.rfTree T.normTree
        (4 * k) (packSVec128 r_i) (packSVec128Rev rf_i) rf_i norm_i maskAcc genJs chunk with
    | none => simp [hmid] at h
    | some pair =>
      rcases pair with ⟨mask', genJs'⟩
      simp only [hmid] at h
      obtain ⟨hsub', hgen_step, hmask_step⟩ :=
        checkRidgeCertsAccum_sound T hk hri hrfi hnmi hgen chunk maskAcc genJs mask' genJs' hsub hmid
      obtain ⟨hgen_rest, hmask_rest⟩ := ih mask' genJs' hsub' h
      refine ⟨fun x hx => ?_, fun j hj hlt hbit => ?_⟩
      · rcases hgen_step x hx with h' | hdone
        · exact hgen_rest x h'
        · exact hdone
      · rcases hmask_rest j hj hlt hbit with hm | hdone
        · exact hmask_step j hj hlt hm
        · exact Or.inr hdone

lemma checkRidgeOneRepSIMD_sound (T : VerifiedTables) {k : ℕ}
    {certChunks : List (List (ℕ × RidgeCert))}
    (h : checkRidgeOneRepSIMD (packSVec128 T.p_SV) (packSVec128Rev T.fp_SV) T.rTree T.rfTree T.normTree
           T.genuineAdj (packTree64 T.rTree).1 (packTree64 T.rTree).2 (packNatTree64 T.normTree)
           slotMask4372 oneMask4372 highMask4372 k certChunks = true) :
    ∃ hk : k < 1093,
      (∃ genJs, T.genuineAdj.get k = some genJs ∧
        ∀ x ∈ genJs, 4 * k < x ∧ ∃ hx : x < 4372,
          posDefGram2 (bisectorNormal (T.facetElem (4 * k) (by omega)) p_A1_1_1_3_5_B2_30)
                      (bisectorNormal (T.facetElem x hx) p_A1_1_1_3_5_B2_30)) ∧
      (∀ (j : ℕ) (hj : j < 4372), 4 * k < j → RidgeProp T (4 * k) j (by omega) hj) := by
  unfold checkRidgeOneRepSIMD at h; dsimp only at h
  cases hklt : Nat.blt k 1093 with
  | false => simp [hklt] at h
  | true =>
    have hk : k < 1093 := Nat.blt_eq.mp hklt
    have hi : 4 * k < 4372 := by omega
    simp only [hklt, nat_mul_eq] at h
    cases hri : T.rTree.get (4 * k) with | none => simp only [hri] at h; exact Bool.noConfusion h | some r_i =>
    cases hrfi : T.rfTree.get (4 * k) with | none => simp only [hri, hrfi] at h; exact Bool.noConfusion h | some rf_i =>
    cases hnmi : T.normTree.get (4 * k) with | none => simp only [hri, hrfi, hnmi] at h; exact Bool.noConfusion h | some norm_i =>
    cases hgen : T.genuineAdj.get k with | none => simp only [hri, hrfi, hnmi, hgen] at h; exact Bool.noConfusion h | some genJs =>
    simp only [hri, hrfi, hnmi, hgen] at h
    cases hchk : checkRidgeCertsChunks (packSVec128 T.p_SV) (packSVec128Rev T.fp_SV) T.rTree T.rfTree T.normTree
        (4 * k) (packSVec128 r_i) (packSVec128Rev rf_i) rf_i norm_i 0 genJs certChunks with
    | none => simp only [hchk] at h; exact Bool.noConfusion h
    | some certMask =>
      simp only [hchk] at h
      have heq_mask := Nat.beq_eq.mp h
      obtain ⟨hgen_ok, hmask_ok⟩ := checkRidgeCertsChunks_sound T hk hri hrfi hnmi hgen certChunks 0 genJs certMask
        (fun _ hx => hx) hchk
      refine ⟨hk, ⟨genJs, rfl, hgen_ok⟩, fun j hj hlt => ?_⟩
      have hbit := congrArg (fun u => Nat.testBit u (1088 * j + 575)) heq_mask
      dsimp only at hbit
      have hskip : Nat.testBit (Nat.land (Nat.sub (Nat.shiftLeft 1 (1088 * Nat.add (4 * k) 1)) 1) highMask4372)
          (1088 * j + 575) = false := by
        rw [← nat_mul_eq]; exact skipMask_testBit_false hlt
      rw [nat_lor_eq, Nat.testBit_or, nat_lor_eq, Nat.testBit_or, hskip,
        Bool.false_or, highMask4372_testBit] at hbit
      have hdiv : (1088 * j + 575) / 1088 = j := by omega
      have hmod : (1088 * j + 575) % 1088 = 575 := by omega
      rw [hdiv, hmod, decide_eq_true hj, decide_eq_true rfl, Bool.and_true, Bool.or_eq_true] at hbit
      rcases hbit with hnpd_bit | hcert_bit
      · -- Certified non-posDef by AM-GM ratio SIMD mask!
        let rP_fn : ℕ → NVec9 := fun t => match T.rTree.get t with | some v => v.p | none => NVec9.zero
        let rM_fn : ℕ → NVec9 := fun t => match T.rTree.get t with | some v => v.m | none => NVec9.zero
        let nm_fn : ℕ → ℕ := fun t => match T.normTree.get t with | some v => v | none => 0
        have hr_lt : ∀ t < 4372, (rP_fn t).ltBound B16 = true ∧ (rM_fn t).ltBound B16 = true := by
          intro t ht
          obtain ⟨_, _, _, r', _, _, _, _, _, _, _, _, _, _, _, hr', _, _, _, _,
            _, _, hrlt, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec ht
          simp only [rP_fn, rM_fn, hr']; exact Bool.and_eq_true _ _ |>.mp hrlt
        have hnm_lt : ∀ t < 4372, nm_fn t < B16 := by
          intro t ht
          obtain ⟨_, _, _, _, _, _, nm', _, _, _, _, _, _, _, _, _, _, _, hnm', _,
            _, _, _, _, _, _, hnmlt, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec ht
          simp only [nm_fn, hnm']; exact hnmlt
        obtain ⟨_, _, _, r_i', rf_i', _, nm_i', _, _, _, _, _, _, _, _, hri', hrfi', _, hnmi', _,
          _, _, _, hrfi_lt, _, _, hnmi_lt, _, _, _, hrfi_eq, _, _, _, _, _⟩ := T.facet_spec hi
        have heq1 : r_i' = r_i := Option.some.inj (hri'.symm.trans hri)
        have heq2 : rf_i' = rf_i := Option.some.inj (hrfi'.symm.trans hrfi)
        have heq3 : nm_i' = norm_i := Option.some.inj (hnmi'.symm.trans hnmi)
        subst heq1; subst heq2; subst heq3
        have hrfi_pm := Bool.and_eq_true _ _ |>.mp hrfi_lt
        have hbd : 18 * (B16 * B16) ≤ 2 ^ 64 := by norm_num [B16_eq]
        have hpack := packTree64_eq T.rTree
        have hGp := simd_dot_extract_4372 (by decide : 0 < B16) (by decide : 0 < B16) hbd
          (fun t ht => (hr_lt t ht).1) (fun t ht => (hr_lt t ht).2) hrfi_pm.1 hrfi_pm.2
        have hGm := simd_dot_extract_4372 (by decide : 0 < B16) (by decide : 0 < B16) hbd
          (fun t ht => (hr_lt t ht).1) (fun t ht => (hr_lt t ht).2) hrfi_pm.2 hrfi_pm.1
        rw [← hpack.1, ← hpack.2] at hGp hGm
        dsimp only at hGp hGm
        rw [nat_mul_eq, nat_mul_eq] at hGp hGm
        set gp : ℕ → ℕ := fun t => (rP_fn t).dot rf_i'.p + (rM_fn t).dot rf_i'.m
        set gm : ℕ → ℕ := fun t => (rP_fn t).dot rf_i'.m + (rM_fn t).dot rf_i'.p
        have hgp_lt : ∀ t < 4372, gp t < 18 * (B16 * B16) := fun t ht => by
          have h1 := NVec9_dot_lt (by decide) (by decide) (hr_lt t ht).1 hrfi_pm.1
          have h2 := NVec9_dot_lt (by decide) (by decide) (hr_lt t ht).2 hrfi_pm.2
          dsimp only [gp]; omega
        have hgm_lt : ∀ t < 4372, gm t < 18 * (B16 * B16) := fun t ht => by
          have h1 := NVec9_dot_lt (by decide) (by decide) (hr_lt t ht).1 hrfi_pm.2
          have h2 := NVec9_dot_lt (by decide) (by decide) (hr_lt t ht).2 hrfi_pm.1
          dsimp only [gm]; omega
        rw [hGp, hGm, packNatTree64_eq] at hnpd_bit
        rcases ridgeRatiosMaskLoop_sound hgp_lt hgm_lt hnm_lt hnmi_lt hj ridgeRatios 0 ridgeRatios_bounds
            hnpd_bit with h0 | hineq
        · simp at h0
        · left
          intro hpd
          obtain ⟨_, _, _, r_j, _, _, nm_j, _, _, _, _, _, _, _, _, hrj, _, _, hnmj, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := T.facet_spec hj
          obtain ⟨hBi_Z, _⟩ := T.facetElem_B_Z_self hi hri' hnmi'
          obtain ⟨hBj_Z, _⟩ := T.facetElem_B_Z_self hj hrj hnmj
          have hBi_R : B_R (bisectorNormal (T.facetElem (4 * k) hi) p_A1_1_1_3_5_B2_30)
                           (bisectorNormal (T.facetElem (4 * k) hi) p_A1_1_1_3_5_B2_30) = (nm_i' : ℝ) := by
            rw [T.facetElem_bisector hi hri', B_R_cast, hBi_Z, Int.cast_natCast]
          have hBj_R : B_R (bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30)
                           (bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30) = (nm_j : ℝ) := by
            rw [T.facetElem_bisector hj hrj, B_R_cast, hBj_Z, Int.cast_natCast]
          have hBij_R : B_R (bisectorNormal (T.facetElem (4 * k) hi) p_A1_1_1_3_5_B2_30)
                            (bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30) = (gp j : ℝ) - (gm j : ℝ) := by
            rw [T.facetElem_bisector hi hri', T.facetElem_bisector hj hrj, B_R_cast]
            have h1 := SVec9.dotPair_eq r_j rf_i'
            rw [hrfi_eq] at h1
            have h2 : B_Z r_i'.toFin9 r_j.toFin9 = dotProduct r_j.toFin9 (Q_UA7.mulVec r_i'.toFin9) := by
              rw [B_Z_symm, B_Z]
            have hgpj : gp j = (r_j.dotPair rf_i').1 := by simp [gp, rP_fn, rM_fn, hrj, SVec9.dotPair]
            have hgmj : gm j = (r_j.dotPair rf_i').2 := by simp [gm, rP_fn, rM_fn, hrj, SVec9.dotPair]
            rw [h2, ← h1, ← hgpj, ← hgmj]; push_cast; rfl
          have hnmj_eq : nm_fn j = nm_j := by simp [nm_fn, hnmj]
          rw [hnmj_eq] at hineq
          have hdet := hpd.2
          rw [hBi_R, hBj_R, hBij_R] at hdet
          linarith
      · rcases hmask_ok j hj hlt hcert_bit with h0 | hdone
        · simp at h0
        · exact hdone

lemma checkRidgesSIMD_sound (T : VerifiedTables)
    {shard : List (ℕ × List (List (ℕ × RidgeCert)))}
    (h : checkRidgesSIMD T.p_SV T.fp_SV T.rTree T.rfTree T.normTree T.genuineAdj shard = true) :
    ∀ p ∈ shard, ∃ hk : p.1 < 1093,
      (∃ genJs, T.genuineAdj.get p.1 = some genJs ∧
        ∀ x ∈ genJs, 4 * p.1 < x ∧ ∃ hx : x < 4372,
          posDefGram2 (bisectorNormal (T.facetElem (4 * p.1) (by omega)) p_A1_1_1_3_5_B2_30)
                      (bisectorNormal (T.facetElem x hx) p_A1_1_1_3_5_B2_30)) ∧
      (∀ (j : ℕ) (hj : j < 4372), 4 * p.1 < j → RidgeProp T (4 * p.1) j (by omega) hj) := by
  unfold checkRidgesSIMD at h; dsimp only at h
  induction shard with
  | nil => intro _ hp; cases hp
  | cons hd rest ih =>
    rcases hd with ⟨k, chunks⟩
    unfold checkRidgesLoopSIMD at h
    cases hone : checkRidgeOneRepSIMD (packSVec128 T.p_SV) (packSVec128Rev T.fp_SV) T.rTree T.rfTree T.normTree
        T.genuineAdj (packTree64 T.rTree).1 (packTree64 T.rTree).2 (packNatTree64 T.normTree)
        slotMask4372 oneMask4372 highMask4372 k chunks with
    | false => simp [hone] at h
    | true =>
      simp only [hone] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact checkRidgeOneRepSIMD_sound T hone
      · exact ih h p hmem

/-! ### 4. Soundness of `checkCyclesRange`, `checkCycleCoverageShard` & Certificate Assembly -/

/-- Genuine ridge predicate for `A1.1.1.3.5_B2.30`: `(g₁, g₂)` corresponds to a `D_2`-orbit pair in `genuineAdj`. -/
def isGenuineRidgeOf (T : VerifiedTables) (g₁ g₂ : IntOrthGroup G_UA7) : Prop :=
  ∃ (i j : ℕ) (hi : i < 4372) (hj : j < 4372),
    g₁ = T.facetElem i hi ∧ g₂ = T.facetElem j hj ∧ isGenuineD2 T.genuineAdj i j = true

/-- Lift rep-level side-pairing inclusions to every active facet `i < 4372`. -/
lemma all_facets_inDirichletPoly (T : VerifiedTables)
    (hPairAll : ∀ (k : ℕ) (hk : k < 1093),
      ∃ g' ∈ T.G_ret,
        (g'⁻¹ * (T.facetElem (4 * k) (by omega))⁻¹ = 1 ∨
         g'⁻¹ * (T.facetElem (4 * k) (by omega))⁻¹ = T.J_g) ∧
        ∀ x : Fin 9 → ℝ, onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem (4 * k) (by omega)) x →
          onFacet T.G_ret p_A1_1_1_3_5_B2_30 g' (applyReal (T.facetElem (4 * k) (by omega))⁻¹ x))
    {i : ℕ} (hi : i < 4372) {x : Fin 9 → ℝ}
    (hx : onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem i hi) x) :
    inDirichletPoly T.G_ret p_A1_1_1_3_5_B2_30 (applyReal (T.facetElem i hi)⁻¹ x) := by
  set k := i / 4
  set m := i % 4
  have hk : k < 1093 := by omega
  have hm : m < 4 := Nat.mod_lt i (by decide)
  have h4k : 4 * k < 4372 := by omega
  set d := d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m
  have hfi : T.facetElem i hi = d * T.facetElem (4 * k) h4k * d := by
    have h1 := T.facetElem_d2 h4k hm
    have hidx : d2ActIdx m (4 * k) = i := by rw [d2ActIdx_four_mul hm]; omega
    exact by convert h1 using 1; congr 1; exact hidx.symm
  have hfinv : (T.facetElem i hi)⁻¹ = d * (T.facetElem (4 * k) h4k)⁻¹ * d := by
    rw [hfi, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_eq_of_mul_eq_one_right (T.hd2_sq hm), mul_assoc]
  have hx0 : onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem (4 * k) h4k) (applyReal d x) := by
    refine ⟨d2_apply_inDirichletPoly T hm hx.1, ?_⟩
    have hbis : bisectorNormal (T.facetElem i hi) p_A1_1_1_3_5_B2_30 =
        applyReal d (bisectorNormal (T.facetElem (4 * k) h4k) p_A1_1_1_3_5_B2_30) := by
      have h1 := bisectorNormal_d2 T hm h4k
      have hidx : d2ActIdx m (4 * k) = i := by rw [d2ActIdx_four_mul hm]; omega
      exact by convert h1 using 1; congr 1; congr 1; exact hidx.symm
    have := B_R_applyReal d (applyReal d x) (bisectorNormal (T.facetElem (4 * k) h4k) p_A1_1_1_3_5_B2_30)
    rw [← applyReal_mul, T.hd2_sq hm, applyReal_one, ← hbis] at this
    rw [← this]; exact hx.2
  obtain ⟨g', _, _, hinc⟩ := hPairAll k hk
  have hstep := (hinc (applyReal d x) hx0).1
  rw [hfinv, applyReal_mul, applyReal_mul]
  exact d2_apply_inDirichletPoly T hm hstep

/-- Single-winding `ord = 1` cycle certificate satisfaction at every step `pos` of `cyc`. -/
def ValidCycleD1 (T : VerifiedTables) (cyc : CycleCert) : Prop :=
  ∀ (pos a0 b0 : ℕ), cyc.stepPair pos = some (a0, b0) →
    ∃ (ha0 : a0 < 4372) (hb0 : b0 < 4372),
      ∃ (L : ℕ) (hL : 0 < L) (a b k : Fin L → IntOrthGroup G_UA7),
        (a ⟨0, hL⟩ = T.facetElem a0 ha0 ∧ b ⟨0, hL⟩ = T.facetElem b0 hb0) ∧
        (∀ t : Fin L, isGenuineRidgeOf T (a t) (b t)) ∧
        (∀ t : Fin L, k t = 1 ∨ k t = T.J_g) ∧
        (∀ t : Fin L,
          let next : Fin L := ⟨(t.val + 1) % L, Nat.mod_lt _ hL⟩
          let s := k t * (a t)⁻¹
          ((b next)⁻¹ * s = 1 ∨ (b next)⁻¹ * s = T.J_g) ∧
          ∀ x : Fin 9 → ℝ, onFacet T.G_ret p_A1_1_1_3_5_B2_30 (a t) x →
            B_R x (bisectorNormal (b t) p_A1_1_1_3_5_B2_30) = 0 →
            onFacet T.G_ret p_A1_1_1_3_5_B2_30 (a next) (applyReal s x) ∧
            B_R (applyReal s x) (bisectorNormal (b next) p_A1_1_1_3_5_B2_30) = 0) ∧
        ((List.finRange L).reverse.map fun t => k t * (a t)⁻¹).prod = 1 ∧
        (∑ t : Fin L, dihedralAngle (bisectorNormal (a t) p_A1_1_1_3_5_B2_30) (bisectorNormal (b t) p_A1_1_1_3_5_B2_30)) =
          2 * Real.pi

private lemma step_b_next_spec (T : VerifiedTables) {ai bnext invI : ℕ} {kB invK : Bool}
    (hai : ai < 4372) (hinv : T.invTree.get ai = some (invI, invK))
    (hbnext_eq : bnext = if kB then d2ActIdx 1 invI else invI) :
    ∃ (hbnext : bnext < 4372),
      let K := if kB then T.J_g else 1
      let s := K * (T.facetElem ai hai)⁻¹
      T.facetElem bnext hbnext = s * (if bxor kB invK then T.J_g else 1) ∧
      ((T.facetElem bnext hbnext)⁻¹ * s = 1 ∨ (T.facetElem bnext hbnext)⁻¹ * s = T.J_g) ∧
      applyReal s (castR p_A1_1_1_3_5_B2_30) = applyReal (T.facetElem bnext hbnext) (castR p_A1_1_1_3_5_B2_30) ∧
      applyReal s (bisectorNormal (T.facetElem ai hai) p_A1_1_1_3_5_B2_30) =
        -bisectorNormal (T.facetElem bnext hbnext) p_A1_1_1_3_5_B2_30 := by
  obtain ⟨hinv_lt, hmul⟩ := T.facetElem_inv hai hinv
  have hbnext : bnext < 4372 := by
    rw [hbnext_eq]; cases kB
    · simpa using hinv_lt
    · simpa using d2ActIdx_lt (by decide : 1 < 4) hinv_lt
  have hinv_el : T.facetElem invI hinv_lt = (T.facetElem ai hai)⁻¹ * (if invK then T.J_g else 1) := by
    calc T.facetElem invI hinv_lt = (T.facetElem ai hai)⁻¹ * (T.facetElem ai hai * T.facetElem invI hinv_lt) := by
          rw [← mul_assoc, inv_mul_cancel, one_mul]
      _ = (T.facetElem ai hai)⁻¹ * (if invK then T.J_g else 1) := by rw [hmul]
  have hfb : T.facetElem bnext hbnext =
      (if kB then T.J_g else 1) * (T.facetElem ai hai)⁻¹ * (if bxor kB invK then T.J_g else 1) := by
    cases kB
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hbnext_eq ⊢
      subst hbnext_eq
      cases invK <;> simpa [bxor] using hinv_el
    · simp only [↓reduceIte] at hbnext_eq ⊢
      subst hbnext_eq
      rw [T.facetElem_d2 hinv_lt (by decide : 1 < 4)]
      dsimp only [d2GroupElem]
      rw [hinv_el]
      cases invK
      · simp [bxor, mul_assoc]
      · simp only [↓reduceIte, bxor, Bool.false_eq_true, mul_one]
        rw [mul_assoc, mul_assoc, T.hJ_sq, mul_one]
  set K := if kB then T.J_g else 1
  set s := K * (T.facetElem ai hai)⁻¹
  have hKxor_sq : (if bxor kB invK then T.J_g else 1) * (if bxor kB invK then T.J_g else 1) = 1 := by
    cases bxor kB invK <;> [simp; exact T.hJ_sq]
  have hKxor_inv : (if bxor kB invK then T.J_g else 1)⁻¹ = (if bxor kB invK then T.J_g else 1) :=
    inv_eq_of_mul_eq_one_right hKxor_sq
  have hbinv_s : (T.facetElem bnext hbnext)⁻¹ * s = (if bxor kB invK then T.J_g else 1) := by
    rw [hfb, _root_.mul_inv_rev, hKxor_inv, mul_assoc, inv_mul_cancel, mul_one]
  have hKp : ∀ b : Bool, applyReal (if b then T.J_g else 1) (castR p_A1_1_1_3_5_B2_30) = castR p_A1_1_1_3_5_B2_30 := fun b => by
    cases b
    · simp [applyReal_one]
    · have hJp : T.J_g.val (castVec ℚ p_A1_1_1_3_5_B2_30) = castVec ℚ p_A1_1_1_3_5_B2_30 := T.hd2_fix_p (by decide : 1 < 4)
      rw [if_pos rfl, applyReal_castR, hJp, castQ_castVec]
  have hsp : applyReal s (castR p_A1_1_1_3_5_B2_30) = applyReal (T.facetElem bnext hbnext) (castR p_A1_1_1_3_5_B2_30) := by
    rw [hfb, applyReal_mul s, hKp]
  have hsr : applyReal s (bisectorNormal (T.facetElem ai hai) p_A1_1_1_3_5_B2_30) =
      -bisectorNormal (T.facetElem bnext hbnext) p_A1_1_1_3_5_B2_30 := by
    rw [bisectorNormal_eq, bisectorNormal_eq, applyReal_sub, ← applyReal_mul]
    have hsg : s * T.facetElem ai hai = K := by
      dsimp only [s]; rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [hsg, hKp, hsp, neg_sub]
  refine ⟨hbnext, hfb, ?_, hsp, hsr⟩
  cases hbx : bxor kB invK
  · rw [hbx] at hbinv_s; left; simpa using hbinv_s
  · rw [hbx] at hbinv_s; right; simpa using hbinv_s

private lemma applyReal_K_inDirichletPoly (T : VerifiedTables) (kB : Bool) {x : Fin 9 → ℝ}
    (hx : inDirichletPoly T.G_ret p_A1_1_1_3_5_B2_30 x) :
    inDirichletPoly T.G_ret p_A1_1_1_3_5_B2_30 (applyReal (if kB then T.J_g else 1) x) := by
  cases kB
  · simpa [applyReal_one] using hx
  · exact d2_apply_inDirichletPoly T (by decide : 1 < 4) hx

private lemma dihedralAngle_eq_arccos_neg {r₁ r₂ : Fin 9 → ℝ} :
    dihedralAngle r₁ r₂ = Real.arccos (-B_R r₁ r₂ / Real.sqrt (B_R r₁ r₁ * B_R r₂ r₂)) := by
  unfold dihedralAngle
  rw [neg_div, Real.arccos_neg]

private lemma arccos_neg_eq_dihedralAngle {a b : Fin 9 → ℝ} :
    Real.arccos (B_R (-b) a / Real.sqrt (B_R (-b) (-b) * B_R a a)) = dihedralAngle a b := by
  rw [dihedralAngle_eq_arccos_neg]
  have h1 : B_R (-b) a = -B_R a b := by rw [B_R_neg_left, B_R_symm]
  have h2 : B_R (-b) (-b) = B_R b b := by rw [B_R_neg_left, B_R_neg_right, neg_neg]
  rw [h1, h2, mul_comm (B_R b b)]

private lemma dihedralAngle_orth {r₁ r₂ : Fin 9 → ℝ} (h : B_R r₁ r₂ = 0) :
    dihedralAngle r₁ r₂ = Real.pi / 2 := by
  unfold dihedralAngle; rw [h, zero_div, Real.arccos_zero]; ring

private lemma group_rot_left {G : Type*} [Group G] {a b : G} (h : b * a = 1) : a * b = 1 := by
  calc a * b = a * (b * a) * a⁻¹ := by rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
    _ = 1 := by rw [h, mul_one, mul_inv_cancel]

private lemma group_mul_eq_inv {G : Type*} [Group G] {a b c : G} (h : a * (b * c) = 1) :
    a * b = c⁻¹ := by
  calc a * b = (a * (b * c)) * c⁻¹ := by rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
    _ = c⁻¹ := by rw [h, one_mul]

private lemma isGenuineD2_bounds {genuineAdj : BTree (List ℕ)} {a b : ℕ}
    (h : isGenuineD2 genuineAdj a b = true) : a < 4372 ∧ b < 4372 ∧ a ≠ b := by
  simp only [isGenuineD2, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', nat_beq_false_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

private lemma intOrth_eq_of_mat_br {g h : IntOrthGroup G_UA7} {M : Matrix (Fin 9) (Fin 9) ℤ}
    (hg : ∀ x : Fin 9 → ℚ, g.val x = (M.map (Int.castRingHom ℚ)).mulVec x)
    (hh : ∀ x : Fin 9 → ℚ, h.val x = (M.map (Int.castRingHom ℚ)).mulVec x) : g = h := by
  apply Subtype.ext; ext x i; rw [hg, hh]

private lemma intOrth_mul_app_br {g h : IntOrthGroup G_UA7} {A B : Matrix (Fin 9) (Fin 9) ℤ}
    (hg : ∀ x : Fin 9 → ℚ, g.val x = (A.map (Int.castRingHom ℚ)).mulVec x)
    (hh : ∀ x : Fin 9 → ℚ, h.val x = (B.map (Int.castRingHom ℚ)).mulVec x) :
    ∀ x : Fin 9 → ℚ, (g * h).val x = ((A * B).map (Int.castRingHom ℚ)).mulVec x := fun x => by
  change g.val (h.val x) = _; rw [hg, hh, Matrix.mulVec_mulVec, ← Matrix.map_mul]

private lemma facetElem_mulK_app (T : VerifiedTables) {i : ℕ} (hi : i < 4372) (kB : Bool)
    {M : SMat9} (hM : T.allMats.get i = some M) (x : Fin 9 → ℚ) :
    (T.facetElem i hi * (if kB then T.J_g else 1)).val x =
      ((mulKRightFast T.p_SV T.fp_SV kB M).toMatrix.map (Int.castRingHom ℚ)).mulVec x := by
  rw [mulKRightFast_toMatrix kB M T.hp_SV T.hfp_SV]
  refine intOrth_mul_app_br (T.facetElem_app hi hM) ?_ x
  cases kB
  · intro y; simp [Matrix.map_one]
  · intro y; exact T.hJ_app y

set_option maxHeartbeats 400000 in
private lemma checkCycleOne_tri_sound (T : VerifiedTables)
    (hPairAll : ∀ (k : ℕ) (hk : k < 1093),
      ∃ g' ∈ T.G_ret,
        (g'⁻¹ * (T.facetElem (4 * k) (by omega))⁻¹ = 1 ∨
         g'⁻¹ * (T.facetElem (4 * k) (by omega))⁻¹ = T.J_g) ∧
        ∀ x : Fin 9 → ℝ, onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem (4 * k) (by omega)) x →
          onFacet T.G_ret p_A1_1_1_3_5_B2_30 g' (applyReal (T.facetElem (4 * k) (by omega))⁻¹ x))
    (hGenPd : ∀ (i j : ℕ) (hi : i < 4372) (hj : j < 4372),
      isGenuineD2 T.genuineAdj i j = true →
      posDefGram2 (bisectorNormal (T.facetElem i hi) p_A1_1_1_3_5_B2_30)
                  (bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30))
    {a0 b0 a1 b1 a2 b2 : ℕ} {k0 k1 k2 : Bool}
    (h : checkCycleOne T.p_SV T.fp_SV T.allMats T.rTree T.rfTree T.invTree T.genuineAdj
      (.tri a0 b0 k0 a1 b1 k1 a2 b2 k2) = true) :
    ValidCycleD1 T (.tri a0 b0 k0 a1 b1 k1 a2 b2 k2) := by
  unfold checkCycleOne at h; dsimp only at h
  cases hg0 : isGenuineD2 T.genuineAdj a0 b0 with | false => simp [hg0] at h | true =>
  cases hg1 : isGenuineD2 T.genuineAdj a1 b1 with | false => simp [hg0, hg1] at h | true =>
  cases hg2 : isGenuineD2 T.genuineAdj a2 b2 with | false => simp [hg0, hg1, hg2] at h | true =>
  simp only [hg0, hg1, hg2, Bool.true_and] at h
  cases hinv0 : T.invTree.get a0 with | none => simp [hinv0] at h | some p0 =>
  cases hinv1 : T.invTree.get a1 with | none => simp [hinv0, hinv1] at h | some p1 =>
  cases hinv2 : T.invTree.get a2 with | none => simp [hinv0, hinv1, hinv2] at h | some p2 =>
  cases hM0 : T.allMats.get a0 with | none => simp [hinv0, hinv1, hinv2, hM0] at h | some M0 =>
  cases hM1 : T.allMats.get a1 with | none => simp [hinv0, hinv1, hinv2, hM0, hM1] at h | some M1 =>
  cases hMb0 : T.allMats.get b0 with | none => simp [hinv0, hinv1, hinv2, hM0, hM1, hMb0] at h | some Mb0 =>
  rcases p0 with ⟨inv0, invK0⟩
  rcases p1 with ⟨inv1, invK1⟩
  rcases p2 with ⟨inv2, invK2⟩
  simp only [hinv0, hinv1, hinv2, hM0, hM1, hMb0, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨hb1_eq, hb2_eq⟩, hb0_eq⟩, hmul64⟩
  obtain ⟨ha0, hb0, _⟩ := isGenuineD2_bounds hg0
  obtain ⟨ha1, hb1, _⟩ := isGenuineD2_bounds hg1
  obtain ⟨ha2, hb2, _⟩ := isGenuineD2_bounds hg2
  obtain ⟨_, hfb1, hb1_K, hs0p, hs0r⟩ := step_b_next_spec T ha0 hinv0 hb1_eq
  obtain ⟨_, hfb2, hb2_K, hs1p, hs1r⟩ := step_b_next_spec T ha1 hinv1 hb2_eq
  obtain ⟨_, hfb0, hb0_K, hs2p, hs2r⟩ := step_b_next_spec T ha2 hinv2 hb0_eq
  set K0 := if k0 then T.J_g else 1
  set K1 := if k1 then T.J_g else 1
  set K2 := if k2 then T.J_g else 1
  set s0 := K0 * (T.facetElem a0 ha0)⁻¹
  set s1 := K1 * (T.facetElem a1 ha1)⁻¹
  set s2 := K2 * (T.facetElem a2 ha2)⁻¹
  have hK_sq : ∀ b : Bool, (if b then T.J_g else 1) * (if b then T.J_g else 1) = 1 := fun b => by
    cases b <;> [simp; exact T.hJ_sq]
  have hK_inv : ∀ b : Bool, (if b then T.J_g else 1)⁻¹ = (if b then T.J_g else 1) :=
    fun b => inv_eq_of_mul_eq_one_right (hK_sq b)
  have hsinv0 : s0⁻¹ = T.facetElem a0 ha0 * K0 := by
    dsimp only [s0]; rw [_root_.mul_inv_rev, inv_inv, hK_inv]
  have hsinv1 : s1⁻¹ = T.facetElem a1 ha1 * K1 := by
    dsimp only [s1]; rw [_root_.mul_inv_rev, inv_inv, hK_inv]
  have hsinv2 : s2⁻¹ = T.facetElem a2 ha2 * K2 := by
    dsimp only [s2]; rw [_root_.mul_inv_rev, inv_inv, hK_inv]
  -- Verify `s0⁻¹ * s1⁻¹ = s2`, hence `s2 * s1 * s0 = 1`!
  have hcm := checkMatMulEq64_sound hmul64
  have hprod_inv : s0⁻¹ * s1⁻¹ = s2 := by
    have hrhs : T.facetElem b0 hb0 * (if bxor k2 invK2 then T.J_g else 1) = s2 := by
      rw [hfb0, mul_assoc, hK_sq, mul_one]
    rw [hsinv0, hsinv1, ← hrhs]
    apply intOrth_eq_of_mat_br (intOrth_mul_app_br (facetElem_mulK_app T ha0 k0 hM0)
      (facetElem_mulK_app T ha1 k1 hM1))
    intro x; rw [hcm]; exact facetElem_mulK_app T hb0 (bxor k2 invK2) hMb0 x
  have hC1 : s2 * (s1 * s0) = 1 := by
    have h1 := congrArg Inv.inv hprod_inv
    rw [_root_.mul_inv_rev, inv_inv, inv_inv] at h1
    calc s2 * (s1 * s0) = s2 * s2⁻¹ := by rw [h1]
      _ = 1 := mul_inv_cancel s2
  have hC1_rot1 : s0 * (s2 * s1) = 1 := by
    have h1 := group_rot_left (a := s0) (b := s2 * s1) (by rw [mul_assoc]; exact hC1)
    exact h1
  have hC1_rot2 : s1 * (s0 * s2) = 1 := by
    have h1 := group_rot_left (a := s1) (b := s0 * s2) (by rw [mul_assoc]; exact hC1_rot1)
    exact h1
  -- Compute `s_t(r_{b_t}) = r_{a_{t+1}} - r_{b_{t+1}}` purely algebraically!
  have hKp : ∀ b : Bool, applyReal (if b then T.J_g else 1) (castR p_A1_1_1_3_5_B2_30) = castR p_A1_1_1_3_5_B2_30 := fun b => by
    cases b
    · simp [applyReal_one]
    · have hJp : T.J_g.val (castVec ℚ p_A1_1_1_3_5_B2_30) = castVec ℚ p_A1_1_1_3_5_B2_30 := T.hd2_fix_p (by decide : 1 < 4)
      rw [if_pos rfl, applyReal_castR, hJp, castQ_castVec]
  have hs_inv_p : ∀ (idx : ℕ) (hi : idx < 4372) (kB : Bool),
      applyReal (((if kB then T.J_g else 1) * (T.facetElem idx hi)⁻¹)⁻¹) (castR p_A1_1_1_3_5_B2_30) =
        applyReal (T.facetElem idx hi) (castR p_A1_1_1_3_5_B2_30) := fun idx hi kB => by
    rw [_root_.mul_inv_rev, inv_inv, hK_inv, applyReal_mul, hKp]
  have hs0_rb0 : applyReal s0 (bisectorNormal (T.facetElem b0 hb0) p_A1_1_1_3_5_B2_30) =
      bisectorNormal (T.facetElem a1 ha1) p_A1_1_1_3_5_B2_30 - bisectorNormal (T.facetElem b1 hb1) p_A1_1_1_3_5_B2_30 := by
    have hs0s2 : s0 * s2 = s1⁻¹ := group_mul_eq_inv hC1_rot1
    rw [bisectorNormal_eq, bisectorNormal_eq, bisectorNormal_eq, applyReal_sub, ← hs2p, ← applyReal_mul,
      hs0s2, hs_inv_p a1 ha1 k1, hs0p]; abel
  have hs1_rb1 : applyReal s1 (bisectorNormal (T.facetElem b1 hb1) p_A1_1_1_3_5_B2_30) =
      bisectorNormal (T.facetElem a2 ha2) p_A1_1_1_3_5_B2_30 - bisectorNormal (T.facetElem b2 hb2) p_A1_1_1_3_5_B2_30 := by
    have hs1s0 : s1 * s0 = s2⁻¹ := group_mul_eq_inv hC1_rot2
    rw [bisectorNormal_eq, bisectorNormal_eq, bisectorNormal_eq, applyReal_sub, ← hs0p, ← applyReal_mul,
      hs1s0, hs_inv_p a2 ha2 k2, hs1p]; abel
  have hs2_rb2 : applyReal s2 (bisectorNormal (T.facetElem b2 hb2) p_A1_1_1_3_5_B2_30) =
      bisectorNormal (T.facetElem a0 ha0) p_A1_1_1_3_5_B2_30 - bisectorNormal (T.facetElem b0 hb0) p_A1_1_1_3_5_B2_30 := by
    have hs2s1 : s2 * s1 = s0⁻¹ := group_mul_eq_inv hC1
    rw [bisectorNormal_eq, bisectorNormal_eq, bisectorNormal_eq, applyReal_sub, ← hs1p, ← applyReal_mul,
      hs2s1, hs_inv_p a0 ha0 k0, hs2p]; abel
  -- Step inclusions for each of the 3 transitions
  have hstep0 : ∀ x : Fin 9 → ℝ, onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem a0 ha0) x →
      B_R x (bisectorNormal (T.facetElem b0 hb0) p_A1_1_1_3_5_B2_30) = 0 →
      onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem a1 ha1) (applyReal s0 x) ∧
      B_R (applyReal s0 x) (bisectorNormal (T.facetElem b1 hb1) p_A1_1_1_3_5_B2_30) = 0 := by
    intro x hxa hxb
    have hpoly : inDirichletPoly T.G_ret p_A1_1_1_3_5_B2_30 (applyReal s0 x) := by
      rw [show s0 = K0 * (T.facetElem a0 ha0)⁻¹ from rfl, applyReal_mul]
      exact applyReal_K_inDirichletPoly T k0 (all_facets_inDirichletPoly T hPairAll ha0 hxa)
    have hb1_0 : B_R (applyReal s0 x) (bisectorNormal (T.facetElem b1 hb1) p_A1_1_1_3_5_B2_30) = 0 := by
      have := B_R_applyReal s0 x (bisectorNormal (T.facetElem a0 ha0) p_A1_1_1_3_5_B2_30)
      rw [hs0r, B_R_neg_right, hxa.2] at this; linarith
    have ha1_0 : B_R (applyReal s0 x) (bisectorNormal (T.facetElem a1 ha1) p_A1_1_1_3_5_B2_30) = 0 := by
      have := B_R_applyReal s0 x (bisectorNormal (T.facetElem b0 hb0) p_A1_1_1_3_5_B2_30)
      rw [hs0_rb0, B_R_sub_right, hb1_0, sub_zero, hxb] at this; exact this
    exact ⟨⟨hpoly, ha1_0⟩, hb1_0⟩
  have hstep1 : ∀ x : Fin 9 → ℝ, onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem a1 ha1) x →
      B_R x (bisectorNormal (T.facetElem b1 hb1) p_A1_1_1_3_5_B2_30) = 0 →
      onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem a2 ha2) (applyReal s1 x) ∧
      B_R (applyReal s1 x) (bisectorNormal (T.facetElem b2 hb2) p_A1_1_1_3_5_B2_30) = 0 := by
    intro x hxa hxb
    have hpoly : inDirichletPoly T.G_ret p_A1_1_1_3_5_B2_30 (applyReal s1 x) := by
      rw [show s1 = K1 * (T.facetElem a1 ha1)⁻¹ from rfl, applyReal_mul]
      exact applyReal_K_inDirichletPoly T k1 (all_facets_inDirichletPoly T hPairAll ha1 hxa)
    have hb2_0 : B_R (applyReal s1 x) (bisectorNormal (T.facetElem b2 hb2) p_A1_1_1_3_5_B2_30) = 0 := by
      have := B_R_applyReal s1 x (bisectorNormal (T.facetElem a1 ha1) p_A1_1_1_3_5_B2_30)
      rw [hs1r, B_R_neg_right, hxa.2] at this; linarith
    have ha2_0 : B_R (applyReal s1 x) (bisectorNormal (T.facetElem a2 ha2) p_A1_1_1_3_5_B2_30) = 0 := by
      have := B_R_applyReal s1 x (bisectorNormal (T.facetElem b1 hb1) p_A1_1_1_3_5_B2_30)
      rw [hs1_rb1, B_R_sub_right, hb2_0, sub_zero, hxb] at this; exact this
    exact ⟨⟨hpoly, ha2_0⟩, hb2_0⟩
  have hstep2 : ∀ x : Fin 9 → ℝ, onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem a2 ha2) x →
      B_R x (bisectorNormal (T.facetElem b2 hb2) p_A1_1_1_3_5_B2_30) = 0 →
      onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem a0 ha0) (applyReal s2 x) ∧
      B_R (applyReal s2 x) (bisectorNormal (T.facetElem b0 hb0) p_A1_1_1_3_5_B2_30) = 0 := by
    intro x hxa hxb
    have hpoly : inDirichletPoly T.G_ret p_A1_1_1_3_5_B2_30 (applyReal s2 x) := by
      rw [show s2 = K2 * (T.facetElem a2 ha2)⁻¹ from rfl, applyReal_mul]
      exact applyReal_K_inDirichletPoly T k2 (all_facets_inDirichletPoly T hPairAll ha2 hxa)
    have hb0_0 : B_R (applyReal s2 x) (bisectorNormal (T.facetElem b0 hb0) p_A1_1_1_3_5_B2_30) = 0 := by
      have := B_R_applyReal s2 x (bisectorNormal (T.facetElem a2 ha2) p_A1_1_1_3_5_B2_30)
      rw [hs2r, B_R_neg_right, hxa.2] at this; linarith
    have ha0_0 : B_R (applyReal s2 x) (bisectorNormal (T.facetElem a0 ha0) p_A1_1_1_3_5_B2_30) = 0 := by
      have := B_R_applyReal s2 x (bisectorNormal (T.facetElem b2 hb2) p_A1_1_1_3_5_B2_30)
      rw [hs2_rb2, B_R_sub_right, hb0_0, sub_zero, hxb] at this; exact this
    exact ⟨⟨hpoly, ha0_0⟩, hb0_0⟩
  -- Exact dihedral angle sum = `2π` via `arccos_sum_tri_eq_two_pi`!
  set u0 := -bisectorNormal (T.facetElem b0 hb0) p_A1_1_1_3_5_B2_30
  set u1 := bisectorNormal (T.facetElem a0 ha0) p_A1_1_1_3_5_B2_30
  set u2 := bisectorNormal (T.facetElem b0 hb0) p_A1_1_1_3_5_B2_30 - bisectorNormal (T.facetElem a0 ha0) p_A1_1_1_3_5_B2_30
  have hu_sum : u0 + u1 + u2 = 0 := by dsimp only [u0, u1, u2]; abel
  have hpd01 : posDefGram2 u0 u1 := by
    have hpd := posDefGram2_symm (hGenPd a0 b0 ha0 hb0 hg0)
    rcases hpd with ⟨hpos, hdet⟩
    refine ⟨by dsimp only [u0]; rw [B_R_neg_left, B_R_neg_right, neg_neg]; exact hpos, ?_⟩
    dsimp only [u0, u1]
    rw [B_R_neg_left, B_R_neg_right, neg_neg, B_R_neg_left, neg_sq]; exact hdet
  have htri := (arccos_sum_tri_eq_two_pi hpd01 hu_sum).2.2.2.2.2
  have hang0 : Real.arccos (B_R u0 u1 / Real.sqrt (B_R u0 u0 * B_R u1 u1)) =
      dihedralAngle (bisectorNormal (T.facetElem a0 ha0) p_A1_1_1_3_5_B2_30)
                    (bisectorNormal (T.facetElem b0 hb0) p_A1_1_1_3_5_B2_30) := arccos_neg_eq_dihedralAngle
  have hs0_u1 : applyReal s0 u1 = -bisectorNormal (T.facetElem b1 hb1) p_A1_1_1_3_5_B2_30 := hs0r
  have hs0_u2 : applyReal s0 u2 = bisectorNormal (T.facetElem a1 ha1) p_A1_1_1_3_5_B2_30 := by
    dsimp only [u2]; rw [applyReal_sub, hs0_rb0, hs0r]; abel
  have hang1 : Real.arccos (B_R u1 u2 / Real.sqrt (B_R u1 u1 * B_R u2 u2)) =
      dihedralAngle (bisectorNormal (T.facetElem a1 ha1) p_A1_1_1_3_5_B2_30)
                    (bisectorNormal (T.facetElem b1 hb1) p_A1_1_1_3_5_B2_30) := by
    rw [← B_R_applyReal s0 u1 u2, ← B_R_applyReal s0 u1 u1, ← B_R_applyReal s0 u2 u2, hs0_u1, hs0_u2]
    exact arccos_neg_eq_dihedralAngle
  have hs1s0_u2 : applyReal (s1 * s0) u2 = -bisectorNormal (T.facetElem b2 hb2) p_A1_1_1_3_5_B2_30 := by
    rw [applyReal_mul, hs0_u2, hs1r]
  have hs1s0_u0 : applyReal (s1 * s0) u0 = bisectorNormal (T.facetElem a2 ha2) p_A1_1_1_3_5_B2_30 := by
    dsimp only [u0]
    rw [applyReal_mul, applyReal_neg, hs0_rb0, neg_sub, applyReal_sub, hs1_rb1, hs1r]; abel
  have hang2 : Real.arccos (B_R u2 u0 / Real.sqrt (B_R u2 u2 * B_R u0 u0)) =
      dihedralAngle (bisectorNormal (T.facetElem a2 ha2) p_A1_1_1_3_5_B2_30)
                    (bisectorNormal (T.facetElem b2 hb2) p_A1_1_1_3_5_B2_30) := by
    rw [← B_R_applyReal (s1 * s0) u2 u0, ← B_R_applyReal (s1 * s0) u2 u2,
      ← B_R_applyReal (s1 * s0) u0 u0, hs1s0_u2, hs1s0_u0]
    exact arccos_neg_eq_dihedralAngle
  have hang_sum :
      dihedralAngle (bisectorNormal (T.facetElem a0 ha0) p_A1_1_1_3_5_B2_30) (bisectorNormal (T.facetElem b0 hb0) p_A1_1_1_3_5_B2_30) +
      dihedralAngle (bisectorNormal (T.facetElem a1 ha1) p_A1_1_1_3_5_B2_30) (bisectorNormal (T.facetElem b1 hb1) p_A1_1_1_3_5_B2_30) +
      dihedralAngle (bisectorNormal (T.facetElem a2 ha2) p_A1_1_1_3_5_B2_30) (bisectorNormal (T.facetElem b2 hb2) p_A1_1_1_3_5_B2_30) =
        2 * Real.pi := by
    rw [← hang0, ← hang1, ← hang2]; exact htri
  have hK_mem : ∀ b : Bool, (if b then T.J_g else 1) = 1 ∨ (if b then T.J_g else 1) = T.J_g := fun b => by
    cases b <;> simp
  have hgr0 : isGenuineRidgeOf T (T.facetElem a0 ha0) (T.facetElem b0 hb0) := ⟨a0, b0, ha0, hb0, rfl, rfl, hg0⟩
  have hgr1 : isGenuineRidgeOf T (T.facetElem a1 ha1) (T.facetElem b1 hb1) := ⟨a1, b1, ha1, hb1, rfl, rfl, hg1⟩
  have hgr2 : isGenuineRidgeOf T (T.facetElem a2 ha2) (T.facetElem b2 hb2) := ⟨a2, b2, ha2, hb2, rfl, rfl, hg2⟩
  have hfr3 : (List.finRange 3).reverse = [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] := rfl
  intro pos x0 y0 hsp
  match pos with
  | 0 =>
    simp only [CycleCert.stepPair, Option.some.injEq, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, rfl⟩
    refine ⟨ha0, hb0, 3, by decide,
      fun t => match t.val with | 0 => T.facetElem a0 ha0 | 1 => T.facetElem a1 ha1 | _ => T.facetElem a2 ha2,
      fun t => match t.val with | 0 => T.facetElem b0 hb0 | 1 => T.facetElem b1 hb1 | _ => T.facetElem b2 hb2,
      fun t => match t.val with | 0 => K0 | 1 => K1 | _ => K2,
      ⟨rfl, rfl⟩,
      fun t => by fin_cases t <;> [exact hgr0; exact hgr1; exact hgr2],
      fun t => by fin_cases t <;> [exact hK_mem k0; exact hK_mem k1; exact hK_mem k2],
      fun t => by fin_cases t <;> [exact ⟨hb1_K, hstep0⟩; exact ⟨hb2_K, hstep1⟩; exact ⟨hb0_K, hstep2⟩],
      ?_, ?_⟩
    · rw [hfr3]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; exact hC1
    · simp only [Fin.sum_univ_three]; exact hang_sum
  | 1 =>
    simp only [CycleCert.stepPair, Option.some.injEq, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, rfl⟩
    refine ⟨ha1, hb1, 3, by decide,
      fun t => match t.val with | 0 => T.facetElem a1 ha1 | 1 => T.facetElem a2 ha2 | _ => T.facetElem a0 ha0,
      fun t => match t.val with | 0 => T.facetElem b1 hb1 | 1 => T.facetElem b2 hb2 | _ => T.facetElem b0 hb0,
      fun t => match t.val with | 0 => K1 | 1 => K2 | _ => K0,
      ⟨rfl, rfl⟩,
      fun t => by fin_cases t <;> [exact hgr1; exact hgr2; exact hgr0],
      fun t => by fin_cases t <;> [exact hK_mem k1; exact hK_mem k2; exact hK_mem k0],
      fun t => by fin_cases t <;> [exact ⟨hb2_K, hstep1⟩; exact ⟨hb0_K, hstep2⟩; exact ⟨hb1_K, hstep0⟩],
      ?_, ?_⟩
    · rw [hfr3]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; exact hC1_rot1
    · simp only [Fin.sum_univ_three]; linarith
  | 2 =>
    simp only [CycleCert.stepPair, Option.some.injEq, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, rfl⟩
    refine ⟨ha2, hb2, 3, by decide,
      fun t => match t.val with | 0 => T.facetElem a2 ha2 | 1 => T.facetElem a0 ha0 | _ => T.facetElem a1 ha1,
      fun t => match t.val with | 0 => T.facetElem b2 hb2 | 1 => T.facetElem b0 hb0 | _ => T.facetElem b1 hb1,
      fun t => match t.val with | 0 => K2 | 1 => K0 | _ => K1,
      ⟨rfl, rfl⟩,
      fun t => by fin_cases t <;> [exact hgr2; exact hgr0; exact hgr1],
      fun t => by fin_cases t <;> [exact hK_mem k2; exact hK_mem k0; exact hK_mem k1],
      fun t => by fin_cases t <;> [exact ⟨hb0_K, hstep2⟩; exact ⟨hb1_K, hstep0⟩; exact ⟨hb2_K, hstep1⟩],
      ?_, ?_⟩
    · rw [hfr3]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; exact hC1_rot2
    · simp only [Fin.sum_univ_three]; linarith
  | pos + 3 => simp [CycleCert.stepPair] at hsp

set_option maxHeartbeats 600000 in
private lemma checkCycleOne_quad_sound (T : VerifiedTables)
    (hPairAll : ∀ (k : ℕ) (hk : k < 1093),
      ∃ g' ∈ T.G_ret,
        (g'⁻¹ * (T.facetElem (4 * k) (by omega))⁻¹ = 1 ∨
         g'⁻¹ * (T.facetElem (4 * k) (by omega))⁻¹ = T.J_g) ∧
        ∀ x : Fin 9 → ℝ, onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem (4 * k) (by omega)) x →
          onFacet T.G_ret p_A1_1_1_3_5_B2_30 g' (applyReal (T.facetElem (4 * k) (by omega))⁻¹ x))
    {a0 b0 a1 b1 a2 b2 a3 b3 : ℕ} {k0 k1 k2 k3 : Bool}
    (h : checkCycleOne T.p_SV T.fp_SV T.allMats T.rTree T.rfTree T.invTree T.genuineAdj
      (.quad a0 b0 k0 a1 b1 k1 a2 b2 k2 a3 b3 k3) = true) :
    ValidCycleD1 T (.quad a0 b0 k0 a1 b1 k1 a2 b2 k2 a3 b3 k3) := by
  unfold checkCycleOne at h; dsimp only at h
  cases hg0 : isGenuineD2 T.genuineAdj a0 b0 with | false => simp [hg0] at h | true =>
  cases hg1 : isGenuineD2 T.genuineAdj a1 b1 with | false => simp [hg0, hg1] at h | true =>
  cases hg2 : isGenuineD2 T.genuineAdj a2 b2 with | false => simp [hg0, hg1, hg2] at h | true =>
  cases hg3 : isGenuineD2 T.genuineAdj a3 b3 with | false => simp [hg0, hg1, hg2, hg3] at h | true =>
  simp only [hg0, hg1, hg2, hg3, Bool.true_and] at h
  cases hinv0 : T.invTree.get a0 with | none => simp [hinv0] at h | some p0 =>
  cases hinv1 : T.invTree.get a1 with | none => simp [hinv0, hinv1] at h | some p1 =>
  cases hinv2 : T.invTree.get a2 with | none => simp [hinv0, hinv1, hinv2] at h | some p2 =>
  cases hinv3 : T.invTree.get a3 with | none => simp [hinv0, hinv1, hinv2, hinv3] at h | some p3 =>
  cases hM0 : T.allMats.get a0 with | none => simp [hinv0, hinv1, hinv2, hinv3, hM0] at h | some M0 =>
  cases hM1 : T.allMats.get a1 with | none => simp [hinv0, hinv1, hinv2, hinv3, hM0, hM1] at h | some M1 =>
  cases hM2 : T.allMats.get a2 with | none => simp [hinv0, hinv1, hinv2, hinv3, hM0, hM1, hM2] at h | some M2 =>
  cases hM3 : T.allMats.get a3 with | none => simp [hinv0, hinv1, hinv2, hinv3, hM0, hM1, hM2, hM3] at h | some M3 =>
  rcases p0 with ⟨inv0, invK0⟩
  rcases p1 with ⟨inv1, invK1⟩
  rcases p2 with ⟨inv2, invK2⟩
  rcases p3 with ⟨inv3, invK3⟩
  simp only [hinv0, hinv1, hinv2, hinv3, hM0, hM1, hM2, hM3, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hb1_eq, hb2_eq⟩, hb3_eq⟩, hb0_eq⟩, horthInc⟩, hprodEye⟩
  cases hra0 : T.rTree.get a0 with | none => simp [hra0] at horthInc | some ra0 =>
  cases hra1 : T.rTree.get a1 with | none => simp [hra0, hra1] at horthInc | some ra1 =>
  cases hra2 : T.rTree.get a2 with | none => simp [hra0, hra1, hra2] at horthInc | some ra2 =>
  cases hra3 : T.rTree.get a3 with | none => simp [hra0, hra1, hra2, hra3] at horthInc | some ra3 =>
  cases hrb0 : T.rTree.get b0 with | none => simp [hra0, hra1, hra2, hra3, hrb0] at horthInc | some rb0 =>
  cases hrb1 : T.rTree.get b1 with | none => simp [hra0, hra1, hra2, hra3, hrb0, hrb1] at horthInc | some rb1 =>
  cases hrb2 : T.rTree.get b2 with | none => simp [hra0, hra1, hra2, hra3, hrb0, hrb1, hrb2] at horthInc | some rb2 =>
  cases hrb3 : T.rTree.get b3 with | none => simp [hra0, hra1, hra2, hra3, hrb0, hrb1, hrb2, hrb3] at horthInc | some rb3 =>
  cases hrfa0 : T.rfTree.get a0 with | none => simp [hra0, hra1, hra2, hra3, hrb0, hrb1, hrb2, hrb3, hrfa0] at horthInc | some rfa0 =>
  cases hrfa1 : T.rfTree.get a1 with | none => simp [hra0, hra1, hra2, hra3, hrb0, hrb1, hrb2, hrb3, hrfa0, hrfa1] at horthInc | some rfa1 =>
  cases hrfa2 : T.rfTree.get a2 with | none => simp [hra0, hra1, hra2, hra3, hrb0, hrb1, hrb2, hrb3, hrfa0, hrfa1, hrfa2] at horthInc | some rfa2 =>
  cases hrfa3 : T.rfTree.get a3 with | none => simp [hra0, hra1, hra2, hra3, hrb0, hrb1, hrb2, hrb3, hrfa0, hrfa1, hrfa2, hrfa3] at horthInc | some rfa3 =>
  simp only [hra0, hra1, hra2, hra3, hrb0, hrb1, hrb2, hrb3, hrfa0, hrfa1, hrfa2, hrfa3,
    Bool.and_eq_true] at horthInc
  rcases horthInc with ⟨⟨⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩, hi0⟩, hi1⟩, hi2⟩, hi3⟩
  obtain ⟨ha0, hb0, _⟩ := isGenuineD2_bounds hg0
  obtain ⟨ha1, hb1, _⟩ := isGenuineD2_bounds hg1
  obtain ⟨ha2, hb2, _⟩ := isGenuineD2_bounds hg2
  obtain ⟨ha3, hb3, _⟩ := isGenuineD2_bounds hg3
  obtain ⟨_, _, hb1_K, _, hs0r⟩ := step_b_next_spec T ha0 hinv0 hb1_eq
  obtain ⟨_, _, hb2_K, _, hs1r⟩ := step_b_next_spec T ha1 hinv1 hb2_eq
  obtain ⟨_, _, hb3_K, _, hs2r⟩ := step_b_next_spec T ha2 hinv2 hb3_eq
  obtain ⟨_, _, hb0_K, _, hs3r⟩ := step_b_next_spec T ha3 hinv3 hb0_eq
  set K0 := if k0 then T.J_g else 1
  set K1 := if k1 then T.J_g else 1
  set K2 := if k2 then T.J_g else 1
  set K3 := if k3 then T.J_g else 1
  set s0 := K0 * (T.facetElem a0 ha0)⁻¹
  set s1 := K1 * (T.facetElem a1 ha1)⁻¹
  set s2 := K2 * (T.facetElem a2 ha2)⁻¹
  set s3 := K3 * (T.facetElem a3 ha3)⁻¹
  have hK_sq : ∀ b : Bool, (if b then T.J_g else 1) * (if b then T.J_g else 1) = 1 := fun b => by
    cases b <;> [simp; exact T.hJ_sq]
  have hK_inv : ∀ b : Bool, (if b then T.J_g else 1)⁻¹ = (if b then T.J_g else 1) :=
    fun b => inv_eq_of_mul_eq_one_right (hK_sq b)
  have hsinv_app : ∀ (idx : ℕ) (hi : idx < 4372) (kB : Bool) (M : SMat9),
      T.allMats.get idx = some M →
      ∀ x : Fin 9 → ℚ, (((if kB then T.J_g else 1) * (T.facetElem idx hi)⁻¹)⁻¹).val x =
        ((mulKRightFast T.p_SV T.fp_SV kB M).toMatrix.map (Int.castRingHom ℚ)).mulVec x := by
    intro idx hi kB M hM x
    rw [_root_.mul_inv_rev, inv_inv, hK_inv]
    exact facetElem_mulK_app T hi kB hM x
  have hprod_inv : s0⁻¹ * s1⁻¹ * (s2⁻¹ * s3⁻¹) = 1 := by
    have hm := SMat9.eq_of_eqv hprodEye
    rw [SMat9.mul_toMatrix, SMat9.mul_toMatrix, SMat9.mul_toMatrix, SMat9.eye_toMatrix] at hm
    apply intOrth_eq_of_mat_br
      (intOrth_mul_app_br (intOrth_mul_app_br (hsinv_app a0 ha0 k0 M0 hM0) (hsinv_app a1 ha1 k1 M1 hM1))
        (intOrth_mul_app_br (hsinv_app a2 ha2 k2 M2 hM2) (hsinv_app a3 ha3 k3 M3 hM3)))
    intro x; rw [hm, Matrix.map_one _ (map_zero _) (map_one _)]; simp
  have hC1 : s3 * (s2 * (s1 * s0)) = 1 := by
    have h1 := congrArg Inv.inv hprod_inv
    simp only [_root_.mul_inv_rev, inv_inv, inv_one, mul_assoc] at h1
    exact h1
  have hC1_rot1 : s0 * (s3 * (s2 * s1)) = 1 := by
    have h1 := group_rot_left (a := s0) (b := s3 * (s2 * s1)) (by simp only [mul_assoc] at hC1 ⊢; exact hC1)
    exact h1
  have hC1_rot2 : s1 * (s0 * (s3 * s2)) = 1 := by
    have h1 := group_rot_left (a := s1) (b := s0 * (s3 * s2)) (by simp only [mul_assoc] at hC1_rot1 ⊢; exact hC1_rot1)
    exact h1
  have hC1_rot3 : s2 * (s1 * (s0 * s3)) = 1 := by
    have h1 := group_rot_left (a := s2) (b := s1 * (s0 * s3)) (by simp only [mul_assoc] at hC1_rot2 ⊢; exact hC1_rot2)
    exact h1
  have hinc_step : ∀ (ai bi anext : ℕ) (hai : ai < 4372) (hbi : bi < 4372) (han : anext < 4372)
      (kB : Bool) (Mi : SMat9) (ran rbi : SVec9),
      T.allMats.get ai = some Mi → T.rTree.get anext = some ran → T.rTree.get bi = some rbi →
      ((mulKRightFast T.p_SV T.fp_SV kB Mi).mulVec ran).eqv rbi = true →
      applyReal ((if kB then T.J_g else 1) * (T.facetElem ai hai)⁻¹)
        (bisectorNormal (T.facetElem bi hbi) p_A1_1_1_3_5_B2_30) =
        bisectorNormal (T.facetElem anext han) p_A1_1_1_3_5_B2_30 := by
    intro ai bi anext hai hbi han kB Mi ran rbi hMi hran hrbi heqv
    set s := (if kB then T.J_g else 1) * (T.facetElem ai hai)⁻¹
    have h1 : applyReal s⁻¹ (bisectorNormal (T.facetElem anext han) p_A1_1_1_3_5_B2_30) =
        bisectorNormal (T.facetElem bi hbi) p_A1_1_1_3_5_B2_30 := by
      rw [T.facetElem_bisector han hran, T.facetElem_bisector hbi hrbi]
      have heq := SVec9.eq_of_eqv heqv
      rw [SMat9.mulVec_toFin9] at heq
      have happR : applyReal s⁻¹ (castR ran.toFin9) =
          ((mulKRightFast T.p_SV T.fp_SV kB Mi).toMatrix.map (Int.castRingHom ℝ)).mulVec (castR ran.toFin9) := by
        ext c
        simp only [applyReal, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj := congrFun (hsinv_app ai hai kB Mi hMi (Pi.single j (1 : ℚ))) c
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
        rw [hj]; norm_cast
      rw [happR]
      ext c
      have hc := congrFun heq c
      simp only [castR, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom] at hc ⊢
      exact_mod_cast hc
    rw [← h1, applyReal_apply_inv]
  have hmap_quad : ∀ (ai bi anext bnext : ℕ) (hai : ai < 4372) (hbi : bi < 4372)
      (han : anext < 4372) (hbn : bnext < 4372) (kB : Bool) (Mi : SMat9) (ran rbi : SVec9),
      T.allMats.get ai = some Mi → T.rTree.get anext = some ran → T.rTree.get bi = some rbi →
      ((mulKRightFast T.p_SV T.fp_SV kB Mi).mulVec ran).eqv rbi = true →
      applyReal ((if kB then T.J_g else 1) * (T.facetElem ai hai)⁻¹)
        (bisectorNormal (T.facetElem ai hai) p_A1_1_1_3_5_B2_30) =
        -bisectorNormal (T.facetElem bnext hbn) p_A1_1_1_3_5_B2_30 →
      ∀ x : Fin 9 → ℝ, onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem ai hai) x →
        B_R x (bisectorNormal (T.facetElem bi hbi) p_A1_1_1_3_5_B2_30) = 0 →
        onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem anext han)
          (applyReal ((if kB then T.J_g else 1) * (T.facetElem ai hai)⁻¹) x) ∧
        B_R (applyReal ((if kB then T.J_g else 1) * (T.facetElem ai hai)⁻¹) x)
          (bisectorNormal (T.facetElem bnext hbn) p_A1_1_1_3_5_B2_30) = 0 := by
    intro ai bi anext bnext hai hbi han hbn kB Mi ran rbi hMi hran hrbi heqv hsr x hxa hxb
    set s := (if kB then T.J_g else 1) * (T.facetElem ai hai)⁻¹
    have hpoly : inDirichletPoly T.G_ret p_A1_1_1_3_5_B2_30 (applyReal s x) := by
      dsimp only [s]; rw [applyReal_mul]
      exact applyReal_K_inDirichletPoly T kB (all_facets_inDirichletPoly T hPairAll hai hxa)
    have hsb := hinc_step ai bi anext hai hbi han kB Mi ran rbi hMi hran hrbi heqv
    have han_0 : B_R (applyReal s x) (bisectorNormal (T.facetElem anext han) p_A1_1_1_3_5_B2_30) = 0 := by
      rw [← hsb, B_R_applyReal]; exact hxb
    have hbn_0 : B_R (applyReal s x) (bisectorNormal (T.facetElem bnext hbn) p_A1_1_1_3_5_B2_30) = 0 := by
      have := B_R_applyReal s x (bisectorNormal (T.facetElem ai hai) p_A1_1_1_3_5_B2_30)
      rw [hsr, B_R_neg_right, hxa.2] at this; linarith
    exact ⟨⟨hpoly, han_0⟩, hbn_0⟩
  have hstep0 := hmap_quad a0 b0 a1 b1 ha0 hb0 ha1 hb1 k0 M0 ra1 rb0 hM0 hra1 hrb0 hi0 hs0r
  have hstep1 := hmap_quad a1 b1 a2 b2 ha1 hb1 ha2 hb2 k1 M1 ra2 rb1 hM1 hra2 hrb1 hi1 hs1r
  have hstep2 := hmap_quad a2 b2 a3 b3 ha2 hb2 ha3 hb3 k2 M2 ra3 rb2 hM2 hra3 hrb2 hi2 hs2r
  have hstep3 := hmap_quad a3 b3 a0 b0 ha3 hb3 ha0 hb0 k3 M3 ra0 rb3 hM3 hra0 hrb3 hi3 hs3r
  have horth_ang : ∀ (ai bi : ℕ) (hai : ai < 4372) (hbi : bi < 4372) (rfai rbi : SVec9),
      T.rfTree.get ai = some rfai → T.rTree.get bi = some rbi → rfai.dotEqZero rbi = true →
      dihedralAngle (bisectorNormal (T.facetElem ai hai) p_A1_1_1_3_5_B2_30)
                    (bisectorNormal (T.facetElem bi hbi) p_A1_1_1_3_5_B2_30) = Real.pi / 2 := by
    intro ai bi hai hbi rfai rbi hrfai hrbi hdot
    apply dihedralAngle_orth
    rw [B_R_symm, T.facetElem_bisector hbi hrbi, T.facetElem_B_R_bisector hai hrfai,
      dotProduct_comm, dotProduct_castR_eq]
    exact_mod_cast SVec9.dot_eq_zero_of_check hdot
  have hang0 := horth_ang a0 b0 ha0 hb0 rfa0 rb0 hrfa0 hrb0 hd0
  have hang1 := horth_ang a1 b1 ha1 hb1 rfa1 rb1 hrfa1 hrb1 hd1
  have hang2 := horth_ang a2 b2 ha2 hb2 rfa2 rb2 hrfa2 hrb2 hd2
  have hang3 := horth_ang a3 b3 ha3 hb3 rfa3 rb3 hrfa3 hrb3 hd3
  have hK_mem : ∀ b : Bool, (if b then T.J_g else 1) = 1 ∨ (if b then T.J_g else 1) = T.J_g := fun b => by
    cases b <;> simp
  have hgr0 : isGenuineRidgeOf T (T.facetElem a0 ha0) (T.facetElem b0 hb0) := ⟨a0, b0, ha0, hb0, rfl, rfl, hg0⟩
  have hgr1 : isGenuineRidgeOf T (T.facetElem a1 ha1) (T.facetElem b1 hb1) := ⟨a1, b1, ha1, hb1, rfl, rfl, hg1⟩
  have hgr2 : isGenuineRidgeOf T (T.facetElem a2 ha2) (T.facetElem b2 hb2) := ⟨a2, b2, ha2, hb2, rfl, rfl, hg2⟩
  have hgr3 : isGenuineRidgeOf T (T.facetElem a3 ha3) (T.facetElem b3 hb3) := ⟨a3, b3, ha3, hb3, rfl, rfl, hg3⟩
  have hfr4 : (List.finRange 4).reverse = [⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] := rfl
  intro pos x0 y0 hsp
  match pos with
  | 0 =>
    simp only [CycleCert.stepPair, Option.some.injEq, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, rfl⟩
    refine ⟨ha0, hb0, 4, by decide,
      fun t => match t.val with | 0 => T.facetElem a0 ha0 | 1 => T.facetElem a1 ha1 | 2 => T.facetElem a2 ha2 | _ => T.facetElem a3 ha3,
      fun t => match t.val with | 0 => T.facetElem b0 hb0 | 1 => T.facetElem b1 hb1 | 2 => T.facetElem b2 hb2 | _ => T.facetElem b3 hb3,
      fun t => match t.val with | 0 => K0 | 1 => K1 | 2 => K2 | _ => K3,
      ⟨rfl, rfl⟩,
      fun t => by fin_cases t <;> [exact hgr0; exact hgr1; exact hgr2; exact hgr3],
      fun t => by fin_cases t <;> [exact hK_mem k0; exact hK_mem k1; exact hK_mem k2; exact hK_mem k3],
      fun t => by fin_cases t <;> [exact ⟨hb1_K, hstep0⟩; exact ⟨hb2_K, hstep1⟩; exact ⟨hb3_K, hstep2⟩; exact ⟨hb0_K, hstep3⟩],
      ?_, ?_⟩
    · rw [hfr4]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; exact hC1
    · simp only [Fin.sum_univ_four, hang0, hang1, hang2, hang3]; ring
  | 1 =>
    simp only [CycleCert.stepPair, Option.some.injEq, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, rfl⟩
    refine ⟨ha1, hb1, 4, by decide,
      fun t => match t.val with | 0 => T.facetElem a1 ha1 | 1 => T.facetElem a2 ha2 | 2 => T.facetElem a3 ha3 | _ => T.facetElem a0 ha0,
      fun t => match t.val with | 0 => T.facetElem b1 hb1 | 1 => T.facetElem b2 hb2 | 2 => T.facetElem b3 hb3 | _ => T.facetElem b0 hb0,
      fun t => match t.val with | 0 => K1 | 1 => K2 | 2 => K3 | _ => K0,
      ⟨rfl, rfl⟩,
      fun t => by fin_cases t <;> [exact hgr1; exact hgr2; exact hgr3; exact hgr0],
      fun t => by fin_cases t <;> [exact hK_mem k1; exact hK_mem k2; exact hK_mem k3; exact hK_mem k0],
      fun t => by fin_cases t <;> [exact ⟨hb2_K, hstep1⟩; exact ⟨hb3_K, hstep2⟩; exact ⟨hb0_K, hstep3⟩; exact ⟨hb1_K, hstep0⟩],
      ?_, ?_⟩
    · rw [hfr4]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; exact hC1_rot1
    · simp only [Fin.sum_univ_four, hang0, hang1, hang2, hang3]; ring
  | 2 =>
    simp only [CycleCert.stepPair, Option.some.injEq, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, rfl⟩
    refine ⟨ha2, hb2, 4, by decide,
      fun t => match t.val with | 0 => T.facetElem a2 ha2 | 1 => T.facetElem a3 ha3 | 2 => T.facetElem a0 ha0 | _ => T.facetElem a1 ha1,
      fun t => match t.val with | 0 => T.facetElem b2 hb2 | 1 => T.facetElem b3 hb3 | 2 => T.facetElem b0 hb0 | _ => T.facetElem b1 hb1,
      fun t => match t.val with | 0 => K2 | 1 => K3 | 2 => K0 | _ => K1,
      ⟨rfl, rfl⟩,
      fun t => by fin_cases t <;> [exact hgr2; exact hgr3; exact hgr0; exact hgr1],
      fun t => by fin_cases t <;> [exact hK_mem k2; exact hK_mem k3; exact hK_mem k0; exact hK_mem k1],
      fun t => by fin_cases t <;> [exact ⟨hb3_K, hstep2⟩; exact ⟨hb0_K, hstep3⟩; exact ⟨hb1_K, hstep0⟩; exact ⟨hb2_K, hstep1⟩],
      ?_, ?_⟩
    · rw [hfr4]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; exact hC1_rot2
    · simp only [Fin.sum_univ_four, hang0, hang1, hang2, hang3]; ring
  | 3 =>
    simp only [CycleCert.stepPair, Option.some.injEq, Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl, rfl⟩
    refine ⟨ha3, hb3, 4, by decide,
      fun t => match t.val with | 0 => T.facetElem a3 ha3 | 1 => T.facetElem a0 ha0 | 2 => T.facetElem a1 ha1 | _ => T.facetElem a2 ha2,
      fun t => match t.val with | 0 => T.facetElem b3 hb3 | 1 => T.facetElem b0 hb0 | 2 => T.facetElem b1 hb1 | _ => T.facetElem b2 hb2,
      fun t => match t.val with | 0 => K3 | 1 => K0 | 2 => K1 | _ => K2,
      ⟨rfl, rfl⟩,
      fun t => by fin_cases t <;> [exact hgr3; exact hgr0; exact hgr1; exact hgr2],
      fun t => by fin_cases t <;> [exact hK_mem k3; exact hK_mem k0; exact hK_mem k1; exact hK_mem k2],
      fun t => by fin_cases t <;> [exact ⟨hb0_K, hstep3⟩; exact ⟨hb1_K, hstep0⟩; exact ⟨hb2_K, hstep1⟩; exact ⟨hb3_K, hstep2⟩],
      ?_, ?_⟩
    · rw [hfr4]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; exact hC1_rot3
    · simp only [Fin.sum_univ_four, hang0, hang1, hang2, hang3]; ring
  | pos + 4 => simp [CycleCert.stepPair] at hsp

private lemma checkCycleOne_sound (T : VerifiedTables)
    (hPairAll : ∀ (k : ℕ) (hk : k < 1093),
      ∃ g' ∈ T.G_ret,
        (g'⁻¹ * (T.facetElem (4 * k) (by omega))⁻¹ = 1 ∨
         g'⁻¹ * (T.facetElem (4 * k) (by omega))⁻¹ = T.J_g) ∧
        ∀ x : Fin 9 → ℝ, onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem (4 * k) (by omega)) x →
          onFacet T.G_ret p_A1_1_1_3_5_B2_30 g' (applyReal (T.facetElem (4 * k) (by omega))⁻¹ x))
    (hGenPd : ∀ (i j : ℕ) (hi : i < 4372) (hj : j < 4372),
      isGenuineD2 T.genuineAdj i j = true →
      posDefGram2 (bisectorNormal (T.facetElem i hi) p_A1_1_1_3_5_B2_30)
                  (bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30))
    {cyc : CycleCert}
    (h : checkCycleOne T.p_SV T.fp_SV T.allMats T.rTree T.rfTree T.invTree T.genuineAdj cyc = true) :
    ValidCycleD1 T cyc := by
  cases cyc with
  | tri a0 b0 k0 a1 b1 k1 a2 b2 k2 => exact checkCycleOne_tri_sound T hPairAll hGenPd h
  | quad a0 b0 k0 a1 b1 k1 a2 b2 k2 a3 b3 k3 => exact checkCycleOne_quad_sound T hPairAll h

lemma checkCyclesRange_raw {p fp : SVec9} {allMats : BTree SMat9} {rTree rfTree : BTree SVec9}
    {invTree : BTree (ℕ × Bool)} {genuineAdj : BTree (List ℕ)} {allCycles : BTree CycleCert}
    {s count : ℕ}
    (h : checkCyclesRange p fp allMats rTree rfTree invTree genuineAdj allCycles s count = true) :
    ∀ c, s ≤ c → c < s + count →
      ∃ cyc : CycleCert, allCycles.get c = some cyc ∧
        checkCycleOne p fp allMats rTree rfTree invTree genuineAdj cyc = true := by
  induction count generalizing s with
  | zero => intro _ hge hlt; omega
  | succ count' ih =>
    unfold checkCyclesRange at h
    cases hget : allCycles.get s with
    | none => simp [hget] at h
    | some cyc =>
      simp only [hget] at h
      cases hone : checkCycleOne p fp allMats rTree rfTree invTree genuineAdj cyc with
      | false => simp [hone] at h
      | true =>
        simp only [hone, nat_add_eq] at h
        intro c hge hlt
        by_cases hcs : c = s
        · subst hcs; exact ⟨cyc, hget, hone⟩
        · exact ih h c (by omega) (by omega)

/-- Coverage witness property for a canonical genuine ridge `(4*k, j)`. -/
def CovOk (numCycles : ℕ) (allCycles : BTree CycleCert) (i j : ℕ) : Prop :=
  (∃ dFwd < 4, ∃ cFwd < numCycles, ∃ posFwd cyc,
    allCycles.get cFwd = some cyc ∧ cyc.stepPair posFwd = some (d2ActIdx dFwd i, d2ActIdx dFwd j)) ∧
  (∃ dRev < 4, ∃ cRev < numCycles, ∃ posRev cyc,
    allCycles.get cRev = some cyc ∧ cyc.stepPair posRev = some (d2ActIdx dRev j, d2ActIdx dRev i))

private lemma checkCovList_sound {numCycles : ℕ} {allCycles : BTree CycleCert} {i : ℕ}
    (genJs : List ℕ) (ws : List CovWitness) (rem : List ℕ)
    (h : checkCovList numCycles allCycles i genJs ws = some rem) :
    ∀ j ∈ genJs, j ∈ rem ∨ CovOk numCycles allCycles i j := by
  induction ws generalizing genJs with
  | nil =>
    simp only [checkCovList, Option.some.injEq] at h; subst h
    intro j hj; exact Or.inl hj
  | cons w restW ih =>
    cases genJs with
    | nil => simp [checkCovList] at h
    | cons j0 restJ =>
      unfold checkCovList at h
      set okFwd := Nat.blt w.dFwd 4 && Nat.blt w.cFwd numCycles &&
        (match allCycles.get w.cFwd with
         | some cyc => match cyc.stepPair w.posFwd with
           | some (a, b) => Nat.beq a (d2ActIdx w.dFwd i) && Nat.beq b (d2ActIdx w.dFwd j0)
           | none => false
         | none => false)
      set okRev := Nat.blt w.dRev 4 && Nat.blt w.cRev numCycles &&
        (match allCycles.get w.cRev with
         | some cyc => match cyc.stepPair w.posRev with
           | some (a, b) => Nat.beq a (d2ActIdx w.dRev j0) && Nat.beq b (d2ActIdx w.dRev i)
           | none => false
         | none => false)
      change (match okFwd && okRev with
              | false => none
              | true => checkCovList numCycles allCycles i restJ restW) = some rem at h
      cases hok : okFwd && okRev with
      | false => rw [hok] at h; dsimp only at h; cases h
      | true =>
        rw [hok] at h; dsimp only at h
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hrest
        · right
          dsimp only [okFwd, okRev] at hok
          simp only [Bool.and_eq_true, Nat.blt_eq] at hok
          rcases hok with ⟨⟨⟨hdF, hcF⟩, hmF⟩, ⟨⟨hdR, hcR⟩, hmR⟩⟩
          constructor
          · cases hget : allCycles.get w.cFwd with
            | none => simp [hget] at hmF
            | some cyc =>
              rw [hget] at hmF; dsimp only at hmF
              cases hsp : cyc.stepPair w.posFwd with
              | none => simp [hsp] at hmF
              | some ab =>
                rcases ab with ⟨a, b⟩
                rw [hsp] at hmF; dsimp only at hmF
                simp only [Bool.and_eq_true, Nat.beq_eq] at hmF
                exact ⟨w.dFwd, hdF, w.cFwd, hcF, w.posFwd, cyc, hget, hmF.1 ▸ hmF.2 ▸ hsp⟩
          · cases hget : allCycles.get w.cRev with
            | none => simp [hget] at hmR
            | some cyc =>
              rw [hget] at hmR; dsimp only at hmR
              cases hsp : cyc.stepPair w.posRev with
              | none => simp [hsp] at hmR
              | some ab =>
                rcases ab with ⟨a, b⟩
                rw [hsp] at hmR; dsimp only at hmR
                simp only [Bool.and_eq_true, Nat.beq_eq] at hmR
                exact ⟨w.dRev, hdR, w.cRev, hcR, w.posRev, cyc, hget, hmR.1 ▸ hmR.2 ▸ hsp⟩
        · exact ih restJ h j hrest

private lemma checkCovChunks_sound {numCycles : ℕ} {allCycles : BTree CycleCert} {i : ℕ}
    (chunks : List (List CovWitness)) (genJs : List ℕ)
    (h : checkCovChunks numCycles allCycles i genJs chunks = true) :
    ∀ j ∈ genJs, CovOk numCycles allCycles i j := by
  induction chunks generalizing genJs with
  | nil =>
    unfold checkCovChunks at h
    cases genJs with
    | nil => intro _ hj; cases hj
    | cons _ _ => simp at h
  | cons chunk rest ih =>
    unfold checkCovChunks at h
    cases hmid : checkCovList numCycles allCycles i genJs chunk with
    | none => simp [hmid] at h
    | some genJs' =>
      simp only [hmid] at h
      intro j hj
      rcases checkCovList_sound genJs chunk genJs' hmid j hj with hrem | hok
      · exact ih genJs' h j hrem
      · exact hok

lemma checkCycleCoverageShard_sound {numCycles : ℕ} {genuineAdj : BTree (List ℕ)}
    {allCycles : BTree CycleCert}
    {shard : List (ℕ × List (List CovWitness))}
    (h : checkCycleCoverageShard numCycles genuineAdj allCycles shard = true) :
    ∀ p ∈ shard, ∃ genJs, genuineAdj.get p.1 = some genJs ∧
      ∀ j ∈ genJs, CovOk numCycles allCycles (4 * p.1) j := by
  induction shard with
  | nil => intro _ hp; cases hp
  | cons hd rest ih =>
    rcases hd with ⟨k, covChunks⟩
    unfold checkCycleCoverageShard at h
    cases hgen : genuineAdj.get k with
    | none => simp [hgen] at h
    | some genJs =>
      simp only [hgen, nat_mul_eq] at h
      cases hchk : checkCovChunks numCycles allCycles (4 * k) genJs covChunks with
      | false => rw [hchk] at h; dsimp only at h; exact Bool.noConfusion h
      | true =>
        rw [hchk] at h; dsimp only at h
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact ⟨genJs, hgen, checkCovChunks_sound covChunks genJs hchk⟩
        · exact ih h p hmem

/-! ### 5. Master Assembly: `buildPoincareDirichletCertD2Core` -/

/-- Assemble a complete `PoincareDirichletCertD2Core` for `A1.1.1.3.5_B2.30` from a `VerifiedTables`
instance and the five sharded verification witnesses. -/
def buildPoincareDirichletCertD2Core (T : VerifiedTables) (numCycles : ℕ) (allCycles : BTree CycleCert)
    (hGenAll : ∀ (k : ℕ) (hk : k < 1093),
      ∃ wQ : Fin 9 → ℚ,
        B_R (castQ wQ) (castQ wQ) < 0 ∧
        B_R (castQ wQ) (castR p_A1_1_1_3_5_B2_30) < 0 ∧
        B_R (castQ wQ) (bisectorNormal (T.facetElem (4 * k) (by omega)) p_A1_1_1_3_5_B2_30) = 0 ∧
        ∀ h ∈ T.G_ret, h ≠ T.facetElem (4 * k) (by omega) →
          B_R (castQ wQ) (bisectorNormal h p_A1_1_1_3_5_B2_30) < 0)
    (hPairAll : ∀ (k : ℕ) (hk : k < 1093),
      ∃ g' ∈ T.G_ret,
        (g'⁻¹ * (T.facetElem (4 * k) (by omega))⁻¹ = 1 ∨
         g'⁻¹ * (T.facetElem (4 * k) (by omega))⁻¹ = T.J_g) ∧
        ∀ x : Fin 9 → ℝ, onFacet T.G_ret p_A1_1_1_3_5_B2_30 (T.facetElem (4 * k) (by omega)) x →
          onFacet T.G_ret p_A1_1_1_3_5_B2_30 g' (applyReal (T.facetElem (4 * k) (by omega))⁻¹ x))
    (hRidgeAll : ∀ (k : ℕ) (hk : k < 1093),
      (∃ genJs, T.genuineAdj.get k = some genJs ∧
        ∀ x ∈ genJs, 4 * k < x ∧ ∃ hx : x < 4372,
          posDefGram2 (bisectorNormal (T.facetElem (4 * k) (by omega)) p_A1_1_1_3_5_B2_30)
                      (bisectorNormal (T.facetElem x hx) p_A1_1_1_3_5_B2_30)) ∧
      (∀ (j : ℕ) (hj : j < 4372), 4 * k < j → RidgeProp T (4 * k) j (by omega) hj))
    (hCyclesAll : ∀ c < numCycles,
      ∃ cyc : CycleCert, allCycles.get c = some cyc ∧
        checkCycleOne T.p_SV T.fp_SV T.allMats T.rTree T.rfTree T.invTree T.genuineAdj cyc = true)
    (hCovAll : ∀ k < 1093,
      ∃ genJs, T.genuineAdj.get k = some genJs ∧
        ∀ j ∈ genJs, CovOk numCycles allCycles (4 * k) j) :
    PoincareDirichletCertD2Core T.X_g T.J_g S_g_A1_1_1_3_5_B2_30 p_A1_1_1_3_5_B2_30 xi_A1_1_1_3_5_B2_30 := by
  have hGenPd : ∀ (i j : ℕ) (hi : i < 4372) (hj : j < 4372),
      isGenuineD2 T.genuineAdj i j = true →
      posDefGram2 (bisectorNormal (T.facetElem i hi) p_A1_1_1_3_5_B2_30)
                  (bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30) := by
    intro i j hi hj hgen
    have hne : i ≠ j := (isGenuineD2_bounds hgen).2.2
    obtain ⟨hmod, huv_lt, hv_lt, m, hm, hcases⟩ := canonD2Pair_spec hi hj hne
    set uv := canonD2Pair i j
    set k := uv.1 / 4
    have hk : k < 1093 := by omega
    have hu_eq : 4 * k = uv.1 := by omega
    simp only [isGenuineD2, Bool.and_eq_true] at hgen
    have hmem_lst : ∃ lst, T.genuineAdj.get k = some lst ∧ uv.2 ∈ lst := by
      have h2 := hgen.2
      have hmod0 : Nat.beq (Nat.mod uv.1 4) 0 = true := Nat.beq_eq.mpr (by rw [nat_mod_eq]; exact hmod)
      change (match Nat.beq (Nat.mod uv.1 4) 0, T.genuineAdj.get (Nat.div uv.1 4) with
        | true, some lst => memNat uv.2 lst | _, _ => false) = true at h2
      rw [hmod0, nat_div_eq] at h2
      change (match true, T.genuineAdj.get k with
        | true, some lst => memNat uv.2 lst | _, _ => false) = true at h2
      cases hget : T.genuineAdj.get k with
      | none => simp only [hget] at h2; exact Bool.noConfusion h2
      | some lst =>
        simp only [hget] at h2
        exact ⟨lst, rfl, memNat_iff.mp h2⟩
    obtain ⟨lst, hget_lst, hv_mem⟩ := hmem_lst
    obtain ⟨⟨genJs, hget_gen, hpd_all⟩, _⟩ := hRidgeAll k hk
    have heq_lst : genJs = lst := Option.some.inj (hget_gen.symm.trans hget_lst)
    subst heq_lst
    obtain ⟨_, hv_lt', hpd_uv⟩ := hpd_all uv.2 hv_mem
    set d := d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m
    have hbi := bisectorNormal_d2 T hm hi
    have hbj := bisectorNormal_d2 T hm hj
    have hpd_d2 : posDefGram2 (applyReal d (bisectorNormal (T.facetElem i hi) p_A1_1_1_3_5_B2_30))
                              (applyReal d (bisectorNormal (T.facetElem j hj) p_A1_1_1_3_5_B2_30)) := by
      rw [← hbi, ← hbj]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · convert hpd_uv using 1
        · congr 2; exact h1.trans hu_eq.symm
        · congr 2
      · apply posDefGram2_symm
        convert hpd_uv using 1
        · congr 2; exact h2.trans hu_eq.symm
        · congr 2
    have hback := posDefGram2_applyReal (g := d) hpd_d2
    rwa [← applyReal_mul, ← applyReal_mul, T.hd2_sq hm, applyReal_one, applyReal_one] at hback
  have hCyclesValid : ∀ c < numCycles, ∃ cyc, allCycles.get c = some cyc ∧ ValidCycleD1 T cyc := by
    intro c hc
    obtain ⟨cyc, hget, hok⟩ := hCyclesAll c hc
    exact ⟨cyc, hget, checkCycleOne_sound T hPairAll hGenPd hok⟩
  refine
    { rep_facets := T.rep_facets
      reps_mem := by
        intro g hg
        rw [T.rep_facets_mem_iff] at hg
        rcases hg with ⟨k, hk, rfl⟩
        exact T.facetElem_mem_Gamma (by omega)
      reps_nonempty := T.rep_facets_nonempty
      reps_future := by
        intro g hg
        rw [T.rep_facets_mem_iff] at hg
        rcases hg with ⟨k, hk, rfl⟩
        exact T.facetElem_future (by omega)
      genuine_reps := by
        intro g hg
        rw [T.rep_facets_mem_iff] at hg
        rcases hg with ⟨k, hk, rfl⟩
        exact hGenAll k hk
      rep_pairings_and_gen := by
        refine ⟨?_, Subgroup.subset_closure (Or.inr T.X_g_mem_G_ret)⟩
        intro g hg
        rw [T.rep_facets_mem_iff] at hg
        rcases hg with ⟨k, hk, rfl⟩
        exact hPairAll k hk
      isGenuineRidge := isGenuineRidgeOf T
      isGenuineRidge_props := by
        dsimp only
        rintro g₁ g₂ ⟨i, j, hi, hj, rfl, rfl, hgen⟩
        have hne : i ≠ j := (isGenuineD2_bounds hgen).2.2
        exact ⟨T.G_ret_mem_iff.mpr ⟨i, hi, rfl⟩, T.G_ret_mem_iff.mpr ⟨j, hj, rfl⟩,
          T.facetElem_inj hi hj hne, hGenPd i j hi hj hgen⟩
      isGenuineRidge_d2 := by
        rintro d hd g₁ g₂ ⟨i, j, hi, hj, rfl, rfl, hgen⟩
        simp only [d2Elems, List.mem_cons, List.not_mem_nil, or_false] at hd
        have hex_m : ∃ m < 4, d = d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m := by
          rcases hd with rfl | rfl | rfl | rfl
          · exact ⟨0, by decide, rfl⟩
          · exact ⟨1, by decide, rfl⟩
          · exact ⟨2, by decide, rfl⟩
          · exact ⟨3, by decide, rfl⟩
        obtain ⟨m, hm, rfl⟩ := hex_m
        exact ⟨d2ActIdx m i, d2ActIdx m j, d2ActIdx_lt hm hi, d2ActIdx_lt hm hj,
          (T.facetElem_d2 hi hm).symm, (T.facetElem_d2 hj hm).symm, (isGenuineD2_d2 hm).mpr hgen⟩
      ridge_classification_d2 := by
        dsimp only
        intro g₁ hg₁ g₂ hg₂ hne hpd
        change g₁ ∈ T.G_ret at hg₁
        change g₂ ∈ T.G_ret at hg₂
        rw [T.G_ret_mem_iff] at hg₁ hg₂
        rcases hg₁ with ⟨i, hi, rfl⟩
        rcases hg₂ with ⟨j, hj, rfl⟩
        have hij : i ≠ j := fun heq => hne (by subst heq; rfl)
        obtain ⟨hmod, huv_lt, hv_lt, m, hm, hcases⟩ := canonD2Pair_spec hi hj hij
        set uv := canonD2Pair i j
        set k := uv.1 / 4
        have hk : k < 1093 := by omega
        have hu_eq : 4 * k = uv.1 := by omega
        set d := d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m
        refine ⟨d, d2GroupElem_mem hm, ?_⟩
        have hrp := (hRidgeAll k hk).2 uv.2 hv_lt (by omega)
        have hpd_d := posDefGram2_applyReal (g := d) hpd
        rw [← bisectorNormal_d2 T hm hi, ← bisectorNormal_d2 T hm hj] at hpd_d
        have hpd_uv : posDefGram2 (bisectorNormal (T.facetElem (4 * k) (by omega)) p_A1_1_1_3_5_B2_30)
                                  (bisectorNormal (T.facetElem uv.2 hv_lt) p_A1_1_1_3_5_B2_30) := by
          rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · convert hpd_d using 1
            · congr 2; exact hu_eq.trans h1.symm
            · congr 2; exact h2.symm
          · apply posDefGram2_symm
            convert hpd_d using 1
            · congr 2; exact h1.symm
            · congr 2; exact hu_eq.trans h2.symm
        rcases hrp with hnpd | hgen | hforce
        · exact absurd hpd_uv hnpd
        · left
          refine ⟨d2ActIdx m i, d2ActIdx m j, d2ActIdx_lt hm hi, d2ActIdx_lt hm hj,
            (T.facetElem_d2 hi hm).symm, (T.facetElem_d2 hj hm).symm, ?_⟩
          rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, ← hu_eq]; exact hgen
          · rw [h1, h2, ← hu_eq]; exact isGenuineD2_swap.mp hgen
        · right
          intro x hpoly hx1 hx2
          rw [← T.facetElem_d2 hi hm] at hx1 ⊢
          rw [← T.facetElem_d2 hj hm] at hx2 ⊢
          rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h1' : T.facetElem (d2ActIdx m i) (d2ActIdx_lt hm hi) = T.facetElem (4 * k) (by omega) := by
              congr 1; exact h1.trans hu_eq.symm
            have h2' : T.facetElem (d2ActIdx m j) (d2ActIdx_lt hm hj) = T.facetElem uv.2 hv_lt := by
              congr 1
            rw [h1'] at hx1 ⊢
            rw [h2'] at hx2 ⊢
            exact hforce x hpoly hx1 hx2
          · have h1' : T.facetElem (d2ActIdx m i) (d2ActIdx_lt hm hi) = T.facetElem uv.2 hv_lt := by
              congr 1
            have h2' : T.facetElem (d2ActIdx m j) (d2ActIdx_lt hm hj) = T.facetElem (4 * k) (by omega) := by
              congr 1; exact h2.trans hu_eq.symm
            rw [h1'] at hx1 ⊢
            rw [h2'] at hx2 ⊢
            obtain ⟨h, hh, hne1, hne2, hxh⟩ := hforce x hpoly hx2 hx1
            exact ⟨h, hh, hne2, hne1, hxh⟩
      ridge_cycles_d2 := by
        dsimp only
        rintro g₁ g₂ ⟨i, j, hi, hj, rfl, rfl, hgen⟩
        have hij : i ≠ j := (isGenuineD2_bounds hgen).2.2
        obtain ⟨hmod, huv_lt, hv_lt, m, hm, hcases⟩ := canonD2Pair_spec hi hj hij
        set uv := canonD2Pair i j
        set k := uv.1 / 4
        have hk : k < 1093 := by omega
        have hu_eq : 4 * k = uv.1 := by omega
        simp only [isGenuineD2, Bool.and_eq_true] at hgen
        have hv_mem : ∃ lst, T.genuineAdj.get k = some lst ∧ uv.2 ∈ lst := by
          have h2 := hgen.2
          have hmod0 : Nat.beq (Nat.mod uv.1 4) 0 = true := Nat.beq_eq.mpr (by rw [nat_mod_eq]; exact hmod)
          change (match Nat.beq (Nat.mod uv.1 4) 0, T.genuineAdj.get (Nat.div uv.1 4) with
            | true, some lst => memNat uv.2 lst | _, _ => false) = true at h2
          rw [hmod0, nat_div_eq] at h2
          change (match true, T.genuineAdj.get k with
            | true, some lst => memNat uv.2 lst | _, _ => false) = true at h2
          cases hget : T.genuineAdj.get k with
          | none => simp only [hget] at h2; exact Bool.noConfusion h2
          | some lst => simp only [hget] at h2; exact ⟨lst, rfl, memNat_iff.mp h2⟩
        obtain ⟨lst, hget_lst, hv_in⟩ := hv_mem
        obtain ⟨genJs, hget_gen, hcov⟩ := hCovAll k hk
        have heq_lst : genJs = lst := Option.some.inj (hget_gen.symm.trans hget_lst)
        subst heq_lst
        obtain ⟨hcovFwd, hcovRev⟩ := hcov uv.2 hv_in
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨dFwd, hdF, cFwd, hcF, posFwd, cyc, hgetC, hsp⟩ := hcovFwd
          obtain ⟨cyc', hgetC', hvalid⟩ := hCyclesValid cFwd hcF
          have hceq : cyc' = cyc := Option.some.inj (hgetC'.symm.trans hgetC)
          subst hceq
          set m' := xor2Bit dFwd m
          have hm' : m' < 4 := xor2Bit_lt hdF hm
          have hmi : d2ActIdx m' i = d2ActIdx dFwd (4 * k) := by
            rw [← d2ActIdx_comp hdF hm, h1, hu_eq]
          have hmj : d2ActIdx m' j = d2ActIdx dFwd uv.2 := by
            rw [← d2ActIdx_comp hdF hm, h2]
          obtain ⟨ha0, hb0, L, hL, a, b, kf, ⟨ha0_eq, hb0_eq⟩, hgen_ab, hkf, htrans, hC1, hsum⟩ :=
            hvalid posFwd (d2ActIdx dFwd (4 * k)) (d2ActIdx dFwd uv.2) hsp
          refine ⟨d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m', d2GroupElem_mem hm', L, 1, hL, a, b, kf, le_rfl,
            ?_, hgen_ab, hkf, htrans, ?_, ?_⟩
          · constructor
            · rw [ha0_eq, ← T.facetElem_d2 hi hm']; congr 1; exact hmi.symm
            · rw [hb0_eq, ← T.facetElem_d2 hj hm']; congr 1; exact hmj.symm
          · exact ⟨by simpa using hC1, fun t ht1 htlt => by omega⟩
          · simpa using hsum
        · obtain ⟨dRev, hdR, cRev, hcR, posRev, cyc, hgetC, hsp⟩ := hcovRev
          obtain ⟨cyc', hgetC', hvalid⟩ := hCyclesValid cRev hcR
          have hceq : cyc' = cyc := Option.some.inj (hgetC'.symm.trans hgetC)
          subst hceq
          set m' := xor2Bit dRev m
          have hm' : m' < 4 := xor2Bit_lt hdR hm
          have hmi : d2ActIdx m' i = d2ActIdx dRev uv.2 := by
            rw [← d2ActIdx_comp hdR hm, h1]
          have hmj : d2ActIdx m' j = d2ActIdx dRev (4 * k) := by
            rw [← d2ActIdx_comp hdR hm, h2, hu_eq]
          obtain ⟨ha0, hb0, L, hL, a, b, kf, ⟨ha0_eq, hb0_eq⟩, hgen_ab, hkf, htrans, hC1, hsum⟩ :=
            hvalid posRev (d2ActIdx dRev uv.2) (d2ActIdx dRev (4 * k)) hsp
          refine ⟨d2GroupElem T.J_g S_g_A1_1_1_3_5_B2_30 m', d2GroupElem_mem hm', L, 1, hL, a, b, kf, le_rfl,
            ?_, hgen_ab, hkf, htrans, ?_, ?_⟩
          · constructor
            · rw [ha0_eq, ← T.facetElem_d2 hi hm']; congr 1; exact hmi.symm
            · rw [hb0_eq, ← T.facetElem_d2 hj hm']; congr 1; exact hmj.symm
          · exact ⟨by simpa using hC1, fun t ht1 htlt => by omega⟩
          · simpa using hsum
      xi_isotropic := by
        have h := A1_1_1_3_5_B2_30_obstructions.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [B_UA7_L_eq] at h; exact h
      xi_future := by
        have h := A1_1_1_3_5_B2_30_obstructions.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [B_UA7_L_eq] at h
        change B_Z p_A1_1_1_3_5_B2_30 xi_A1_1_1_3_5_B2_30 = -3 at h; omega
      xi_strict_opening := by
        dsimp only
        intro g hg
        change g ∈ T.G_ret at hg
        rw [T.G_ret_mem_iff] at hg
        rcases hg with ⟨i, hi, rfl⟩
        exact T.facetElem_xi hi }

end HGM.Lorentzian.PoincareCertBridge
