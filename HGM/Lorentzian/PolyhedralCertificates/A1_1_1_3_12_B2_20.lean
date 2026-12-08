import HGM.Lorentzian.Polyhedral.CertFast
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q00
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q01
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q02
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q03
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q04
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q05
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q06
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q07
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q08
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q09
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q10
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q11
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q12
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q13
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q14
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q15
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q16
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q17
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20_Q18

/-!
# Unconditional Pure-Kernel 19-State DFA Orbit-Barrier Certificate for `A1.1.1.3.12_B2.20` (`ordX = 20`, 3,828 walls)
-/

open Matrix
open HGM.Lorentzian.PolyhedralBarrier
open HGM.Lorentzian.PolyhedralCertFast
open HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20

namespace HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20

private def wallsListOf (q : Fin 19) : List (Fin 9 → ℤ) :=
  (wallsTreeOf q).toList.map SVec9.toFin9

private theorem X_M_eq : X_M.toMatrix = X_mat_A1_1_1_3_12_B2_20 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem J_M_eq : J_M.toMatrix = J_mat_A1_1_1_3_12_B2_20 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem pX_V_eq : pX_V.toFin9 = pX_A1_1_1_3_12_B2_20 := by
  ext i; fin_cases i <;> rfl

private theorem qPX_V_eq : qPX_V.toFin9 = Q_UA7.mulVec pX_V.toFin9 := by
  ext i; fin_cases i <;> rfl

private theorem u_V_eq : u_V.toFin9 = u_A1_1_1_3_12_B2_20 := by
  ext i; fin_cases i <;> rfl

private theorem v_V_eq : v_V.toFin9 = v_A1_1_1_3_12_B2_20 := by
  ext i; fin_cases i <;> rfl

private theorem w1_V_eq :
    w1_V.toFin9 = fun i => B_Z pX_V.toFin9 v_V.toFin9 * u_V.toFin9 i - B_Z pX_V.toFin9 u_V.toFin9 * v_V.toFin9 i := by
  ext i; fin_cases i <;> rfl

private theorem w2_V_eq :
    w2_V.toFin9 = fun i => (1 : ℤ) * (-B_Z pX_V.toFin9 u_V.toFin9) * u_V.toFin9 i := by
  ext i; fin_cases i <;> rfl

private theorem hpp_V : B_Z pX_V.toFin9 pX_V.toFin9 < 0 :=
  SVec9.B_lt_zero_of_check check_hpp

private theorem trans_sound_of_check (q q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (certs : List FarkasCert)
    (hchk : checkImpZip (wallsTreeOf q) (MpbOf k) qPX_V (wallsPreOf q') certs = true) :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  have hi : k - 1 < 19 := by omega
  have hall := checkModelEdges_true
  simp only [checkModelEdges, List.all_eq_true, List.mem_range] at hall
  have he := hall (k - 1) hi
  have hk_eq : Nat.add (k - 1) 1 = k := by change k - 1 + 1 = k; omega
  simp only [hk_eq, Bool.and_eq_true] at he
  have hM_inv : (J_M.mul (X_M.pow k)).toMatrix * (MpbOf k).toMatrix = 1 :=
    SMat9.mul_eq_one_of_check he.1.1
  have hM_orth : (J_M.mul (X_M.pow k)).toMatrix.transpose * Q_UA7 *
      (J_M.mul (X_M.pow k)).toMatrix = Q_UA7 :=
    SMat9.orth_of_check he.1.2
  have hsheet : B_Z pX_V.toFin9 ((J_M.mul (X_M.pow k)).toMatrix.mulVec pX_V.toFin9) < 0 := by
    rw [← SMat9.mulVec_toFin9]; exact SVec9.B_lt_zero_of_check he.2
  have hchk' : checkImpZip (wallsTreeOf q) (MpbOf k) qPX_V (wallsTreeOf q').toList certs = true := by
    rw [wallsTreeOf_toList_eq]; exact hchk
  have hres := checkImpZip_sound hpp_V qPX_V_eq hM_orth hM_inv hsheet hchk'
  have hM_mat : (J_M.mul (X_M.pow k)).toMatrix = J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k := by
    rw [SMat9.mul_toMatrix, SMat9.pow_toMatrix, J_M_eq, X_M_eq]
  rw [hM_mat, pX_V_eq] at hres
  exact hres

private theorem base_in :
    castR (J_mat_A1_1_1_3_12_B2_20.mulVec pX_A1_1_1_3_12_B2_20) ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨0, by decide⟩) := by
  have hv0_neg : B_Z (J_M.mulVec pX_V).toFin9 (J_M.mulVec pX_V).toFin9 < 0 :=
    SVec9.B_lt_zero_of_check check_hv0_neg
  have hv0_pX : B_Z (J_M.mulVec pX_V).toFin9 pX_V.toFin9 < 0 :=
    SVec9.B_lt_zero_of_check check_hv0_pX
  have h := checkBaseIn_sound hv0_neg hv0_pX checkBaseIn_true
  rw [SMat9.mulVec_toFin9, J_M_eq, pX_V_eq] at h
  exact h

private theorem dfa_accepts_inv (ks : List ℕ)
    (hks : ∀ k ∈ ks, 1 ≤ k ∧ k < 20)
    (hav : AvoidsForbid forbid_A1_1_1_3_12_B2_20 ks) :
    ∃ q : Fin 19,
      ks.foldl (fun oq k => oq.bind (fun s => delta18 s k)) (some ⟨0, by decide⟩) = some q ∧
      ∃ pre : List ℕ, ks = pre ++ stateSuffix18 q := by
  induction ks using List.reverseRecOn with
  | nil =>
    exact ⟨⟨0, by decide⟩, rfl, [], rfl⟩
  | append_singleton xs k ih =>
    have hxs : ∀ a ∈ xs, 1 ≤ a ∧ a < 20 := fun a ha => hks a (List.mem_append_left _ ha)
    have hk : 1 ≤ k ∧ k < 20 := hks k (List.mem_append_right _ (List.mem_singleton_self k))
    have hav_xs : AvoidsForbid forbid_A1_1_1_3_12_B2_20 xs := by
      intro fw hfw pre suf heq
      exact hav fw hfw pre (suf ++ [k]) (by rw [heq]; simp [List.append_assoc])
    obtain ⟨q, hfold, pre, hpre⟩ := ih hxs hav_xs
    have hstep := checkDelta18Step_true
    simp only [checkDelta18Step, List.all_eq_true] at hstep
    have hq_mem : q ∈ List.finRange 19 := List.mem_finRange q
    have hi_mem : k - 1 ∈ List.range 19 := List.mem_range.mpr (by omega)
    have hst := hstep q hq_mem (k - 1) hi_mem
    have hk_eq : Nat.add (k - 1) 1 = k := by change k - 1 + 1 = k; omega
    simp only [hk_eq] at hst
    cases hd : delta18 q k with
    | none =>
      rw [hd] at hst
      simp only [decide_eq_true_eq] at hst
      exfalso
      exact hav (stateSuffix18 q ++ [k]) hst pre [] (by rw [hpre]; simp [List.append_assoc])
    | some q' =>
      rw [hd] at hst
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
      refine ⟨q', ?_, pre ++ (stateSuffix18 q ++ [k]).take ((stateSuffix18 q ++ [k]).length - (stateSuffix18 q').length), ?_⟩
      · rw [List.foldl_append, hfold]
        simp [hd]
      · have hsplit := List.take_append_drop ((stateSuffix18 q ++ [k]).length - (stateSuffix18 q').length)
          (stateSuffix18 q ++ [k])
        rw [hst.2] at hsplit
        calc xs ++ [k] = pre ++ (stateSuffix18 q ++ [k]) := by rw [hpre, List.append_assoc]
          _ = pre ++ ((stateSuffix18 q ++ [k]).take ((stateSuffix18 q ++ [k]).length - (stateSuffix18 q').length) ++
                stateSuffix18 q') := by rw [hsplit]
          _ = _ := by rw [List.append_assoc]

private theorem dfa_accepts (ks : List ℕ)
    (hks : ∀ k ∈ ks, 1 ≤ k ∧ k < 20)
    (hav : AvoidsForbid forbid_A1_1_1_3_12_B2_20 ks) :
    ∃ q : Fin 19,
      ks.foldl (fun oq k => oq.bind (fun s => delta18 s k)) (some ⟨0, by decide⟩) = some q :=
  let ⟨q, hq, _⟩ := dfa_accepts_inv ks hks hav
  ⟨q, hq⟩

private theorem escape_all (q : Fin 19) :
    ∀ k₀ : ℕ, k₀ < 20 →
      ∃ a ∈ wallsListOf q,
        let w1 : Fin 9 → ℤ := fun i => B_Z pX_A1_1_1_3_12_B2_20 v_A1_1_1_3_12_B2_20 * u_A1_1_1_3_12_B2_20 i - B_Z pX_A1_1_1_3_12_B2_20 u_A1_1_1_3_12_B2_20 * v_A1_1_1_3_12_B2_20 i
        let w2 : Fin 9 → ℤ := fun i => (1 : ℤ) * (-B_Z pX_A1_1_1_3_12_B2_20 u_A1_1_1_3_12_B2_20) * u_A1_1_1_3_12_B2_20 i
        let Xinv := X_mat_A1_1_1_3_12_B2_20 ^ ((20 - k₀) % 20)
        let c2 := B_Z (Xinv.mulVec w2) a
        let c1 := B_Z (Xinv.mulVec w1) a
        let c0 := B_Z (Xinv.mulVec pX_A1_1_1_3_12_B2_20) a
        0 < c2 ∧ 0 < c2 * (5 : ℤ) * (5 : ℤ) + c1 * (5 : ℤ) + c0 ∧
        0 ≤ 2 * c2 * (5 : ℤ) + c1 := by
  match q with
  | ⟨0, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q0
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨1, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q1
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨2, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q2
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨3, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q3
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨4, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q4
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨5, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q5
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨6, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q6
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨7, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q7
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨8, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q8
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨9, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q9
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨10, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q10
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨11, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q11
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨12, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q12
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨13, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q13
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨14, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q14
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨15, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q15
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨16, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q16
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨17, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q17
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨18, _⟩ =>
    have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_q18
    rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
    exact hres
  | ⟨_ + 19, h⟩ => exact absurd h (by omega)

private theorem trans_from_q0 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨0, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨0, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 1 (by decide) (by decide) certs_0_1 check_tr_0_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_0_2 check_tr_0_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨1, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨1, by decide⟩ 3 (by decide) (by decide) certs_0_3 check_tr_0_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_0_4 check_tr_0_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_0_5 check_tr_0_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_0_6 check_tr_0_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_0_7 check_tr_0_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_0_8 check_tr_0_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_0_9 check_tr_0_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_0_10 check_tr_0_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_0_11 check_tr_0_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_0_12 check_tr_0_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_0_13 check_tr_0_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_0_14 check_tr_0_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_0_15 check_tr_0_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_0_16 check_tr_0_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 17 (by decide) (by decide) certs_0_17 check_tr_0_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_0_18 check_tr_0_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨10, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨0, by decide⟩ ⟨10, by decide⟩ 19 (by decide) (by decide) certs_0_19 check_tr_0_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q1 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨1, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨1, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨2, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨2, by decide⟩ 1 (by decide) (by decide) certs_1_1 check_tr_1_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_1_2 check_tr_1_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨1, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨1, by decide⟩ 3 (by decide) (by decide) certs_1_3 check_tr_1_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_1_4 check_tr_1_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_1_5 check_tr_1_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_1_6 check_tr_1_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_1_7 check_tr_1_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_1_8 check_tr_1_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_1_9 check_tr_1_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_1_10 check_tr_1_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_1_11 check_tr_1_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_1_12 check_tr_1_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_1_13 check_tr_1_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_1_14 check_tr_1_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_1_15 check_tr_1_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_1_16 check_tr_1_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 17 (by decide) (by decide) certs_1_17 check_tr_1_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_1_18 check_tr_1_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨10, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨1, by decide⟩ ⟨10, by decide⟩ 19 (by decide) (by decide) certs_1_19 check_tr_1_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q2 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨2, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨2, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 1 (by decide) (by decide) certs_2_1 check_tr_2_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_2_2 check_tr_2_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨3, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨3, by decide⟩ 3 (by decide) (by decide) certs_2_3 check_tr_2_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_2_4 check_tr_2_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_2_5 check_tr_2_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_2_6 check_tr_2_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_2_7 check_tr_2_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_2_8 check_tr_2_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_2_9 check_tr_2_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_2_10 check_tr_2_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_2_11 check_tr_2_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_2_12 check_tr_2_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_2_13 check_tr_2_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_2_14 check_tr_2_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_2_15 check_tr_2_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_2_16 check_tr_2_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 17 (by decide) (by decide) certs_2_17 check_tr_2_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_2_18 check_tr_2_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨10, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨2, by decide⟩ ⟨10, by decide⟩ 19 (by decide) (by decide) certs_2_19 check_tr_2_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q3 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨3, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨3, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨4, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨4, by decide⟩ 1 (by decide) (by decide) certs_3_1 check_tr_3_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_3_2 check_tr_3_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨1, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨1, by decide⟩ 3 (by decide) (by decide) certs_3_3 check_tr_3_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_3_4 check_tr_3_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_3_5 check_tr_3_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_3_6 check_tr_3_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_3_7 check_tr_3_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_3_8 check_tr_3_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_3_9 check_tr_3_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_3_10 check_tr_3_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_3_11 check_tr_3_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_3_12 check_tr_3_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_3_13 check_tr_3_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_3_14 check_tr_3_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_3_15 check_tr_3_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_3_16 check_tr_3_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 17 (by decide) (by decide) certs_3_17 check_tr_3_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_3_18 check_tr_3_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨10, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨3, by decide⟩ ⟨10, by decide⟩ 19 (by decide) (by decide) certs_3_19 check_tr_3_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q4 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨4, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨4, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 1 (by decide) (by decide) certs_4_1 check_tr_4_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_4_2 check_tr_4_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨5, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨5, by decide⟩ 3 (by decide) (by decide) certs_4_3 check_tr_4_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_4_4 check_tr_4_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_4_5 check_tr_4_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_4_6 check_tr_4_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_4_7 check_tr_4_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_4_8 check_tr_4_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_4_9 check_tr_4_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_4_10 check_tr_4_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_4_11 check_tr_4_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_4_12 check_tr_4_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_4_13 check_tr_4_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_4_14 check_tr_4_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_4_15 check_tr_4_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_4_16 check_tr_4_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 17 (by decide) (by decide) certs_4_17 check_tr_4_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_4_18 check_tr_4_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨10, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨4, by decide⟩ ⟨10, by decide⟩ 19 (by decide) (by decide) certs_4_19 check_tr_4_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q5 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨5, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨5, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨6, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨6, by decide⟩ 1 (by decide) (by decide) certs_5_1 check_tr_5_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_5_2 check_tr_5_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨1, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨1, by decide⟩ 3 (by decide) (by decide) certs_5_3 check_tr_5_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_5_4 check_tr_5_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_5_5 check_tr_5_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_5_6 check_tr_5_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_5_7 check_tr_5_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_5_8 check_tr_5_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_5_9 check_tr_5_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_5_10 check_tr_5_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_5_11 check_tr_5_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_5_12 check_tr_5_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_5_13 check_tr_5_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_5_14 check_tr_5_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_5_15 check_tr_5_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_5_16 check_tr_5_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 17 (by decide) (by decide) certs_5_17 check_tr_5_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_5_18 check_tr_5_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨10, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨5, by decide⟩ ⟨10, by decide⟩ 19 (by decide) (by decide) certs_5_19 check_tr_5_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q6 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨6, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨6, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 1 (by decide) (by decide) certs_6_1 check_tr_6_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_6_2 check_tr_6_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨7, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨7, by decide⟩ 3 (by decide) (by decide) certs_6_3 check_tr_6_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_6_4 check_tr_6_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_6_5 check_tr_6_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_6_6 check_tr_6_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_6_7 check_tr_6_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_6_8 check_tr_6_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_6_9 check_tr_6_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_6_10 check_tr_6_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_6_11 check_tr_6_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_6_12 check_tr_6_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_6_13 check_tr_6_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_6_14 check_tr_6_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_6_15 check_tr_6_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_6_16 check_tr_6_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 17 (by decide) (by decide) certs_6_17 check_tr_6_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_6_18 check_tr_6_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨10, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨6, by decide⟩ ⟨10, by decide⟩ 19 (by decide) (by decide) certs_6_19 check_tr_6_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q7 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨7, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨7, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨8, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨8, by decide⟩ 1 (by decide) (by decide) certs_7_1 check_tr_7_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_7_2 check_tr_7_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨1, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨1, by decide⟩ 3 (by decide) (by decide) certs_7_3 check_tr_7_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_7_4 check_tr_7_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_7_5 check_tr_7_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_7_6 check_tr_7_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_7_7 check_tr_7_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_7_8 check_tr_7_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_7_9 check_tr_7_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_7_10 check_tr_7_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_7_11 check_tr_7_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_7_12 check_tr_7_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_7_13 check_tr_7_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_7_14 check_tr_7_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_7_15 check_tr_7_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_7_16 check_tr_7_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 17 (by decide) (by decide) certs_7_17 check_tr_7_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_7_18 check_tr_7_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨10, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨7, by decide⟩ ⟨10, by decide⟩ 19 (by decide) (by decide) certs_7_19 check_tr_7_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q8 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨8, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨8, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 1 (by decide) (by decide) certs_8_1 check_tr_8_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_8_2 check_tr_8_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨9, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨9, by decide⟩ 3 (by decide) (by decide) certs_8_3 check_tr_8_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_8_4 check_tr_8_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_8_5 check_tr_8_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_8_6 check_tr_8_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_8_7 check_tr_8_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_8_8 check_tr_8_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_8_9 check_tr_8_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_8_10 check_tr_8_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_8_11 check_tr_8_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_8_12 check_tr_8_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_8_13 check_tr_8_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_8_14 check_tr_8_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_8_15 check_tr_8_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_8_16 check_tr_8_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 17 (by decide) (by decide) certs_8_17 check_tr_8_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_8_18 check_tr_8_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨10, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨8, by decide⟩ ⟨10, by decide⟩ 19 (by decide) (by decide) certs_8_19 check_tr_8_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q9 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨9, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨9, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd => simp [delta18] at hd
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_9_2 check_tr_9_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨1, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨1, by decide⟩ 3 (by decide) (by decide) certs_9_3 check_tr_9_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_9_4 check_tr_9_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_9_5 check_tr_9_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_9_6 check_tr_9_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_9_7 check_tr_9_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_9_8 check_tr_9_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_9_9 check_tr_9_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_9_10 check_tr_9_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_9_11 check_tr_9_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_9_12 check_tr_9_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_9_13 check_tr_9_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_9_14 check_tr_9_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_9_15 check_tr_9_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_9_16 check_tr_9_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 17 (by decide) (by decide) certs_9_17 check_tr_9_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_9_18 check_tr_9_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨10, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨9, by decide⟩ ⟨10, by decide⟩ 19 (by decide) (by decide) certs_9_19 check_tr_9_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q10 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨10, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨10, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 1 (by decide) (by decide) certs_10_1 check_tr_10_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_10_2 check_tr_10_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨1, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨1, by decide⟩ 3 (by decide) (by decide) certs_10_3 check_tr_10_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_10_4 check_tr_10_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_10_5 check_tr_10_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_10_6 check_tr_10_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_10_7 check_tr_10_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_10_8 check_tr_10_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_10_9 check_tr_10_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_10_10 check_tr_10_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_10_11 check_tr_10_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_10_12 check_tr_10_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_10_13 check_tr_10_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_10_14 check_tr_10_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_10_15 check_tr_10_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_10_16 check_tr_10_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨11, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨11, by decide⟩ 17 (by decide) (by decide) certs_10_17 check_tr_10_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_10_18 check_tr_10_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨10, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨10, by decide⟩ ⟨10, by decide⟩ 19 (by decide) (by decide) certs_10_19 check_tr_10_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q11 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨11, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨11, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 1 (by decide) (by decide) certs_11_1 check_tr_11_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_11_2 check_tr_11_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨1, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨1, by decide⟩ 3 (by decide) (by decide) certs_11_3 check_tr_11_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_11_4 check_tr_11_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_11_5 check_tr_11_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_11_6 check_tr_11_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_11_7 check_tr_11_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_11_8 check_tr_11_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_11_9 check_tr_11_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_11_10 check_tr_11_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_11_11 check_tr_11_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_11_12 check_tr_11_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_11_13 check_tr_11_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_11_14 check_tr_11_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_11_15 check_tr_11_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_11_16 check_tr_11_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 17 (by decide) (by decide) certs_11_17 check_tr_11_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_11_18 check_tr_11_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨12, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨11, by decide⟩ ⟨12, by decide⟩ 19 (by decide) (by decide) certs_11_19 check_tr_11_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q12 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨12, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨12, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 1 (by decide) (by decide) certs_12_1 check_tr_12_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_12_2 check_tr_12_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨1, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨1, by decide⟩ 3 (by decide) (by decide) certs_12_3 check_tr_12_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_12_4 check_tr_12_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_12_5 check_tr_12_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_12_6 check_tr_12_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_12_7 check_tr_12_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_12_8 check_tr_12_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_12_9 check_tr_12_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_12_10 check_tr_12_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_12_11 check_tr_12_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_12_12 check_tr_12_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_12_13 check_tr_12_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_12_14 check_tr_12_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_12_15 check_tr_12_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_12_16 check_tr_12_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨13, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨13, by decide⟩ 17 (by decide) (by decide) certs_12_17 check_tr_12_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_12_18 check_tr_12_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨10, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨12, by decide⟩ ⟨10, by decide⟩ 19 (by decide) (by decide) certs_12_19 check_tr_12_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q13 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨13, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨13, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 1 (by decide) (by decide) certs_13_1 check_tr_13_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_13_2 check_tr_13_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨1, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨1, by decide⟩ 3 (by decide) (by decide) certs_13_3 check_tr_13_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_13_4 check_tr_13_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_13_5 check_tr_13_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_13_6 check_tr_13_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_13_7 check_tr_13_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_13_8 check_tr_13_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_13_9 check_tr_13_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_13_10 check_tr_13_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_13_11 check_tr_13_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_13_12 check_tr_13_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_13_13 check_tr_13_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_13_14 check_tr_13_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_13_15 check_tr_13_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_13_16 check_tr_13_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 17 (by decide) (by decide) certs_13_17 check_tr_13_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_13_18 check_tr_13_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨14, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨13, by decide⟩ ⟨14, by decide⟩ 19 (by decide) (by decide) certs_13_19 check_tr_13_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q14 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨14, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨14, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 1 (by decide) (by decide) certs_14_1 check_tr_14_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_14_2 check_tr_14_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨1, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨1, by decide⟩ 3 (by decide) (by decide) certs_14_3 check_tr_14_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_14_4 check_tr_14_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_14_5 check_tr_14_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_14_6 check_tr_14_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_14_7 check_tr_14_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_14_8 check_tr_14_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_14_9 check_tr_14_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_14_10 check_tr_14_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_14_11 check_tr_14_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_14_12 check_tr_14_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_14_13 check_tr_14_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_14_14 check_tr_14_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_14_15 check_tr_14_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_14_16 check_tr_14_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨15, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨15, by decide⟩ 17 (by decide) (by decide) certs_14_17 check_tr_14_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_14_18 check_tr_14_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨10, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨14, by decide⟩ ⟨10, by decide⟩ 19 (by decide) (by decide) certs_14_19 check_tr_14_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q15 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨15, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨15, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 1 (by decide) (by decide) certs_15_1 check_tr_15_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_15_2 check_tr_15_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨1, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨1, by decide⟩ 3 (by decide) (by decide) certs_15_3 check_tr_15_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_15_4 check_tr_15_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_15_5 check_tr_15_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_15_6 check_tr_15_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_15_7 check_tr_15_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_15_8 check_tr_15_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_15_9 check_tr_15_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_15_10 check_tr_15_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_15_11 check_tr_15_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_15_12 check_tr_15_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_15_13 check_tr_15_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_15_14 check_tr_15_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_15_15 check_tr_15_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_15_16 check_tr_15_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 17 (by decide) (by decide) certs_15_17 check_tr_15_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_15_18 check_tr_15_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨16, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨15, by decide⟩ ⟨16, by decide⟩ 19 (by decide) (by decide) certs_15_19 check_tr_15_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q16 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨16, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨16, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 1 (by decide) (by decide) certs_16_1 check_tr_16_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_16_2 check_tr_16_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨1, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨1, by decide⟩ 3 (by decide) (by decide) certs_16_3 check_tr_16_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_16_4 check_tr_16_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_16_5 check_tr_16_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_16_6 check_tr_16_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_16_7 check_tr_16_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_16_8 check_tr_16_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_16_9 check_tr_16_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_16_10 check_tr_16_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_16_11 check_tr_16_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_16_12 check_tr_16_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_16_13 check_tr_16_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_16_14 check_tr_16_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_16_15 check_tr_16_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_16_16 check_tr_16_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨17, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨17, by decide⟩ 17 (by decide) (by decide) certs_16_17 check_tr_16_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_16_18 check_tr_16_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨10, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨16, by decide⟩ ⟨10, by decide⟩ 19 (by decide) (by decide) certs_16_19 check_tr_16_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q17 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨17, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨17, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 1 (by decide) (by decide) certs_17_1 check_tr_17_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_17_2 check_tr_17_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨1, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨1, by decide⟩ 3 (by decide) (by decide) certs_17_3 check_tr_17_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_17_4 check_tr_17_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_17_5 check_tr_17_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_17_6 check_tr_17_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_17_7 check_tr_17_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_17_8 check_tr_17_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_17_9 check_tr_17_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_17_10 check_tr_17_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_17_11 check_tr_17_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_17_12 check_tr_17_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_17_13 check_tr_17_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_17_14 check_tr_17_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_17_15 check_tr_17_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_17_16 check_tr_17_16
  | 17, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 17 (by decide) (by decide) certs_17_17 check_tr_17_17
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_17_18 check_tr_17_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨18, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨17, by decide⟩ ⟨18, by decide⟩ 19 (by decide) (by decide) certs_17_19 check_tr_17_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

private theorem trans_from_q18 (q' : Fin 19) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 20)
    (hd : delta18 ⟨18, by decide⟩ k = some q') :
    ∀ x ∈ D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf ⟨18, by decide⟩),
      ((J_mat_A1_1_1_3_12_B2_20 * X_mat_A1_1_1_3_12_B2_20 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_3_12_B2_20 (wallsListOf q') := by
  match k, hk1, hk2, hd with
  | 1, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 1 (by decide) (by decide) certs_18_1 check_tr_18_1
  | 2, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 2 (by decide) (by decide) certs_18_2 check_tr_18_2
  | 3, _, _, hd =>
    have hq' : q' = ⟨1, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨1, by decide⟩ 3 (by decide) (by decide) certs_18_3 check_tr_18_3
  | 4, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 4 (by decide) (by decide) certs_18_4 check_tr_18_4
  | 5, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 5 (by decide) (by decide) certs_18_5 check_tr_18_5
  | 6, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 6 (by decide) (by decide) certs_18_6 check_tr_18_6
  | 7, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 7 (by decide) (by decide) certs_18_7 check_tr_18_7
  | 8, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 8 (by decide) (by decide) certs_18_8 check_tr_18_8
  | 9, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 9 (by decide) (by decide) certs_18_9 check_tr_18_9
  | 10, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 10 (by decide) (by decide) certs_18_10 check_tr_18_10
  | 11, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 11 (by decide) (by decide) certs_18_11 check_tr_18_11
  | 12, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 12 (by decide) (by decide) certs_18_12 check_tr_18_12
  | 13, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 13 (by decide) (by decide) certs_18_13 check_tr_18_13
  | 14, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 14 (by decide) (by decide) certs_18_14 check_tr_18_14
  | 15, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 15 (by decide) (by decide) certs_18_15 check_tr_18_15
  | 16, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 16 (by decide) (by decide) certs_18_16 check_tr_18_16
  | 17, _, _, hd => simp [delta18] at hd
  | 18, _, _, hd =>
    have hq' : q' = ⟨0, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨0, by decide⟩ 18 (by decide) (by decide) certs_18_18 check_tr_18_18
  | 19, _, _, hd =>
    have hq' : q' = ⟨10, by decide⟩ := (Option.some.inj hd).symm
    subst hq'
    exact trans_sound_of_check ⟨18, by decide⟩ ⟨10, by decide⟩ 19 (by decide) (by decide) certs_18_19 check_tr_18_19
  | 0, hk1, _, _ => omega
  | k + 20, _, hk2, _ => omega

end HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20

namespace HGM.Lorentzian.PolyhedralCertificates

/-- **Unconditional pure-kernel proof of `A1_1_1_3_12_B2_20_Cert`** (zero `native_decide`, zero axioms beyond standard). -/
theorem A1_1_1_3_12_B2_20_cert_proved : A1_1_1_3_12_B2_20_Cert := by
  refine ⟨⟨0, by decide⟩, delta18, A1_1_1_3_12_B2_20.wallsListOf, A1_1_1_3_12_B2_20.base_in, A1_1_1_3_12_B2_20.dfa_accepts, ?_, A1_1_1_3_12_B2_20.escape_all⟩
  intro q q' k hk1 hk2 hd
  match q with
  | ⟨0, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q0 q' k hk1 hk2 hd
  | ⟨1, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q1 q' k hk1 hk2 hd
  | ⟨2, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q2 q' k hk1 hk2 hd
  | ⟨3, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q3 q' k hk1 hk2 hd
  | ⟨4, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q4 q' k hk1 hk2 hd
  | ⟨5, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q5 q' k hk1 hk2 hd
  | ⟨6, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q6 q' k hk1 hk2 hd
  | ⟨7, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q7 q' k hk1 hk2 hd
  | ⟨8, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q8 q' k hk1 hk2 hd
  | ⟨9, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q9 q' k hk1 hk2 hd
  | ⟨10, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q10 q' k hk1 hk2 hd
  | ⟨11, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q11 q' k hk1 hk2 hd
  | ⟨12, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q12 q' k hk1 hk2 hd
  | ⟨13, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q13 q' k hk1 hk2 hd
  | ⟨14, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q14 q' k hk1 hk2 hd
  | ⟨15, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q15 q' k hk1 hk2 hd
  | ⟨16, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q16 q' k hk1 hk2 hd
  | ⟨17, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q17 q' k hk1 hk2 hd
  | ⟨18, _⟩ => exact A1_1_1_3_12_B2_20.trans_from_q18 q' k hk1 hk2 hd
  | ⟨_ + 19, h⟩ => exact absurd h (by omega)

end HGM.Lorentzian.PolyhedralCertificates
