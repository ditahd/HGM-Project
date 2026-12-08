import HGM.Lorentzian.Polyhedral.CertFast
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_S00
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_S01
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_S02
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_S03
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_S04
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_S05
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_S06
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_S07
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_S08
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_S09
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_S10
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_S11
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_S12
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_S13
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15_S14

/-!
# Unconditional Pure-Kernel Single-Cone Orbit-Barrier Certificate for `A1.1.1.9_B2.15` (`ordX = 30`, `1469` walls)
-/

open Matrix
open HGM.Lorentzian.PolyhedralBarrier
open HGM.Lorentzian.PolyhedralCertFast
open HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15

namespace HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15

private def wallsList : List (Fin 9 → ℤ) := wallsTree.toList.map SVec9.toFin9

private theorem X_M_eq : X_M.toMatrix = X_mat_A1_1_1_9_B2_15 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem J_M_eq : J_M.toMatrix = J_mat_A1_1_1_9_B2_15 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem pX_V_eq : pX_V.toFin9 = pX_A1_1_1_9_B2_15 := by
  ext i; fin_cases i <;> rfl

private theorem qPX_V_eq : qPX_V.toFin9 = Q_UA7.mulVec pX_V.toFin9 := by
  ext i; fin_cases i <;> rfl

private theorem u_V_eq : u_V.toFin9 = u_A1_1_1_9_B2_15 := by
  ext i; fin_cases i <;> rfl

private theorem v_V_eq : v_V.toFin9 = v_A1_1_1_9_B2_15 := by
  ext i; fin_cases i <;> rfl

private theorem w1_V_eq :
    w1_V.toFin9 = fun i => B_Z pX_V.toFin9 v_V.toFin9 * u_V.toFin9 i - B_Z pX_V.toFin9 u_V.toFin9 * v_V.toFin9 i := by
  ext i; fin_cases i <;> rfl

private theorem w2_V_eq :
    w2_V.toFin9 = fun i => (1 : ℤ) * (-B_Z pX_V.toFin9 u_V.toFin9) * u_V.toFin9 i := by
  ext i; fin_cases i <;> rfl

private theorem hpp_V : B_Z pX_V.toFin9 pX_V.toFin9 < 0 :=
  SVec9.B_lt_zero_of_check check_hpp

private theorem pb_sound_of_check (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < 30)
    (certs : List FarkasCert)
    (hchk : checkImpZip wallsTree (MpbOf k) qPX_V wallsPre certs = true) :
    ∀ x ∈ D_cone pX_A1_1_1_9_B2_15 wallsList,
      ((J_mat_A1_1_1_9_B2_15 * X_mat_A1_1_1_9_B2_15 ^ k).map (Int.castRingHom ℝ)).mulVec x ∈
        D_cone pX_A1_1_1_9_B2_15 wallsList := by
  have hi : k - 1 < 29 := by omega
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
  have hchk' : checkImpZip wallsTree (MpbOf k) qPX_V wallsTree.toList certs = true := by
    rw [wallsTree_toList_eq]; exact hchk
  have hres := checkImpZip_sound hpp_V qPX_V_eq hM_orth hM_inv hsheet hchk'
  have hM_mat : (J_M.mul (X_M.pow k)).toMatrix = J_mat_A1_1_1_9_B2_15 * X_mat_A1_1_1_9_B2_15 ^ k := by
    rw [SMat9.mul_toMatrix, SMat9.pow_toMatrix, J_M_eq, X_M_eq]
  rw [hM_mat, pX_V_eq] at hres
  exact hres

private theorem base_in :
    castR (J_mat_A1_1_1_9_B2_15.mulVec pX_A1_1_1_9_B2_15) ∈ D_cone pX_A1_1_1_9_B2_15 wallsList := by
  have hv0_neg : B_Z (J_M.mulVec pX_V).toFin9 (J_M.mulVec pX_V).toFin9 < 0 :=
    SVec9.B_lt_zero_of_check check_hv0_neg
  have hv0_pX : B_Z (J_M.mulVec pX_V).toFin9 pX_V.toFin9 < 0 :=
    SVec9.B_lt_zero_of_check check_hv0_pX
  have h := checkBaseIn_sound hv0_neg hv0_pX checkBaseIn_true
  rw [SMat9.mulVec_toFin9, J_M_eq, pX_V_eq] at h
  exact h

private theorem escape_all :
    ∀ k₀ : ℕ, k₀ < 30 →
      ∃ a ∈ wallsList,
        let w1 : Fin 9 → ℤ := fun i => B_Z pX_A1_1_1_9_B2_15 v_A1_1_1_9_B2_15 * u_A1_1_1_9_B2_15 i - B_Z pX_A1_1_1_9_B2_15 u_A1_1_1_9_B2_15 * v_A1_1_1_9_B2_15 i
        let w2 : Fin 9 → ℤ := fun i => (1 : ℤ) * (-B_Z pX_A1_1_1_9_B2_15 u_A1_1_1_9_B2_15) * u_A1_1_1_9_B2_15 i
        let Xinv := X_mat_A1_1_1_9_B2_15 ^ ((30 - k₀) % 30)
        let c2 := B_Z (Xinv.mulVec w2) a
        let c1 := B_Z (Xinv.mulVec w1) a
        let c0 := B_Z (Xinv.mulVec pX_A1_1_1_9_B2_15) a
        0 < c2 ∧ 0 < c2 * (1 : ℤ) * (1 : ℤ) + c1 * (1 : ℤ) + c0 ∧
        0 ≤ 2 * c2 * (1 : ℤ) + c1 := by
  have hres := checkEscapeAll_sound w1_V_eq w2_V_eq checkEscape_true
  rw [X_M_eq, pX_V_eq, u_V_eq, v_V_eq] at hres
  exact hres

end HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15

namespace HGM.Lorentzian.PolyhedralCertificates

/-- **Unconditional pure-kernel proof of `A1_1_1_9_B2_15_Cert`** (zero `native_decide`, zero axioms beyond standard). -/
theorem A1_1_1_9_B2_15_cert_proved : A1_1_1_9_B2_15_Cert := by
  refine ⟨A1_1_1_9_B2_15.wallsList, A1_1_1_9_B2_15.base_in, ?_, A1_1_1_9_B2_15.escape_all⟩
  intro k hk1 hk2
  match k, hk1, hk2 with
  | 1, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 1 (by decide) (by decide) certs_1 check_pb_1
  | 2, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 2 (by decide) (by decide) certs_2 check_pb_2
  | 3, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 3 (by decide) (by decide) certs_3 check_pb_3
  | 4, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 4 (by decide) (by decide) certs_4 check_pb_4
  | 5, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 5 (by decide) (by decide) certs_5 check_pb_5
  | 6, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 6 (by decide) (by decide) certs_6 check_pb_6
  | 7, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 7 (by decide) (by decide) certs_7 check_pb_7
  | 8, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 8 (by decide) (by decide) certs_8 check_pb_8
  | 9, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 9 (by decide) (by decide) certs_9 check_pb_9
  | 10, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 10 (by decide) (by decide) certs_10 check_pb_10
  | 11, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 11 (by decide) (by decide) certs_11 check_pb_11
  | 12, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 12 (by decide) (by decide) certs_12 check_pb_12
  | 13, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 13 (by decide) (by decide) certs_13 check_pb_13
  | 14, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 14 (by decide) (by decide) certs_14 check_pb_14
  | 15, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 15 (by decide) (by decide) certs_15 check_pb_15
  | 16, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 16 (by decide) (by decide) certs_16 check_pb_16
  | 17, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 17 (by decide) (by decide) certs_17 check_pb_17
  | 18, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 18 (by decide) (by decide) certs_18 check_pb_18
  | 19, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 19 (by decide) (by decide) certs_19 check_pb_19
  | 20, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 20 (by decide) (by decide) certs_20 check_pb_20
  | 21, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 21 (by decide) (by decide) certs_21 check_pb_21
  | 22, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 22 (by decide) (by decide) certs_22 check_pb_22
  | 23, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 23 (by decide) (by decide) certs_23 check_pb_23
  | 24, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 24 (by decide) (by decide) certs_24 check_pb_24
  | 25, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 25 (by decide) (by decide) certs_25 check_pb_25
  | 26, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 26 (by decide) (by decide) certs_26 check_pb_26
  | 27, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 27 (by decide) (by decide) certs_27 check_pb_27
  | 28, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 28 (by decide) (by decide) certs_28 check_pb_28
  | 29, _, _ => exact A1_1_1_9_B2_15.pb_sound_of_check 29 (by decide) (by decide) certs_29 check_pb_29
  | 0, hk1, _ => omega
  | k + 30, _, hk2 => omega

end HGM.Lorentzian.PolyhedralCertificates
