import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.3.4.6_B2.24.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_3_4_6_B2_24 : ℕ := 210

private def shortC_A1_1_1_3_4_6_B2_24 : Fin 7 → ℕ := ![105, 210, 21, 14, 10, 18, 672]

private def shortU_A1_1_1_3_4_6_B2_24 : Fin 7 → Fin 7 → ℤ := Matrix.of ![![2, 0, -1, -1, -1, 0, -1], ![0, 2, -1, -1, -1, -1, 0], ![0, 0, 5, -1, -1, 2, 1], ![0, 0, 0, 6, 1, -2, -1], ![0, 0, 0, 0, 7, -2, -1], ![0, 0, 0, 0, 0, 5, -1], ![0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_3_4_6_B2_24 : Fin 7 → ℤ := ![0, 4, -2, -2, -2, -2, 0]

/-- Exact subtree with 10 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_B2_24_000 :
    checkTail shortC_A1_1_1_3_4_6_B2_24 shortU_A1_1_1_3_4_6_B2_24 (List.ofFn shortV_A1_1_1_3_4_6_B2_24)
      7 (by decide) 420 [] = true := by
  decide +kernel

private theorem shortCheck_A1_1_1_3_4_6_B2_24 :
    checkShortVectors shortM_A1_1_1_3_4_6_B2_24 shortC_A1_1_1_3_4_6_B2_24 shortU_A1_1_1_3_4_6_B2_24 shortV_A1_1_1_3_4_6_B2_24 = true := by
  exact shortChunk_A1_1_1_3_4_6_B2_24_000

/-- Exact cusp certificate: 2 norm-two roots, 10 DFS nodes. -/
def cert_A1_1_1_3_4_6_B2_24 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 7, 8, 8, 8, 9, 12, 16], ![4, 2, 4, 7, 8, 8, 8, 9, 12], ![7, 4, 2, 4, 7, 8, 8, 8, 9], ![8, 7, 4, 2, 4, 7, 8, 8, 8], ![8, 8, 7, 4, 2, 4, 7, 8, 8], ![8, 8, 8, 7, 4, 2, 4, 7, 8], ![9, 8, 8, 8, 7, 4, 2, 4, 7], ![12, 9, 8, 8, 8, 7, 4, 2, 4], ![16, 12, 9, 8, 8, 8, 7, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, -2, 3, 3, 4, 2, -8, -7, 2], ![-1, 3, -4, -4, -5, -2, 10, 8, -2], ![0, -2, 2, 2, 3, 1, -5, -4, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -2, 1, 4, 5, 3, -6, -5, 0], ![0, 2, 0, -4, -5, -4, 6, 5, 0], ![0, -2, 0, 3, 4, 4, -5, -3, 0], ![0, 1, 0, -1, -3, -3, 4, 2, 0], ![0, 0, 0, 0, 1, 1, -2, -1, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 1, 0, 0, 0, 0, 0], ![3, 4, 2, 1, 3, 4, 4, 5, 6], ![-2, -4, -4, -2, -1, -2, -4, -6, -7], ![2, 3, 2, 1, 2, 3, 4, 5, 5], ![3, 5, 4, 2, 3, 4, 4, 5, 6], ![-2, -4, -4, -2, -2, -3, -4, -6, -7], ![-1, -2, -2, -1, -1, -2, -3, -4, -5], ![3, 5, 4, 2, 3, 5, 6, 7, 8], ![6, 9, 7, 3, 4, 7, 9, 11, 12]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, -1, -1, 0, -1], ![0, 4, -2, -2, -2, -2, 0], ![-1, -2, 4, 1, 1, 2, 1], ![-1, -2, 1, 4, 2, 0, 0], ![-1, -2, 1, 2, 4, 0, 0], ![0, -2, 2, 0, 0, 4, 0], ![-1, 0, 1, 0, 0, 0, 4]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![6, -12, 12, 19, 25, 11, -40, -29, 3], ![9, -17, 20, 27, 35, 17, -60, -46, 8], ![7, -12, 16, 21, 26, 14, -46, -37, 8], ![3, -5, 8, 8, 10, 6, -20, -17, 6], ![4, -8, 8, 11, 15, 9, -26, -23, 7], ![7, -13, 12, 21, 29, 15, -44, -40, 8], ![9, -16, 18, 25, 38, 18, -58, -51, 10], ![11, -21, 24, 30, 46, 24, -72, -61, 14], ![12, -24, 26, 35, 49, 27, -76, -67, 17]])
    · decide +kernel
    · decide +kernel
  M := 210
  M_pos := by decide +kernel
  c := ![105, 210, 21, 14, 10, 18, 672]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, -1, -1, 0, -1], ![0, 2, -1, -1, -1, -1, 0], ![0, 0, 5, -1, -1, 2, 1], ![0, 0, 0, 6, 1, -2, -1], ![0, 0, 0, 0, 7, -2, -1], ![0, 0, 0, 0, 0, 5, -1], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![0, 1, 0, 0, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 4, -2, -2, -2, -2, 0]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_3_4_6_B2_24

def target_A1_1_1_3_4_6_B2_24 : Fin 9 → ℤ := ![1, -2, 3, -4, 4, -4, 3, -2, 1]

theorem target_A1_1_1_3_4_6_B2_24_dual : cert_A1_1_1_3_4_6_B2_24.G.mulVec target_A1_1_1_3_4_6_B2_24 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_3_4_6_B2_24_first : target_A1_1_1_3_4_6_B2_24 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_3_4_6_B2_24_isotropic : matBilin ℤ cert_A1_1_1_3_4_6_B2_24.G target_A1_1_1_3_4_6_B2_24 target_A1_1_1_3_4_6_B2_24 = 0 := by decide +kernel

theorem target_A1_1_1_3_4_6_B2_24_pair_two : matBilin ℤ cert_A1_1_1_3_4_6_B2_24.G cert_A1_1_1_3_4_6_B2_24.uVec target_A1_1_1_3_4_6_B2_24 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
