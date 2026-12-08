import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.12_B2.24.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_12_B2_24 : ℕ := 210

private def shortC_A1_1_1_4_12_B2_24 : Fin 7 → ℕ := ![105, 105, 105, 21, 14, 10, 480]

private def shortU_A1_1_1_4_12_B2_24 : Fin 7 → Fin 7 → ℤ := Matrix.of ![![2, 0, 0, -1, -1, -1, -1], ![0, 2, 0, -1, -1, -1, -1], ![0, 0, 2, -1, -1, -1, -1], ![0, 0, 0, 5, 1, 1, -1], ![0, 0, 0, 0, 6, 1, -1], ![0, 0, 0, 0, 0, 7, -1], ![0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_12_B2_24 : Fin 7 → ℤ := ![0, 0, 0, 5, 1, 1, -1]

/-- Exact subtree with 20 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_B2_24_000 :
    checkTail shortC_A1_1_1_4_12_B2_24 shortU_A1_1_1_4_12_B2_24 (List.ofFn shortV_A1_1_1_4_12_B2_24)
      7 (by decide) 420 [] = true := by
  decide +kernel

private theorem shortCheck_A1_1_1_4_12_B2_24 :
    checkShortVectors shortM_A1_1_1_4_12_B2_24 shortC_A1_1_1_4_12_B2_24 shortU_A1_1_1_4_12_B2_24 shortV_A1_1_1_4_12_B2_24 = true := by
  exact shortChunk_A1_1_1_4_12_B2_24_000

/-- Exact cusp certificate: 6 norm-two roots, 20 DFS nodes. -/
def cert_A1_1_1_4_12_B2_24 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 9, 16, 24, 32, 39, 44, 48], ![4, 2, 4, 9, 16, 24, 32, 39, 44], ![9, 4, 2, 4, 9, 16, 24, 32, 39], ![16, 9, 4, 2, 4, 9, 16, 24, 32], ![24, 16, 9, 4, 2, 4, 9, 16, 24], ![32, 24, 16, 9, 4, 2, 4, 9, 16], ![39, 32, 24, 16, 9, 4, 2, 4, 9], ![44, 39, 32, 24, 16, 9, 4, 2, 4], ![48, 44, 39, 32, 24, 16, 9, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 2, 1, 0, -1, -1, 1, 1, -5], ![-1, -4, -2, -2, 3, 3, -1, 1, 6], ![-1, 2, 0, 4, -3, -3, -1, -4, 0], ![1, 0, 2, -2, 1, 0, 0, 1, 0], ![0, 0, -1, -1, 0, 2, 2, 2, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 1, 0, -2, 1, 1, 0], ![0, -2, -2, -4, 2, 3, 0, 1, 0], ![0, 1, 1, 2, -1, -1, 0, -1, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 1, 0, 0, 0], ![234, 195, 144, 87, 43, 18, 19, 39, 84], ![-60, -50, -37, -22, -11, -5, -5, -10, -21], ![12, 10, 7, 4, 2, 1, 1, 2, 5], ![90, 75, 55, 33, 16, 7, 8, 16, 34], ![54, 45, 33, 20, 10, 4, 4, 9, 20], ![-132, -110, -81, -49, -24, -10, -10, -21, -46], ![54, 45, 33, 20, 10, 4, 4, 8, 18], ![37, 31, 23, 14, 7, 3, 3, 6, 13]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, 0, -1, -1, -1, -1], ![0, 2, 0, -1, -1, -1, -1], ![0, 0, 2, -1, -1, -1, -1], ![-1, -1, -1, 4, 2, 2, 1], ![-1, -1, -1, 2, 4, 2, 1], ![-1, -1, -1, 2, 2, 4, 1], ![-1, -1, -1, 1, 1, 1, 4]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![37, 5, 1, -69, 39, 37, 76, 69, 14], ![31, 6, 0, -58, 33, 31, 62, 58, -8], ![23, 5, -1, -43, 26, 24, 45, 44, -21], ![14, 4, -2, -26, 17, 15, 27, 27, -26], ![7, 3, -1, -13, 9, 7, 12, 13, -24], ![3, 2, 0, -6, 3, 3, 4, 6, -16], ![3, 1, 1, -5, 0, 2, 3, 6, -3], ![6, 0, 2, -10, 1, 3, 9, 13, 14], ![13, 1, 3, -23, 5, 7, 22, 27, 24]])
    · decide +kernel
    · decide +kernel
  M := 210
  M_pos := by decide +kernel
  c := ![105, 105, 105, 21, 14, 10, 480]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, 0, -1, -1, -1, -1], ![0, 2, 0, -1, -1, -1, -1], ![0, 0, 2, -1, -1, -1, -1], ![0, 0, 0, 5, 1, 1, -1], ![0, 0, 0, 0, 6, 1, -1], ![0, 0, 0, 0, 0, 7, -1], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![1, 1, 1, 2, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 5, 1, 1, -1]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_12_B2_24

def target_A1_1_1_4_12_B2_24 : Fin 9 → ℤ := ![1, -2, 1, 0, 0, 0, 1, -2, 1]

theorem target_A1_1_1_4_12_B2_24_dual : cert_A1_1_1_4_12_B2_24.G.mulVec target_A1_1_1_4_12_B2_24 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_12_B2_24_first : target_A1_1_1_4_12_B2_24 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_12_B2_24_isotropic : matBilin ℤ cert_A1_1_1_4_12_B2_24.G target_A1_1_1_4_12_B2_24 target_A1_1_1_4_12_B2_24 = 0 := by decide +kernel

theorem target_A1_1_1_4_12_B2_24_pair_two : matBilin ℤ cert_A1_1_1_4_12_B2_24.G cert_A1_1_1_4_12_B2_24.uVec target_A1_1_1_4_12_B2_24 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
