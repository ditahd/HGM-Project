import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.6.8_B2.20.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_6_8_B2_20 : ℕ := 20

private def shortC_A1_1_1_6_8_B2_20 : Fin 7 → ℕ := ![10, 10, 5, 1, 10, 30, 64]

private def shortU_A1_1_1_6_8_B2_20 : Fin 7 → Fin 7 → ℤ := Matrix.of ![![2, 0, -1, 0, 0, 0, -1], ![0, 2, -1, -1, 0, 0, 0], ![0, 0, 2, -1, 0, 0, -1], ![0, 0, 0, 5, 0, 0, -1], ![0, 0, 0, 0, 2, -1, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_6_8_B2_20 : Fin 7 → ℤ := ![0, 0, 0, 0, 0, 0, 16]

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_6_8_B2_20_000 :
    checkTail shortC_A1_1_1_6_8_B2_20 shortU_A1_1_1_6_8_B2_20 (List.ofFn shortV_A1_1_1_6_8_B2_20)
      5 (by decide) 10 [-1, 0] = true := by
  decide +kernel

/-- Exact subtree with 56 recursive nodes. -/
private theorem shortChunk_A1_1_1_6_8_B2_20_001 :
    checkTail shortC_A1_1_1_6_8_B2_20 shortU_A1_1_1_6_8_B2_20 (List.ofFn shortV_A1_1_1_6_8_B2_20)
      5 (by decide) 40 [0, 0] = true := by
  decide +kernel

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_6_8_B2_20_002 :
    checkTail shortC_A1_1_1_6_8_B2_20 shortU_A1_1_1_6_8_B2_20 (List.ofFn shortV_A1_1_1_6_8_B2_20)
      5 (by decide) 10 [1, 0] = true := by
  decide +kernel

/-- Exact subtree with 79 recursive nodes. -/
private theorem shortChunk_A1_1_1_6_8_B2_20_003 :
    checkTail shortC_A1_1_1_6_8_B2_20 shortU_A1_1_1_6_8_B2_20 (List.ofFn shortV_A1_1_1_6_8_B2_20)
      6 (by decide) 40 [0] = true := by
  apply checkTail_eq_true_of_children (k := 5)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (40 / shortC_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) 6 [0]) / shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) (⟨5, by decide⟩ : Fin 7))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (40 / shortC_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) 6 [0]) / shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) (⟨5, by decide⟩ : Fin 7)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 40 - (shortC_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) * (shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) (⟨5, by decide⟩ : Fin 7) * (-1 : ℤ) + upperShift shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) 6 [0]).natAbs * (shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) (⟨5, by decide⟩ : Fin 7) * (-1 : ℤ) + upperShift shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) 6 [0]).natAbs) = 10 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_6_8_B2_20 shortU_A1_1_1_6_8_B2_20 (List.ofFn shortV_A1_1_1_6_8_B2_20)
        5 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_6_8_B2_20_000
  · have hrem : 40 - (shortC_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) * (shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) (⟨5, by decide⟩ : Fin 7) * (0 : ℤ) + upperShift shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) 6 [0]).natAbs * (shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) (⟨5, by decide⟩ : Fin 7) * (0 : ℤ) + upperShift shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) 6 [0]).natAbs) = 40 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_6_8_B2_20 shortU_A1_1_1_6_8_B2_20 (List.ofFn shortV_A1_1_1_6_8_B2_20)
        5 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_6_8_B2_20_001
  · have hrem : 40 - (shortC_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) * (shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) (⟨5, by decide⟩ : Fin 7) * (1 : ℤ) + upperShift shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) 6 [0]).natAbs * (shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) (⟨5, by decide⟩ : Fin 7) * (1 : ℤ) + upperShift shortU_A1_1_1_6_8_B2_20 (⟨5, by decide⟩ : Fin 7) 6 [0]).natAbs) = 10 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_6_8_B2_20 shortU_A1_1_1_6_8_B2_20 (List.ofFn shortV_A1_1_1_6_8_B2_20)
        5 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_6_8_B2_20_002

/-- Exact subtree with 80 recursive nodes. -/
private theorem shortChunk_A1_1_1_6_8_B2_20_004 :
    checkTail shortC_A1_1_1_6_8_B2_20 shortU_A1_1_1_6_8_B2_20 (List.ofFn shortV_A1_1_1_6_8_B2_20)
      7 (by decide) 40 [] = true := by
  apply checkTail_eq_true_of_children (k := 6)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (40 / shortC_A1_1_1_6_8_B2_20 (⟨6, by decide⟩ : Fin 7)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_6_8_B2_20 (⟨6, by decide⟩ : Fin 7) 7 []) / shortU_A1_1_1_6_8_B2_20 (⟨6, by decide⟩ : Fin 7) (⟨6, by decide⟩ : Fin 7))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (40 / shortC_A1_1_1_6_8_B2_20 (⟨6, by decide⟩ : Fin 7)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_6_8_B2_20 (⟨6, by decide⟩ : Fin 7) 7 []) / shortU_A1_1_1_6_8_B2_20 (⟨6, by decide⟩ : Fin 7) (⟨6, by decide⟩ : Fin 7)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) := by omega
  subst w
  have hrem : 40 - (shortC_A1_1_1_6_8_B2_20 (⟨6, by decide⟩ : Fin 7) * (shortU_A1_1_1_6_8_B2_20 (⟨6, by decide⟩ : Fin 7) (⟨6, by decide⟩ : Fin 7) * (0 : ℤ) + upperShift shortU_A1_1_1_6_8_B2_20 (⟨6, by decide⟩ : Fin 7) 7 []).natAbs * (shortU_A1_1_1_6_8_B2_20 (⟨6, by decide⟩ : Fin 7) (⟨6, by decide⟩ : Fin 7) * (0 : ℤ) + upperShift shortU_A1_1_1_6_8_B2_20 (⟨6, by decide⟩ : Fin 7) 7 []).natAbs) = 40 := by decide +kernel
  exact (congrArg (fun r : ℕ =>
    checkTail shortC_A1_1_1_6_8_B2_20 shortU_A1_1_1_6_8_B2_20 (List.ofFn shortV_A1_1_1_6_8_B2_20)
      6 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_6_8_B2_20_003

private theorem shortCheck_A1_1_1_6_8_B2_20 :
    checkShortVectors shortM_A1_1_1_6_8_B2_20 shortC_A1_1_1_6_8_B2_20 shortU_A1_1_1_6_8_B2_20 shortV_A1_1_1_6_8_B2_20 = true := by
  exact shortChunk_A1_1_1_6_8_B2_20_004

/-- Exact cusp certificate: 26 norm-two roots, 80 DFS nodes. -/
def cert_A1_1_1_6_8_B2_20 : HoroballCert 9 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 5, 12, 19, 23, 24, 25, 29, 37], ![5, 2, 5, 12, 19, 23, 24, 25, 29], ![12, 5, 2, 5, 12, 19, 23, 24, 25], ![19, 12, 5, 2, 5, 12, 19, 23, 24], ![23, 19, 12, 5, 2, 5, 12, 19, 23], ![24, 23, 19, 12, 5, 2, 5, 12, 19], ![25, 24, 23, 19, 12, 5, 2, 5, 12], ![29, 25, 24, 23, 19, 12, 5, 2, 5], ![37, 29, 25, 24, 23, 19, 12, 5, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, -1, 1, -3, 4, -1, 9, 6, -11], ![-1, 2, -1, 0, 0, 1, -4, -5, 11], ![1, -2, 0, 1, -1, 0, 0, 6, -2], ![-1, 1, 2, 0, -2, -1, -2, -7, 0], ![0, 0, -4, 4, -2, 1, -5, -2, 0], ![0, 0, 3, -5, 4, 0, 7, 6, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -3, 4, -2, 9, 4, 0], ![0, 0, 0, 1, -1, 1, -3, -1, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 1, 0, 0], ![-229, -303, -407, -436, -345, -194, -103, -147, -311], ![-62, -82, -110, -118, -94, -53, -28, -39, -82], ![-87, -115, -154, -165, -131, -74, -39, -54, -114], ![-67, -89, -121, -131, -105, -60, -32, -44, -92], ![135, 179, 242, 261, 208, 118, 63, 89, 188], ![61, 81, 110, 119, 95, 54, 29, 41, 86], ![-68, -90, -121, -130, -103, -58, -31, -44, -93], ![15, 20, 27, 29, 23, 13, 7, 10, 21]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, 0, 0, 0, -1], ![0, 2, -1, -1, 0, 0, 0], ![-1, -1, 2, 0, 0, 0, 0], ![0, -1, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 2, -1, 0], ![0, 0, 0, 0, -1, 2, 0], ![-1, 0, 0, 0, 0, 0, 4]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![15, 3, 15, -72, 87, -14, 163, 103, 9], ![20, 1, 20, -95, 116, -17, 217, 137, -43], ![27, -1, 26, -128, 159, -23, 292, 185, -81], ![29, -3, 27, -137, 173, -26, 313, 200, -87], ![23, -4, 21, -108, 139, -22, 248, 159, -68], ![13, -4, 11, -60, 80, -13, 140, 90, -49], ![7, -4, 6, -32, 43, -6, 75, 49, -57], ![10, -4, 10, -48, 59, -7, 107, 69, -92], ![21, -5, 21, -102, 123, -17, 226, 145, -138]])
    · decide +kernel
    · decide +kernel
  M := 20
  M_pos := by decide +kernel
  c := ![10, 10, 5, 1, 10, 30, 64]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, 0, 0, 0, -1], ![0, 2, -1, -1, 0, 0, 0], ![0, 0, 2, -1, 0, 0, -1], ![0, 0, 0, 5, 0, 0, -1], ![0, 0, 0, 0, 2, -1, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![4, 2, 3, 1, 0, 0, 5]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 0, 16]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_6_8_B2_20

def target_A1_1_1_6_8_B2_20 : Fin 9 → ℤ := ![1, -3, 4, -3, 2, -3, 4, -3, 1]

theorem target_A1_1_1_6_8_B2_20_dual : cert_A1_1_1_6_8_B2_20.G.mulVec target_A1_1_1_6_8_B2_20 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_6_8_B2_20_first : target_A1_1_1_6_8_B2_20 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_6_8_B2_20_isotropic : matBilin ℤ cert_A1_1_1_6_8_B2_20.G target_A1_1_1_6_8_B2_20 target_A1_1_1_6_8_B2_20 = 0 := by decide +kernel

theorem target_A1_1_1_6_8_B2_20_pair_two : matBilin ℤ cert_A1_1_1_6_8_B2_20.G cert_A1_1_1_6_8_B2_20.uVec target_A1_1_1_6_8_B2_20 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
