import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.12.20_B2.15.30.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_12_20_B2_15_30 : ℕ := 51252605040

private def shortC_A1_1_1_4_12_20_B2_15_30 : Fin 15 → ℕ := ![25626302520, 8542100840, 1708420168, 640657563, 6406575630, 2135525210, 14626885, 5754840, 3530280, 3313032, 16427117, 34443955, 21196280, 5256677440, 25626302520]

private def shortU_A1_1_1_4_12_20_B2_15_30 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, -1, -1, -1, -1, 0, 0, -1, 0, 0, -1, -1, 0, -1, -1], ![0, 3, 1, -1, 1, 0, 0, -1, 0, 0, 1, -1, 0, 1, 1], ![0, 0, 10, 2, 4, 0, 0, -4, 0, 0, 4, -4, 0, -2, 1], ![0, 0, 0, 16, -8, 0, -5, -7, 0, 0, -8, -2, 0, -1, 3], ![0, 0, 0, 0, 4, -2, 1, -1, -2, -2, -2, 0, -2, 1, -1], ![0, 0, 0, 0, 0, 6, 1, -1, 2, -2, 2, 0, -2, 1, -1], ![0, 0, 0, 0, 0, 0, 73, 35, 8, 16, -16, -6, 16, -11, -31], ![0, 0, 0, 0, 0, 0, 0, 122, 55, -36, -37, -23, 37, -30, 15], ![0, 0, 0, 0, 0, 0, 0, 0, 119, -18, -49, 19, 49, 46, -23], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 130, -56, -5, 56, 38, -19], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, -5, 17, -14, 7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 5, 10, -5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39, 16, -8], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_12_20_B2_15_30 : Fin 15 → ℤ := ![0, 0, 0, 5, -2, 0, 0, -2, 0, 0, -3, 0, 0, 0, 0]

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_000 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      14 (by decide) 0 [-2] = true := by
  decide +kernel

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_001 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      13 (by decide) 29568810600 [-2, -1] = true := by
  decide +kernel

/-- Exact subtree with 9 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_002 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 24799647600 [-1, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_003 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 25626302520 [-1, 0, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 49 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_004 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 69404569325 [0, 0, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 25 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_005 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 46981554620 [1, 0, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 82 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_006 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 70265668200 [0, -1, -1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]).natAbs) = 25626302520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [-1, 0, -1, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_003
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]).natAbs) = 69404569325 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [0, 0, -1, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_004
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]).natAbs) = 46981554620 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [1, 0, -1, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_005

/-- Exact subtree with 32 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_007 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 51252605040 [1, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 124 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_008 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      13 (by decide) 71622230120 [-1, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (71622230120 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (71622230120 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 71622230120 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs) = 24799647600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [-1, -1, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_002
  · have hrem : 71622230120 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs) = 70265668200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [0, -1, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_006
  · have hrem : 71622230120 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs) = 51252605040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [1, -1, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_007

/-- Exact subtree with 32 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_009 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 51252605040 [-1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 25 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_010 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 46981554620 [-1, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 49 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_011 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 69404569325 [0, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_012 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 25626302520 [1, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 82 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_013 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 70265668200 [0, 0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 46981554620 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [-1, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_010
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 69404569325 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [0, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_011
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 25626302520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [1, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_012

/-- Exact subtree with 9 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_014 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 24799647600 [1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 124 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_015 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      13 (by decide) 71622230120 [0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (71622230120 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (71622230120 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 71622230120 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 51252605040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [-1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_009
  · have hrem : 71622230120 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 70265668200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_013
  · have hrem : 71622230120 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 24799647600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_014

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_016 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      13 (by decide) 29568810600 [1, -1] = true := by
  decide +kernel

/-- Exact subtree with 279 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_017 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      14 (by decide) 76878907560 [-1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (76878907560 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (76878907560 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 76878907560 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 29568810600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        13 (by decide) r [-2, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_001
  · have hrem : 76878907560 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 71622230120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        13 (by decide) r [-1, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_008
  · have hrem : 76878907560 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 71622230120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        13 (by decide) r [0, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_015
  · have hrem : 76878907560 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 29568810600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        13 (by decide) r [1, -1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_016

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_018 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      13 (by decide) 18398371040 [-2, 0] = true := by
  decide +kernel

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_019 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 17359753320 [-1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_020 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 18151964285 [-1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 37 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_021 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 53618109888 [-1, 0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_022 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 69388142208 [0, 0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 4 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_023 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 9462019392 [1, 0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 87 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_024 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 72607857140 [0, 0, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (72607857140 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (72607857140 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 72607857140 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs) = 53618109888 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [-1, 0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_021
  · have hrem : 72607857140 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs) = 69388142208 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [0, 0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_022
  · have hrem : 72607857140 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs) = 9462019392 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [1, 0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_023

/-- Exact subtree with 35 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_025 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 60862468485 [1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 129 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_026 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 76052252640 [0, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (76052252640 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (76052252640 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 76052252640 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 18151964285 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [-1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_020
  · have hrem : 76052252640 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 72607857140 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_024
  · have hrem : 76052252640 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 60862468485 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_025

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_027 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 25626302520 [-1, 1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_028 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 0 [-2, 0, 1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 58 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_029 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 64657132512 [-1, 0, 1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 37 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_030 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 53618109888 [0, 0, 1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 107 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_031 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 69404569325 [0, 1, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (69404569325 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, -1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (69404569325 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, -1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 69404569325 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, -1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, -1, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [-2, 0, 1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_028
  · have hrem : 69404569325 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, -1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, -1, 0]).natAbs) = 64657132512 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [-1, 0, 1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_029
  · have hrem : 69404569325 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, -1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, -1, 0]).natAbs) = 53618109888 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [0, 0, 1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_030

/-- Exact subtree with 17 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_032 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 46981554620 [1, 1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 133 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_033 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 70265668200 [1, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs) = 25626302520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [-1, 1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_027
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs) = 69404569325 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [0, 1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_031
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs) = 46981554620 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [1, 1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_032

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_034 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 0 [2, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 287 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_035 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      13 (by decide) 81478500320 [-1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (81478500320 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (81478500320 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 81478500320 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 17359753320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [-1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_019
  · have hrem : 81478500320 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 76052252640 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_026
  · have hrem : 81478500320 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 70265668200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_033
  · have hrem : 81478500320 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [2, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_034

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_036 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 25626302520 [-1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_037 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 0 [-1, 0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 58 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_038 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 64657132512 [0, 0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 37 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_039 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 53618109888 [1, 0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 107 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_040 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 69404569325 [0, -1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (69404569325 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (69404569325 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 69404569325 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [-1, 0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_037
  · have hrem : 69404569325 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs) = 64657132512 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [0, 0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_038
  · have hrem : 69404569325 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs) = 53618109888 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [1, 0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_039

/-- Exact subtree with 17 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_041 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 46981554620 [1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 133 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_042 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 70265668200 [-1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 25626302520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [-1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_036
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 69404569325 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_040
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 46981554620 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_041

/-- Exact subtree with 41 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_043 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 69404569325 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 58 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_044 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 64657132512 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 19 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_045 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      9 (by decide) 46514969280 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 18 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_046 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      8 (by decide) 52512915000 [-1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 49 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_047 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      8 (by decide) 102505210080 [0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 18 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_048 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      8 (by decide) 52512915000 [1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 86 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_049 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      9 (by decide) 102505210080 [0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 8)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (102505210080 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (102505210080 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 52512915000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        8 (by decide) r [-1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_046
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 102505210080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        8 (by decide) r [0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_047
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 52512915000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        8 (by decide) r [1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_048

/-- Exact subtree with 19 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_050 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      9 (by decide) 46514969280 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 125 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_051 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 102505210080 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (102505210080 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (102505210080 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 46514969280 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_045
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 102505210080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_049
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 46514969280 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_050

/-- Exact subtree with 58 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_052 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 64657132512 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 242 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_053 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 102505210080 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (102505210080 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (102505210080 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 64657132512 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_044
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 102505210080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_051
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 64657132512 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_052

/-- Exact subtree with 41 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_054 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 69404569325 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 325 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_055 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 102505210080 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (102505210080 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (102505210080 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 69404569325 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_043
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 102505210080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_053
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 69404569325 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_054

/-- Exact subtree with 17 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_056 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 46981554620 [-1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 37 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_057 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 53618109888 [-1, 0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 58 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_058 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 64657132512 [0, 0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_059 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 0 [1, 0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 107 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_060 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 69404569325 [0, 1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (69404569325 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (69404569325 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 69404569325 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs) = 53618109888 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [-1, 0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_057
  · have hrem : 69404569325 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs) = 64657132512 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [0, 0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_058
  · have hrem : 69404569325 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [1, 0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_059

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_061 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 25626302520 [1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 133 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_062 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 70265668200 [1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 46981554620 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [-1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_056
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 69404569325 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_060
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 25626302520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_061

/-- Exact subtree with 592 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_063 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      13 (by decide) 102505210080 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (102505210080 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (102505210080 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 70265668200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_042
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 102505210080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_055
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 70265668200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_062

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_064 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 0 [-2, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 17 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_065 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 46981554620 [-1, -1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 37 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_066 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 53618109888 [0, 0, -1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 58 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_067 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 64657132512 [1, 0, -1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_068 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 0 [2, 0, -1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 107 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_069 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 69404569325 [0, -1, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (69404569325 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (69404569325 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 69404569325 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 1, 0]).natAbs) = 53618109888 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [0, 0, -1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_066
  · have hrem : 69404569325 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 1, 0]).natAbs) = 64657132512 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [1, 0, -1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_067
  · have hrem : 69404569325 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 1, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [2, 0, -1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_068

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_070 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 25626302520 [1, -1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 133 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_071 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 70265668200 [-1, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs) = 46981554620 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [-1, -1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_065
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs) = 69404569325 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [0, -1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_069
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs) = 25626302520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [1, -1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_070

/-- Exact subtree with 35 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_072 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 60862468485 [-1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 4 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_073 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 9462019392 [-1, 0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_074 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 69388142208 [0, 0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 37 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_075 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      10 (by decide) 53618109888 [1, 0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 87 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_076 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 72607857140 [0, 0, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (72607857140 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (72607857140 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 72607857140 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs) = 9462019392 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [-1, 0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_073
  · have hrem : 72607857140 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs) = 69388142208 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [0, 0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_074
  · have hrem : 72607857140 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs) = 53618109888 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        10 (by decide) r [1, 0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_075

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_077 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 18151964285 [1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 129 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_078 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 76052252640 [0, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (76052252640 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (76052252640 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 76052252640 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 60862468485 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [-1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_072
  · have hrem : 76052252640 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 72607857140 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_076
  · have hrem : 76052252640 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 18151964285 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_077

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_079 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 17359753320 [1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 287 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_080 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      13 (by decide) 81478500320 [1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (81478500320 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (81478500320 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 81478500320 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [-2, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_064
  · have hrem : 81478500320 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 70265668200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [-1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_071
  · have hrem : 81478500320 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 76052252640 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_078
  · have hrem : 81478500320 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 17359753320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_079

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_081 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      13 (by decide) 18398371040 [2, 0] = true := by
  decide +kernel

/-- Exact subtree with 1191 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_082 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      14 (by decide) 102505210080 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (102505210080 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (102505210080 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 18398371040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        13 (by decide) r [-2, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_018
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 81478500320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_035
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 102505210080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_063
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 81478500320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_080
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 18398371040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        13 (by decide) r [2, 0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_081

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_083 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      13 (by decide) 29568810600 [-1, 1] = true := by
  decide +kernel

/-- Exact subtree with 9 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_084 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 24799647600 [-1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_085 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 25626302520 [-1, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 49 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_086 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 69404569325 [0, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 25 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_087 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 46981554620 [1, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 82 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_088 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 70265668200 [0, 0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 25626302520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [-1, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_085
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 69404569325 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [0, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_086
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 46981554620 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [1, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_087

/-- Exact subtree with 32 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_089 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 51252605040 [1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 124 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_090 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      13 (by decide) 71622230120 [0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (71622230120 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (71622230120 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 71622230120 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 24799647600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [-1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_084
  · have hrem : 71622230120 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 70265668200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_088
  · have hrem : 71622230120 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 51252605040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_089

/-- Exact subtree with 32 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_091 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 51252605040 [-1, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 25 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_092 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 46981554620 [-1, 0, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 49 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_093 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 69404569325 [0, 0, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_094 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      11 (by decide) 25626302520 [1, 0, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 82 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_095 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 70265668200 [0, 1, 1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (70265668200 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]).natAbs) = 46981554620 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [-1, 0, 1, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_092
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]).natAbs) = 69404569325 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [0, 0, 1, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_093
  · have hrem : 70265668200 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]).natAbs) = 25626302520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        11 (by decide) r [1, 0, 1, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_094

/-- Exact subtree with 9 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_096 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      12 (by decide) 24799647600 [1, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 124 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_097 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      13 (by decide) 71622230120 [1, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (71622230120 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (71622230120 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 71622230120 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs) = 51252605040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [-1, 1, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_091
  · have hrem : 71622230120 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs) = 70265668200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [0, 1, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_095
  · have hrem : 71622230120 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs) = 24799647600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        12 (by decide) r [1, 1, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_096

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_098 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      13 (by decide) 29568810600 [2, 1] = true := by
  decide +kernel

/-- Exact subtree with 279 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_099 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      14 (by decide) 76878907560 [1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (76878907560 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (76878907560 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 76878907560 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 29568810600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        13 (by decide) r [-1, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_083
  · have hrem : 76878907560 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 71622230120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        13 (by decide) r [0, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_090
  · have hrem : 76878907560 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 71622230120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        13 (by decide) r [1, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_097
  · have hrem : 76878907560 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 29568810600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        13 (by decide) r [2, 1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_098

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_100 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      14 (by decide) 0 [2] = true := by
  decide +kernel

/-- Exact subtree with 1780 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_20_B2_15_30_101 :
    checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
      15 (by decide) 102505210080 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (102505210080 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (102505210080 / shortC_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        14 (by decide) r [-2]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_000
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 76878907560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_017
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 102505210080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_082
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 76878907560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_099
  · have hrem : 102505210080 - (shortC_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_12_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_20_B2_15_30)
        14 (by decide) r [2]) hrem).trans shortChunk_A1_1_1_4_12_20_B2_15_30_100

private theorem shortCheck_A1_1_1_4_12_20_B2_15_30 :
    checkShortVectors shortM_A1_1_1_4_12_20_B2_15_30 shortC_A1_1_1_4_12_20_B2_15_30 shortU_A1_1_1_4_12_20_B2_15_30 shortV_A1_1_1_4_12_20_B2_15_30 = true := by
  exact shortChunk_A1_1_1_4_12_20_B2_15_30_101

/-- Exact cusp certificate: 134 norm-two roots, 1780 DFS nodes. -/
def cert_A1_1_1_4_12_20_B2_15_30 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 72, 80, 89, 100, 113, 128, 144], ![4, 2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 72, 80, 89, 100, 113, 128], ![9, 4, 2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 72, 80, 89, 100, 113], ![16, 9, 4, 2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 72, 80, 89, 100], ![24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 72, 80, 89], ![32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 72, 80], ![40, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 72], ![48, 40, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 40, 48, 56, 64], ![56, 48, 40, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 40, 48, 56], ![64, 56, 48, 40, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 40, 48], ![72, 64, 56, 48, 40, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 40], ![80, 72, 64, 56, 48, 40, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32], ![89, 80, 72, 64, 56, 48, 40, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24], ![100, 89, 80, 72, 64, 56, 48, 40, 32, 24, 16, 9, 4, 2, 4, 9, 16], ![113, 100, 89, 80, 72, 64, 56, 48, 40, 32, 24, 16, 9, 4, 2, 4, 9], ![128, 113, 100, 89, 80, 72, 64, 56, 48, 40, 32, 24, 16, 9, 4, 2, 4], ![144, 128, 113, 100, 89, 80, 72, 64, 56, 48, 40, 32, 24, 16, 9, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, -1, 0, 0, 2, -4, 0, -3, 2, 0, 0, 6, -3, 7, 6, 1, -5], ![-1, 2, 0, 0, -4, 6, 0, 4, -3, -1, -1, -8, 4, -11, -8, -2, 6], ![-1, -1, 0, -1, 1, 0, 0, 2, 1, 2, 2, -3, 3, -1, -5, 1, 0], ![1, 0, 0, 2, 2, -2, 0, -4, -2, -1, 0, 6, -6, 7, 10, 0, 0], ![0, 0, 0, -1, -1, -1, 0, 0, 3, 0, -2, 1, 1, 0, -1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, -3, 0, 0, 1, 0, 2, 3, -1, 4, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0, -2, -2, 0, 0, -2, 0, -1, 2, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 1, 1, 0, -2, 2, 0, 0, -1, 0, 0], ![0, 0, -2, 0, 0, 0, 1, 0, 0, 1, 1, -1, 0, 0, 0, 0, 0], ![0, -1, 1, 1, 1, 0, -2, 0, 1, -2, 0, 2, -1, 2, 2, 0, 0], ![0, 2, 0, -2, -2, 0, 1, 0, -2, 1, 0, -5, 2, -5, -4, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 2, -1, -1, 0], ![0, -2, 0, 2, 2, 0, 0, -2, 0, 1, 1, 3, -2, 4, 6, 2, 0], ![0, 1, 0, -1, -1, 0, 0, 1, 0, -2, -2, -1, 0, -2, 0, -2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, 2, -3, -6, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 2, 3, -1, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-12, -10, -9, -6, -3, -1, 2, 3, 5, 6, 7, 8, 8, 8, 7, 8, 9], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7], ![-312, -260, -192, -116, -57, -24, -33, -76, -136, -204, -272, -340, -416, -500, -576, -644, -704], ![102, 85, 62, 37, 18, 8, 13, 29, 51, 75, 99, 123, 150, 180, 207, 232, 254], ![144, 120, 88, 53, 26, 11, 16, 37, 66, 99, 132, 165, 202, 242, 278, 311, 340], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 6, 7, 8, 8, 8], ![-54, -45, -33, -20, -10, -4, -6, -14, -24, -36, -48, -60, -74, -89, -103, -116, -127], ![66, 55, 40, 24, 12, 5, 8, 18, 32, 48, 64, 80, 98, 118, 136, 153, 168], ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, -3, -4, -4, -4, -3, -2], ![144, 120, 88, 53, 26, 11, 16, 36, 64, 96, 128, 160, 196, 236, 272, 305, 334], ![144, 120, 88, 53, 26, 11, 16, 36, 64, 95, 126, 157, 192, 231, 266, 298, 326], ![-108, -90, -67, -41, -20, -8, -10, -24, -44, -67, -90, -113, -139, -168, -195, -219, -240], ![-144, -120, -88, -53, -26, -11, -16, -36, -64, -95, -126, -157, -192, -232, -268, -301, -330], ![12, 10, 7, 4, 2, 1, 2, 4, 7, 10, 13, 16, 19, 23, 26, 29, 32], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 4, 4, 3, 2, 1], ![37, 31, 23, 14, 7, 3, 4, 9, 16, 24, 32, 40, 49, 59, 68, 76, 83]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, -1, -1, -1, -1, 0, 0, -1, 0, 0, -1, -1, 0, -1, -1], ![-1, 2, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1], ![-1, 1, 4, 1, 2, 0, 0, -1, 0, 0, 2, -1, 0, 0, 1], ![-1, 0, 1, 4, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 1], ![-1, 1, 2, -1, 4, -1, 1, 0, -1, -1, 1, 0, -1, 1, 0], ![0, 0, 0, 0, -1, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0], ![0, 0, 0, -1, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0, -1], ![-1, 0, -1, -1, 0, 0, 1, 4, 1, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, -1, 1, 0, 1, 2, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0], ![-1, 1, 2, -1, 1, 1, 0, 0, 0, 0, 4, 0, 0, 0, 1], ![-1, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0], ![0, 0, 0, 0, -1, 0, 0, 1, 1, 1, 0, 0, 2, 0, 0], ![-1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0], ![-1, 1, 1, 1, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 2]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![37, -2, 0, -2, 44, -112, 0, -74, 42, 0, 0, 142, -75, 185, 150, 0, 14], ![31, -2, 0, -4, 36, -94, 0, -62, 36, -1, 0, 119, -62, 154, 126, 0, -8], ![23, -2, 0, -4, 26, -69, 0, -46, 27, -2, 0, 89, -45, 113, 94, 0, -21], ![14, -2, 0, -4, 16, -42, 0, -28, 17, -2, 0, 54, -26, 68, 58, 0, -26], ![7, -1, 0, -3, 8, -21, 0, -14, 8, -2, 0, 27, -13, 33, 29, 0, -24], ![3, 0, 0, -2, 2, -9, 0, -6, 4, -1, 0, 12, -6, 14, 12, 0, -16], ![4, 0, 1, -1, 1, -11, 0, -7, 6, 0, 0, 17, -9, 20, 16, 0, -8], ![9, 0, 2, 0, 4, -26, 1, -16, 12, 1, 1, 39, -20, 46, 36, 0, 0], ![16, -1, 3, 1, 10, -47, 2, -30, 20, 2, 2, 69, -34, 82, 65, 0, 8], ![24, -2, 4, 2, 18, -71, 3, -46, 28, 3, 2, 103, -50, 122, 98, 0, 16], ![32, -2, 3, 2, 26, -96, 4, -62, 36, 4, 2, 136, -66, 162, 130, -1, 24], ![40, -2, 2, 2, 34, -120, 3, -78, 44, 4, 2, 168, -82, 202, 162, -2, 32], ![49, -1, 1, 0, 42, -148, 2, -96, 53, 4, 2, 203, -100, 247, 198, -3, 35], ![59, 0, 0, -2, 50, -178, 1, -116, 63, 3, 2, 243, -120, 297, 238, -4, 34], ![68, 0, 0, -3, 57, -204, 0, -134, 72, 2, 2, 280, -137, 342, 275, -4, 35], ![76, 0, 0, -4, 64, -228, 0, -150, 79, 1, 2, 313, -152, 382, 308, -4, 38], ![83, 0, 0, -3, 71, -249, 0, -165, 84, 0, 2, 343, -166, 417, 336, -3, 48]])
    · decide +kernel
    · decide +kernel
  M := 51252605040
  M_pos := by decide +kernel
  c := ![25626302520, 8542100840, 1708420168, 640657563, 6406575630, 2135525210, 14626885, 5754840, 3530280, 3313032, 16427117, 34443955, 21196280, 5256677440, 25626302520]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, -1, -1, -1, -1, 0, 0, -1, 0, 0, -1, -1, 0, -1, -1], ![0, 3, 1, -1, 1, 0, 0, -1, 0, 0, 1, -1, 0, 1, 1], ![0, 0, 10, 2, 4, 0, 0, -4, 0, 0, 4, -4, 0, -2, 1], ![0, 0, 0, 16, -8, 0, -5, -7, 0, 0, -8, -2, 0, -1, 3], ![0, 0, 0, 0, 4, -2, 1, -1, -2, -2, -2, 0, -2, 1, -1], ![0, 0, 0, 0, 0, 6, 1, -1, 2, -2, 2, 0, -2, 1, -1], ![0, 0, 0, 0, 0, 0, 73, 35, 8, 16, -16, -6, 16, -11, -31], ![0, 0, 0, 0, 0, 0, 0, 122, 55, -36, -37, -23, 37, -30, 15], ![0, 0, 0, 0, 0, 0, 0, 0, 119, -18, -49, 19, 49, 46, -23], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 130, -56, -5, 56, 38, -19], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, -5, 17, -14, 7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 5, 10, -5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39, 16, -8], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![2, 1, 0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 5, -2, 0, 0, -2, 0, 0, -3, 0, 0, 0, 0]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_12_20_B2_15_30

def target_A1_1_1_4_12_20_B2_15_30 : Fin 17 → ℤ := ![1, -2, 0, 2, 0, -2, 1, 0, 0, 0, 1, -2, 0, 2, 0, -2, 1]

theorem target_A1_1_1_4_12_20_B2_15_30_dual : cert_A1_1_1_4_12_20_B2_15_30.G.mulVec target_A1_1_1_4_12_20_B2_15_30 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_12_20_B2_15_30_first : target_A1_1_1_4_12_20_B2_15_30 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_12_20_B2_15_30_isotropic : matBilin ℤ cert_A1_1_1_4_12_20_B2_15_30.G target_A1_1_1_4_12_20_B2_15_30 target_A1_1_1_4_12_20_B2_15_30 = 0 := by decide +kernel

theorem target_A1_1_1_4_12_20_B2_15_30_pair_two : matBilin ℤ cert_A1_1_1_4_12_20_B2_15_30.G cert_A1_1_1_4_12_20_B2_15_30.uVec target_A1_1_1_4_12_20_B2_15_30 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
