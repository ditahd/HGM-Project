import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.8.20_B2.15.30.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_8_20_B2_15_30 : ℕ := 27189988800

private def shortC_A1_1_1_4_8_20_B2_15_30 : Fin 15 → ℕ := ![13594994400, 13594994400, 6797497200, 522884400, 69717920, 19283680, 9039225, 5819775, 3724656, 2140944, 2230150, 4357370, 174294800, 104576880, 22309734400]

private def shortU_A1_1_1_4_8_20_B2_15_30 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, 0, -1, -1, -1, 0, 0, 0, -1, -1, 0, -1, 0, -1, 0], ![0, 2, -1, 0, -1, 0, 0, -1, -1, -1, 0, -1, 0, 0, 0], ![0, 0, 2, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 13, 6, 0, 0, -1, -6, -6, 0, 2, 0, -3, 0], ![0, 0, 0, 0, 30, -13, 13, -5, 9, 9, -13, -3, 13, -2, 13], ![0, 0, 0, 0, 0, 47, -17, -5, -21, -21, 17, -3, -17, -2, -17], ![0, 0, 0, 0, 0, 0, 64, 5, -26, -26, -17, 3, 17, 2, 17], ![0, 0, 0, 0, 0, 0, 0, 73, 30, 30, -5, 31, 5, -22, 5], ![0, 0, 0, 0, 0, 0, 0, 0, 100, 27, -41, 6, -32, 24, -32], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 127, 59, 6, -32, 24, -32], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, -1, -37, -4, -37], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65, 5, -28, 5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 3, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_8_20_B2_15_30 : Fin 15 → ℤ := ![0, 0, 0, -3, 5, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0]

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_000 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      12 (by decide) 8366150400 [-1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_001 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 7930413400 [-1, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 53 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_002 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 29172592150 [0, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_003 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 13594994400 [1, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 67 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_004 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      12 (by decide) 29281526400 [0, 0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (29281526400 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (29281526400 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 29281526400 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 7930413400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [-1, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_001
  · have hrem : 29281526400 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 29172592150 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [0, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_002
  · have hrem : 29281526400 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 13594994400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [1, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_003

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_005 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      12 (by decide) 0 [1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 86 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_006 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      13 (by decide) 29455821200 [0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (29455821200 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (29455821200 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 29455821200 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 8366150400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        12 (by decide) r [-1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_000
  · have hrem : 29455821200 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 29281526400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        12 (by decide) r [0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_004
  · have hrem : 29455821200 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        12 (by decide) r [1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_005

/-- Exact subtree with 35 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_007 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      13 (by decide) 25377322880 [1, -1] = true := by
  decide +kernel

/-- Exact subtree with 122 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_008 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      14 (by decide) 32070243200 [-1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (32070243200 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (32070243200 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 32070243200 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 29455821200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        13 (by decide) r [0, -1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_006
  · have hrem : 32070243200 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 25377322880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        13 (by decide) r [1, -1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_007

/-- Exact subtree with 38 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_009 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 29172592150 [-1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 38 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_010 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 31721653600 [0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 77 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_011 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      12 (by decide) 35137831680 [0, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (35137831680 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (35137831680 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 35137831680 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 29172592150 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [-1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_009
  · have hrem : 35137831680 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 31721653600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_010

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_012 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      12 (by decide) 22588606080 [1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 101 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_013 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      13 (by decide) 36706484880 [-1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (36706484880 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (36706484880 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 36706484880 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 35137831680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        12 (by decide) r [0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_011
  · have hrem : 36706484880 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 22588606080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        12 (by decide) r [1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_012

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_014 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 7930413400 [-1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 53 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_015 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 29172592150 [0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_016 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 13594994400 [1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 67 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_017 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      12 (by decide) 29281526400 [-1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (29281526400 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (29281526400 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 29281526400 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 7930413400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [-1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_014
  · have hrem : 29281526400 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 29172592150 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_015
  · have hrem : 29281526400 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 13594994400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_016

/-- Exact subtree with 51 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_018 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 35970089350 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 52 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_019 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      10 (by decide) 33826915200 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_020 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      9 (by decide) 19848691824 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 4 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_021 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      8 (by decide) 17133417600 [-1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_022 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      7 (by decide) 23366396625 [-1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_023 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      6 (by decide) 17355312000 [-1, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 39 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_024 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      6 (by decide) 54379977600 [0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_025 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      6 (by decide) 17355312000 [1, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 66 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_026 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      7 (by decide) 54379977600 [0, 0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 6)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 17355312000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        6 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_023
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 54379977600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        6 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_024
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 17355312000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        6 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_025

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_027 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      7 (by decide) 23366396625 [1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 95 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_028 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      8 (by decide) 54379977600 [0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 7)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 23366396625 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        7 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_022
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 54379977600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        7 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_026
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 23366396625 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        7 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_027

/-- Exact subtree with 4 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_029 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      8 (by decide) 17133417600 [1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 104 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_030 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      9 (by decide) 54379977600 [0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 8)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 17133417600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        8 (by decide) r [-1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_021
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 54379977600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        8 (by decide) r [0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_028
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 17133417600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        8 (by decide) r [1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_029

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_031 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      9 (by decide) 19848691824 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 133 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_032 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      10 (by decide) 54379977600 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 19848691824 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_020
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 54379977600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_030
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 19848691824 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_031

/-- Exact subtree with 52 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_033 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      10 (by decide) 33826915200 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 238 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_034 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 54379977600 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 33826915200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_019
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 54379977600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_032
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 33826915200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_033

/-- Exact subtree with 51 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_035 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 35970089350 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 341 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_036 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      12 (by decide) 54379977600 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 35970089350 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_018
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 54379977600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_034
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 35970089350 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_035

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_037 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 13594994400 [-1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 53 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_038 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 29172592150 [0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_039 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 7930413400 [1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 67 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_040 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      12 (by decide) 29281526400 [1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (29281526400 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (29281526400 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 29281526400 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 13594994400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [-1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_037
  · have hrem : 29281526400 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 29172592150 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_038
  · have hrem : 29281526400 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 7930413400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_039

/-- Exact subtree with 476 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_041 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      13 (by decide) 54379977600 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 29281526400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_017
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 54379977600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_036
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 29281526400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_040

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_042 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      12 (by decide) 22588606080 [-1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 38 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_043 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 31721653600 [0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 38 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_044 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 29172592150 [1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 77 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_045 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      12 (by decide) 35137831680 [0, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (35137831680 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (35137831680 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 35137831680 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 31721653600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_043
  · have hrem : 35137831680 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 29172592150 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_044

/-- Exact subtree with 101 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_046 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      13 (by decide) 36706484880 [1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (36706484880 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (36706484880 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 36706484880 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 22588606080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        12 (by decide) r [-1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_042
  · have hrem : 36706484880 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 35137831680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        12 (by decide) r [0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_045

/-- Exact subtree with 679 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_047 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      14 (by decide) 54379977600 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 36706484880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_013
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 54379977600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_041
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 36706484880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_046

/-- Exact subtree with 35 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_048 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      13 (by decide) 25377322880 [-1, 1] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_049 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      12 (by decide) 0 [-1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_050 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 13594994400 [-1, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 53 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_051 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 29172592150 [0, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_052 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      11 (by decide) 7930413400 [1, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 67 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_053 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      12 (by decide) 29281526400 [0, 0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (29281526400 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (29281526400 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 29281526400 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 13594994400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [-1, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_050
  · have hrem : 29281526400 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 29172592150 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [0, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_051
  · have hrem : 29281526400 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 7930413400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        11 (by decide) r [1, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_052

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_054 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      12 (by decide) 8366150400 [1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 86 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_055 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      13 (by decide) 29455821200 [0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (29455821200 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (29455821200 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 29455821200 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        12 (by decide) r [-1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_049
  · have hrem : 29455821200 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 29281526400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        12 (by decide) r [0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_053
  · have hrem : 29455821200 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 8366150400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        12 (by decide) r [1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_054

/-- Exact subtree with 122 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_056 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      14 (by decide) 32070243200 [1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (32070243200 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (32070243200 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 32070243200 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 25377322880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        13 (by decide) r [-1, 1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_048
  · have hrem : 32070243200 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 29455821200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        13 (by decide) r [0, 1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_055

/-- Exact subtree with 924 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_15_30_057 :
    checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
      15 (by decide) 54379977600 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (54379977600 / shortC_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 32070243200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_008
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 54379977600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_047
  · have hrem : 54379977600 - (shortC_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 32070243200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_20_B2_15_30)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_15_30_056

private theorem shortCheck_A1_1_1_4_8_20_B2_15_30 :
    checkShortVectors shortM_A1_1_1_4_8_20_B2_15_30 shortC_A1_1_1_4_8_20_B2_15_30 shortU_A1_1_1_4_8_20_B2_15_30 shortV_A1_1_1_4_8_20_B2_15_30 = true := by
  exact shortChunk_A1_1_1_4_8_20_B2_15_30_057

/-- Exact cusp certificate: 102 norm-two roots, 924 DFS nodes. -/
def cert_A1_1_1_4_8_20_B2_15_30 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 8, 12, 15, 16, 17, 20, 25, 32, 39, 44, 48, 52, 57, 64, 72], ![4, 2, 4, 8, 12, 15, 16, 17, 20, 25, 32, 39, 44, 48, 52, 57, 64], ![8, 4, 2, 4, 8, 12, 15, 16, 17, 20, 25, 32, 39, 44, 48, 52, 57], ![12, 8, 4, 2, 4, 8, 12, 15, 16, 17, 20, 25, 32, 39, 44, 48, 52], ![15, 12, 8, 4, 2, 4, 8, 12, 15, 16, 17, 20, 25, 32, 39, 44, 48], ![16, 15, 12, 8, 4, 2, 4, 8, 12, 15, 16, 17, 20, 25, 32, 39, 44], ![17, 16, 15, 12, 8, 4, 2, 4, 8, 12, 15, 16, 17, 20, 25, 32, 39], ![20, 17, 16, 15, 12, 8, 4, 2, 4, 8, 12, 15, 16, 17, 20, 25, 32], ![25, 20, 17, 16, 15, 12, 8, 4, 2, 4, 8, 12, 15, 16, 17, 20, 25], ![32, 25, 20, 17, 16, 15, 12, 8, 4, 2, 4, 8, 12, 15, 16, 17, 20], ![39, 32, 25, 20, 17, 16, 15, 12, 8, 4, 2, 4, 8, 12, 15, 16, 17], ![44, 39, 32, 25, 20, 17, 16, 15, 12, 8, 4, 2, 4, 8, 12, 15, 16], ![48, 44, 39, 32, 25, 20, 17, 16, 15, 12, 8, 4, 2, 4, 8, 12, 15], ![52, 48, 44, 39, 32, 25, 20, 17, 16, 15, 12, 8, 4, 2, 4, 8, 12], ![57, 52, 48, 44, 39, 32, 25, 20, 17, 16, 15, 12, 8, 4, 2, 4, 8], ![64, 57, 52, 48, 44, 39, 32, 25, 20, 17, 16, 15, 12, 8, 4, 2, 4], ![72, 64, 57, 52, 48, 44, 39, 32, 25, 20, 17, 16, 15, 12, 8, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, -1, 5, -4, 6, -2, 0, 1, 0, -2, -1, -3, -3, 4, 8, 4, -6], ![-1, 1, -7, 5, -8, 2, 0, -2, 1, 4, 2, 4, 4, -6, -10, -6, 5], ![0, 0, 3, -1, 3, 0, 0, 1, -2, -2, -1, -1, -1, 1, 2, 1, 0], ![0, 1, -2, 0, -2, 0, 0, 0, 1, -1, -1, 0, 0, 2, -1, 2, 0], ![0, -2, 3, -1, 3, -1, 0, 0, 0, 1, 1, -1, -1, 0, 4, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 3, -3, 3, -2, 0, -1, 0, 1, 1, 0, -1, 0, 4, -1, 0], ![0, 1, -1, 1, -2, 1, 0, 2, 0, -3, -3, -2, 0, 2, -3, 4, 0], ![0, -2, 0, 0, 2, 0, 0, -2, 0, 4, 3, 2, 0, -2, 4, -3, 0], ![0, 1, 0, 1, -2, 0, 0, 2, 0, -3, -1, -2, 1, 2, -3, 2, 0], ![0, 0, 1, -3, 3, -1, 1, -1, 0, -1, -1, 2, -3, 0, 4, 0, 0], ![0, 0, -2, 3, -3, 2, -2, 0, 1, 4, 2, -2, 4, -2, -6, -2, 0], ![0, 0, 1, -1, 1, -1, 1, 0, -2, -2, -1, 2, -3, 0, 4, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -2, 2, 2, -1, 0, 0], ![0, 0, 1, -1, 1, -1, 1, 0, 0, -2, -1, 1, -3, 0, 2, 2, 0], ![0, 0, -2, 2, -2, 2, -2, 0, 0, 4, 2, 0, 3, -2, -4, -4, 0], ![0, 0, 1, -1, 1, -1, 1, 0, 0, -2, -1, 0, -1, 1, 2, 2, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![75, 90, 84, 62, 35, 15, 27, 59, 91, 117, 122, 118, 130, 158, 202, 250, 282], ![-25, -30, -28, -21, -12, -5, -8, -18, -28, -36, -37, -34, -36, -43, -55, -69, -78], ![90, 108, 101, 75, 43, 18, 31, 69, 107, 138, 144, 139, 153, 186, 238, 295, 333], ![30, 36, 34, 25, 14, 6, 10, 22, 34, 43, 44, 41, 44, 54, 70, 87, 98], ![-25, -30, -28, -21, -12, -5, -8, -17, -26, -33, -33, -30, -32, -39, -51, -64, -72], ![-70, -84, -79, -60, -35, -14, -23, -52, -82, -108, -114, -110, -120, -144, -184, -230, -261], ![-5, -6, -6, -5, -3, -1, -1, -3, -6, -9, -11, -12, -13, -15, -18, -22, -26], ![60, 72, 67, 50, 29, 12, 21, 47, 73, 95, 100, 97, 107, 130, 166, 206, 233], ![-40, -48, -45, -34, -20, -8, -13, -30, -48, -64, -68, -66, -72, -86, -109, -136, -155], ![-35, -42, -39, -29, -17, -7, -12, -27, -41, -53, -56, -54, -60, -73, -93, -116, -131], ![-35, -42, -39, -29, -17, -7, -12, -27, -42, -55, -58, -56, -61, -73, -92, -114, -129], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2], ![-35, -42, -39, -29, -17, -7, -12, -27, -42, -55, -58, -56, -61, -73, -93, -116, -132], ![60, 72, 67, 50, 29, 12, 21, 47, 73, 95, 100, 97, 107, 129, 164, 204, 231], ![-35, -42, -39, -29, -17, -7, -12, -27, -42, -55, -58, -56, -62, -75, -95, -118, -133], ![14, 17, 16, 12, 7, 3, 5, 11, 17, 22, 23, 22, 24, 29, 37, 46, 52]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, -1, -1, 0, 0, 0, -1, -1, 0, -1, 0, -1, 0], ![0, 2, -1, 0, -1, 0, 0, -1, -1, -1, 0, -1, 0, 0, 0], ![-1, -1, 2, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0], ![-1, 0, 0, 4, 2, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0], ![-1, -1, 1, 2, 4, -1, 1, 0, 1, 1, -1, 1, 1, 0, 1], ![0, 0, 0, 0, -1, 2, -1, 0, -1, -1, 1, 0, -1, 0, -1], ![0, 0, 0, 0, 1, -1, 2, 0, 0, 0, -1, 0, 1, 0, 1], ![0, -1, 0, 0, 0, 0, 0, 2, 1, 1, 0, 1, 0, 0, 0], ![-1, -1, 1, -1, 1, -1, 0, 1, 4, 3, -1, 1, 0, 1, 0], ![-1, -1, 1, -1, 1, -1, 0, 1, 3, 4, 0, 1, 0, 1, 0], ![0, 0, 0, 0, -1, 1, -1, 0, -1, 0, 2, 0, -1, 0, -1], ![-1, -1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 1, -1, 1, 0, 0, 0, -1, 0, 2, 0, 1], ![-1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 1, -1, 1, 0, 0, 0, -1, 0, 1, 0, 2]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![14, -14, 58, -44, 56, -25, 0, 0, 0, -1, 1, -28, -30, 30, 86, 30, 8], ![17, -16, 69, -53, 69, -31, 0, 0, 1, -2, 0, -34, -36, 36, 104, 36, -14], ![16, -14, 64, -50, 64, -31, 1, 0, 2, -2, -1, -32, -34, 33, 98, 33, -28], ![12, -10, 47, -37, 49, -23, 2, 0, 2, -2, -2, -24, -25, 24, 73, 24, -32], ![7, -5, 26, -21, 29, -13, 1, 0, 2, -1, -1, -14, -14, 14, 42, 14, -30], ![3, -2, 11, -9, 13, -6, 0, 0, 1, -1, -1, -6, -6, 6, 18, 6, -21], ![5, -5, 20, -15, 23, -10, 0, -1, 0, -3, -2, -9, -10, 10, 30, 10, -22], ![11, -10, 45, -34, 47, -24, 0, -2, 0, -5, -3, -20, -23, 22, 66, 22, -35], ![17, -15, 70, -53, 71, -38, 1, -2, 0, -7, -6, -32, -36, 34, 102, 34, -50], ![22, -20, 89, -67, 92, -48, 2, -2, 1, -7, -7, -42, -45, 44, 132, 44, -67], ![23, -21, 92, -69, 95, -51, 2, -1, 2, -6, -6, -44, -46, 46, 138, 46, -74], ![22, -21, 88, -66, 92, -49, 2, 0, 2, -6, -6, -42, -43, 44, 132, 44, -69], ![24, -24, 96, -72, 102, -52, 1, 0, 2, -6, -5, -46, -46, 48, 144, 49, -68], ![29, -29, 117, -88, 122, -63, 0, 0, 1, -7, -5, -56, -57, 58, 175, 60, -72], ![37, -37, 150, -113, 155, -80, 1, -1, 0, -9, -7, -72, -74, 74, 224, 76, -82], ![46, -45, 186, -140, 191, -99, 2, -2, 0, -10, -8, -90, -93, 92, 278, 94, -99], ![52, -50, 210, -158, 214, -112, 2, -1, 0, -10, -9, -103, -106, 105, 314, 106, -112]])
    · decide +kernel
    · decide +kernel
  M := 27189988800
  M_pos := by decide +kernel
  c := ![13594994400, 13594994400, 6797497200, 522884400, 69717920, 19283680, 9039225, 5819775, 3724656, 2140944, 2230150, 4357370, 174294800, 104576880, 22309734400]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, -1, -1, 0, 0, 0, -1, -1, 0, -1, 0, -1, 0], ![0, 2, -1, 0, -1, 0, 0, -1, -1, -1, 0, -1, 0, 0, 0], ![0, 0, 2, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 13, 6, 0, 0, -1, -6, -6, 0, 2, 0, -3, 0], ![0, 0, 0, 0, 30, -13, 13, -5, 9, 9, -13, -3, 13, -2, 13], ![0, 0, 0, 0, 0, 47, -17, -5, -21, -21, 17, -3, -17, -2, -17], ![0, 0, 0, 0, 0, 0, 64, 5, -26, -26, -17, 3, 17, 2, 17], ![0, 0, 0, 0, 0, 0, 0, 73, 30, 30, -5, 31, 5, -22, 5], ![0, 0, 0, 0, 0, 0, 0, 0, 100, 27, -41, 6, -32, 24, -32], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 127, 59, 6, -32, 24, -32], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, -1, -37, -4, -37], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65, 5, -28, 5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 3, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![2, 3, -1, -2, 4, 2, 0, 0, 2, 0, 2, 1, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, -3, 5, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_8_20_B2_15_30

def target_A1_1_1_4_8_20_B2_15_30 : Fin 17 → ℤ := ![1, -2, 1, 0, 1, -2, 1, 0, 0, 0, 1, -2, 1, 0, 1, -2, 1]

theorem target_A1_1_1_4_8_20_B2_15_30_dual : cert_A1_1_1_4_8_20_B2_15_30.G.mulVec target_A1_1_1_4_8_20_B2_15_30 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_8_20_B2_15_30_first : target_A1_1_1_4_8_20_B2_15_30 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_8_20_B2_15_30_isotropic : matBilin ℤ cert_A1_1_1_4_8_20_B2_15_30.G target_A1_1_1_4_8_20_B2_15_30 target_A1_1_1_4_8_20_B2_15_30 = 0 := by decide +kernel

theorem target_A1_1_1_4_8_20_B2_15_30_pair_two : matBilin ℤ cert_A1_1_1_4_8_20_B2_15_30.G cert_A1_1_1_4_8_20_B2_15_30.uVec target_A1_1_1_4_8_20_B2_15_30 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
