import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.9.18_B2.40.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_9_18_B2_40 : ℕ := 610847491800

private def shortC_A1_1_1_4_9_18_B2_40 : Fin 15 → ℕ := ![152711872950, 152711872950, 76355936475, 15271187295, 2349413430, 559384150, 2994350450, 1497175225, 21514775, 1571514, 2447796, 20398300, 62344100, 860348580, 366508495080]

private def shortU_A1_1_1_4_9_18_B2_40 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![4, 0, -2, -2, -1, -2, -1, 0, 0, -1, 0, -2, -2, -1, 0], ![0, 4, -2, 0, 1, -2, 0, 1, 0, 0, -2, -2, -2, 0, -1], ![0, 0, 4, -2, -2, 0, -1, -1, 0, 1, 0, -2, -2, -1, 1], ![0, 0, 0, 10, -4, 0, 1, -1, 0, -1, 0, 2, -2, 1, 1], ![0, 0, 0, 0, 26, 10, 6, -6, 10, 9, -5, 7, -7, -4, 6], ![0, 0, 0, 0, 0, 42, 7, -7, 16, 4, 5, -7, -19, 17, -19], ![0, 0, 0, 0, 0, 0, 17, 1, 8, 8, 1, 1, -5, 7, 1], ![0, 0, 0, 0, 0, 0, 0, 24, 5, 5, 7, -10, -1, -2, -10], ![0, 0, 0, 0, 0, 0, 0, 0, 169, 37, -1, -14, -41, -58, 22], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 575, 21, -213, 185, -134, -124], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 434, 198, -10, -86, -71], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138, -53, 65, 36], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 71, -35, -30], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_9_18_B2_40 : Fin 15 → ℤ := ![4, 0, -3, -4, -1, -3, 0, 0, 0, 0, 0, -1, -1, 0, 0]

/-- Exact subtree with 10 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_000 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      13 (by decide) 227992373700 [-1, -1] = true := by
  decide +kernel

/-- Exact subtree with 1 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_001 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 30985017700 [-2, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 19 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_002 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 409577465700 [-1, -1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 49 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_003 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 702333867300 [0, -1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_004 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 218159818500 [1, -1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 75 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_005 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 708228976000 [-1, 0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (708228976000 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, -1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (708228976000 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, -1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 708228976000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, -1]).natAbs) = 409577465700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [-1, -1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_002
  · have hrem : 708228976000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, -1]).natAbs) = 702333867300 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [0, -1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_003
  · have hrem : 708228976000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, -1]).natAbs) = 218159818500 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [1, -1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_004

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_006 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 139340787300 [-1, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_007 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 730483521300 [0, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 36 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_008 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 544695804900 [1, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 94 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_009 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 756919718100 [0, 0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (756919718100 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (756919718100 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 756919718100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 139340787300 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [-1, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_006
  · have hrem : 756919718100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 730483521300 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [0, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_007
  · have hrem : 756919718100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 544695804900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [1, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_008

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_010 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 177057244000 [1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 177 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_011 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      13 (by decide) 813029408100 [0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (813029408100 / shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (813029408100 / shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 813029408100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 30985017700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [-2, 0, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_001
  · have hrem : 813029408100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 708228976000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [-1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_005
  · have hrem : 813029408100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 756919718100 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_009
  · have hrem : 813029408100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 177057244000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_010

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_012 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 349688056900 [-1, 1, -1] = true := by
  decide +kernel

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_013 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 465876773700 [-1, 0, 1, -1] = true := by
  decide +kernel

/-- Exact subtree with 42 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_014 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 691074005700 [0, 0, 1, -1] = true := by
  decide +kernel

/-- Exact subtree with 2 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_015 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 139340787300 [1, 0, 1, -1] = true := by
  decide +kernel

/-- Exact subtree with 68 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_016 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 708228976000 [0, 1, -1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (708228976000 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, -1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (708228976000 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, -1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 708228976000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, -1]).natAbs) = 465876773700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [-1, 0, 1, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_013
  · have hrem : 708228976000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, -1]).natAbs) = 691074005700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [0, 0, 1, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_014
  · have hrem : 708228976000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, -1]).natAbs) = 139340787300 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [1, 0, 1, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_015

/-- Exact subtree with 22 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_017 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 438216678900 [1, 1, -1] = true := by
  decide +kernel

/-- Exact subtree with 105 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_018 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      13 (by decide) 709787578500 [1, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (709787578500 / shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (709787578500 / shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 709787578500 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs) = 349688056900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [-1, 1, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_012
  · have hrem : 709787578500 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs) = 708228976000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [0, 1, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_016
  · have hrem : 709787578500 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs) = 438216678900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [1, 1, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_017

/-- Exact subtree with 293 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_019 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      14 (by decide) 855186488520 [-1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (855186488520 / shortC_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (855186488520 / shortC_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 855186488520 - (shortC_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 227992373700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        13 (by decide) r [-1, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_000
  · have hrem : 855186488520 - (shortC_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 813029408100 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        13 (by decide) r [0, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_011
  · have hrem : 855186488520 - (shortC_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 709787578500 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        13 (by decide) r [1, -1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_018

/-- Exact subtree with 4 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_020 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 163777950700 [-2, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_021 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 337795848000 [-1, -1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 61 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_022 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 793820242800 [0, -1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 17 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_023 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 472914187200 [1, -1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 92 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_024 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 796757598000 [-1, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (796757598000 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (796757598000 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 796757598000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs) = 337795848000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [-1, -1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_021
  · have hrem : 796757598000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs) = 793820242800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [0, -1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_022
  · have hrem : 796757598000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs) = 472914187200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [1, -1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_023

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_025 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 715001211600 [0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 35 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_026 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 692481488400 [1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 90 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_027 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 801184029100 [0, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (801184029100 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (801184029100 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 801184029100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 715001211600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_025
  · have hrem : 801184029100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 692481488400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_026

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_028 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 177057244000 [1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 192 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_029 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      13 (by decide) 877555551600 [-1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (877555551600 / shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (877555551600 / shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 877555551600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 163777950700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [-2, -1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_020
  · have hrem : 877555551600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 796757598000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [-1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_024
  · have hrem : 877555551600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 801184029100 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_027
  · have hrem : 877555551600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 177057244000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_028

/-- Exact subtree with 56 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_030 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 760040658000 [-1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 10 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_031 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      10 (by decide) 410064577104 [-1, 0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 35 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_032 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      9 (by decide) 796089704550 [0, 0, 0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 30 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_033 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      9 (by decide) 610847491800 [1, 0, 0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 66 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_034 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      10 (by decide) 849874771200 [0, 0, -1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (849874771200 / shortC_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, -1, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (849874771200 / shortC_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, -1, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 849874771200 - (shortC_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, -1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, -1, 0, 0]).natAbs) = 796089704550 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        9 (by decide) r [0, 0, 0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_032
  · have hrem : 849874771200 - (shortC_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, -1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, -1, 0, 0]).natAbs) = 610847491800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        9 (by decide) r [1, 0, 0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_033

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_035 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      10 (by decide) 367570838544 [1, 0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 83 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_036 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 850119550800 [0, -1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (850119550800 / shortC_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (850119550800 / shortC_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 850119550800 - (shortC_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs) = 410064577104 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        10 (by decide) r [-1, 0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_031
  · have hrem : 850119550800 - (shortC_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs) = 849874771200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        10 (by decide) r [0, 0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_034
  · have hrem : 850119550800 - (shortC_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs) = 367570838544 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        10 (by decide) r [1, 0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_035

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_037 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 163267993200 [1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 145 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_038 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 907418375500 [-1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (907418375500 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (907418375500 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 907418375500 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 760040658000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [-1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_030
  · have hrem : 907418375500 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 850119550800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_036
  · have hrem : 907418375500 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 163267993200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_037

/-- Exact subtree with 63 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_039 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 833229758400 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 31 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_040 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      10 (by decide) 760637920224 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 28 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_041 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      9 (by decide) 702113167350 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_042 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      8 (by decide) 607211494825 [-1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 49 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_043 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      8 (by decide) 1221694983600 [0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_044 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      8 (by decide) 607211494825 [1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 92 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_045 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      9 (by decide) 1221694983600 [0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 8)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1221694983600 / shortC_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1221694983600 / shortC_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 607211494825 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        8 (by decide) r [-1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_042
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 1221694983600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        8 (by decide) r [0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_043
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 607211494825 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        8 (by decide) r [1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_044

/-- Exact subtree with 28 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_046 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      9 (by decide) 702113167350 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 149 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_047 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      10 (by decide) 1221694983600 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1221694983600 / shortC_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1221694983600 / shortC_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 702113167350 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_041
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 1221694983600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_045
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 702113167350 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_046

/-- Exact subtree with 31 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_048 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      10 (by decide) 760637920224 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 212 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_049 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 1221694983600 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1221694983600 / shortC_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1221694983600 / shortC_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 760637920224 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_040
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 1221694983600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_047
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 760637920224 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_048

/-- Exact subtree with 63 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_050 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 833229758400 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 339 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_051 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 1221694983600 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1221694983600 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1221694983600 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 833229758400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_039
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 1221694983600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_049
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 833229758400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_050

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_052 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 163267993200 [-1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_053 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      10 (by decide) 367570838544 [-1, 0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 30 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_054 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      9 (by decide) 610847491800 [-1, 0, 0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 35 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_055 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      9 (by decide) 796089704550 [0, 0, 0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 66 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_056 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      10 (by decide) 849874771200 [0, 0, 1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (849874771200 / shortC_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 1, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (849874771200 / shortC_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 1, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 849874771200 - (shortC_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 1, 0, 0]).natAbs) = 610847491800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        9 (by decide) r [-1, 0, 0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_054
  · have hrem : 849874771200 - (shortC_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 1, 0, 0]).natAbs) = 796089704550 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        9 (by decide) r [0, 0, 0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_055

/-- Exact subtree with 10 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_057 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      10 (by decide) 410064577104 [1, 0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 83 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_058 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 850119550800 [0, 1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (850119550800 / shortC_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (850119550800 / shortC_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 850119550800 - (shortC_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs) = 367570838544 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        10 (by decide) r [-1, 0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_053
  · have hrem : 850119550800 - (shortC_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs) = 849874771200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        10 (by decide) r [0, 0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_056
  · have hrem : 850119550800 - (shortC_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs) = 410064577104 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        10 (by decide) r [1, 0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_057

/-- Exact subtree with 56 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_059 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 760040658000 [1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 145 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_060 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 907418375500 [1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (907418375500 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (907418375500 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 907418375500 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 163267993200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [-1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_052
  · have hrem : 907418375500 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 850119550800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_058
  · have hrem : 907418375500 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 760040658000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_059

/-- Exact subtree with 630 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_061 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      13 (by decide) 1221694983600 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1221694983600 / shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1221694983600 / shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 907418375500 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_038
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 1221694983600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_051
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 907418375500 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_060

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_062 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 177057244000 [-1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 35 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_063 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 692481488400 [-1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_064 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 715001211600 [0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 90 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_065 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 801184029100 [0, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (801184029100 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (801184029100 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 801184029100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 692481488400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [-1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_063
  · have hrem : 801184029100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 715001211600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_064

/-- Exact subtree with 17 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_066 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 472914187200 [-1, 1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 61 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_067 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 793820242800 [0, 1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_068 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 337795848000 [1, 1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 92 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_069 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 796757598000 [1, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (796757598000 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (796757598000 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 796757598000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs) = 472914187200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [-1, 1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_066
  · have hrem : 796757598000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs) = 793820242800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [0, 1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_067
  · have hrem : 796757598000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs) = 337795848000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [1, 1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_068

/-- Exact subtree with 4 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_070 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 163777950700 [2, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 192 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_071 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      13 (by decide) 877555551600 [1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (877555551600 / shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (877555551600 / shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 877555551600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 177057244000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [-1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_062
  · have hrem : 877555551600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 801184029100 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_065
  · have hrem : 877555551600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 796757598000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_069
  · have hrem : 877555551600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 163777950700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [2, 1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_070

/-- Exact subtree with 1015 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_072 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      14 (by decide) 1221694983600 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1221694983600 / shortC_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1221694983600 / shortC_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 877555551600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_029
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 1221694983600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_061
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 877555551600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_071

/-- Exact subtree with 22 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_073 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 438216678900 [-1, -1, 1] = true := by
  decide +kernel

/-- Exact subtree with 2 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_074 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 139340787300 [-1, 0, -1, 1] = true := by
  decide +kernel

/-- Exact subtree with 42 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_075 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 691074005700 [0, 0, -1, 1] = true := by
  decide +kernel

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_076 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 465876773700 [1, 0, -1, 1] = true := by
  decide +kernel

/-- Exact subtree with 68 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_077 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 708228976000 [0, -1, 1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (708228976000 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (708228976000 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 708228976000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 1]).natAbs) = 139340787300 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [-1, 0, -1, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_074
  · have hrem : 708228976000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 1]).natAbs) = 691074005700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [0, 0, -1, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_075
  · have hrem : 708228976000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 1]).natAbs) = 465876773700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [1, 0, -1, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_076

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_078 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 349688056900 [1, -1, 1] = true := by
  decide +kernel

/-- Exact subtree with 105 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_079 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      13 (by decide) 709787578500 [-1, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (709787578500 / shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (709787578500 / shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 709787578500 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs) = 438216678900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [-1, -1, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_073
  · have hrem : 709787578500 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs) = 708228976000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [0, -1, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_077
  · have hrem : 709787578500 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs) = 349688056900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [1, -1, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_078

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_080 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 177057244000 [-1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 36 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_081 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 544695804900 [-1, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_082 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 730483521300 [0, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_083 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 139340787300 [1, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 94 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_084 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 756919718100 [0, 0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (756919718100 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (756919718100 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 756919718100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 544695804900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [-1, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_081
  · have hrem : 756919718100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 730483521300 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [0, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_082
  · have hrem : 756919718100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 139340787300 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [1, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_083

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_085 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 218159818500 [-1, 1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 49 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_086 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 702333867300 [0, 1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 19 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_087 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      11 (by decide) 409577465700 [1, 1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 75 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_088 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 708228976000 [1, 0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (708228976000 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (708228976000 / shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 708228976000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 1]).natAbs) = 218159818500 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [-1, 1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_085
  · have hrem : 708228976000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 1]).natAbs) = 702333867300 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [0, 1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_086
  · have hrem : 708228976000 - (shortC_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 1]).natAbs) = 409577465700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        11 (by decide) r [1, 1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_087

/-- Exact subtree with 1 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_089 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      12 (by decide) 30985017700 [2, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 177 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_090 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      13 (by decide) 813029408100 [0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (813029408100 / shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (813029408100 / shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 813029408100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 177057244000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [-1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_080
  · have hrem : 813029408100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 756919718100 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_084
  · have hrem : 813029408100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 708228976000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_088
  · have hrem : 813029408100 - (shortC_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 30985017700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        12 (by decide) r [2, 0, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_089

/-- Exact subtree with 10 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_091 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      13 (by decide) 227992373700 [1, 1] = true := by
  decide +kernel

/-- Exact subtree with 293 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_092 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      14 (by decide) 855186488520 [1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (855186488520 / shortC_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (855186488520 / shortC_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 855186488520 - (shortC_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 709787578500 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        13 (by decide) r [-1, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_079
  · have hrem : 855186488520 - (shortC_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 813029408100 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        13 (by decide) r [0, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_090
  · have hrem : 855186488520 - (shortC_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 227992373700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        13 (by decide) r [1, 1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_091

/-- Exact subtree with 1602 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_40_093 :
    checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
      15 (by decide) 1221694983600 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1221694983600 / shortC_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1221694983600 / shortC_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 855186488520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_019
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 1221694983600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_072
  · have hrem : 1221694983600 - (shortC_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 855186488520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 (List.ofFn shortV_A1_1_1_4_9_18_B2_40)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_40_092

private theorem shortCheck_A1_1_1_4_9_18_B2_40 :
    checkShortVectors shortM_A1_1_1_4_9_18_B2_40 shortC_A1_1_1_4_9_18_B2_40 shortU_A1_1_1_4_9_18_B2_40 shortV_A1_1_1_4_9_18_B2_40 = true := by
  exact shortChunk_A1_1_1_4_9_18_B2_40_093

/-- Exact cusp certificate: 82 norm-two roots, 1602 DFS nodes. -/
def cert_A1_1_1_4_9_18_B2_40 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 8, 12, 16, 20, 23, 24, 25, 28, 32, 36, 40, 44, 47, 48, 49], ![4, 2, 4, 8, 12, 16, 20, 23, 24, 25, 28, 32, 36, 40, 44, 47, 48], ![8, 4, 2, 4, 8, 12, 16, 20, 23, 24, 25, 28, 32, 36, 40, 44, 47], ![12, 8, 4, 2, 4, 8, 12, 16, 20, 23, 24, 25, 28, 32, 36, 40, 44], ![16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 23, 24, 25, 28, 32, 36, 40], ![20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 23, 24, 25, 28, 32, 36], ![23, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 23, 24, 25, 28, 32], ![24, 23, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 23, 24, 25, 28], ![25, 24, 23, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 23, 24, 25], ![28, 25, 24, 23, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 23, 24], ![32, 28, 25, 24, 23, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 23], ![36, 32, 28, 25, 24, 23, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20], ![40, 36, 32, 28, 25, 24, 23, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16], ![44, 40, 36, 32, 28, 25, 24, 23, 20, 16, 12, 8, 4, 2, 4, 8, 12], ![47, 44, 40, 36, 32, 28, 25, 24, 23, 20, 16, 12, 8, 4, 2, 4, 8], ![48, 47, 44, 40, 36, 32, 28, 25, 24, 23, 20, 16, 12, 8, 4, 2, 4], ![49, 48, 47, 44, 40, 36, 32, 28, 25, 24, 23, 20, 16, 12, 8, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 0, 0, 2, -3, -3, -2, 0, -1, 3, -3, -1, 2, -6, 1, 0, 8], ![-1, 0, 0, -2, 4, 4, 2, 0, 1, -4, 4, 2, -2, 8, -2, 1, -7], ![0, 1, 0, 0, -3, -2, -1, -1, 0, 1, -1, -2, -1, -4, 1, -2, 0], ![0, -2, 1, -1, 4, 2, 2, 2, 0, 0, 0, 1, 1, 4, 0, 0, 0], ![0, 1, -2, 2, -3, -2, -2, -1, 0, -1, 0, 0, 0, -1, 0, 2, 0], ![0, 0, 1, -2, 2, 2, 2, 0, 1, 2, 0, 0, 0, -1, 0, -2, 0], ![0, 0, 0, 2, -2, -2, -2, 0, -2, 0, -1, 0, 1, -2, 0, 2, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, -2, -3, -2, 0, 0, 1, 0, -2, 0, -4, 0, -2, 0], ![0, 0, 0, -2, 2, 1, 2, 0, 0, 0, -2, 1, -1, 4, 0, 0, 0], ![0, 0, 0, 1, -1, 0, -2, 1, 0, 0, 1, 0, 2, -2, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 1, -2, 1, 0, 0, 0, -2, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 1, -2, 1, -1, 0, 3, -2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 2, 1, -3, 4, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -2, 2, -4, 1, -2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 4, -2, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 1, 0, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-28, -32, -32, -27, -21, -15, -9, -4, -5, -11, -17, -22, -26, -29, -30, -31, -36], ![14, 16, 15, 12, 9, 7, 4, 2, 5, 11, 16, 19, 22, 24, 23, 21, 22], ![-140, -160, -155, -129, -103, -77, -45, -20, -32, -70, -102, -127, -152, -170, -170, -165, -185], ![35, 40, 38, 32, 26, 20, 12, 5, 8, 17, 24, 30, 36, 41, 41, 39, 44], ![-196, -224, -216, -180, -144, -108, -63, -28, -47, -102, -148, -184, -220, -246, -245, -236, -263], ![196, 224, 216, 180, 144, 108, 63, 28, 47, 103, 150, 187, 224, 251, 251, 242, 269], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5], ![21, 24, 23, 19, 15, 11, 6, 3, 6, 13, 19, 23, 27, 30, 30, 29, 32], ![-42, -48, -46, -38, -30, -22, -13, -6, -10, -22, -32, -40, -48, -54, -55, -54, -61], ![77, 88, 85, 71, 57, 43, 25, 11, 18, 39, 57, 71, 85, 95, 94, 90, 100], ![-175, -200, -193, -161, -129, -97, -57, -25, -41, -90, -131, -163, -195, -219, -219, -210, -233], ![21, 24, 23, 19, 15, 11, 6, 3, 6, 13, 19, 23, 27, 29, 28, 26, 28], ![-49, -56, -54, -45, -36, -27, -16, -7, -11, -24, -35, -44, -53, -60, -61, -60, -68], ![-119, -136, -131, -109, -87, -65, -38, -17, -28, -61, -89, -111, -133, -149, -150, -146, -163], ![175, 200, 193, 161, 129, 97, 57, 25, 41, 90, 131, 163, 195, 219, 219, 211, 235], ![22, 25, 24, 20, 16, 12, 7, 3, 5, 11, 16, 20, 24, 27, 27, 26, 29]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![4, 0, -2, -2, -1, -2, -1, 0, 0, -1, 0, -2, -2, -1, 0], ![0, 4, -2, 0, 1, -2, 0, 1, 0, 0, -2, -2, -2, 0, -1], ![-2, -2, 4, 0, -1, 2, 0, -1, 0, 1, 1, 1, 1, 0, 1], ![-2, 0, 0, 4, 0, 1, 1, 0, 0, 0, 0, 2, 1, 1, 0], ![-1, 1, -1, 0, 4, 1, 1, 0, 1, 1, -1, 1, 0, 0, 0], ![-2, -2, 2, 1, 1, 4, 1, -1, 1, 1, 1, 2, 1, 1, 0], ![-1, 0, 0, 1, 1, 1, 2, 0, 1, 1, 0, 1, 0, 1, 0], ![0, 1, -1, 0, 0, -1, 0, 2, 0, 0, 0, -1, 0, 0, -1], ![0, 0, 0, 0, 1, 1, 1, 0, 2, 1, 0, 0, -1, 0, 0], ![-1, 0, 1, 0, 1, 1, 1, 0, 1, 2, 0, 0, 0, 0, 0], ![0, -2, 1, 0, -1, 1, 0, 0, 0, 0, 2, 1, 1, 0, 0], ![-2, -2, 1, 2, 1, 2, 1, -1, 0, 0, 1, 4, 2, 1, 1], ![-2, -2, 1, 1, 0, 1, 0, 0, -1, 0, 1, 2, 4, 0, 0], ![-1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 2, 0], ![0, -1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 2]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![22, 0, 0, 48, -46, -67, -40, 0, -24, 46, -44, -22, 22, -96, 2, 2, -12], ![25, 0, 0, 54, -54, -75, -46, 0, -26, 52, -50, -24, 25, -108, 2, 1, 18], ![24, 2, 0, 51, -53, -73, -46, -1, -24, 49, -49, -22, 23, -104, 1, 0, 36], ![20, 4, 2, 40, -46, -61, -41, -2, -19, 40, -42, -19, 17, -88, 0, -1, 40], ![16, 2, 4, 31, -37, -48, -34, -2, -14, 31, -34, -16, 13, -70, 0, -2, 44], ![12, 0, 2, 24, -28, -36, -25, -2, -10, 22, -26, -11, 11, -50, 0, -2, 48], ![7, 0, 0, 14, -17, -21, -14, -1, -5, 13, -15, -5, 7, -28, 0, -2, 44], ![3, 0, 0, 6, -8, -8, -6, 0, -2, 6, -6, -2, 3, -12, 0, -1, 31], ![5, -1, 0, 10, -12, -11, -9, 1, -5, 11, -9, -5, 6, -20, 0, 0, 32], ![11, -2, -1, 23, -24, -28, -20, 2, -11, 24, -20, -10, 13, -44, 0, 0, 49], ![16, 0, -2, 32, -34, -44, -31, 2, -16, 34, -31, -14, 18, -65, 0, 0, 60], ![20, 2, 0, 37, -42, -56, -42, 2, -19, 42, -40, -19, 21, -83, 0, 0, 64], ![24, 1, 2, 44, -49, -68, -52, 1, -22, 49, -49, -24, 25, -99, 0, 0, 68], ![27, 0, 1, 50, -54, -78, -58, 0, -25, 54, -56, -26, 30, -109, 0, 0, 72], ![27, 0, 0, 50, -53, -80, -58, 0, -25, 54, -56, -25, 31, -108, 1, 0, 68], ![26, 0, 0, 48, -50, -77, -56, 0, -25, 52, -54, -25, 31, -104, 2, 1, 55], ![29, -1, 0, 55, -57, -84, -61, 0, -29, 59, -59, -29, 35, -116, 2, 2, 56]])
    · decide +kernel
    · decide +kernel
  M := 610847491800
  M_pos := by decide +kernel
  c := ![152711872950, 152711872950, 76355936475, 15271187295, 2349413430, 559384150, 2994350450, 1497175225, 21514775, 1571514, 2447796, 20398300, 62344100, 860348580, 366508495080]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![4, 0, -2, -2, -1, -2, -1, 0, 0, -1, 0, -2, -2, -1, 0], ![0, 4, -2, 0, 1, -2, 0, 1, 0, 0, -2, -2, -2, 0, -1], ![0, 0, 4, -2, -2, 0, -1, -1, 0, 1, 0, -2, -2, -1, 1], ![0, 0, 0, 10, -4, 0, 1, -1, 0, -1, 0, 2, -2, 1, 1], ![0, 0, 0, 0, 26, 10, 6, -6, 10, 9, -5, 7, -7, -4, 6], ![0, 0, 0, 0, 0, 42, 7, -7, 16, 4, 5, -7, -19, 17, -19], ![0, 0, 0, 0, 0, 0, 17, 1, 8, 8, 1, 1, -5, 7, 1], ![0, 0, 0, 0, 0, 0, 0, 24, 5, 5, 7, -10, -1, -2, -10], ![0, 0, 0, 0, 0, 0, 0, 0, 169, 37, -1, -14, -41, -58, 22], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 575, 21, -213, 185, -134, -124], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 434, 198, -10, -86, -71], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 138, -53, 65, 36], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 71, -35, -30], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![0, 0, -2, -2, -2, 0, 0, 0, 0, 2, -1, 2, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![4, 0, -3, -4, -1, -3, 0, 0, 0, 0, 0, -1, -1, 0, 0]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_9_18_B2_40

def target_A1_1_1_4_9_18_B2_40 : Fin 17 → ℤ := ![1, -2, 2, -2, 1, 0, 1, -2, 2, -2, 1, 0, 1, -2, 2, -2, 1]

theorem target_A1_1_1_4_9_18_B2_40_dual : cert_A1_1_1_4_9_18_B2_40.G.mulVec target_A1_1_1_4_9_18_B2_40 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_9_18_B2_40_first : target_A1_1_1_4_9_18_B2_40 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_9_18_B2_40_isotropic : matBilin ℤ cert_A1_1_1_4_9_18_B2_40.G target_A1_1_1_4_9_18_B2_40 target_A1_1_1_4_9_18_B2_40 = 0 := by decide +kernel

theorem target_A1_1_1_4_9_18_B2_40_pair_two : matBilin ℤ cert_A1_1_1_4_9_18_B2_40.G cert_A1_1_1_4_9_18_B2_40.uVec target_A1_1_1_4_9_18_B2_40 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
