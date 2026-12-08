import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.7.14_B2.48.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_7_14_B2_48 : ℕ := 21648

private def shortC_A1_1_1_4_7_14_B2_48 : Fin 15 → ℕ := ![5412, 1804, 902, 2706, 2706, 246, 41, 451, 1353, 123, 5412, 12, 3696, 21648, 21648]

private def shortU_A1_1_1_4_7_14_B2_48 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![4, -2, -2, -2, -2, -1, 1, -2, -1, -1, 0, 0, 0, -2, -2], ![0, 6, 2, 2, 2, 1, 1, -2, -1, 1, 2, -2, 0, 0, 0], ![0, 0, 8, -4, -4, 1, 1, -2, -1, 1, -4, 1, 3, 3, 3], ![0, 0, 0, 4, 0, -1, 1, -2, -1, 1, 0, -1, 1, 1, 1], ![0, 0, 0, 0, 4, -1, 1, -2, -1, -1, 0, -1, -1, 1, 1], ![0, 0, 0, 0, 0, 11, -5, 2, 5, 5, 0, -1, -1, 5, 5], ![0, 0, 0, 0, 0, 0, 24, 8, -2, 9, 0, 7, -4, 9, 9], ![0, 0, 0, 0, 0, 0, 0, 8, -2, 3, 0, 1, -4, 3, 3], ![0, 0, 0, 0, 0, 0, 0, 0, 4, -1, 0, -1, 0, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, -1, 0, -5, -5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, -11, -15, -15], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_7_14_B2_48 : Fin 15 → ℤ := ![14, -8, -8, -4, -12, 0, 0, -2, 0, 0, 0, 0, 0, -6, -6]

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_000 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      13 (by decide) 0 [-1, -1] = true := by
  decide +kernel

/-- Exact subtree with 59 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_001 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      13 (by decide) 21648 [0, -1] = true := by
  decide +kernel

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_002 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      13 (by decide) 0 [1, -1] = true := by
  decide +kernel

/-- Exact subtree with 80 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_003 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      14 (by decide) 21648 [-1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (21648 / shortC_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (21648 / shortC_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 21648 - (shortC_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        13 (by decide) r [-1, -1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_000
  · have hrem : 21648 - (shortC_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 21648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        13 (by decide) r [0, -1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_001
  · have hrem : 21648 - (shortC_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        13 (by decide) r [1, -1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_002

/-- Exact subtree with 59 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_004 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      13 (by decide) 21648 [-1, 0] = true := by
  decide +kernel

/-- Exact subtree with 26 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_005 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      11 (by decide) 17712 [-1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 63 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_006 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      11 (by decide) 27060 [0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 90 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_007 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      12 (by decide) 28512 [-1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (28512 / shortC_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (28512 / shortC_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 28512 - (shortC_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 17712 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        11 (by decide) r [-1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_005
  · have hrem : 28512 - (shortC_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 27060 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        11 (by decide) r [0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_006

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_008 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      11 (by decide) 23124 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 22 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_009 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      10 (by decide) 21648 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 44 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_010 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      9 (by decide) 28413 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 25 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_011 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      8 (by decide) 21648 [-1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_012 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      7 (by decide) 14432 [-1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 52 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_013 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      7 (by decide) 43296 [0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_014 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      7 (by decide) 14432 [1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 67 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_015 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      8 (by decide) 43296 [0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 7)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 14432 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        7 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_012
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 43296 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        7 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_013
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 14432 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        7 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_014

/-- Exact subtree with 25 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_016 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      8 (by decide) 21648 [1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 118 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_017 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      9 (by decide) 43296 [0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 8)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 21648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        8 (by decide) r [-1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_011
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 43296 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        8 (by decide) r [0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_015
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 21648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        8 (by decide) r [1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_016

/-- Exact subtree with 44 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_018 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      9 (by decide) 28413 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 207 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_019 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      10 (by decide) 43296 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 28413 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_010
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 43296 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_017
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 28413 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_018

/-- Exact subtree with 22 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_020 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      10 (by decide) 21648 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 252 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_021 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      11 (by decide) 43296 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 21648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_009
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 43296 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_019
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 21648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_020

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_022 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      11 (by decide) 23124 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 343 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_023 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      12 (by decide) 43296 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 23124 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_008
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 43296 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_021
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 23124 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_022

/-- Exact subtree with 63 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_024 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      11 (by decide) 27060 [0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 26 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_025 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      11 (by decide) 17712 [1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 90 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_026 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      12 (by decide) 28512 [1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (28512 / shortC_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (28512 / shortC_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 28512 - (shortC_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 27060 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        11 (by decide) r [0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_024
  · have hrem : 28512 - (shortC_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 17712 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        11 (by decide) r [1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_025

/-- Exact subtree with 524 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_027 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      13 (by decide) 43296 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 28512 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_007
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 43296 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_023
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 28512 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_026

/-- Exact subtree with 59 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_028 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      13 (by decide) 21648 [1, 0] = true := by
  decide +kernel

/-- Exact subtree with 643 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_029 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      14 (by decide) 43296 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 21648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_004
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 43296 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_027
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 21648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_028

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_030 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      13 (by decide) 0 [-1, 1] = true := by
  decide +kernel

/-- Exact subtree with 59 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_031 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      13 (by decide) 21648 [0, 1] = true := by
  decide +kernel

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_032 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      13 (by decide) 0 [1, 1] = true := by
  decide +kernel

/-- Exact subtree with 80 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_033 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      14 (by decide) 21648 [1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (21648 / shortC_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (21648 / shortC_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 21648 - (shortC_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        13 (by decide) r [-1, 1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_030
  · have hrem : 21648 - (shortC_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 21648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        13 (by decide) r [0, 1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_031
  · have hrem : 21648 - (shortC_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        13 (by decide) r [1, 1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_032

/-- Exact subtree with 804 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_48_034 :
    checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
      15 (by decide) 43296 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (43296 / shortC_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 21648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_003
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 43296 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_029
  · have hrem : 43296 - (shortC_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 21648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 (List.ofFn shortV_A1_1_1_4_7_14_B2_48)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_48_033

private theorem shortCheck_A1_1_1_4_7_14_B2_48 :
    checkShortVectors shortM_A1_1_1_4_7_14_B2_48 shortC_A1_1_1_4_7_14_B2_48 shortU_A1_1_1_4_7_14_B2_48 shortV_A1_1_1_4_7_14_B2_48 = true := by
  exact shortChunk_A1_1_1_4_7_14_B2_48_034

/-- Exact cusp certificate: 42 norm-two roots, 804 DFS nodes. -/
def cert_A1_1_1_4_7_14_B2_48 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 7, 8, 9, 12, 15, 16, 16, 16, 16, 16, 16, 16, 17, 20, 24], ![4, 2, 4, 7, 8, 9, 12, 15, 16, 16, 16, 16, 16, 16, 16, 17, 20], ![7, 4, 2, 4, 7, 8, 9, 12, 15, 16, 16, 16, 16, 16, 16, 16, 17], ![8, 7, 4, 2, 4, 7, 8, 9, 12, 15, 16, 16, 16, 16, 16, 16, 16], ![9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 15, 16, 16, 16, 16, 16, 16], ![12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 15, 16, 16, 16, 16, 16], ![15, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 15, 16, 16, 16, 16], ![16, 15, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 15, 16, 16, 16], ![16, 16, 15, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 15, 16, 16], ![16, 16, 16, 15, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 15, 16], ![16, 16, 16, 16, 15, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 15], ![16, 16, 16, 16, 16, 15, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12], ![16, 16, 16, 16, 16, 16, 15, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9], ![16, 16, 16, 16, 16, 16, 16, 15, 12, 9, 8, 7, 4, 2, 4, 7, 8], ![17, 16, 16, 16, 16, 16, 16, 16, 15, 12, 9, 8, 7, 4, 2, 4, 7], ![20, 17, 16, 16, 16, 16, 16, 16, 16, 15, 12, 9, 8, 7, 4, 2, 4], ![24, 20, 17, 16, 16, 16, 16, 16, 16, 16, 15, 12, 9, 8, 7, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 1, -5, -4, -2, -2, 2, 3, 7, 0, 2, -2, 0, -6, 12, 10, 2], ![-1, -2, 7, 5, 3, 3, -2, -4, -8, 0, -2, 3, 0, 7, -15, -12, -2], ![0, 1, -4, -2, -2, -2, 1, 2, 4, 0, 1, -2, 0, -3, 8, 6, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, -3, -3, -1, -2, 2, 2, 7, -1, 3, -2, 0, -6, 11, 9, 0], ![0, 0, 1, 2, -1, 2, -2, -2, -7, 2, -4, 1, 0, 6, -11, -9, 0], ![0, 0, 0, -2, 2, -2, 1, 3, 6, -2, 3, 0, 0, -6, 10, 8, 0], ![0, 0, 0, 1, -2, 2, 0, -4, -5, 2, -2, 0, 1, 5, -10, -8, 0], ![0, 0, 0, 0, 1, -2, 1, 4, 4, -1, 2, 0, -2, -4, 10, 8, 0], ![0, 0, 0, 0, 0, 1, -2, -4, -4, 0, -2, 1, 2, 4, -11, -9, 0], ![0, 0, 0, 0, 0, 0, 2, 4, 4, -1, 3, -2, -2, -4, 12, 10, 0], ![0, 0, 0, 0, 0, 0, -2, -4, -4, 2, -4, 2, 1, 5, -12, -10, 0], ![0, 0, 0, 0, 0, 0, 1, 4, 4, -3, 3, -2, 0, -6, 12, 10, 0], ![0, 0, 0, 0, 0, 0, 0, -4, -4, 4, -2, 1, 0, 6, -11, -9, 0], ![0, 0, 0, 0, 0, 0, 0, 3, 3, -3, 1, 0, 0, -5, 8, 6, 0], ![0, 0, 0, 0, 0, 0, 0, -2, -2, 2, 0, 0, 0, 3, -5, -4, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1, -1, 0, 0, 0, -1, 2, 2, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![7, 12, 10, 5, 8, 15, 17, 16, 19, 24, 27, 28, 28, 29, 32, 36, 38], ![3, 5, 4, 2, 3, 6, 7, 6, 6, 7, 8, 8, 7, 6, 7, 9, 9], ![3, 5, 4, 2, 3, 5, 5, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 3, 2, 3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 4], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, -1, 0, -2, -4, -2], ![0, 0, 0, 0, 0, 0, -1, -2, -2, -2, -3, -4, -3, -2, -3, -4, -3], ![3, 5, 4, 2, 3, 5, 5, 4, 5, 7, 8, 8, 8, 9, 10, 11, 12], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1], ![-2, -3, -2, -1, -2, -3, -2, -1, -2, -3, -2, -1, -2, -2, 0, 1, 0], ![-1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 1, 1, 1, 2, 3, 3], ![-1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 1, 1], ![-1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1], ![-1, -2, -2, -1, -1, -2, -2, -1, -1, -2, -2, -1, -1, -2, -2, -1, -1], ![6, 9, 7, 3, 5, 10, 11, 10, 12, 15, 16, 16, 16, 16, 17, 19, 20]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![4, -2, -2, -2, -2, -1, 1, -2, -1, -1, 0, 0, 0, -2, -2], ![-2, 4, 2, 2, 2, 1, 0, 0, 0, 1, 1, -1, 0, 1, 1], ![-2, 2, 4, 0, 0, 1, 0, 0, 0, 1, -1, 0, 1, 2, 2], ![-2, 2, 0, 4, 2, 0, 0, 0, 0, 1, 1, -1, 0, 1, 1], ![-2, 2, 0, 2, 4, 0, 0, 0, 0, 0, 1, -1, -1, 1, 1], ![-1, 1, 1, 0, 0, 2, -1, 1, 1, 1, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 0, -1, 2, -1, -1, 0, 0, 0, 0, 0, 0], ![-2, 0, 0, 0, 0, 1, -1, 4, 1, 1, 0, 1, -1, 1, 1], ![-1, 0, 0, 0, 0, 1, -1, 1, 2, 0, 0, 0, 0, 0, 0], ![-1, 1, 1, 1, 0, 1, 0, 1, 0, 2, 0, 0, 0, 1, 1], ![0, 1, -1, 1, 1, 0, 0, 0, 0, 0, 2, -1, -1, -1, -1], ![0, -1, 0, -1, -1, 0, 0, 1, 0, 0, -1, 2, 0, 0, 0], ![0, 0, 1, 0, -1, 0, 0, -1, 0, 0, -1, 0, 2, 0, 0], ![-2, 1, 2, 1, 1, 1, 0, 1, 0, 1, -1, 0, 0, 4, 3], ![-2, 1, 2, 1, 1, 1, 0, 1, 0, 1, -1, 0, 0, 3, 4]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![6, 10, -25, -19, -13, -14, 12, 14, 34, -2, 12, -12, 0, -30, 61, 49, 3], ![9, 12, -37, -29, -17, -18, 18, 20, 52, -2, 18, -17, -1, -46, 92, 75, 8], ![7, 8, -28, -23, -12, -12, 14, 15, 41, -1, 14, -12, -2, -37, 71, 59, 8], ![3, 2, -12, -10, -4, -4, 6, 6, 18, 0, 6, -5, -1, -16, 31, 26, 6], ![5, 2, -19, -14, -7, -8, 11, 10, 31, 0, 11, -10, 0, -25, 54, 44, 9], ![10, 6, -39, -28, -17, -18, 22, 20, 63, 0, 22, -20, 0, -51, 106, 87, 14], ![11, 7, -44, -31, -20, -20, 23, 23, 70, 0, 24, -22, 0, -57, 115, 95, 15], ![10, 6, -40, -29, -18, -18, 20, 22, 65, 0, 22, -20, 1, -52, 104, 85, 14], ![12, 8, -47, -35, -23, -22, 25, 26, 78, 0, 26, -24, 2, -62, 125, 101, 15], ![15, 12, -59, -43, -31, -30, 32, 32, 96, 0, 32, -30, 2, -77, 155, 126, 16], ![16, 15, -65, -47, -34, -34, 33, 35, 101, -1, 34, -32, 2, -82, 163, 133, 16], ![16, 16, -65, -49, -33, -33, 32, 36, 100, -2, 34, -31, 1, -82, 162, 131, 16], ![16, 16, -64, -50, -33, -32, 32, 35, 100, -2, 33, -30, 0, -82, 162, 130, 16], ![16, 16, -64, -49, -34, -33, 32, 34, 99, -2, 32, -31, 0, -81, 162, 131, 16], ![17, 17, -69, -52, -35, -36, 34, 36, 104, -2, 34, -34, 0, -85, 172, 140, 18], ![19, 18, -77, -59, -37, -38, 38, 40, 116, -2, 38, -37, -1, -96, 193, 156, 22], ![20, 17, -80, -62, -38, -38, 40, 41, 123, -1, 40, -38, -2, -102, 204, 164, 25]])
    · decide +kernel
    · decide +kernel
  M := 21648
  M_pos := by decide +kernel
  c := ![5412, 1804, 902, 2706, 2706, 246, 41, 451, 1353, 123, 5412, 12, 3696, 21648, 21648]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![4, -2, -2, -2, -2, -1, 1, -2, -1, -1, 0, 0, 0, -2, -2], ![0, 6, 2, 2, 2, 1, 1, -2, -1, 1, 2, -2, 0, 0, 0], ![0, 0, 8, -4, -4, 1, 1, -2, -1, 1, -4, 1, 3, 3, 3], ![0, 0, 0, 4, 0, -1, 1, -2, -1, 1, 0, -1, 1, 1, 1], ![0, 0, 0, 0, 4, -1, 1, -2, -1, -1, 0, -1, -1, 1, 1], ![0, 0, 0, 0, 0, 11, -5, 2, 5, 5, 0, -1, -1, 5, 5], ![0, 0, 0, 0, 0, 0, 24, 8, -2, 9, 0, 7, -4, 9, 9], ![0, 0, 0, 0, 0, 0, 0, 8, -2, 3, 0, 1, -4, 3, 3], ![0, 0, 0, 0, 0, 0, 0, 0, 4, -1, 0, -1, 0, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, -1, 0, -5, -5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, -11, -15, -15], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![9, -1, 3, 4, 0, 0, -2, 3, 2, 0, 0, 0, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![14, -8, -8, -4, -12, 0, 0, -2, 0, 0, 0, 0, 0, -6, -6]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_7_14_B2_48

def target_A1_1_1_4_7_14_B2_48 : Fin 17 → ℤ := ![1, -2, 3, -4, 4, -4, 4, -4, 4, -4, 4, -4, 4, -4, 3, -2, 1]

theorem target_A1_1_1_4_7_14_B2_48_dual : cert_A1_1_1_4_7_14_B2_48.G.mulVec target_A1_1_1_4_7_14_B2_48 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_7_14_B2_48_first : target_A1_1_1_4_7_14_B2_48 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_7_14_B2_48_isotropic : matBilin ℤ cert_A1_1_1_4_7_14_B2_48.G target_A1_1_1_4_7_14_B2_48 target_A1_1_1_4_7_14_B2_48 = 0 := by decide +kernel

theorem target_A1_1_1_4_7_14_B2_48_pair_two : matBilin ℤ cert_A1_1_1_4_7_14_B2_48.G cert_A1_1_1_4_7_14_B2_48.uVec target_A1_1_1_4_7_14_B2_48 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
