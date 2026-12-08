import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.12.16_B2.40.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_12_16_B2_40 : ℕ := 1610505600

private def shortC_A1_1_1_4_12_16_B2_40 : Fin 15 → ℕ := ![805252800, 805252800, 805252800, 161050560, 40262640, 402626400, 18301200, 9150600, 12582075, 83325, 71104, 106304, 724800, 4880320, 858936320]

private def shortU_A1_1_1_4_12_16_B2_40 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, 0, 0, -1, 0, 0, 0, 0, -1, -1, 0, 0, 0, -1, -1], ![0, 2, 0, -1, 0, 0, -1, 0, 0, -1, -1, -1, -1, 0, 0], ![0, 0, 2, -1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 5, 2, -1, -1, -2, 2, 2, -1, 1, 1, -1, -1], ![0, 0, 0, 0, 8, -4, 1, 2, -2, 3, 1, -1, -1, -4, -4], ![0, 0, 0, 0, 0, 2, 0, 0, -1, -1, 0, 0, 0, -1, -1], ![0, 0, 0, 0, 0, 0, 11, -2, 2, 5, 3, 5, -3, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 16, 6, -7, -2, -7, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 16, -7, 2, -1, -2, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 151, -66, -31, 66, -18, -18], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150, 43, 1, -14, -14], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 101, -43, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44, 5, 5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, -7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_12_16_B2_40 : Fin 15 → ℤ := ![0, 0, 0, -3, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0]

/-- Exact subtree with 59 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_000 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 1977254400 [0, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 16 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_001 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 1211865600 [1, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 76 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_002 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      13 (by decide) 2049734400 [-1, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2049734400 / shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]) / shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2049734400 / shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]) / shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 2049734400 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs) = 1977254400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [0, -1, -1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_000
  · have hrem : 2049734400 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs) = 1211865600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [1, -1, -1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_001

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_003 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 382694400 [-1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_004 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 2104819200 [0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_005 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 1020518400 [1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 74 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_006 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      13 (by decide) 2122939200 [0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2122939200 / shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2122939200 / shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 2122939200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 382694400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [-1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_003
  · have hrem : 2122939200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 2104819200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_004
  · have hrem : 2122939200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 1020518400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_005

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_007 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      13 (by decide) 0 [1, -1] = true := by
  decide +kernel

/-- Exact subtree with 165 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_008 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      14 (by decide) 2362074880 [-1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2362074880 / shortC_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2362074880 / shortC_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 2362074880 - (shortC_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 2049734400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        13 (by decide) r [-1, -1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_002
  · have hrem : 2362074880 - (shortC_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 2122939200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        13 (by decide) r [0, -1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_006
  · have hrem : 2362074880 - (shortC_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        13 (by decide) r [1, -1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_007

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_009 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 382694400 [-1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_010 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 2104819200 [0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_011 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 1020518400 [1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 74 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_012 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      13 (by decide) 2122939200 [-1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2122939200 / shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2122939200 / shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 2122939200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 382694400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [-1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_009
  · have hrem : 2122939200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 2104819200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_010
  · have hrem : 2122939200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 1020518400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_011

/-- Exact subtree with 64 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_013 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 1817798400 [-1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 62 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_014 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      11 (by decide) 2136604096 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_015 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      10 (by decide) 1621171200 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_016 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      9 (by decide) 1321117875 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 1 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_017 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      8 (by decide) 0 [-1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_018 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      7 (by decide) 878457600 [-1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 9 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_019 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      6 (by decide) 1006566000 [-1, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 63 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_020 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      6 (by decide) 3221011200 [0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 9 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_021 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      6 (by decide) 1006566000 [1, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 82 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_022 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      7 (by decide) 3221011200 [0, 0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 6)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 1006566000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        6 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_019
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 3221011200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        6 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_020
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 1006566000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        6 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_021

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_023 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      7 (by decide) 878457600 [1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 99 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_024 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      8 (by decide) 3221011200 [0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 7)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 878457600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        7 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_018
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 3221011200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        7 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_022
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 878457600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        7 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_023

/-- Exact subtree with 1 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_025 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      8 (by decide) 0 [1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 102 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_026 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      9 (by decide) 3221011200 [0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 8)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        8 (by decide) r [-1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_017
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 3221011200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        8 (by decide) r [0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_024
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        8 (by decide) r [1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_025

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_027 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      9 (by decide) 1321117875 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 117 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_028 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      10 (by decide) 3221011200 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 1321117875 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_016
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 3221011200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_026
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 1321117875 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_027

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_029 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      10 (by decide) 1621171200 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 164 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_030 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      11 (by decide) 3221011200 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 1621171200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_015
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 3221011200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_028
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 1621171200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_029

/-- Exact subtree with 62 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_031 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      11 (by decide) 2136604096 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 289 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_032 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 3221011200 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 2136604096 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_014
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 3221011200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_030
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 2136604096 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_031

/-- Exact subtree with 64 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_033 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 1817798400 [1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 418 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_034 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      13 (by decide) 3221011200 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 1817798400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_013
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 3221011200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_032
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 1817798400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_033

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_035 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 1020518400 [-1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_036 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 2104819200 [0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_037 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 382694400 [1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 74 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_038 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      13 (by decide) 2122939200 [1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2122939200 / shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2122939200 / shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 2122939200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 1020518400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [-1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_035
  · have hrem : 2122939200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 2104819200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_036
  · have hrem : 2122939200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 382694400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_037

/-- Exact subtree with 567 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_039 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      14 (by decide) 3221011200 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 2122939200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_012
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 3221011200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_034
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 2122939200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_038

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_040 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      13 (by decide) 0 [-1, 1] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_041 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 1020518400 [-1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_042 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 2104819200 [0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_043 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 382694400 [1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 74 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_044 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      13 (by decide) 2122939200 [0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2122939200 / shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2122939200 / shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 2122939200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 1020518400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [-1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_041
  · have hrem : 2122939200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 2104819200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_042
  · have hrem : 2122939200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 382694400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_043

/-- Exact subtree with 16 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_045 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 1211865600 [-1, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 59 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_046 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      12 (by decide) 1977254400 [0, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 76 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_047 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      13 (by decide) 2049734400 [1, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2049734400 / shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]) / shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2049734400 / shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]) / shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 2049734400 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs) = 1211865600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [-1, 1, 1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_045
  · have hrem : 2049734400 - (shortC_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs) = 1977254400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        12 (by decide) r [0, 1, 1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_046

/-- Exact subtree with 165 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_048 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      14 (by decide) 2362074880 [1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2362074880 / shortC_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2362074880 / shortC_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 2362074880 - (shortC_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        13 (by decide) r [-1, 1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_040
  · have hrem : 2362074880 - (shortC_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 2122939200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        13 (by decide) r [0, 1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_044
  · have hrem : 2362074880 - (shortC_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 2049734400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        13 (by decide) r [1, 1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_047

/-- Exact subtree with 898 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_40_049 :
    checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
      15 (by decide) 3221011200 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3221011200 / shortC_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 2362074880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_008
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 3221011200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_039
  · have hrem : 3221011200 - (shortC_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 2362074880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 (List.ofFn shortV_A1_1_1_4_12_16_B2_40)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_40_048

private theorem shortCheck_A1_1_1_4_12_16_B2_40 :
    checkShortVectors shortM_A1_1_1_4_12_16_B2_40 shortC_A1_1_1_4_12_16_B2_40 shortU_A1_1_1_4_12_16_B2_40 shortV_A1_1_1_4_12_16_B2_40 = true := by
  exact shortChunk_A1_1_1_4_12_16_B2_40_049

/-- Exact cusp certificate: 102 norm-two roots, 898 DFS nodes. -/
def cert_A1_1_1_4_12_16_B2_40 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 48, 48, 49, 52, 57, 64, 73], ![4, 2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 48, 48, 49, 52, 57, 64], ![9, 4, 2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 48, 48, 49, 52, 57], ![16, 9, 4, 2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 48, 48, 49, 52], ![24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 48, 48, 49], ![32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 48, 48], ![39, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 48], ![44, 39, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 39, 44, 47, 48], ![47, 44, 39, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 39, 44, 47], ![48, 47, 44, 39, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 39, 44], ![48, 48, 47, 44, 39, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 39], ![48, 48, 48, 47, 44, 39, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32], ![49, 48, 48, 48, 47, 44, 39, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24], ![52, 49, 48, 48, 48, 47, 44, 39, 32, 24, 16, 9, 4, 2, 4, 9, 16], ![57, 52, 49, 48, 48, 48, 47, 44, 39, 32, 24, 16, 9, 4, 2, 4, 9], ![64, 57, 52, 49, 48, 48, 48, 47, 44, 39, 32, 24, 16, 9, 4, 2, 4], ![73, 64, 57, 52, 49, 48, 48, 48, 47, 44, 39, 32, 24, 16, 9, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 0, 3, 3, -2, 1, 4, -3, 1, -2, -2, -3, -7, 0, -8, -4, 16], ![-1, 0, -4, -4, 3, -2, -5, 4, -2, 2, 3, 4, 10, 0, 11, 5, -15], ![0, 0, 1, 1, 0, 2, 1, -1, 0, 1, -1, 0, -2, 0, -4, -1, 0], ![0, 0, 0, 1, -2, -1, -1, 0, 2, -2, 0, -2, -2, 0, 2, 0, 0], ![0, 0, 0, -2, 2, 0, 2, 0, -1, 2, 0, 1, 2, 0, -2, 0, 0], ![0, 1, 0, 1, -2, 0, -1, 0, 0, -2, -1, 0, -2, 0, 1, 0, 0], ![0, -2, 0, 1, 1, 0, 1, -1, 1, 1, 1, -1, -1, 0, -2, -1, 0], ![0, 1, 0, -2, 0, -1, -2, 2, -2, 1, 0, 2, 4, 0, 5, 3, 0], ![0, 0, 1, 2, 0, 2, 2, -2, 1, -2, 0, -2, -4, 0, -6, -4, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, -1, 0, 3, -1, 0, -1, -2, 0, -1, 0, -4, -1, 0], ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, -2, -2, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, -1, -2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 1, 1, 0], ![0, 0, 1, 1, -1, 0, 1, -2, 1, -1, -1, -2, -2, -1, -2, -3, 0], ![0, 0, -2, -2, 2, 0, -2, 4, -2, 2, 2, 4, 6, 0, 4, 3, 0], ![0, 0, 1, 1, -1, 0, 1, -2, 1, -1, -1, -2, -3, 0, -2, -1, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![-900, -960, -961, -903, -786, -630, -454, -277, -139, -60, -79, -176, -332, -527, -722, -897, -1033], ![-345, -368, -368, -345, -300, -240, -172, -104, -52, -23, -31, -69, -129, -204, -279, -346, -398], ![-810, -864, -865, -813, -708, -567, -408, -249, -125, -54, -71, -159, -300, -476, -652, -810, -933], ![-780, -832, -833, -782, -680, -544, -391, -238, -119, -52, -70, -156, -293, -464, -635, -788, -907], ![735, 784, 785, 737, 641, 513, 369, 225, 113, 49, 65, 145, 273, 434, 595, 740, 853], ![15, 16, 16, 15, 13, 10, 7, 4, 2, 1, 2, 4, 7, 12, 17, 22, 26], ![-270, -288, -288, -270, -235, -188, -135, -82, -41, -18, -24, -54, -102, -162, -222, -276, -319], ![-255, -272, -272, -255, -222, -178, -128, -78, -39, -17, -23, -51, -95, -150, -205, -254, -292], ![-255, -272, -272, -256, -223, -179, -129, -79, -40, -17, -22, -49, -93, -148, -203, -253, -292], ![15, 16, 16, 15, 13, 10, 7, 4, 2, 1, 2, 5, 9, 14, 19, 24, 28], ![-165, -176, -176, -165, -143, -114, -82, -50, -25, -11, -15, -33, -61, -96, -131, -162, -186], ![165, 176, 176, 165, 143, 114, 82, 50, 25, 11, 15, 33, 62, 98, 134, 166, 191], ![165, 176, 176, 165, 143, 114, 82, 50, 25, 11, 15, 33, 62, 98, 133, 164, 188], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2], ![46, 49, 49, 46, 40, 32, 23, 14, 7, 3, 4, 9, 17, 27, 37, 46, 53]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, 0, -1, 0, 0, 0, 0, -1, -1, 0, 0, 0, -1, -1], ![0, 2, 0, -1, 0, 0, -1, 0, 0, -1, -1, -1, -1, 0, 0], ![0, 0, 2, -1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0], ![-1, -1, -1, 4, 1, 0, 0, -1, 2, 2, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 2, -1, 0, 0, 0, 1, 0, 0, 0, -1, -1], ![0, 0, -1, 0, -1, 2, 0, 0, 0, -1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 2, 0, 0, 1, 1, 1, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 2, 0, -1, 0, -1, 0, 0, 0], ![-1, 0, -1, 2, 0, 0, 0, 0, 4, 0, 0, 0, 0, 1, 1], ![-1, -1, 0, 2, 1, -1, 1, -1, 0, 4, 0, 1, 1, 0, 0], ![0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 0, 0, 0], ![0, -1, 0, 1, 0, 0, 1, -1, 0, 1, 1, 2, 0, 0, 0], ![0, -1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0], ![-1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 2, 1], ![-1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 2]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![46, -2, 96, 94, -51, 46, 140, -96, 2, -96, -44, -94, -190, -2, -278, -140, -28], ![49, -1, 102, 101, -54, 48, 149, -102, 2, -101, -48, -100, -202, -2, -296, -149, 34], ![49, 0, 101, 102, -53, 47, 149, -102, 1, -101, -48, -100, -201, -1, -296, -149, 84], ![46, 1, 94, 97, -49, 44, 139, -96, 0, -94, -45, -94, -188, 0, -278, -140, 121], ![40, 2, 81, 86, -43, 38, 120, -83, 0, -82, -39, -82, -163, 1, -242, -122, 144], ![32, 3, 64, 69, -34, 30, 96, -66, 0, -65, -31, -66, -130, 2, -194, -98, 152], ![23, 4, 45, 50, -25, 21, 69, -47, 0, -47, -23, -47, -93, 2, -140, -71, 144], ![14, 3, 26, 31, -15, 12, 42, -28, 0, -28, -14, -28, -56, 2, -85, -43, 119], ![7, 2, 13, 16, -8, 5, 21, -14, 0, -13, -8, -14, -28, 1, -42, -21, 92], ![3, 1, 6, 7, -3, 2, 9, -6, 0, -5, -4, -6, -12, 0, -18, -9, 63], ![4, 0, 9, 8, -3, 4, 12, -9, 1, -6, -6, -8, -17, -1, -24, -12, 48], ![9, -1, 20, 18, -8, 9, 28, -20, 2, -16, -13, -18, -38, -2, -54, -27, 48], ![17, -2, 37, 34, -15, 17, 53, -37, 2, -31, -22, -35, -71, -3, -102, -51, 64], ![27, -2, 58, 55, -25, 27, 83, -58, 2, -51, -33, -56, -112, -4, -163, -81, 97], ![37, -2, 78, 76, -34, 37, 113, -79, 2, -71, -43, -77, -153, -3, -224, -111, 132], ![46, -1, 96, 95, -43, 46, 140, -98, 2, -89, -53, -96, -190, -2, -279, -139, 169], ![53, 0, 109, 110, -50, 53, 161, -111, 2, -103, -60, -110, -218, -1, -322, -161, 208]])
    · decide +kernel
    · decide +kernel
  M := 1610505600
  M_pos := by decide +kernel
  c := ![805252800, 805252800, 805252800, 161050560, 40262640, 402626400, 18301200, 9150600, 12582075, 83325, 71104, 106304, 724800, 4880320, 858936320]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, 0, -1, 0, 0, 0, 0, -1, -1, 0, 0, 0, -1, -1], ![0, 2, 0, -1, 0, 0, -1, 0, 0, -1, -1, -1, -1, 0, 0], ![0, 0, 2, -1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 5, 2, -1, -1, -2, 2, 2, -1, 1, 1, -1, -1], ![0, 0, 0, 0, 8, -4, 1, 2, -2, 3, 1, -1, -1, -4, -4], ![0, 0, 0, 0, 0, 2, 0, 0, -1, -1, 0, 0, 0, -1, -1], ![0, 0, 0, 0, 0, 0, 11, -2, 2, 5, 3, 5, -3, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 16, 6, -7, -2, -7, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 16, -7, 2, -1, -2, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 151, -66, -31, 66, -18, -18], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150, 43, 1, -14, -14], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 101, -43, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44, 5, 5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, -7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![1, -2, 1, -6, 3, 4, -4, 0, 4, 4, 0, 2, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, -3, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_12_16_B2_40

def target_A1_1_1_4_12_16_B2_40 : Fin 17 → ℤ := ![1, -2, 1, 0, 0, 0, 1, -2, 2, -2, 1, 0, 0, 0, 1, -2, 1]

theorem target_A1_1_1_4_12_16_B2_40_dual : cert_A1_1_1_4_12_16_B2_40.G.mulVec target_A1_1_1_4_12_16_B2_40 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_12_16_B2_40_first : target_A1_1_1_4_12_16_B2_40 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_12_16_B2_40_isotropic : matBilin ℤ cert_A1_1_1_4_12_16_B2_40.G target_A1_1_1_4_12_16_B2_40 target_A1_1_1_4_12_16_B2_40 = 0 := by decide +kernel

theorem target_A1_1_1_4_12_16_B2_40_pair_two : matBilin ℤ cert_A1_1_1_4_12_16_B2_40.G cert_A1_1_1_4_12_16_B2_40.uVec target_A1_1_1_4_12_16_B2_40 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
