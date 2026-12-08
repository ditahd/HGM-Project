import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.12.16_B2.15.30.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_12_16_B2_15_30 : ℕ := 1806420

private def shortC_A1_1_1_4_12_16_B2_15_30 : Fin 15 → ℕ := ![903210, 301070, 150535, 90321, 60214, 903210, 301070, 150535, 30107, 16422, 4830, 7590, 451605, 2805, 2513280]

private def shortU_A1_1_1_4_12_16_B2_15_30 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, -1, -1, -1, -1, 0, 0, 0, -1, 0, 0, 0, -1, -1, -1], ![0, 3, -1, -1, -1, 0, 0, 0, -1, 0, 0, 0, -1, -1, -1], ![0, 0, 4, 1, 1, 0, 0, 0, -2, 0, 0, 0, -2, -2, -2], ![0, 0, 0, 5, 1, 0, 0, 0, 2, 0, 0, 0, 2, 2, -2], ![0, 0, 0, 0, 6, 0, 0, 0, 2, 0, 0, 0, -3, 2, -2], ![0, 0, 0, 0, 0, 2, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 3, 1, 1, 1, 1, 1, 1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 4, -2, 1, -2, 1, -2, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 10, -3, 0, 3, 0, -5, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 5, 4, -5, -5, -3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 7, 5, -6, -8], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, -7, 5, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_12_16_B2_15_30 : Fin 15 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, -7, 0, 0, 0, 4, 3, -1]

/-- Exact subtree with 18 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_000 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      14 (by decide) 1099560 [-1] = true := by
  decide +kernel

/-- Exact subtree with 37 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_001 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      12 (by decide) 1677390 [-1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 31 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_002 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      12 (by decide) 1677390 [0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 69 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_003 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      13 (by decide) 2128995 [-1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2128995 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2128995 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 2128995 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 1677390 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        12 (by decide) r [-1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_001
  · have hrem : 2128995 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 1677390 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        12 (by decide) r [0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_002

/-- Exact subtree with 35 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_004 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      12 (by decide) 1806420 [-1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 47 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_005 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      10 (by decide) 1888530 [0, -1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 44 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_006 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      10 (by decide) 1642200 [1, -1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 92 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_007 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      11 (by decide) 2125200 [-1, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2125200 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2125200 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 2125200 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs) = 1888530 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        10 (by decide) r [0, -1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_005
  · have hrem : 2125200 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs) = 1642200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        10 (by decide) r [1, -1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_006

/-- Exact subtree with 44 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_008 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      9 (by decide) 1806420 [0, -1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 33 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_009 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      9 (by decide) 1625778 [1, -1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 78 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_010 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      10 (by decide) 2216970 [-1, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2216970 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [-1, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2216970 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [-1, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 2216970 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [-1, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [-1, 0, 0, 0, 0]).natAbs) = 1806420 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        9 (by decide) r [0, -1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_008
  · have hrem : 2216970 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [-1, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [-1, 0, 0, 0, 0]).natAbs) = 1625778 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        9 (by decide) r [1, -1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_009

/-- Exact subtree with 33 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_011 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      9 (by decide) 1625778 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_012 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      8 (by decide) 602140 [-1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_013 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      7 (by decide) 1204280 [-1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_014 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      6 (by decide) 903210 [-1, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_015 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      5 (by decide) 0 [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_016 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      4 (by decide) 1445136 [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_017 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      4 (by decide) 3612840 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_018 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      4 (by decide) 1445136 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 76 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_019 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      5 (by decide) 3612840 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 4)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) 5 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) (⟨4, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) 5 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) (⟨4, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) (⟨4, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) 5 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) (⟨4, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) 5 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 1445136 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        4 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_016
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) (⟨4, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) 5 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) (⟨4, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) 5 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 3612840 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        4 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_017
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) (⟨4, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) 5 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) (⟨4, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨4, by decide⟩ : Fin 15) 5 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 1445136 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        4 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_018

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_020 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      5 (by decide) 0 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 89 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_021 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      6 (by decide) 3612840 [0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 5)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        5 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_015
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 3612840 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        5 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_019
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        5 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_020

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_022 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      6 (by decide) 903210 [1, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 116 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_023 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      7 (by decide) 3612840 [0, 0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 6)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 903210 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        6 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_014
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 3612840 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        6 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_021
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 903210 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        6 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_022

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_024 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      7 (by decide) 1204280 [1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 159 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_025 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      8 (by decide) 3612840 [0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 7)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 1204280 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        7 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_013
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 3612840 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        7 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_023
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 1204280 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        7 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_024

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_026 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      8 (by decide) 602140 [1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 166 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_027 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      9 (by decide) 3612840 [0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 8)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 602140 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        8 (by decide) r [-1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_012
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 3612840 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        8 (by decide) r [0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_025
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 602140 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        8 (by decide) r [1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_026

/-- Exact subtree with 33 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_028 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      9 (by decide) 1625778 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 233 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_029 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      10 (by decide) 3612840 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 1625778 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_011
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 3612840 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_027
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 1625778 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_028

/-- Exact subtree with 33 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_030 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      9 (by decide) 1625778 [-1, 1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 44 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_031 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      9 (by decide) 1806420 [0, 1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 78 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_032 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      10 (by decide) 2216970 [1, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2216970 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [1, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2216970 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [1, 0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 2216970 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [1, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [1, 0, 0, 0, 0]).natAbs) = 1625778 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        9 (by decide) r [-1, 1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_030
  · have hrem : 2216970 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [1, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [1, 0, 0, 0, 0]).natAbs) = 1806420 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        9 (by decide) r [0, 1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_031

/-- Exact subtree with 390 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_033 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      11 (by decide) 3612840 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 2216970 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_010
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 3612840 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_029
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 2216970 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_032

/-- Exact subtree with 44 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_034 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      10 (by decide) 1642200 [-1, 1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 47 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_035 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      10 (by decide) 1888530 [0, 1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 92 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_036 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      11 (by decide) 2125200 [1, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2125200 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2125200 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 2125200 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs) = 1642200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        10 (by decide) r [-1, 1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_034
  · have hrem : 2125200 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs) = 1888530 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        10 (by decide) r [0, 1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_035

/-- Exact subtree with 575 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_037 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      12 (by decide) 3612840 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 2125200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_007
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 3612840 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_033
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 2125200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_036

/-- Exact subtree with 35 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_038 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      12 (by decide) 1806420 [1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 646 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_039 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      13 (by decide) 3612840 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 1806420 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_004
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 3612840 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_037
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 1806420 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_038

/-- Exact subtree with 31 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_040 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      12 (by decide) 1677390 [0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 37 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_041 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      12 (by decide) 1677390 [1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 69 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_042 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      13 (by decide) 2128995 [1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2128995 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2128995 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 2128995 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 1677390 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        12 (by decide) r [0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_040
  · have hrem : 2128995 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 1677390 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        12 (by decide) r [1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_041

/-- Exact subtree with 785 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_043 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      14 (by decide) 3612840 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 2128995 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_003
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 3612840 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_039
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 2128995 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_042

/-- Exact subtree with 18 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_044 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      14 (by decide) 1099560 [1] = true := by
  decide +kernel

/-- Exact subtree with 822 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_12_16_B2_15_30_045 :
    checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
      15 (by decide) 3612840 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (3612840 / shortC_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 1099560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_000
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 3612840 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_043
  · have hrem : 3612840 - (shortC_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_12_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 1099560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_12_16_B2_15_30)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_12_16_B2_15_30_044

private theorem shortCheck_A1_1_1_4_12_16_B2_15_30 :
    checkShortVectors shortM_A1_1_1_4_12_16_B2_15_30 shortC_A1_1_1_4_12_16_B2_15_30 shortU_A1_1_1_4_12_16_B2_15_30 shortV_A1_1_1_4_12_16_B2_15_30 = true := by
  exact shortChunk_A1_1_1_4_12_16_B2_15_30_045

/-- Exact cusp certificate: 102 norm-two roots, 822 DFS nodes. -/
def cert_A1_1_1_4_12_16_B2_15_30 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 33, 36, 41, 48, 56, 64, 73], ![4, 2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 33, 36, 41, 48, 56, 64], ![8, 4, 2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 33, 36, 41, 48, 56], ![12, 8, 4, 2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 33, 36, 41, 48], ![16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 33, 36, 41], ![20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 33, 36], ![24, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 33], ![28, 24, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 24, 28, 31, 32], ![31, 28, 24, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 24, 28, 31], ![32, 31, 28, 24, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 24, 28], ![33, 32, 31, 28, 24, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 24], ![36, 33, 32, 31, 28, 24, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20], ![41, 36, 33, 32, 31, 28, 24, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16], ![48, 41, 36, 33, 32, 31, 28, 24, 20, 16, 12, 8, 4, 2, 4, 8, 12], ![56, 48, 41, 36, 33, 32, 31, 28, 24, 20, 16, 12, 8, 4, 2, 4, 8], ![64, 56, 48, 41, 36, 33, 32, 31, 28, 24, 20, 16, 12, 8, 4, 2, 4], ![73, 64, 56, 48, 41, 36, 33, 32, 31, 28, 24, 20, 16, 12, 8, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 0, -4, -4, 0, 4, -8, 8, 7, 10, -1, 5, -4, 15, 5, 8, -11], ![-1, 0, 6, 6, 0, -6, 10, -10, -7, -15, 3, -7, 6, -21, -8, -12, 11], ![0, 1, -1, -2, 1, 2, -2, 2, -2, 6, -4, 3, -3, 7, 3, 3, -1], ![0, -2, -2, 0, -2, 0, 1, 0, 2, -1, 3, -2, 2, -2, 0, 2, 0], ![0, 1, 3, 1, 1, -1, -2, 0, 0, -1, -2, 2, -2, 2, -1, -1, 0], ![0, 0, -4, -2, 0, 2, 2, -1, -2, 3, 0, -2, 1, -1, 3, 1, 0], ![0, 0, 1, 0, -1, -1, -4, 4, 6, -1, 2, 3, -1, 4, -2, 2, 0], ![0, 0, 2, 2, 2, 0, 6, -6, -7, -3, -1, -4, 2, -9, 0, -6, 0], ![0, 0, -2, -2, -1, 1, -6, 6, 6, 5, 0, 4, -2, 10, 1, 5, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, -4, 4, 2, 2, -2, 3, -3, 7, 1, 2, 0], ![0, -2, -2, -2, 0, 2, 3, -2, -2, 3, 0, -2, 1, -1, 2, 2, 0], ![0, 1, 2, 2, -1, -3, -4, 2, 4, -4, 2, 2, 0, 1, -2, 0, 0], ![0, 0, -2, -2, 2, 4, 3, -2, -5, 5, -3, -1, -1, 0, 3, -1, 0], ![0, 0, -1, -1, -3, -2, -4, 4, 8, -2, 4, 1, 1, 2, -1, 4, 0], ![0, 0, 4, 4, 4, 0, 5, -5, -7, -3, -2, -2, 1, -7, -2, -8, 0], ![0, 0, -2, -2, -2, 0, -2, 2, 2, 2, 0, 1, -1, 4, 1, 4, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![174, 191, 187, 164, 141, 118, 95, 72, 41, 17, 28, 63, 99, 135, 167, 192, 223], ![103, 113, 110, 96, 82, 68, 55, 42, 24, 10, 17, 38, 59, 80, 98, 112, 130], ![195, 214, 209, 184, 158, 132, 106, 80, 46, 19, 31, 69, 108, 147, 181, 208, 241], ![32, 35, 33, 28, 24, 20, 15, 10, 6, 3, 6, 13, 19, 25, 30, 34, 38], ![-156, -171, -165, -144, -124, -104, -83, -62, -36, -15, -25, -55, -84, -113, -138, -158, -183], ![-33, -36, -33, -28, -23, -18, -13, -9, -6, -3, -6, -13, -20, -26, -29, -32, -36], ![1, 1, 0, -1, -2, -2, -2, -2, -1, 0, 1, 1, 1, 1, 0, -1, -2], ![-1, -1, 0, 1, 2, 2, 2, 2, 1, 0, -1, -2, -3, -3, -2, -2, -2], ![362, 397, 385, 337, 289, 241, 193, 145, 84, 35, 58, 129, 200, 271, 331, 379, 439], ![269, 295, 286, 250, 214, 179, 144, 108, 62, 26, 44, 98, 152, 205, 250, 287, 333], ![-208, -228, -220, -192, -164, -136, -108, -81, -47, -20, -35, -77, -119, -161, -196, -224, -259], ![-363, -398, -385, -337, -289, -241, -193, -144, -83, -35, -59, -130, -201, -272, -331, -379, -439], ![-156, -171, -165, -144, -123, -102, -81, -60, -35, -15, -25, -55, -85, -115, -139, -158, -182], ![-73, -80, -77, -67, -57, -47, -37, -27, -16, -7, -12, -27, -42, -57, -69, -79, -91], ![103, 113, 110, 96, 82, 68, 54, 40, 23, 10, 17, 38, 59, 80, 98, 112, 129], ![30, 33, 32, 28, 24, 20, 16, 12, 7, 3, 5, 11, 17, 23, 28, 32, 37]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, -1, -1, -1, -1, 0, 0, 0, -1, 0, 0, 0, -1, -1, -1], ![-1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, 0, 1, 2, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0], ![-1, 0, 1, 1, 2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 2, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, -1, 2, 1, 1, 1, 1, 1, 1, 0, 0], ![0, 0, 0, 0, 0, -1, 1, 2, 0, 1, 0, 1, 0, 0, 0], ![-1, 0, 0, 1, 1, -1, 1, 0, 4, 0, 1, 1, 2, 1, 1], ![0, 0, 0, 0, 0, -1, 1, 1, 0, 2, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 1, 0, 1, 1, 2, 1, 1, 0, 0], ![0, 0, 0, 0, 0, -1, 1, 1, 1, 1, 1, 2, 0, 0, 0], ![-1, 0, 0, 1, 0, -1, 1, 0, 2, 0, 1, 0, 4, 1, 1], ![-1, 0, 0, 1, 1, -1, 0, 0, 1, 0, 0, 0, 1, 4, 2], ![-1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 1, 2, 4]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![30, 2, -62, -62, -2, 60, -180, 182, 152, 179, -30, 120, -90, 336, 85, 149, 14], ![33, 2, -68, -68, -2, 66, -198, 200, 167, 198, -33, 131, -100, 369, 93, 165, -26], ![32, 2, -65, -67, -2, 63, -192, 194, 162, 192, -32, 126, -98, 358, 90, 160, -46], ![28, 2, -56, -60, -2, 54, -169, 171, 142, 169, -27, 111, -85, 314, 79, 141, -48], ![24, 1, -47, -51, -2, 47, -146, 148, 122, 146, -22, 96, -72, 269, 68, 122, -52], ![20, 0, -38, -42, -2, 40, -122, 123, 102, 122, -19, 79, -60, 223, 57, 103, -56], ![16, 0, -31, -33, -1, 32, -98, 98, 82, 98, -16, 62, -48, 178, 46, 84, -60], ![12, 0, -24, -24, 0, 24, -73, 73, 61, 73, -12, 46, -37, 133, 34, 64, -64], ![7, 0, -14, -14, 0, 14, -42, 42, 35, 42, -7, 26, -23, 77, 20, 38, -57], ![3, 0, -6, -6, 0, 6, -18, 18, 15, 19, -3, 11, -10, 33, 8, 16, -39], ![5, 1, -11, -10, -1, 10, -30, 30, 25, 32, -5, 20, -15, 54, 12, 25, -42], ![11, 2, -24, -22, -2, 22, -65, 66, 55, 68, -12, 43, -34, 119, 28, 54, -65], ![17, 2, -36, -35, -2, 33, -100, 102, 85, 105, -19, 66, -53, 186, 45, 84, -88], ![23, 2, -48, -48, -2, 44, -137, 139, 115, 143, -24, 91, -71, 254, 63, 115, -113], ![28, 2, -57, -59, -3, 54, -168, 170, 140, 174, -28, 112, -86, 309, 78, 140, -129], ![32, 2, -64, -68, -4, 62, -193, 195, 161, 199, -32, 128, -97, 352, 91, 161, -136], ![37, 1, -74, -77, -3, 73, -224, 226, 187, 231, -37, 148, -111, 407, 107, 188, -155]])
    · decide +kernel
    · decide +kernel
  M := 1806420
  M_pos := by decide +kernel
  c := ![903210, 301070, 150535, 90321, 60214, 903210, 301070, 150535, 30107, 16422, 4830, 7590, 451605, 2805, 2513280]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, -1, -1, -1, -1, 0, 0, 0, -1, 0, 0, 0, -1, -1, -1], ![0, 3, -1, -1, -1, 0, 0, 0, -1, 0, 0, 0, -1, -1, -1], ![0, 0, 4, 1, 1, 0, 0, 0, -2, 0, 0, 0, -2, -2, -2], ![0, 0, 0, 5, 1, 0, 0, 0, 2, 0, 0, 0, 2, 2, -2], ![0, 0, 0, 0, 6, 0, 0, 0, 2, 0, 0, 0, -3, 2, -2], ![0, 0, 0, 0, 0, 2, -1, -1, -1, -1, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 3, 1, 1, 1, 1, 1, 1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 4, -2, 1, -2, 1, -2, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 10, -3, 0, 3, 0, -5, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 5, 4, -5, -5, -3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 7, 5, -6, -8], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, -7, 5, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![0, 0, -2, 0, 4, -1, 1, -3, -6, -1, -2, 5, 4, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 0, 0, 0, -7, 0, 0, 0, 4, 3, -1]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_12_16_B2_15_30

def target_A1_1_1_4_12_16_B2_15_30 : Fin 17 → ℤ := ![1, -2, 1, 0, 0, 0, 1, -2, 2, -2, 1, 0, 0, 0, 1, -2, 1]

theorem target_A1_1_1_4_12_16_B2_15_30_dual : cert_A1_1_1_4_12_16_B2_15_30.G.mulVec target_A1_1_1_4_12_16_B2_15_30 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_12_16_B2_15_30_first : target_A1_1_1_4_12_16_B2_15_30 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_12_16_B2_15_30_isotropic : matBilin ℤ cert_A1_1_1_4_12_16_B2_15_30.G target_A1_1_1_4_12_16_B2_15_30 target_A1_1_1_4_12_16_B2_15_30 = 0 := by decide +kernel

theorem target_A1_1_1_4_12_16_B2_15_30_pair_two : matBilin ℤ cert_A1_1_1_4_12_16_B2_15_30.G cert_A1_1_1_4_12_16_B2_15_30.uVec target_A1_1_1_4_12_16_B2_15_30 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
