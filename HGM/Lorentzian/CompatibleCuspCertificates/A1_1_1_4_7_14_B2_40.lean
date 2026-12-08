import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.7.14_B2.40.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_7_14_B2_40 : ℕ := 13101587520

private def shortC_A1_1_1_4_7_14_B2_40 : Fin 15 → ℕ := ![6550793760, 6550793760, 2183597920, 2183597920, 1091798960, 155971280, 29244615, 1949641, 6453984, 1636880, 1802640, 448224, 1475404, 1910648180, 13101587520]

private def shortU_A1_1_1_4_7_14_B2_40 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, 0, -1, 0, 0, -1, -1, -1, -1, -1, 0, -1, -1, -1, -1], ![0, 2, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, -1], ![0, 0, 3, 0, 0, -1, -1, -1, -1, 1, 0, -1, 1, 1, 1], ![0, 0, 0, 3, 1, 1, 1, 1, 1, 1, 1, -1, 1, 0, 1], ![0, 0, 0, 0, 4, -2, 1, -2, -2, -2, 1, -1, -2, 0, 1], ![0, 0, 0, 0, 0, 14, 5, -4, -4, 4, -3, -7, 4, -2, 1], ![0, 0, 0, 0, 0, 0, 32, 15, -13, -15, 6, 7, 13, -3, 12], ![0, 0, 0, 0, 0, 0, 0, 105, -27, -41, 10, -47, 27, -21, 52], ![0, 0, 0, 0, 0, 0, 0, 0, 58, -26, -15, -17, -23, 14, 27], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 92, -25, 20, 39, 33, -13], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79, 38, 35, 19, 19], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 185, 2, 53, -26], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, -46, 47], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_7_14_B2_40 : Fin 15 → ℤ := ![0, 0, 0, 0, 0, 6, -8, -6, 1, 6, 0, -4, -1, 0, -3]

/-- Exact subtree with 46 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_000 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      14 (by decide) 13101587520 [-1] = true := by
  decide +kernel

/-- Exact subtree with 39 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_001 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      12 (by decide) 14872072320 [-1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 33 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_002 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      12 (by decide) 15438627456 [0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 73 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_003 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      13 (by decide) 18560582320 [-1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (18560582320 / shortC_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (18560582320 / shortC_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 18560582320 - (shortC_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 14872072320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        12 (by decide) r [-1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_001
  · have hrem : 18560582320 - (shortC_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 15438627456 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        12 (by decide) r [0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_002

/-- Exact subtree with 27 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_004 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      12 (by decide) 12605851776 [-1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_005 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      11 (by decide) 10862708640 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 29 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_006 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      10 (by decide) 14952898800 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_007 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      9 (by decide) 12348622720 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 64 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_008 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      9 (by decide) 26203175040 [0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_009 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      9 (by decide) 12348622720 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 91 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_010 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      10 (by decide) 26203175040 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (26203175040 / shortC_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (26203175040 / shortC_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 12348622720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_007
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 26203175040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_008
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 12348622720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_009

/-- Exact subtree with 29 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_011 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      10 (by decide) 14952898800 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 150 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_012 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      11 (by decide) 26203175040 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (26203175040 / shortC_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (26203175040 / shortC_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 14952898800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_006
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 26203175040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_010
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 14952898800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_011

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_013 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      11 (by decide) 10862708640 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 177 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_014 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      12 (by decide) 26203175040 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (26203175040 / shortC_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (26203175040 / shortC_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 10862708640 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_005
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 26203175040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_012
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 10862708640 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_013

/-- Exact subtree with 27 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_015 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      12 (by decide) 12605851776 [1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 232 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_016 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      13 (by decide) 26203175040 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (26203175040 / shortC_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (26203175040 / shortC_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 12605851776 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_004
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 26203175040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_014
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 12605851776 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_015

/-- Exact subtree with 33 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_017 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      12 (by decide) 15438627456 [0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 39 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_018 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      12 (by decide) 14872072320 [1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 73 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_019 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      13 (by decide) 18560582320 [1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (18560582320 / shortC_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (18560582320 / shortC_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 18560582320 - (shortC_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 15438627456 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        12 (by decide) r [0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_017
  · have hrem : 18560582320 - (shortC_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 14872072320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        12 (by decide) r [1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_018

/-- Exact subtree with 379 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_020 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      14 (by decide) 26203175040 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (26203175040 / shortC_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (26203175040 / shortC_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 18560582320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_003
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 26203175040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_016
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 18560582320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_019

/-- Exact subtree with 46 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_021 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      14 (by decide) 13101587520 [1] = true := by
  decide +kernel

/-- Exact subtree with 472 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_40_022 :
    checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
      15 (by decide) 26203175040 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (26203175040 / shortC_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (26203175040 / shortC_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 13101587520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_000
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 26203175040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_020
  · have hrem : 26203175040 - (shortC_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 13101587520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 (List.ofFn shortV_A1_1_1_4_7_14_B2_40)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_40_021

private theorem shortCheck_A1_1_1_4_7_14_B2_40 :
    checkShortVectors shortM_A1_1_1_4_7_14_B2_40 shortC_A1_1_1_4_7_14_B2_40 shortU_A1_1_1_4_7_14_B2_40 shortV_A1_1_1_4_7_14_B2_40 = true := by
  exact shortChunk_A1_1_1_4_7_14_B2_40_022

/-- Exact cusp certificate: 42 norm-two roots, 472 DFS nodes. -/
def cert_A1_1_1_4_7_14_B2_40 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 7, 8, 8, 8, 8, 8, 9, 12, 15, 16, 16, 16, 17, 20, 24], ![4, 2, 4, 7, 8, 8, 8, 8, 8, 9, 12, 15, 16, 16, 16, 17, 20], ![7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 9, 12, 15, 16, 16, 16, 17], ![8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 9, 12, 15, 16, 16, 16], ![8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 9, 12, 15, 16, 16], ![8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 9, 12, 15, 16], ![8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 9, 12, 15], ![8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 9, 12], ![9, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 9], ![12, 9, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8], ![15, 12, 9, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8], ![16, 15, 12, 9, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8], ![16, 16, 15, 12, 9, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8], ![16, 16, 16, 15, 12, 9, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8], ![17, 16, 16, 16, 15, 12, 9, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7], ![20, 17, 16, 16, 16, 15, 12, 9, 8, 8, 8, 8, 8, 7, 4, 2, 4], ![24, 20, 17, 16, 16, 16, 15, 12, 9, 8, 8, 8, 8, 8, 7, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, -2, 0, 2, 3, 0, -5, -2, 8, 4, -3, -2, 0, 1, -6, 8, 2], ![-1, 3, 0, -3, -4, 0, 6, 2, -10, -5, 3, 2, -1, -2, 7, -10, -2], ![0, -2, 0, 2, 2, 0, -3, -1, 5, 3, -1, -1, 1, 1, -3, 5, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -2, 1, 2, 1, 0, -5, -3, 5, 2, -3, -3, -1, 1, -6, 6, 0], ![0, 2, -2, -1, 0, 0, 5, 3, -5, -1, 4, 4, 2, -1, 7, -6, 0], ![0, -2, 2, 0, 0, 1, -5, -2, 6, 0, -5, -3, -2, 2, -8, 7, 0], ![0, 2, -2, 1, 0, -2, 5, 1, -6, 0, 6, 2, 2, -2, 9, -8, 0], ![0, -2, 2, -2, 0, 3, -5, 0, 6, -1, -7, -1, -2, 1, -10, 8, 0], ![0, 1, -2, 3, 0, -4, 6, 0, -5, 2, 8, 0, 2, 1, 10, -7, 0], ![0, 0, 2, -4, 1, 4, -6, 0, 5, -2, -8, 1, -2, -2, -10, 6, 0], ![0, 0, -2, 3, -2, -4, 6, 0, -5, 2, 7, -2, 2, 2, 9, -6, 0], ![0, 0, 1, -2, 3, 4, -5, 0, 5, -1, -5, 2, -2, -2, -8, 6, 0], ![0, 0, 0, 1, -4, -4, 4, 0, -5, 0, 4, -2, 2, 2, 7, -6, 0], ![0, 0, 0, 0, 3, 3, -3, 0, 3, 0, -3, 1, -2, -2, -5, 4, 0], ![0, 0, 0, 0, -2, -2, 2, 0, -2, 0, 2, 0, 2, 2, 3, -2, 0], ![0, 0, 0, 0, 1, 1, -1, 0, 1, 0, -1, 0, -1, -1, -1, 1, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-8, -13, -10, -5, -8, -11, -11, -13, -16, -18, -17, -15, -18, -22, -24, -29, -33], ![-3, -4, -2, -1, -4, -5, -4, -5, -6, -6, -6, -6, -7, -8, -8, -10, -12], ![-5, -8, -6, -3, -5, -7, -7, -8, -10, -12, -12, -11, -13, -15, -16, -20, -23], ![6, 10, 8, 4, 6, 9, 10, 11, 13, 16, 16, 14, 16, 20, 23, 27, 30], ![0, 1, 2, 1, -1, 0, 1, -1, -2, -1, 0, 0, -1, -1, 0, -1, -2], ![-2, -3, -2, -1, -3, -4, -3, -3, -4, -5, -5, -5, -7, -8, -7, -8, -10], ![-3, -5, -4, -2, -2, -3, -4, -4, -4, -5, -5, -4, -4, -5, -7, -9, -9], ![-5, -8, -6, -3, -5, -7, -7, -8, -10, -12, -12, -11, -13, -16, -18, -21, -23], ![-2, -3, -2, -1, -2, -3, -4, -5, -5, -5, -5, -5, -6, -7, -8, -10, -11], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0], ![-1, -2, -2, -1, -1, -2, -3, -3, -3, -4, -5, -5, -5, -6, -7, -8, -9], ![-1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1], ![3, 5, 4, 2, 3, 5, 5, 4, 5, 7, 7, 6, 7, 9, 10, 11, 12], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2], ![-1, -2, -2, -1, -1, -2, -2, -1, -1, -2, -2, -1, -1, -2, -2, -1, -1], ![6, 9, 7, 3, 4, 7, 8, 8, 9, 11, 11, 10, 12, 15, 17, 19, 20]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, 0, 0, -1, -1, -1, -1, -1, 0, -1, -1, -1, -1], ![0, 2, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, -1], ![-1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1], ![0, -1, 0, 2, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1], ![0, -1, 0, 1, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1], ![-1, -1, 0, 1, 0, 4, 2, 1, 1, 2, 0, 0, 2, 0, 1], ![-1, -1, 0, 1, 1, 2, 4, 2, 0, 0, 1, 1, 2, 0, 2], ![-1, -1, 0, 1, 0, 1, 2, 4, 1, 0, 1, 1, 2, 0, 2], ![-1, -1, 0, 1, 0, 1, 0, 1, 4, 1, 0, 1, 0, 1, 1], ![-1, -1, 1, 1, 0, 2, 0, 0, 1, 4, 0, 1, 2, 1, 0], ![0, -1, 0, 1, 1, 0, 1, 1, 0, 0, 2, 1, 1, 0, 1], ![-1, -1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 4, 1, 1, 0], ![-1, -1, 1, 1, 0, 2, 2, 2, 0, 2, 1, 1, 4, 0, 2], ![-1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 2, 0], ![-1, -1, 1, 1, 1, 1, 2, 2, 1, 0, 1, 0, 2, 0, 4]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![6, -12, 0, 12, 14, 2, -25, -11, 35, 18, -11, -12, 1, 6, -30, 37, 3], ![9, -17, 0, 18, 20, 2, -38, -16, 54, 26, -19, -18, 0, 9, -46, 57, 8], ![7, -12, 0, 14, 15, 1, -30, -13, 42, 19, -16, -14, -2, 7, -37, 45, 8], ![3, -5, 0, 6, 6, 0, -13, -5, 19, 8, -8, -6, -1, 3, -16, 20, 6], ![4, -8, 1, 8, 8, 0, -16, -7, 25, 12, -10, -9, -1, 3, -20, 26, 7], ![7, -14, 2, 14, 14, 0, -29, -15, 41, 22, -16, -16, -2, 4, -35, 44, 8], ![8, -16, 1, 16, 17, 1, -34, -17, 47, 27, -18, -17, -2, 5, -40, 51, 8], ![8, -15, 0, 16, 18, 2, -35, -17, 48, 27, -18, -16, -2, 6, -40, 51, 8], ![9, -16, 0, 18, 19, 2, -41, -20, 54, 28, -21, -18, -1, 6, -45, 56, 10], ![11, -21, 0, 23, 22, 2, -49, -23, 67, 33, -26, -22, -1, 8, -55, 70, 14], ![11, -22, 1, 24, 22, 1, -48, -23, 68, 33, -26, -22, -3, 9, -55, 71, 15], ![10, -20, 2, 21, 20, 0, -44, -22, 62, 31, -25, -20, -3, 7, -50, 63, 14], ![12, -24, 1, 24, 25, 1, -51, -26, 74, 39, -29, -24, -2, 8, -60, 75, 15], ![15, -30, 0, 30, 32, 2, -63, -33, 92, 49, -33, -30, -2, 11, -75, 94, 16], ![17, -34, 0, 34, 36, 2, -73, -37, 105, 55, -37, -34, -2, 13, -85, 106, 18], ![19, -37, 0, 38, 40, 2, -82, -40, 118, 60, -43, -38, -3, 15, -96, 118, 22], ![20, -38, 0, 40, 41, 1, -86, -43, 124, 62, -46, -40, -3, 16, -102, 124, 25]])
    · decide +kernel
    · decide +kernel
  M := 13101587520
  M_pos := by decide +kernel
  c := ![6550793760, 6550793760, 2183597920, 2183597920, 1091798960, 155971280, 29244615, 1949641, 6453984, 1636880, 1802640, 448224, 1475404, 1910648180, 13101587520]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, 0, 0, -1, -1, -1, -1, -1, 0, -1, -1, -1, -1], ![0, 2, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, -1], ![0, 0, 3, 0, 0, -1, -1, -1, -1, 1, 0, -1, 1, 1, 1], ![0, 0, 0, 3, 1, 1, 1, 1, 1, 1, 1, -1, 1, 0, 1], ![0, 0, 0, 0, 4, -2, 1, -2, -2, -2, 1, -1, -2, 0, 1], ![0, 0, 0, 0, 0, 14, 5, -4, -4, 4, -3, -7, 4, -2, 1], ![0, 0, 0, 0, 0, 0, 32, 15, -13, -15, 6, 7, 13, -3, 12], ![0, 0, 0, 0, 0, 0, 0, 105, -27, -41, 10, -47, 27, -21, 52], ![0, 0, 0, 0, 0, 0, 0, 0, 58, -26, -15, -17, -23, 14, 27], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 92, -25, 20, 39, 33, -13], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79, 38, 35, 19, 19], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 185, 2, 53, -26], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, -46, 47], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![0, 2, 0, -2, 3, 5, -5, 0, 0, 0, 3, 0, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 6, -8, -6, 1, 6, 0, -4, -1, 0, -3]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_7_14_B2_40

def target_A1_1_1_4_7_14_B2_40 : Fin 17 → ℤ := ![1, -2, 3, -4, 4, -4, 4, -4, 4, -4, 4, -4, 4, -4, 3, -2, 1]

theorem target_A1_1_1_4_7_14_B2_40_dual : cert_A1_1_1_4_7_14_B2_40.G.mulVec target_A1_1_1_4_7_14_B2_40 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_7_14_B2_40_first : target_A1_1_1_4_7_14_B2_40 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_7_14_B2_40_isotropic : matBilin ℤ cert_A1_1_1_4_7_14_B2_40.G target_A1_1_1_4_7_14_B2_40 target_A1_1_1_4_7_14_B2_40 = 0 := by decide +kernel

theorem target_A1_1_1_4_7_14_B2_40_pair_two : matBilin ℤ cert_A1_1_1_4_7_14_B2_40.G cert_A1_1_1_4_7_14_B2_40.uVec target_A1_1_1_4_7_14_B2_40 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
