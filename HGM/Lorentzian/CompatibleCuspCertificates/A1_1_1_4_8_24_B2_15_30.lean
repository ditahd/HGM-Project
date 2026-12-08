import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.8.24_B2.15.30.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_8_24_B2_15_30 : ℕ := 475673398200

private def shortC_A1_1_1_4_8_24_B2_15_30 : Fin 15 → ℕ := ![237836699100, 118918349550, 39639449850, 47567339820, 11891834955, 5405379525, 144143454, 34720686, 22256850, 17423934, 1057051996, 2613590100, 49580300, 123423300, 323862739200]

private def shortU_A1_1_1_4_8_24_B2_15_30 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, -1, -1, 0], ![0, 4, -2, -2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 6, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, -2], ![0, 0, 0, 5, 2, 1, 1, 1, -2, -2, -2, 2, -1, -1, 2], ![0, 0, 0, 0, 8, -1, -1, -1, 2, 2, 2, -2, -4, -4, -2], ![0, 0, 0, 0, 0, 11, -5, -1, 2, 2, 2, -2, -4, -4, -2], ![0, 0, 0, 0, 0, 0, 50, -23, 24, 24, 24, -24, 18, 18, -2], ![0, 0, 0, 0, 0, 0, 0, 137, 44, 44, -56, -44, 8, 8, -12], ![0, 0, 0, 0, 0, 0, 0, 0, 156, 19, 63, -19, -9, -9, -55], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 175, 63, -19, -9, -9, -55], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, -9, 1, 1, -5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 1, 3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 82, -35, -14], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, -14], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_8_24_B2_15_30 : Fin 15 → ℤ := ![0, 10, -5, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Exact subtree with 49 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_000 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      13 (by decide) 493076083500 [-1, -1] = true := by
  decide +kernel

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_001 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      12 (by decide) 374033783200 [-1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 57 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_002 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 570053040700 [0, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_003 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 332216341600 [1, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 73 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_004 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      12 (by decide) 593575351600 [0, 0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (593575351600 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (593575351600 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 593575351600 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 570053040700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [0, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_002
  · have hrem : 593575351600 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 332216341600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [1, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_003

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_005 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      12 (by decide) 146361045600 [1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 101 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_006 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      13 (by decide) 603293090400 [0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (603293090400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (603293090400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 603293090400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 374033783200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        12 (by decide) r [-1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_001
  · have hrem : 603293090400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 593575351600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        12 (by decide) r [0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_004
  · have hrem : 603293090400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 146361045600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        12 (by decide) r [1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_005

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_007 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      13 (by decide) 168225957900 [1, -1] = true := by
  decide +kernel

/-- Exact subtree with 158 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_008 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      14 (by decide) 627484057200 [-1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (627484057200 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (627484057200 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 627484057200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 493076083500 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        13 (by decide) r [-1, -1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_000
  · have hrem : 627484057200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 603293090400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        13 (by decide) r [0, -1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_006
  · have hrem : 627484057200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 168225957900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        13 (by decide) r [1, -1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_007

/-- Exact subtree with 57 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_009 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 558727483600 [0, -1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_010 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 252937441900 [1, -1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 69 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_011 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      12 (by decide) 569181844000 [-1, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (569181844000 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (569181844000 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 569181844000 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs) = 558727483600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [0, -1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_009
  · have hrem : 569181844000 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs) = 252937441900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [1, -1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_010

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_012 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 105705199600 [-1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_013 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 233759498544 [-1, 0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_014 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 614298217104 [0, 0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_015 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 309867242256 [1, 0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 72 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_016 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 615355269100 [0, 0, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (615355269100 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (615355269100 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 615355269100 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs) = 233759498544 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [-1, 0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_013
  · have hrem : 615355269100 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs) = 614298217104 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [0, 0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_014
  · have hrem : 615355269100 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs) = 309867242256 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [1, 0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_015

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_017 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 241611884800 [1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 90 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_018 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      12 (by decide) 617968859200 [0, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (617968859200 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (617968859200 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 617968859200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 105705199600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [-1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_012
  · have hrem : 617968859200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 615355269100 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_016
  · have hrem : 617968859200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 241611884800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_017

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_019 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      12 (by decide) 0 [1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 173 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_020 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      13 (by decide) 678704726700 [-1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (678704726700 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (678704726700 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 678704726700 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 569181844000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        12 (by decide) r [-1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_011
  · have hrem : 678704726700 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 617968859200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        12 (by decide) r [0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_018
  · have hrem : 678704726700 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        12 (by decide) r [1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_019

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_021 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 105705199600 [-1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_022 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 233759498544 [-1, 0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_023 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 614298217104 [0, 0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_024 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 309867242256 [1, 0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 72 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_025 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 615355269100 [0, -1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (615355269100 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (615355269100 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 615355269100 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs) = 233759498544 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [-1, 0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_022
  · have hrem : 615355269100 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs) = 614298217104 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [0, 0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_023
  · have hrem : 615355269100 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs) = 309867242256 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [1, 0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_024

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_026 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 241611884800 [1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 90 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_027 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      12 (by decide) 617968859200 [-1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (617968859200 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (617968859200 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 617968859200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 105705199600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [-1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_021
  · have hrem : 617968859200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 615355269100 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_025
  · have hrem : 617968859200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 241611884800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_026

/-- Exact subtree with 31 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_028 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 424028857824 [-1, -1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 35 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_029 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 424028857824 [0, -1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 67 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_030 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 509650069500 [-1, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (509650069500 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (509650069500 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 509650069500 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs) = 424028857824 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [-1, -1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_028
  · have hrem : 509650069500 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs) = 424028857824 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [0, -1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_029

/-- Exact subtree with 40 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_031 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      9 (by decide) 539706355650 [0, -1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 25 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_032 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      9 (by decide) 390296121600 [1, -1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 66 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_033 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 608861949696 [-1, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (608861949696 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [-1, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (608861949696 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [-1, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 608861949696 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [-1, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [-1, 0, 0, 0, 0]).natAbs) = 539706355650 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        9 (by decide) r [0, -1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_031
  · have hrem : 608861949696 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [-1, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [-1, 0, 0, 0, 0]).natAbs) = 390296121600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        9 (by decide) r [1, -1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_032

/-- Exact subtree with 24 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_034 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      9 (by decide) 417738817650 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_035 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      8 (by decide) 409704094800 [-1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_036 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      7 (by decide) 299674240866 [-1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 62 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_037 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      7 (by decide) 951346796400 [0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_038 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      7 (by decide) 299674240866 [1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 85 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_039 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      8 (by decide) 951346796400 [0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 7)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 299674240866 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        7 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_036
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 951346796400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        7 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_037
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 299674240866 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        7 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_038

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_040 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      8 (by decide) 409704094800 [1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 114 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_041 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      9 (by decide) 951346796400 [0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 8)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 409704094800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        8 (by decide) r [-1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_035
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 951346796400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        8 (by decide) r [0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_039
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 409704094800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        8 (by decide) r [1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_040

/-- Exact subtree with 24 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_042 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      9 (by decide) 417738817650 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 163 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_043 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 951346796400 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 417738817650 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_034
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 951346796400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_041
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 417738817650 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_042

/-- Exact subtree with 25 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_044 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      9 (by decide) 390296121600 [-1, 1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 40 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_045 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      9 (by decide) 539706355650 [0, 1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 66 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_046 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 608861949696 [1, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (608861949696 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [1, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (608861949696 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [1, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 608861949696 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [1, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [1, 0, 0, 0, 0]).natAbs) = 390296121600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        9 (by decide) r [-1, 1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_044
  · have hrem : 608861949696 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [1, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [1, 0, 0, 0, 0]).natAbs) = 539706355650 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        9 (by decide) r [0, 1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_045

/-- Exact subtree with 296 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_047 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 951346796400 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 608861949696 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_033
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 951346796400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_043
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 608861949696 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_046

/-- Exact subtree with 35 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_048 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 424028857824 [0, 1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 31 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_049 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 424028857824 [1, 1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 67 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_050 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 509650069500 [1, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (509650069500 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (509650069500 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 509650069500 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs) = 424028857824 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [0, 1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_048
  · have hrem : 509650069500 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs) = 424028857824 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [1, 1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_049

/-- Exact subtree with 431 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_051 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      12 (by decide) 951346796400 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 509650069500 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_030
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 951346796400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_047
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 509650069500 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_050

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_052 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 241611884800 [-1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_053 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 309867242256 [-1, 0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_054 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 614298217104 [0, 0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_055 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 233759498544 [1, 0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 72 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_056 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 615355269100 [0, 1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (615355269100 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (615355269100 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 615355269100 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs) = 309867242256 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [-1, 0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_053
  · have hrem : 615355269100 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs) = 614298217104 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [0, 0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_054
  · have hrem : 615355269100 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs) = 233759498544 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [1, 0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_055

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_057 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 105705199600 [1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 90 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_058 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      12 (by decide) 617968859200 [1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (617968859200 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (617968859200 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 617968859200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 241611884800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [-1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_052
  · have hrem : 617968859200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 615355269100 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_056
  · have hrem : 617968859200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 105705199600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_057

/-- Exact subtree with 612 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_059 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      13 (by decide) 951346796400 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 617968859200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_027
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 951346796400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_051
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 617968859200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_058

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_060 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      12 (by decide) 0 [-1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_061 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 241611884800 [-1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_062 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 309867242256 [-1, 0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_063 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 614298217104 [0, 0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_064 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      10 (by decide) 233759498544 [1, 0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 72 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_065 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 615355269100 [0, 0, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (615355269100 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (615355269100 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 615355269100 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs) = 309867242256 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [-1, 0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_062
  · have hrem : 615355269100 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs) = 614298217104 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [0, 0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_063
  · have hrem : 615355269100 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs) = 233759498544 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        10 (by decide) r [1, 0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_064

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_066 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 105705199600 [1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 90 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_067 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      12 (by decide) 617968859200 [0, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (617968859200 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (617968859200 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 617968859200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 241611884800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [-1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_061
  · have hrem : 617968859200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 615355269100 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_065
  · have hrem : 617968859200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 105705199600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_066

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_068 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 252937441900 [-1, 1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 57 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_069 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 558727483600 [0, 1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 69 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_070 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      12 (by decide) 569181844000 [1, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (569181844000 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (569181844000 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 569181844000 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs) = 252937441900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [-1, 1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_068
  · have hrem : 569181844000 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs) = 558727483600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [0, 1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_069

/-- Exact subtree with 173 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_071 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      13 (by decide) 678704726700 [1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (678704726700 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (678704726700 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 678704726700 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        12 (by decide) r [-1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_060
  · have hrem : 678704726700 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 617968859200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        12 (by decide) r [0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_067
  · have hrem : 678704726700 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 569181844000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        12 (by decide) r [1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_070

/-- Exact subtree with 959 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_072 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      14 (by decide) 951346796400 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 678704726700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_020
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 951346796400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_059
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 678704726700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_071

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_073 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      13 (by decide) 168225957900 [-1, 1] = true := by
  decide +kernel

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_074 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      12 (by decide) 146361045600 [-1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_075 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 332216341600 [-1, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 57 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_076 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      11 (by decide) 570053040700 [0, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 73 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_077 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      12 (by decide) 593575351600 [0, 0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (593575351600 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (593575351600 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 593575351600 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 332216341600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [-1, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_075
  · have hrem : 593575351600 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 570053040700 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        11 (by decide) r [0, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_076

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_078 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      12 (by decide) 374033783200 [1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 101 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_079 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      13 (by decide) 603293090400 [0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (603293090400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (603293090400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 603293090400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 146361045600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        12 (by decide) r [-1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_074
  · have hrem : 603293090400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 593575351600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        12 (by decide) r [0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_077
  · have hrem : 603293090400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 374033783200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        12 (by decide) r [1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_078

/-- Exact subtree with 49 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_080 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      13 (by decide) 493076083500 [1, 1] = true := by
  decide +kernel

/-- Exact subtree with 158 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_081 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      14 (by decide) 627484057200 [1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (627484057200 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (627484057200 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 627484057200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 168225957900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        13 (by decide) r [-1, 1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_073
  · have hrem : 627484057200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 603293090400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        13 (by decide) r [0, 1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_079
  · have hrem : 627484057200 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 493076083500 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        13 (by decide) r [1, 1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_080

/-- Exact subtree with 1276 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_24_B2_15_30_082 :
    checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
      15 (by decide) 951346796400 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (951346796400 / shortC_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 627484057200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_008
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 951346796400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_072
  · have hrem : 951346796400 - (shortC_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_24_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 627484057200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_24_B2_15_30)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_8_24_B2_15_30_081

private theorem shortCheck_A1_1_1_4_8_24_B2_15_30 :
    checkShortVectors shortM_A1_1_1_4_8_24_B2_15_30 shortC_A1_1_1_4_8_24_B2_15_30 shortU_A1_1_1_4_8_24_B2_15_30 shortV_A1_1_1_4_8_24_B2_15_30 = true := by
  exact shortChunk_A1_1_1_4_8_24_B2_15_30_082

/-- Exact cusp certificate: 102 norm-two roots, 1276 DFS nodes. -/
def cert_A1_1_1_4_8_24_B2_15_30 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 7, 8, 9, 12, 16, 20, 24, 28, 33, 40, 47, 52, 57, 64, 72], ![4, 2, 4, 7, 8, 9, 12, 16, 20, 24, 28, 33, 40, 47, 52, 57, 64], ![7, 4, 2, 4, 7, 8, 9, 12, 16, 20, 24, 28, 33, 40, 47, 52, 57], ![8, 7, 4, 2, 4, 7, 8, 9, 12, 16, 20, 24, 28, 33, 40, 47, 52], ![9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 16, 20, 24, 28, 33, 40, 47], ![12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 16, 20, 24, 28, 33, 40], ![16, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 16, 20, 24, 28, 33], ![20, 16, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 16, 20, 24, 28], ![24, 20, 16, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 16, 20, 24], ![28, 24, 20, 16, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 16, 20], ![33, 28, 24, 20, 16, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 16], ![40, 33, 28, 24, 20, 16, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12], ![47, 40, 33, 28, 24, 20, 16, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9], ![52, 47, 40, 33, 28, 24, 20, 16, 12, 9, 8, 7, 4, 2, 4, 7, 8], ![57, 52, 47, 40, 33, 28, 24, 20, 16, 12, 9, 8, 7, 4, 2, 4, 7], ![64, 57, 52, 47, 40, 33, 28, 24, 20, 16, 12, 9, 8, 7, 4, 2, 4], ![72, 64, 57, 52, 47, 40, 33, 28, 24, 20, 16, 12, 9, 8, 7, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 2, 1, -5, 3, 0, 0, 2, -1, -3, -2, -5, 3, 4, -5, -1, 2], ![-1, -3, -2, 7, -3, 0, 0, -2, 2, 4, 2, 6, -4, -5, 7, 2, -2], ![0, 2, 1, -4, 1, 0, 0, 0, -1, -2, -1, -3, 2, 2, -4, -1, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, -3, 2, 0, 0, 1, 2, -1, -2, -3, 0, 3, -3, 1, 0], ![0, -2, 0, 1, -2, 0, 1, -1, -4, 0, 2, 2, 2, -2, 2, -2, 0], ![0, 2, 0, 0, 1, 0, -2, 2, 3, 1, -1, 0, -3, 2, -2, 1, 0], ![0, -1, 0, 0, 0, 0, 2, -2, -2, -2, 0, -2, 4, -2, 2, 0, 0], ![0, 0, 0, 0, 0, 0, -2, 2, 1, 2, 0, 3, -3, 2, -2, 0, 0], ![0, 1, 0, 0, 0, 1, 1, -2, 0, -2, 0, -4, 2, -2, 1, 0, 0], ![0, -2, 0, 0, 0, -2, 0, 2, 0, 2, 1, 4, -1, 2, 0, 0, 0], ![0, 2, 0, 0, 0, 2, 0, -2, 0, -2, -2, -4, 0, -1, -1, 0, 0], ![0, -2, 0, 0, 0, -2, 0, 3, -1, 1, 3, 3, 1, 1, 1, -2, 0], ![0, 1, 0, 0, 0, 1, 0, -3, 2, 0, -4, -2, -2, -1, 1, 4, 0], ![0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 3, 1, 2, 0, -2, -4, 0], ![0, 0, 0, 0, 0, 0, 0, -2, 2, 0, -2, 0, -2, -1, 2, 4, 0], ![0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0, 1, 1, -1, -2, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1, -2, -2, -2, -2, -2, -2, -2, -2, -2], ![1, 2, 2, 1, 2, 5, 7, 8, 10, 13, 16, 19, 22, 25, 29, 34, 38], ![0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 5, 6, 7, 8], ![-8, -13, -10, -5, -8, -13, -14, -15, -18, -21, -26, -33, -36, -37, -44, -53, -58], ![4, 6, 4, 2, 4, 6, 6, 7, 9, 10, 12, 16, 18, 19, 23, 28, 31], ![4, 6, 4, 2, 4, 6, 6, 6, 7, 9, 12, 15, 16, 17, 21, 25, 27], ![4, 6, 4, 2, 4, 6, 6, 6, 7, 8, 10, 13, 14, 14, 17, 20, 21], ![6, 10, 8, 4, 6, 10, 12, 14, 17, 20, 25, 32, 36, 38, 45, 54, 60], ![-3, -5, -4, -2, -3, -5, -6, -7, -8, -9, -12, -16, -17, -17, -21, -26, -28], ![-3, -5, -4, -2, -3, -5, -6, -7, -8, -9, -12, -16, -18, -19, -22, -26, -29], ![3, 5, 4, 2, 3, 5, 6, 7, 8, 9, 12, 16, 18, 19, 23, 28, 31], ![3, 5, 4, 2, 3, 5, 6, 7, 8, 9, 11, 14, 16, 17, 20, 24, 27], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 4], ![-1, -2, -2, -1, -1, -2, -3, -4, -5, -6, -8, -11, -13, -14, -16, -19, -22], ![6, 9, 7, 3, 5, 10, 12, 13, 16, 20, 25, 31, 35, 38, 45, 54, 60]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, -1, -1, 0], ![0, 4, -2, -2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], ![0, -2, 4, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1], ![-1, -2, 1, 4, 1, 1, 1, 1, -1, -1, -1, 1, 0, 0, 1], ![0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0], ![-1, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 1, 0], ![0, -1, 1, 1, 0, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0, 2, 1, 1, -1, 0, 0, -1], ![0, 0, 0, -1, 0, 0, 0, 0, 1, 2, 1, -1, 0, 0, -1], ![0, 0, 0, -1, 0, 0, 0, -1, 1, 1, 2, -1, 0, 0, -1], ![0, 0, 0, 1, 0, 0, 0, 0, -1, -1, -1, 2, 0, 0, 1], ![-1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0], ![-1, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 1, 2, 0], ![0, 0, -1, 1, 0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 2]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![6, 12, 10, -25, 11, 0, 0, 6, 0, -12, -12, -24, 12, 18, -24, -2, 3], ![9, 17, 12, -37, 20, 1, 1, 10, 0, -18, -18, -36, 18, 27, -36, -2, 8], ![7, 12, 8, -28, 18, 2, 2, 9, 0, -14, -14, -28, 14, 21, -28, -1, 8], ![3, 5, 2, -12, 9, 1, 1, 4, 0, -6, -6, -12, 6, 9, -12, 0, 6], ![5, 10, 2, -19, 13, 0, 0, 5, 1, -10, -10, -20, 10, 15, -20, -1, 9], ![10, 19, 6, -39, 25, 1, 1, 10, 2, -20, -20, -40, 20, 30, -40, -2, 14], ![12, 22, 8, -49, 29, 2, 2, 12, 1, -23, -23, -47, 23, 36, -48, -2, 17], ![13, 25, 8, -53, 30, 1, 2, 13, 0, -24, -24, -50, 24, 39, -52, -2, 20], ![16, 32, 9, -63, 37, 0, 2, 16, 0, -31, -31, -62, 31, 48, -64, -2, 24], ![20, 40, 12, -79, 46, 1, 1, 20, 0, -40, -40, -78, 40, 60, -80, -2, 28], ![25, 50, 17, -101, 56, 2, 0, 25, 0, -49, -49, -98, 50, 75, -100, -2, 34], ![31, 62, 22, -125, 69, 2, 1, 31, 0, -60, -60, -122, 62, 93, -125, -2, 42], ![35, 70, 24, -139, 78, 2, 2, 35, 0, -69, -68, -138, 70, 105, -142, -2, 47], ![38, 76, 26, -151, 83, 1, 1, 38, 0, -76, -74, -150, 76, 115, -153, -2, 50], ![45, 90, 33, -180, 96, 0, 0, 45, 0, -89, -88, -178, 90, 137, -180, -3, 57], ![54, 108, 42, -216, 115, 1, 1, 54, 0, -106, -106, -214, 108, 163, -217, -4, 66], ![60, 120, 48, -241, 128, 2, 2, 60, -1, -119, -118, -238, 120, 180, -242, -3, 73]])
    · decide +kernel
    · decide +kernel
  M := 475673398200
  M_pos := by decide +kernel
  c := ![237836699100, 118918349550, 39639449850, 47567339820, 11891834955, 5405379525, 144143454, 34720686, 22256850, 17423934, 1057051996, 2613590100, 49580300, 123423300, 323862739200]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, -1, -1, 0], ![0, 4, -2, -2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 6, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, -2], ![0, 0, 0, 5, 2, 1, 1, 1, -2, -2, -2, 2, -1, -1, 2], ![0, 0, 0, 0, 8, -1, -1, -1, 2, 2, 2, -2, -4, -4, -2], ![0, 0, 0, 0, 0, 11, -5, -1, 2, 2, 2, -2, -4, -4, -2], ![0, 0, 0, 0, 0, 0, 50, -23, 24, 24, 24, -24, 18, 18, -2], ![0, 0, 0, 0, 0, 0, 0, 137, 44, 44, -56, -44, 8, 8, -12], ![0, 0, 0, 0, 0, 0, 0, 0, 156, 19, 63, -19, -9, -9, -55], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 175, 63, -19, -9, -9, -55], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, -9, 1, 1, -5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 1, 1, 3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 82, -35, -14], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, -14], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![0, 4, 0, 2, -1, -1, -1, 2, 0, 0, 2, 0, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 10, -5, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_8_24_B2_15_30

def target_A1_1_1_4_8_24_B2_15_30 : Fin 17 → ℤ := ![1, -2, 2, -2, 1, 0, 0, 0, 0, 0, 0, 0, 1, -2, 2, -2, 1]

theorem target_A1_1_1_4_8_24_B2_15_30_dual : cert_A1_1_1_4_8_24_B2_15_30.G.mulVec target_A1_1_1_4_8_24_B2_15_30 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_8_24_B2_15_30_first : target_A1_1_1_4_8_24_B2_15_30 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_8_24_B2_15_30_isotropic : matBilin ℤ cert_A1_1_1_4_8_24_B2_15_30.G target_A1_1_1_4_8_24_B2_15_30 target_A1_1_1_4_8_24_B2_15_30 = 0 := by decide +kernel

theorem target_A1_1_1_4_8_24_B2_15_30_pair_two : matBilin ℤ cert_A1_1_1_4_8_24_B2_15_30.G cert_A1_1_1_4_8_24_B2_15_30.uVec target_A1_1_1_4_8_24_B2_15_30 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
