import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.8.16_B2.15.30.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_8_16_B2_15_30 : ℕ := 4918342354380

private def shortC_A1_1_1_4_8_16_B2_15_30 : Fin 15 → ℕ := ![2459171177190, 819723725730, 1229585588595, 58551694695, 9007953030, 4203711414, 18216082794, 30360137990, 514578610, 458031510, 730374570, 3909652110, 4988176830, 2735451810, 2538499279680]

private def shortU_A1_1_1_4_8_16_B2_15_30 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, -1, 0, -1, -1, -1, 0, -1, -1, 0, 0, -1, 0, 0, -1], ![0, 3, 0, 1, -1, -1, 0, 1, -1, 0, 0, -1, 0, 0, -1], ![0, 0, 4, -2, 1, -2, 1, 1, -1, -1, -1, 0, 1, -1, 0], ![0, 0, 0, 14, -5, 4, -3, -7, -5, 3, -3, 4, -3, -3, -2], ![0, 0, 0, 0, 39, 15, -6, 14, 18, 6, 15, -6, 8, 15, 3], ![0, 0, 0, 0, 0, 45, 21, 3, -11, -21, 6, 8, -15, 6, 9], ![0, 0, 0, 0, 0, 0, 18, -6, -8, -3, 3, -1, 0, 3, -3], ![0, 0, 0, 0, 0, 0, 0, 18, 8, 3, 6, 1, 3, 6, -6], ![0, 0, 0, 0, 0, 0, 0, 0, 118, -57, -6, -19, -39, -6, -48], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 91, -37, -9, -34, -37, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74, 18, -23, -17, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 10, 9, 12], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, -13, -6], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, -8], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_8_16_B2_15_30 : Fin 15 → ℤ := ![0, 0, 8, 4, 12, 6, 0, 0, 2, 0, 0, 0, 0, 0, 0]

/-- Exact subtree with 46 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_000 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 5352313738590 [-1, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 24 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_001 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 4050399585960 [0, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 71 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_002 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      13 (by decide) 5851131421590 [-1, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (5851131421590 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (5851131421590 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 5851131421590 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs) = 5352313738590 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [-1, -1, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_000
  · have hrem : 5851131421590 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs) = 4050399585960 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [0, -1, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_001

/-- Exact subtree with 26 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_003 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 4484370970170 [-1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 53 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_004 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      11 (by decide) 6380552243520 [0, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 26 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_005 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      11 (by decide) 5051270526120 [1, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 80 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_006 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 6943542147360 [0, 0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (6943542147360 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (6943542147360 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 6943542147360 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 6380552243520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        11 (by decide) r [0, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_004
  · have hrem : 6943542147360 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 5051270526120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        11 (by decide) r [1, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_005

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_007 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 1012599896490 [1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 112 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_008 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      13 (by decide) 7123116513240 [0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (7123116513240 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (7123116513240 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 7123116513240 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 4484370970170 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [-1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_003
  · have hrem : 7123116513240 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 6943542147360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_006
  · have hrem : 7123116513240 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 1012599896490 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_007

/-- Exact subtree with 16 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_009 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      13 (by decide) 3137563226070 [1, -1] = true := by
  decide +kernel

/-- Exact subtree with 200 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_010 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      14 (by decide) 7298185429080 [-1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (7298185429080 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (7298185429080 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 7298185429080 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 5851131421590 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        13 (by decide) r [-1, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_002
  · have hrem : 7298185429080 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 7123116513240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        13 (by decide) r [0, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_008
  · have hrem : 7298185429080 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 3137563226070 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        13 (by decide) r [1, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_009

/-- Exact subtree with 50 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_011 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 5930942250870 [-1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 49 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_012 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      11 (by decide) 6048231814170 [0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 16 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_013 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      11 (by decide) 3921381066330 [1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 66 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_014 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 6364913635080 [0, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (6364913635080 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (6364913635080 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 6364913635080 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 6048231814170 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        11 (by decide) r [0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_012
  · have hrem : 6364913635080 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 3921381066330 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        11 (by decide) r [1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_013

/-- Exact subtree with 117 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_015 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      13 (by decide) 7207915519350 [-1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (7207915519350 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (7207915519350 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 7207915519350 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 5930942250870 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [-1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_011
  · have hrem : 7207915519350 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 6364913635080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_014

/-- Exact subtree with 52 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_016 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 5641627994730 [-1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 28 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_017 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      11 (by decide) 5317126869600 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 27 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_018 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      10 (by decide) 5837153563440 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 28 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_019 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      9 (by decide) 6043725774450 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 42 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_020 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      9 (by decide) 9836684708760 [0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 28 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_021 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      9 (by decide) 6043725774450 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 99 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_022 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      10 (by decide) 9836684708760 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (9836684708760 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (9836684708760 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 6043725774450 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_019
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 9836684708760 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_020
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 6043725774450 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_021

/-- Exact subtree with 27 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_023 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      10 (by decide) 5837153563440 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 154 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_024 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      11 (by decide) 9836684708760 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (9836684708760 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (9836684708760 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 5837153563440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_018
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 9836684708760 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_022
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 5837153563440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_023

/-- Exact subtree with 28 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_025 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      11 (by decide) 5317126869600 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 211 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_026 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 9836684708760 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (9836684708760 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (9836684708760 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 5317126869600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_017
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 9836684708760 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_024
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 5317126869600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_025

/-- Exact subtree with 52 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_027 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 5641627994730 [1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 316 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_028 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      13 (by decide) 9836684708760 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (9836684708760 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (9836684708760 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 5641627994730 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_016
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 9836684708760 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_026
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 5641627994730 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_027

/-- Exact subtree with 16 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_029 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      11 (by decide) 3921381066330 [-1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 49 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_030 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      11 (by decide) 6048231814170 [0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 66 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_031 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 6364913635080 [0, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (6364913635080 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (6364913635080 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 6364913635080 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 3921381066330 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        11 (by decide) r [-1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_029
  · have hrem : 6364913635080 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 6048231814170 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        11 (by decide) r [0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_030

/-- Exact subtree with 50 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_032 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 5930942250870 [1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 117 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_033 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      13 (by decide) 7207915519350 [1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (7207915519350 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (7207915519350 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 7207915519350 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 6364913635080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_031
  · have hrem : 7207915519350 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 5930942250870 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_032

/-- Exact subtree with 551 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_034 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      14 (by decide) 9836684708760 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (9836684708760 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (9836684708760 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 7207915519350 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_015
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 9836684708760 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_028
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 7207915519350 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_033

/-- Exact subtree with 16 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_035 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      13 (by decide) 3137563226070 [-1, 1] = true := by
  decide +kernel

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_036 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 1012599896490 [-1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 26 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_037 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      11 (by decide) 5051270526120 [-1, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 53 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_038 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      11 (by decide) 6380552243520 [0, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 80 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_039 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 6943542147360 [0, 0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (6943542147360 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (6943542147360 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 6943542147360 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 5051270526120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        11 (by decide) r [-1, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_037
  · have hrem : 6943542147360 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 6380552243520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        11 (by decide) r [0, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_038

/-- Exact subtree with 26 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_040 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 4484370970170 [1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 112 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_041 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      13 (by decide) 7123116513240 [0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (7123116513240 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (7123116513240 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 7123116513240 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 1012599896490 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [-1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_036
  · have hrem : 7123116513240 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 6943542147360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_039
  · have hrem : 7123116513240 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 4484370970170 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_040

/-- Exact subtree with 24 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_042 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 4050399585960 [0, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 46 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_043 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      12 (by decide) 5352313738590 [1, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 71 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_044 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      13 (by decide) 5851131421590 [1, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (5851131421590 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (5851131421590 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 5851131421590 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs) = 4050399585960 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [0, 1, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_042
  · have hrem : 5851131421590 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs) = 5352313738590 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        12 (by decide) r [1, 1, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_043

/-- Exact subtree with 200 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_045 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      14 (by decide) 7298185429080 [1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (7298185429080 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (7298185429080 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 7298185429080 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 3137563226070 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        13 (by decide) r [-1, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_035
  · have hrem : 7298185429080 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 7123116513240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        13 (by decide) r [0, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_041
  · have hrem : 7298185429080 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 5851131421590 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        13 (by decide) r [1, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_044

/-- Exact subtree with 952 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_15_30_046 :
    checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
      15 (by decide) 9836684708760 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (9836684708760 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (9836684708760 / shortC_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 7298185429080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_010
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 9836684708760 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_034
  · have hrem : 9836684708760 - (shortC_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 7298185429080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 (List.ofFn shortV_A1_1_1_4_8_16_B2_15_30)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_15_30_045

private theorem shortCheck_A1_1_1_4_8_16_B2_15_30 :
    checkShortVectors shortM_A1_1_1_4_8_16_B2_15_30 shortC_A1_1_1_4_8_16_B2_15_30 shortU_A1_1_1_4_8_16_B2_15_30 shortV_A1_1_1_4_8_16_B2_15_30 = true := by
  exact shortChunk_A1_1_1_4_8_16_B2_15_30_046

/-- Exact cusp certificate: 58 norm-two roots, 952 DFS nodes. -/
def cert_A1_1_1_4_8_16_B2_15_30 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 17, 20, 24, 28, 31, 32, 34], ![4, 2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 17, 20, 24, 28, 31, 32], ![7, 4, 2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 17, 20, 24, 28, 31], ![8, 7, 4, 2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 17, 20, 24, 28], ![8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 17, 20, 24], ![8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 17, 20], ![9, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 17], ![12, 9, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 9, 12, 15, 16], ![15, 12, 9, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 9, 12, 15], ![16, 15, 12, 9, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 9, 12], ![17, 16, 15, 12, 9, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 9], ![20, 17, 16, 15, 12, 9, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8], ![24, 20, 17, 16, 15, 12, 9, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8], ![28, 24, 20, 17, 16, 15, 12, 9, 8, 8, 8, 7, 4, 2, 4, 7, 8], ![31, 28, 24, 20, 17, 16, 15, 12, 9, 8, 8, 8, 7, 4, 2, 4, 7], ![32, 31, 28, 24, 20, 17, 16, 15, 12, 9, 8, 8, 8, 7, 4, 2, 4], ![34, 32, 31, 28, 24, 20, 17, 16, 15, 12, 9, 8, 8, 8, 7, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, -2, 6, 3, 3, 2, -3, -2, 0, -3, -1, 3, -4, -1, 1, -2, 2], ![-1, 3, -8, -4, -4, -3, 3, 2, 0, 4, 2, -4, 5, 2, -2, 2, -2], ![0, -2, 4, 2, 2, 2, -1, -1, 0, -2, -1, 2, -2, -1, 1, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -2, 6, 1, 4, 2, -2, -3, 0, -1, 1, 2, -4, 0, 0, -2, 0], ![0, 2, -7, 0, -4, -2, 2, 4, -1, 0, -2, -2, 5, 0, 0, 3, 0], ![0, -2, 8, 0, 3, 2, -2, -3, 2, 0, 2, 2, -6, 0, 0, -4, 0], ![0, 1, -7, 0, -1, -2, 2, 2, -2, 0, -2, -2, 7, 0, 0, 5, 0], ![0, 0, 6, 0, 0, 1, -2, -1, 1, -1, 2, 1, -8, -1, 0, -6, 0], ![0, 0, -5, 0, 0, 0, 1, 0, 0, 2, -2, 0, 7, 2, 0, 6, 0], ![0, 0, 4, 0, 0, 0, 0, 1, 0, -3, 2, 0, -6, -2, 1, -6, 0], ![0, 0, -3, 0, 0, 0, 0, -2, 0, 3, -2, 0, 5, 2, -2, 6, 0], ![0, 0, 2, 0, 0, 0, 0, 2, 0, -2, 1, 0, -4, -2, 3, -6, 0], ![0, 0, -2, 0, 0, 0, 0, -2, 0, 2, 0, 0, 3, 2, -4, 5, 0], ![0, 0, 2, 0, 0, 0, 0, 2, 0, -2, -1, 1, -2, -2, 4, -4, 0], ![0, 0, -2, 0, 0, 0, 0, -2, 0, 2, 2, -2, 2, 2, -4, 3, 0], ![0, 0, 1, 0, 0, 0, 0, 1, 0, -1, -1, 1, -1, -1, 2, -1, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![5, 8, 6, 3, 5, 8, 10, 13, 14, 13, 16, 21, 23, 26, 30, 32, 37], ![2, 3, 2, 1, 2, 3, 3, 3, 3, 3, 5, 7, 7, 8, 10, 11, 13], ![-2, -4, -4, -2, -1, -2, -4, -6, -6, -4, -3, -4, -5, -6, -6, -4, -4], ![3, 5, 4, 2, 3, 5, 7, 9, 9, 8, 9, 12, 14, 15, 16, 17, 20], ![3, 6, 6, 3, 3, 5, 7, 10, 11, 9, 9, 12, 14, 16, 18, 17, 18], ![2, 3, 2, 1, 2, 3, 3, 3, 3, 4, 7, 9, 9, 9, 10, 12, 15], ![3, 5, 4, 2, 3, 5, 6, 7, 7, 6, 7, 10, 12, 13, 14, 15, 18], ![-2, -3, -2, -1, -2, -2, -1, -1, -1, -1, -3, -5, -5, -5, -6, -7, -9], ![2, 3, 2, 1, 2, 3, 3, 3, 3, 3, 5, 8, 9, 9, 10, 12, 15], ![-1, -2, -2, -1, -1, -2, -3, -4, -4, -3, -3, -4, -4, -4, -4, -3, -3], ![-1, -2, -2, -1, -1, -2, -3, -4, -4, -3, -3, -4, -4, -4, -5, -5, -5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0], ![1, 1, 0, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1], ![-1, -2, -2, -1, -1, -2, -3, -4, -4, -3, -3, -4, -5, -6, -6, -5, -5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2], ![6, 9, 7, 3, 4, 7, 9, 11, 11, 10, 13, 18, 20, 21, 23, 25, 30]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, -1, 0, -1, -1, -1, 0, -1, -1, 0, 0, -1, 0, 0, -1], ![-1, 2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 4, -2, 1, -2, 1, 1, -1, -1, -1, 0, 1, -1, 0], ![-1, 1, -2, 4, -1, 2, -1, -1, 0, 1, 0, 1, -1, 0, 0], ![-1, 0, 1, -1, 4, 1, 0, 2, 2, 0, 1, 0, 1, 1, 1], ![-1, 0, -2, 2, 1, 4, 0, 0, 1, 0, 1, 1, -1, 1, 1], ![0, 0, 1, -1, 0, 0, 2, 0, -1, -1, 0, 0, 0, 0, 0], ![-1, 1, 1, -1, 2, 0, 0, 4, 2, 0, 1, 0, 1, 1, 0], ![-1, 0, -1, 0, 2, 1, -1, 2, 4, 0, 1, 0, 0, 1, 0], ![0, 0, -1, 1, 0, 0, -1, 0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 1, 1, 0, 1, 1, 0, 2, 0, 0, 1, 0], ![-1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1], ![0, 0, 1, -1, 1, -1, 0, 1, 0, 0, 0, 0, 2, 0, 0], ![0, 0, -1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 2, 0], ![-1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![6, -12, 30, 12, 19, 15, -9, -12, 1, -10, 0, 14, -18, -2, 2, -6, 3], ![9, -17, 45, 20, 27, 20, -17, -18, 2, -17, 0, 20, -27, -2, 2, -10, 8], ![7, -12, 35, 16, 21, 13, -15, -14, 1, -15, 0, 15, -21, -1, 1, -9, 8], ![3, -5, 15, 8, 8, 5, -8, -6, 1, -7, 0, 6, -9, 0, 0, -4, 6], ![4, -8, 20, 8, 11, 8, -9, -9, 2, -7, 1, 9, -12, -1, 1, -4, 7], ![7, -13, 34, 12, 21, 14, -14, -16, 0, -13, 2, 16, -21, -2, 2, -7, 8], ![9, -16, 43, 18, 25, 19, -19, -19, -1, -18, 1, 20, -27, -1, 2, -9, 10], ![11, -21, 54, 24, 30, 23, -24, -22, 1, -22, 0, 24, -32, 0, 2, -11, 14], ![11, -22, 55, 23, 32, 20, -24, -22, 0, -23, 0, 23, -31, -1, 1, -11, 15], ![10, -20, 50, 20, 29, 17, -23, -20, -2, -21, 0, 20, -29, -2, 0, -10, 14], ![13, -26, 65, 26, 37, 25, -30, -26, -1, -26, 1, 27, -39, -2, 1, -13, 17], ![18, -35, 90, 36, 52, 35, -40, -36, -1, -38, 2, 38, -54, -2, 2, -18, 22], ![20, -38, 100, 41, 57, 38, -45, -40, -2, -44, 1, 41, -60, -1, 2, -20, 25], ![21, -41, 105, 44, 59, 40, -48, -42, -1, -45, 0, 42, -63, 0, 2, -21, 28], ![23, -46, 115, 46, 66, 43, -51, -46, -1, -48, 0, 47, -69, -1, 2, -23, 30], ![25, -50, 125, 48, 73, 47, -54, -50, -3, -52, 0, 52, -75, -2, 2, -25, 30], ![30, -60, 150, 60, 87, 59, -65, -60, -3, -62, 0, 62, -90, -2, 2, -30, 35]])
    · decide +kernel
    · decide +kernel
  M := 4918342354380
  M_pos := by decide +kernel
  c := ![2459171177190, 819723725730, 1229585588595, 58551694695, 9007953030, 4203711414, 18216082794, 30360137990, 514578610, 458031510, 730374570, 3909652110, 4988176830, 2735451810, 2538499279680]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, -1, 0, -1, -1, -1, 0, -1, -1, 0, 0, -1, 0, 0, -1], ![0, 3, 0, 1, -1, -1, 0, 1, -1, 0, 0, -1, 0, 0, -1], ![0, 0, 4, -2, 1, -2, 1, 1, -1, -1, -1, 0, 1, -1, 0], ![0, 0, 0, 14, -5, 4, -3, -7, -5, 3, -3, 4, -3, -3, -2], ![0, 0, 0, 0, 39, 15, -6, 14, 18, 6, 15, -6, 8, 15, 3], ![0, 0, 0, 0, 0, 45, 21, 3, -11, -21, 6, 8, -15, 6, 9], ![0, 0, 0, 0, 0, 0, 18, -6, -8, -3, 3, -1, 0, 3, -3], ![0, 0, 0, 0, 0, 0, 0, 18, 8, 3, 6, 1, 3, 6, -6], ![0, 0, 0, 0, 0, 0, 0, 0, 118, -57, -6, -19, -39, -6, -48], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 91, -37, -9, -34, -37, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74, 18, -23, -17, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 10, 9, 12], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, -13, -6], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, -8], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![6, 3, 6, 3, 3, 3, 1, -3, 3, 2, 0, 0, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 8, 4, 12, 6, 0, 0, 2, 0, 0, 0, 0, 0, 0]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_8_16_B2_15_30

def target_A1_1_1_4_8_16_B2_15_30 : Fin 17 → ℤ := ![1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1]

theorem target_A1_1_1_4_8_16_B2_15_30_dual : cert_A1_1_1_4_8_16_B2_15_30.G.mulVec target_A1_1_1_4_8_16_B2_15_30 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_8_16_B2_15_30_first : target_A1_1_1_4_8_16_B2_15_30 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_8_16_B2_15_30_isotropic : matBilin ℤ cert_A1_1_1_4_8_16_B2_15_30.G target_A1_1_1_4_8_16_B2_15_30 target_A1_1_1_4_8_16_B2_15_30 = 0 := by decide +kernel

theorem target_A1_1_1_4_8_16_B2_15_30_pair_two : matBilin ℤ cert_A1_1_1_4_8_16_B2_15_30.G cert_A1_1_1_4_8_16_B2_15_30.uVec target_A1_1_1_4_8_16_B2_15_30 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
