import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.36_B2.40.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_36_B2_40 : ℕ := 74437440

private def shortC_A1_1_1_4_36_B2_40 : Fin 15 → ℕ := ![37218720, 37218720, 18609360, 18609360, 37218720, 7443744, 354464, 110770, 211470, 178080, 61215, 21945, 140448, 1063392, 42535680]

private def shortU_A1_1_1_4_36_B2_40 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, -1, -1, 0, -1, -1, 0, 0, 0, -1, 0, -1, 0, 0], ![0, 0, 2, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0], ![0, 0, 0, 2, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0], ![0, 0, 0, 0, 2, -1, -1, 0, 0, -1, 0, -1, 0, -1, -1], ![0, 0, 0, 0, 0, 5, 2, 0, 0, 1, -1, 1, 1, -1, 1], ![0, 0, 0, 0, 0, 0, 21, -10, -10, -7, 2, -7, -2, 7, -7], ![0, 0, 0, 0, 0, 0, 0, 32, -10, -7, 2, -7, -2, 7, -7], ![0, 0, 0, 0, 0, 0, 0, 0, 22, 9, 2, -7, -2, 7, -7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 3, 6, -3, -6, 6], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 7, 6, -7, 7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53, -14, 11, -11], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 7, -7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_36_B2_40 : Fin 15 → ℤ := ![0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_000 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      13 (by decide) 0 [-1, -1] = true := by
  decide +kernel

/-- Exact subtree with 33 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_001 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      12 (by decide) 73032960 [-1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_002 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 51175740 [-1, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_003 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 87231375 [0, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_004 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 0 [1, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 71 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_005 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      12 (by decide) 89886720 [0, 0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (89886720 / shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (89886720 / shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 89886720 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 51175740 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [-1, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_002
  · have hrem : 89886720 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 87231375 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [0, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_003
  · have hrem : 89886720 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [1, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_004

/-- Exact subtree with 105 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_006 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      13 (by decide) 96768672 [0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (96768672 / shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (96768672 / shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 96768672 - (shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 73032960 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        12 (by decide) r [-1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_001
  · have hrem : 96768672 - (shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 89886720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        12 (by decide) r [0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_005

/-- Exact subtree with 62 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_007 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      12 (by decide) 84268800 [-1, 1, -1] = true := by
  decide +kernel

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_008 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      12 (by decide) 61797120 [0, 1, -1] = true := by
  decide +kernel

/-- Exact subtree with 86 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_009 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      13 (by decide) 89324928 [1, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (89324928 / shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]) / shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (89324928 / shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]) / shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 89324928 - (shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs) = 84268800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        12 (by decide) r [-1, 1, -1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_007
  · have hrem : 89324928 - (shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs) = 61797120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        12 (by decide) r [0, 1, -1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_008

/-- Exact subtree with 206 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_010 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      14 (by decide) 106339200 [-1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (106339200 / shortC_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (106339200 / shortC_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 106339200 - (shortC_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        13 (by decide) r [-1, -1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_000
  · have hrem : 106339200 - (shortC_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 96768672 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        13 (by decide) r [0, -1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_006
  · have hrem : 106339200 - (shortC_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 89324928 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        13 (by decide) r [1, -1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_009

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_011 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 0 [-1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_012 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 87231375 [0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_013 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 51175740 [1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 71 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_014 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      12 (by decide) 89886720 [0, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (89886720 / shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (89886720 / shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 89886720 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [-1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_011
  · have hrem : 89886720 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 87231375 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_012
  · have hrem : 89886720 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 51175740 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_013

/-- Exact subtree with 33 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_015 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      12 (by decide) 73032960 [1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 105 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_016 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      13 (by decide) 96768672 [-1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (96768672 / shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (96768672 / shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 96768672 - (shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 89886720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        12 (by decide) r [0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_014
  · have hrem : 96768672 - (shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 73032960 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        12 (by decide) r [1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_015

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_017 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 59317335 [-1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 57 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_018 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 88394460 [0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 70 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_019 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      12 (by decide) 92695680 [-1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (92695680 / shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (92695680 / shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 92695680 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 59317335 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [-1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_017
  · have hrem : 92695680 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 88394460 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_018

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_020 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 87231375 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 32 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_021 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      10 (by decide) 86190720 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 29 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_022 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      9 (by decide) 84588000 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 9 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_023 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      8 (by decide) 46523400 [-1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_024 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      7 (by decide) 35446400 [-1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 64 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_025 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      5 (by decide) 148874880 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 65 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_026 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      6 (by decide) 148874880 [0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 5)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨5, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨5, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) := by omega
  subst w
  have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨5, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 148874880 := by decide +kernel
  exact (congrArg (fun r : ℕ =>
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      5 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_025

/-- Exact subtree with 66 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_027 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      7 (by decide) 148874880 [0, 0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 6)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨6, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨6, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) := by omega
  subst w
  have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 148874880 := by decide +kernel
  exact (congrArg (fun r : ℕ =>
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      6 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_026

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_028 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      7 (by decide) 35446400 [1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 83 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_029 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      8 (by decide) 148874880 [0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 7)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 35446400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        7 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_024
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 148874880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        7 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_027
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 35446400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        7 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_028

/-- Exact subtree with 9 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_030 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      8 (by decide) 46523400 [1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 102 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_031 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      9 (by decide) 148874880 [0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 8)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 46523400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        8 (by decide) r [-1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_023
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 148874880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        8 (by decide) r [0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_029
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 46523400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        8 (by decide) r [1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_030

/-- Exact subtree with 29 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_032 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      9 (by decide) 84588000 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 161 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_033 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      10 (by decide) 148874880 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 84588000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_022
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 148874880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_031
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 84588000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_032

/-- Exact subtree with 32 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_034 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      10 (by decide) 86190720 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 226 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_035 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 148874880 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 86190720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_021
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 148874880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_033
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 86190720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_034

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_036 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 87231375 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 317 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_037 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      12 (by decide) 148874880 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 87231375 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_020
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 148874880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_035
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 87231375 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_036

/-- Exact subtree with 57 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_038 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 88394460 [0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_039 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 59317335 [1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 70 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_040 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      12 (by decide) 92695680 [1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (92695680 / shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (92695680 / shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 92695680 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 88394460 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_038
  · have hrem : 92695680 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 59317335 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_039

/-- Exact subtree with 458 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_041 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      13 (by decide) 148874880 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 92695680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_019
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 148874880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_037
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 92695680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_040

/-- Exact subtree with 33 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_042 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      12 (by decide) 73032960 [-1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_043 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 51175740 [-1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_044 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 87231375 [0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_045 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 0 [1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 71 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_046 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      12 (by decide) 89886720 [0, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (89886720 / shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (89886720 / shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 89886720 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 51175740 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [-1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_043
  · have hrem : 89886720 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 87231375 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_044
  · have hrem : 89886720 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_045

/-- Exact subtree with 105 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_047 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      13 (by decide) 96768672 [1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (96768672 / shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (96768672 / shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 96768672 - (shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 73032960 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        12 (by decide) r [-1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_042
  · have hrem : 96768672 - (shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 89886720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        12 (by decide) r [0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_046

/-- Exact subtree with 669 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_048 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      14 (by decide) 148874880 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 96768672 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_016
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 148874880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_041
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 96768672 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_047

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_049 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      12 (by decide) 61797120 [0, -1, 1] = true := by
  decide +kernel

/-- Exact subtree with 62 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_050 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      12 (by decide) 84268800 [1, -1, 1] = true := by
  decide +kernel

/-- Exact subtree with 86 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_051 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      13 (by decide) 89324928 [-1, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (89324928 / shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]) / shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (89324928 / shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]) / shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 89324928 - (shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs) = 61797120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        12 (by decide) r [0, -1, 1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_049
  · have hrem : 89324928 - (shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs) = 84268800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        12 (by decide) r [1, -1, 1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_050

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_052 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 0 [-1, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_053 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 87231375 [0, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_054 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      11 (by decide) 51175740 [1, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 71 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_055 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      12 (by decide) 89886720 [0, 0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (89886720 / shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (89886720 / shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 89886720 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [-1, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_052
  · have hrem : 89886720 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 87231375 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [0, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_053
  · have hrem : 89886720 - (shortC_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 51175740 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        11 (by decide) r [1, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_054

/-- Exact subtree with 33 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_056 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      12 (by decide) 73032960 [1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 105 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_057 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      13 (by decide) 96768672 [0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (96768672 / shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (96768672 / shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 96768672 - (shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 89886720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        12 (by decide) r [0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_055
  · have hrem : 96768672 - (shortC_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 73032960 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        12 (by decide) r [1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_056

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_058 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      13 (by decide) 0 [1, 1] = true := by
  decide +kernel

/-- Exact subtree with 206 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_059 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      14 (by decide) 106339200 [1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (106339200 / shortC_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (106339200 / shortC_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 106339200 - (shortC_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 89324928 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        13 (by decide) r [-1, 1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_051
  · have hrem : 106339200 - (shortC_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 96768672 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        13 (by decide) r [0, 1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_057
  · have hrem : 106339200 - (shortC_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        13 (by decide) r [1, 1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_058

/-- Exact subtree with 1082 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_36_B2_40_060 :
    checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
      15 (by decide) 148874880 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (148874880 / shortC_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 106339200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_010
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 148874880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_048
  · have hrem : 148874880 - (shortC_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_36_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 106339200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 (List.ofFn shortV_A1_1_1_4_36_B2_40)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_36_B2_40_059

private theorem shortCheck_A1_1_1_4_36_B2_40 :
    checkShortVectors shortM_A1_1_1_4_36_B2_40 shortC_A1_1_1_4_36_B2_40 shortU_A1_1_1_4_36_B2_40 shortV_A1_1_1_4_36_B2_40 = true := by
  exact shortChunk_A1_1_1_4_36_B2_40_060

/-- Exact cusp certificate: 118 norm-two roots, 1082 DFS nodes. -/
def cert_A1_1_1_4_36_B2_40 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 8, 12, 16, 20, 25, 32, 41, 52, 64, 76, 88, 100, 113, 128, 145], ![4, 2, 4, 8, 12, 16, 20, 25, 32, 41, 52, 64, 76, 88, 100, 113, 128], ![8, 4, 2, 4, 8, 12, 16, 20, 25, 32, 41, 52, 64, 76, 88, 100, 113], ![12, 8, 4, 2, 4, 8, 12, 16, 20, 25, 32, 41, 52, 64, 76, 88, 100], ![16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 25, 32, 41, 52, 64, 76, 88], ![20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 25, 32, 41, 52, 64, 76], ![25, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 25, 32, 41, 52, 64], ![32, 25, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 25, 32, 41, 52], ![41, 32, 25, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 25, 32, 41], ![52, 41, 32, 25, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 25, 32], ![64, 52, 41, 32, 25, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 25], ![76, 64, 52, 41, 32, 25, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20], ![88, 76, 64, 52, 41, 32, 25, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16], ![100, 88, 76, 64, 52, 41, 32, 25, 20, 16, 12, 8, 4, 2, 4, 8, 12], ![113, 100, 88, 76, 64, 52, 41, 32, 25, 20, 16, 12, 8, 4, 2, 4, 8], ![128, 113, 100, 88, 76, 64, 52, 41, 32, 25, 20, 16, 12, 8, 4, 2, 4], ![145, 128, 113, 100, 88, 76, 64, 52, 41, 32, 25, 20, 16, 12, 8, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 0, -1, -4, -4, 0, 0, 2, 5, 0, 1, 12, 2, 11, 1, 2, -10], ![-1, 0, 2, 2, 0, -2, -1, 2, -2, 0, 4, -6, -4, -8, 1, 0, 11], ![-1, -1, -3, 11, 17, 5, 4, -13, -14, -1, -16, -29, 3, -18, -7, -8, 0], ![1, 2, 4, -12, -18, -5, -5, 13, 14, 1, 17, 28, -4, 16, 6, 8, 0], ![0, -2, -3, 3, 6, 3, 3, -5, -3, 1, -7, -3, 5, 3, 0, -2, 0], ![0, 2, 2, 0, -2, -2, -2, 2, 0, -1, 3, -4, -4, -8, -1, 0, 0], ![0, -1, -1, -3, -3, 1, 0, 1, 4, 1, 1, 11, 3, 11, 2, 2, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, -7, -10, -2, -2, 5, 9, 0, 6, 17, 0, 11, 2, 4, 0], ![0, -2, -4, 8, 12, 2, 4, -5, -10, 1, -6, -16, 2, -8, -1, -3, 0], ![0, 2, 4, -6, -9, -1, -4, 3, 7, -3, 1, 9, -3, 2, -2, 0, 0], ![0, -2, -4, 4, 6, 0, 4, 0, -4, 3, 3, -2, 3, 4, 4, 2, 0], ![0, 2, 3, -1, -2, 1, -3, -3, 0, -3, -7, -5, -3, -8, -6, -4, 0], ![0, -2, -2, -2, -2, -2, 2, 6, 4, 3, 11, 12, 1, 12, 7, 6, 0], ![0, 1, 1, 3, 4, 2, -1, -6, -5, -2, -10, -12, 0, -11, -6, -6, 0], ![0, 0, 0, -4, -6, -2, 0, 6, 6, 2, 10, 12, -1, 10, 5, 5, 0], ![0, 0, 0, 2, 3, 1, 0, -3, -3, -1, -5, -6, 1, -5, -2, -2, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![165, 150, 126, 87, 58, 39, 24, 24, 39, 59, 76, 88, 103, 128, 168, 223, 284], ![110, 100, 83, 56, 36, 24, 16, 17, 27, 41, 54, 64, 76, 95, 124, 163, 207], ![-55, -50, -43, -31, -21, -13, -7, -7, -12, -18, -21, -22, -26, -33, -44, -60, -77], ![418, 380, 318, 219, 145, 97, 61, 61, 98, 148, 187, 214, 253, 317, 417, 554, 705], ![-341, -310, -259, -179, -119, -79, -49, -49, -79, -118, -147, -167, -197, -247, -327, -436, -555], ![-440, -400, -334, -230, -152, -102, -65, -64, -102, -154, -193, -220, -260, -326, -431, -574, -730], ![297, 270, 225, 154, 101, 68, 44, 44, 71, 108, 136, 156, 185, 232, 306, 406, 515], ![319, 290, 242, 166, 110, 74, 47, 47, 75, 113, 142, 162, 192, 241, 318, 423, 537], ![231, 210, 175, 120, 79, 53, 34, 34, 55, 83, 104, 120, 143, 179, 236, 313, 397], ![-165, -150, -125, -86, -57, -38, -24, -24, -39, -59, -74, -85, -101, -126, -166, -221, -281], ![-253, -230, -192, -132, -87, -58, -37, -37, -59, -89, -111, -126, -149, -187, -248, -331, -420], ![66, 60, 50, 34, 22, 15, 10, 10, 16, 24, 30, 34, 40, 51, 68, 90, 114], ![253, 230, 192, 132, 87, 58, 37, 37, 59, 89, 112, 128, 151, 189, 250, 333, 423], ![-132, -120, -100, -68, -44, -30, -20, -20, -32, -48, -60, -69, -82, -103, -136, -180, -228], ![66, 60, 50, 34, 22, 15, 10, 10, 16, 24, 30, 35, 42, 52, 68, 91, 116], ![34, 31, 26, 18, 12, 8, 5, 5, 8, 12, 15, 17, 20, 25, 33, 44, 56]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, -1, -1, 0, -1, -1, 0, 0, 0, -1, 0, -1, 0, 0], ![-1, -1, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, -1, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, -1, -1, 0, 0, -1, 0, -1, 0, -1, -1], ![-1, -1, 1, 1, -1, 4, 2, 0, 0, 1, 0, 1, 1, 0, 1], ![0, -1, 0, 0, -1, 2, 4, -1, -1, 0, 1, 0, 1, 1, 0], ![0, 0, 0, 0, 0, 0, -1, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0, 2, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 1, 0, 0, 1, 2, 0, 1, 0, 0, 1], ![0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 1], ![0, -1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0], ![0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, -1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![34, 1, 0, -205, -270, -34, -27, 177, 271, 34, 202, 610, 32, 476, 102, 134, 24], ![31, 2, 0, -188, -246, -32, -26, 161, 248, 31, 184, 556, 29, 434, 94, 122, -18], ![26, 1, 0, -157, -206, -28, -22, 135, 209, 26, 154, 466, 24, 364, 80, 102, -36], ![18, 0, 0, -108, -142, -20, -14, 93, 146, 18, 107, 322, 17, 252, 55, 71, -32], ![12, 0, 1, -73, -95, -14, -9, 62, 97, 12, 72, 214, 12, 168, 36, 48, -28], ![8, 0, 2, -50, -64, -10, -6, 42, 64, 8, 48, 142, 8, 112, 25, 32, -24], ![5, 1, 1, -32, -40, -7, -4, 27, 40, 5, 30, 89, 5, 70, 17, 20, -30], ![5, 2, 0, -32, -40, -6, -7, 26, 40, 5, 29, 90, 4, 70, 17, 19, -45], ![8, 2, 1, -50, -64, -8, -13, 38, 65, 8, 46, 143, 6, 111, 26, 30, -58], ![12, 2, 2, -74, -96, -13, -18, 55, 98, 13, 71, 214, 11, 166, 38, 47, -69], ![15, 1, 2, -92, -120, -17, -21, 69, 122, 17, 90, 268, 15, 208, 47, 60, -68], ![17, 0, 2, -104, -136, -19, -23, 79, 138, 18, 102, 304, 18, 236, 53, 68, -56], ![20, 1, 2, -122, -161, -22, -27, 94, 161, 20, 120, 358, 22, 278, 62, 80, -44], ![25, 2, 2, -152, -202, -26, -34, 118, 200, 25, 149, 448, 26, 348, 77, 100, -32], ![33, 2, 2, -200, -265, -33, -44, 156, 264, 33, 196, 592, 33, 459, 101, 132, -30], ![44, 2, 2, -266, -352, -44, -57, 209, 352, 45, 262, 790, 44, 612, 134, 175, -37], ![56, 2, 2, -338, -448, -56, -70, 267, 449, 58, 334, 1005, 56, 780, 170, 222, -42]])
    · decide +kernel
    · decide +kernel
  M := 74437440
  M_pos := by decide +kernel
  c := ![37218720, 37218720, 18609360, 18609360, 37218720, 7443744, 354464, 110770, 211470, 178080, 61215, 21945, 140448, 1063392, 42535680]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, -1, -1, 0, -1, -1, 0, 0, 0, -1, 0, -1, 0, 0], ![0, 0, 2, 0, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0], ![0, 0, 0, 2, 0, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0], ![0, 0, 0, 0, 2, -1, -1, 0, 0, -1, 0, -1, 0, -1, -1], ![0, 0, 0, 0, 0, 5, 2, 0, 0, 1, -1, 1, 1, -1, 1], ![0, 0, 0, 0, 0, 0, 21, -10, -10, -7, 2, -7, -2, 7, -7], ![0, 0, 0, 0, 0, 0, 0, 32, -10, -7, 2, -7, -2, 7, -7], ![0, 0, 0, 0, 0, 0, 0, 0, 22, 9, 2, -7, -2, 7, -7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 3, 6, -3, -6, 6], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 7, 6, -7, 7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53, -14, 11, -11], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 7, -7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![2, 5, 3, 3, 2, -2, 6, 3, 4, -2, -1, 2, 1, -2, 2]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_36_B2_40

def target_A1_1_1_4_36_B2_40 : Fin 17 → ℤ := ![1, -2, 2, -2, 1, 0, -1, 2, -2, 2, -1, 0, 1, -2, 2, -2, 1]

theorem target_A1_1_1_4_36_B2_40_dual : cert_A1_1_1_4_36_B2_40.G.mulVec target_A1_1_1_4_36_B2_40 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_36_B2_40_first : target_A1_1_1_4_36_B2_40 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_36_B2_40_isotropic : matBilin ℤ cert_A1_1_1_4_36_B2_40.G target_A1_1_1_4_36_B2_40 target_A1_1_1_4_36_B2_40 = 0 := by decide +kernel

theorem target_A1_1_1_4_36_B2_40_pair_two : matBilin ℤ cert_A1_1_1_4_36_B2_40.G cert_A1_1_1_4_36_B2_40.uVec target_A1_1_1_4_36_B2_40 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
