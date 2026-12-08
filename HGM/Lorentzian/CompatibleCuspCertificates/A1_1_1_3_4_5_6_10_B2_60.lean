import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.3.4.5.6.10_B2.60.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_3_4_5_6_10_B2_60 : ℕ := 5457028558619317680

private def shortC_A1_1_1_3_4_5_6_10_B2_60 : Fin 15 → ℕ := ![2728514279309658840, 2728514279309658840, 389787754187094120, 11811750126881640, 1476468765860205, 235379078615395, 62470276788920, 75621914007640, 42324201208520, 9740832310440, 7130667535992, 6818643473928, 2194750868170575, 1023192854741122065, 5457028558619317680]

private def shortU_A1_1_1_3_4_5_6_10_B2_60 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, 0, -1, -1, 0, -1, 0, -1, 0, -1, -1, -1, -1, -1, -1], ![0, 2, 0, -1, -1, -1, -1, 0, 0, -1, 0, -1, 0, -1, -1], ![0, 0, 7, 3, 0, -1, 2, -3, 0, 3, -3, -3, -1, -3, -3], ![0, 0, 0, 33, 7, -11, 15, -12, 14, -9, 2, 9, 10, 9, 9], ![0, 0, 0, 0, 112, 55, 42, 39, -7, -45, -34, 45, -5, -54, -21], ![0, 0, 0, 0, 0, 207, -70, -65, -63, 75, 94, 37, -29, 90, 35], ![0, 0, 0, 0, 0, 0, 422, -170, 90, 21, -200, -158, 163, 108, -4], ![0, 0, 0, 0, 0, 0, 0, 342, -119, 134, 30, 87, -35, 26, -126], ![0, 0, 0, 0, 0, 0, 0, 0, 377, -140, 132, 75, 131, -68, -144], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 743, -302, 154, 83, -210, -356], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1030, 513, -288, 111, -385], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 777, -382, -121, -35], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 2, 7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_3_4_5_6_10_B2_60 : Fin 15 → ℤ := ![0, 0, 3, 5, 4, 0, 3, 1, 0, 1, -2, 2, 0, -2, -2]

/-- Exact subtree with 63 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_000 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      14 (by decide) 5457028558619317680 [-1] = true := by
  decide +kernel

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_001 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      12 (by decide) 4284153694668962400 [-1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 37 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_002 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      12 (by decide) 6812506694801464800 [0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 26 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_003 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      12 (by decide) 4846009916920629600 [1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 79 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_004 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      13 (by decide) 6821285698274147100 [-1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (6821285698274147100 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (6821285698274147100 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 6821285698274147100 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 4284153694668962400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        12 (by decide) r [-1, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_001
  · have hrem : 6821285698274147100 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 6812506694801464800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        12 (by decide) r [0, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_002
  · have hrem : 6821285698274147100 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 4846009916920629600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        12 (by decide) r [1, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_003

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_005 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      12 (by decide) 1924357561211960160 [-2, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 38 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_006 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      11 (by decide) 7602753380212350360 [-1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 42 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_007 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      11 (by decide) 7671628497942497088 [0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 81 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_008 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      12 (by decide) 8666632228231966560 [-1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (8666632228231966560 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (8666632228231966560 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 8666632228231966560 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 7602753380212350360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        11 (by decide) r [-1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_006
  · have hrem : 8666632228231966560 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 7671628497942497088 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        11 (by decide) r [0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_007

/-- Exact subtree with 30 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_009 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      11 (by decide) 6797444311367557848 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_010 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      10 (by decide) 3349131928304722560 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 10 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_011 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      9 (by decide) 5536640381092543800 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 44 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_012 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      9 (by decide) 10914057117238635360 [0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 10 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_013 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      9 (by decide) 5536640381092543800 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 65 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_014 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      10 (by decide) 10914057117238635360 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (10914057117238635360 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (10914057117238635360 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 5536640381092543800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_011
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 10914057117238635360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_012
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 5536640381092543800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_013

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_015 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      10 (by decide) 3349131928304722560 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 78 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_016 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      11 (by decide) 10914057117238635360 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (10914057117238635360 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (10914057117238635360 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 3349131928304722560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_010
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 10914057117238635360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_014
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 3349131928304722560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_015

/-- Exact subtree with 30 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_017 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      11 (by decide) 6797444311367557848 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 139 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_018 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      12 (by decide) 10914057117238635360 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (10914057117238635360 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (10914057117238635360 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 6797444311367557848 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_009
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 10914057117238635360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_016
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 6797444311367557848 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_017

/-- Exact subtree with 42 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_019 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      11 (by decide) 7671628497942497088 [0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 38 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_020 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      11 (by decide) 7602753380212350360 [1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 81 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_021 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      12 (by decide) 8666632228231966560 [1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (8666632228231966560 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (8666632228231966560 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 8666632228231966560 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 7671628497942497088 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        11 (by decide) r [0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_019
  · have hrem : 8666632228231966560 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 7602753380212350360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        11 (by decide) r [1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_020

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_022 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      12 (by decide) 1924357561211960160 [2, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 314 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_023 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      13 (by decide) 10914057117238635360 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (10914057117238635360 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (10914057117238635360 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 1924357561211960160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        12 (by decide) r [-2, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_005
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 8666632228231966560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_008
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 10914057117238635360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_018
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 8666632228231966560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_021
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 1924357561211960160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        12 (by decide) r [2, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_022

/-- Exact subtree with 26 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_024 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      12 (by decide) 4846009916920629600 [-1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 37 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_025 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      12 (by decide) 6812506694801464800 [0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_026 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      12 (by decide) 4284153694668962400 [1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 79 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_027 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      13 (by decide) 6821285698274147100 [1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (6821285698274147100 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (6821285698274147100 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 6821285698274147100 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 4846009916920629600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        12 (by decide) r [-1, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_024
  · have hrem : 6821285698274147100 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 6812506694801464800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        12 (by decide) r [0, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_025
  · have hrem : 6821285698274147100 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 4284153694668962400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        12 (by decide) r [1, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_026

/-- Exact subtree with 473 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_028 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      14 (by decide) 10914057117238635360 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (10914057117238635360 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (10914057117238635360 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 6821285698274147100 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_004
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 10914057117238635360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_023
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 6821285698274147100 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_027

/-- Exact subtree with 63 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_029 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      14 (by decide) 5457028558619317680 [1] = true := by
  decide +kernel

/-- Exact subtree with 600 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_5_6_10_B2_60_030 :
    checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
      15 (by decide) 10914057117238635360 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (10914057117238635360 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (10914057117238635360 / shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 5457028558619317680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_000
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 10914057117238635360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_028
  · have hrem : 10914057117238635360 - (shortC_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_5_6_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 5457028558619317680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 (List.ofFn shortV_A1_1_1_3_4_5_6_10_B2_60)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_3_4_5_6_10_B2_60_029

private theorem shortCheck_A1_1_1_3_4_5_6_10_B2_60 :
    checkShortVectors shortM_A1_1_1_3_4_5_6_10_B2_60 shortC_A1_1_1_3_4_5_6_10_B2_60 shortU_A1_1_1_3_4_5_6_10_B2_60 shortV_A1_1_1_3_4_5_6_10_B2_60 = true := by
  exact shortChunk_A1_1_1_3_4_5_6_10_B2_60_030

/-- Exact cusp certificate: 26 norm-two roots, 600 DFS nodes. -/
def cert_A1_1_1_3_4_5_6_10_B2_60 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 12, 15, 16, 16], ![4, 2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 12, 15, 16], ![7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 12, 15], ![8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 12], ![8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9], ![8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8], ![8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 8], ![8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 8, 8], ![8, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 8], ![8, 8, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8], ![8, 8, 8, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8], ![8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8], ![9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8], ![12, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8], ![15, 12, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7], ![16, 15, 12, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 4, 2, 4], ![16, 16, 15, 12, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 5, -3, 3, -2, -2, -4, 3, -3, 5, -5, 1, 1, 0, -9, 2, 2], ![-1, -6, 4, -4, 2, 3, 5, -4, 4, -6, 5, -1, -1, 0, 10, -2, -2], ![0, 3, -2, 2, -1, -2, -3, 2, -2, 3, -2, 0, 0, 0, -5, 1, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 5, -4, 1, -3, -2, -3, 2, -2, 5, -6, 4, 4, 1, -9, 4, 0], ![0, -6, 5, 0, 3, 1, 3, -3, 2, -6, 8, -5, -6, -2, 11, -6, 0], ![0, 6, -6, 0, -2, 0, -3, 4, -2, 7, -9, 6, 8, 3, -12, 7, 0], ![0, -6, 6, 0, 1, 0, 4, -4, 2, -8, 10, -7, -9, -4, 13, -8, 0], ![0, 5, -6, 0, 0, 0, -4, 4, -1, 8, -10, 8, 10, 5, -12, 9, 0], ![0, -4, 5, 0, 0, 0, 4, -4, 0, -8, 10, -8, -10, -6, 12, -9, 0], ![0, 3, -4, 0, 0, 0, -3, 3, 1, 7, -9, 8, 10, 6, -11, 8, 0], ![0, -2, 3, 0, 0, 0, 2, -2, -1, -6, 8, -7, -9, -6, 10, -8, 0], ![0, 1, -2, 0, 0, 0, -1, 1, 1, 4, -6, 6, 8, 5, -8, 7, 0], ![0, 0, 1, 0, 0, 0, 0, 0, -1, -2, 4, -5, -6, -4, 6, -6, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -3, 3, 3, 3, -4, 4, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -2, 2, -2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-2, -4, -4, -2, -2, -4, -4, -2, -1, -1, -1, -1, -1, -2, -3, -2, -1], ![-1, -2, -2, -1, -1, -2, -2, -1, -1, -1, 0, 1, 1, 0, 0, 1, 1], ![-3, -6, -6, -3, -2, -4, -5, -4, -4, -5, -5, -4, -4, -6, -7, -6, -6], ![-3, -4, -2, -1, -3, -4, -4, -4, -3, -2, -3, -5, -6, -6, -5, -5, -7], ![1, 0, -2, -1, 1, 1, 0, 0, 0, -1, 0, 2, 2, 1, 0, 1, 3], ![-1, -1, 0, 0, -1, -1, 0, 0, 0, 1, 0, -2, -2, -1, 0, 0, -1], ![-1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1], ![-3, -5, -4, -2, -3, -5, -5, -4, -4, -4, -4, -5, -6, -7, -7, -6, -7], ![2, 3, 2, 1, 2, 3, 3, 3, 3, 3, 3, 3, 4, 5, 5, 6, 7], ![2, 3, 2, 1, 2, 3, 3, 3, 3, 3, 4, 5, 5, 5, 5, 6, 8], ![2, 3, 2, 1, 2, 3, 3, 3, 3, 3, 4, 4, 3, 4, 5, 5, 6], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0], ![2, 3, 2, 1, 2, 3, 3, 3, 3, 3, 3, 3, 4, 5, 4, 3, 5], ![1, 1, 0, 0, 1, 1, 1, 2, 2, 1, 1, 2, 3, 3, 2, 2, 3], ![-1, -2, -2, -1, -1, -2, -2, -1, -1, -2, -2, -1, -1, -2, -2, -1, -1], ![6, 9, 7, 3, 4, 7, 8, 8, 8, 8, 8, 8, 9, 11, 11, 10, 12]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, -1, 0, -1, 0, -1, 0, -1, -1, -1, -1, -1, -1], ![0, 2, 0, -1, -1, -1, -1, 0, 0, -1, 0, -1, 0, -1, -1], ![-1, 0, 4, 2, 0, 0, 1, -1, 0, 2, -1, -1, 0, -1, -1], ![-1, -1, 2, 4, 1, 0, 2, -1, 1, 1, 0, 1, 1, 1, 1], ![0, -1, 0, 1, 4, 2, 2, 1, 0, -1, -1, 2, 0, -1, 0], ![-1, -1, 0, 0, 2, 4, 0, 1, -1, 1, 1, 2, 0, 1, 1], ![0, -1, 1, 2, 2, 0, 4, -1, 1, 0, -2, 0, 1, 0, 0], ![-1, 0, -1, -1, 1, 1, -1, 4, -1, 0, 1, 2, 0, 0, 0], ![0, 0, 0, 1, 0, -1, 1, -1, 2, -1, 0, 0, 1, 0, 0], ![-1, -1, 2, 1, -1, 1, 0, 0, -1, 4, 0, 0, 0, 1, 0], ![-1, 0, -1, 0, -1, 1, -2, 1, 0, 0, 4, 2, 0, 2, 1], ![-1, -1, -1, 1, 2, 2, 0, 2, 0, 0, 2, 4, 0, 1, 1], ![-1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 2, 1, 1], ![-1, -1, -1, 1, -1, 1, 0, 0, 0, 1, 2, 1, 1, 4, 2], ![-1, -1, -1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 2, 4]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![6, 24, -18, 12, -11, -14, -18, 13, -15, 26, -23, 13, 11, 2, -41, 14, 3], ![9, 36, -27, 20, -16, -18, -26, 20, -21, 38, -35, 18, 17, 2, -64, 20, 8], ![7, 28, -21, 16, -13, -12, -19, 15, -15, 29, -28, 14, 14, 1, -51, 15, 8], ![3, 12, -9, 8, -5, -4, -8, 7, -6, 12, -12, 5, 6, 0, -23, 6, 6], ![4, 17, -12, 8, -7, -6, -12, 10, -8, 16, -17, 6, 8, 0, -30, 9, 7], ![7, 30, -20, 12, -15, -14, -22, 14, -14, 28, -30, 13, 13, 0, -51, 16, 8], ![8, 34, -22, 15, -17, -18, -27, 14, -17, 33, -34, 16, 14, 0, -59, 17, 8], ![8, 34, -22, 16, -17, -17, -27, 15, -18, 34, -34, 15, 14, 0, -61, 15, 8], ![8, 33, -22, 16, -18, -16, -26, 17, -17, 34, -34, 14, 14, 1, -61, 15, 8], ![8, 32, -23, 16, -17, -16, -26, 18, -17, 34, -34, 14, 14, 2, -59, 18, 8], ![8, 32, -24, 16, -16, -16, -25, 17, -18, 34, -34, 14, 14, 2, -58, 20, 8], ![8, 32, -24, 16, -16, -16, -24, 16, -17, 34, -34, 15, 14, 2, -58, 19, 8], ![9, 36, -27, 19, -18, -18, -27, 18, -18, 37, -37, 18, 16, 1, -66, 20, 10], ![11, 44, -33, 24, -22, -21, -33, 22, -21, 44, -44, 21, 21, 0, -82, 24, 14], ![11, 45, -33, 23, -23, -20, -34, 22, -20, 44, -45, 19, 21, 0, -83, 23, 15], ![10, 42, -29, 20, -22, -19, -33, 20, -19, 40, -43, 16, 17, 0, -76, 20, 14], ![12, 50, -34, 23, -26, -24, -40, 24, -24, 49, -53, 21, 21, 0, -90, 25, 15]])
    · decide +kernel
    · decide +kernel
  M := 5457028558619317680
  M_pos := by decide +kernel
  c := ![2728514279309658840, 2728514279309658840, 389787754187094120, 11811750126881640, 1476468765860205, 235379078615395, 62470276788920, 75621914007640, 42324201208520, 9740832310440, 7130667535992, 6818643473928, 2194750868170575, 1023192854741122065, 5457028558619317680]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, -1, 0, -1, 0, -1, 0, -1, -1, -1, -1, -1, -1], ![0, 2, 0, -1, -1, -1, -1, 0, 0, -1, 0, -1, 0, -1, -1], ![0, 0, 7, 3, 0, -1, 2, -3, 0, 3, -3, -3, -1, -3, -3], ![0, 0, 0, 33, 7, -11, 15, -12, 14, -9, 2, 9, 10, 9, 9], ![0, 0, 0, 0, 112, 55, 42, 39, -7, -45, -34, 45, -5, -54, -21], ![0, 0, 0, 0, 0, 207, -70, -65, -63, 75, 94, 37, -29, 90, 35], ![0, 0, 0, 0, 0, 0, 422, -170, 90, 21, -200, -158, 163, 108, -4], ![0, 0, 0, 0, 0, 0, 0, 342, -119, 134, 30, 87, -35, 26, -126], ![0, 0, 0, 0, 0, 0, 0, 0, 377, -140, 132, 75, 131, -68, -144], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 743, -302, 154, 83, -210, -356], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1030, 513, -288, 111, -385], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 777, -382, -121, -35], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 2, 7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![2, 2, 0, 2, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 3, 5, 4, 0, 3, 1, 0, 1, -2, 2, 0, -2, -2]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_3_4_5_6_10_B2_60

def target_A1_1_1_3_4_5_6_10_B2_60 : Fin 17 → ℤ := ![1, -2, 4, -6, 8, -10, 11, -12, 12, -12, 11, -10, 8, -6, 4, -2, 1]

theorem target_A1_1_1_3_4_5_6_10_B2_60_dual : cert_A1_1_1_3_4_5_6_10_B2_60.G.mulVec target_A1_1_1_3_4_5_6_10_B2_60 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_3_4_5_6_10_B2_60_first : target_A1_1_1_3_4_5_6_10_B2_60 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_3_4_5_6_10_B2_60_isotropic : matBilin ℤ cert_A1_1_1_3_4_5_6_10_B2_60.G target_A1_1_1_3_4_5_6_10_B2_60 target_A1_1_1_3_4_5_6_10_B2_60 = 0 := by decide +kernel

theorem target_A1_1_1_3_4_5_6_10_B2_60_pair_two : matBilin ℤ cert_A1_1_1_3_4_5_6_10_B2_60.G cert_A1_1_1_3_4_5_6_10_B2_60.uVec target_A1_1_1_3_4_5_6_10_B2_60 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
