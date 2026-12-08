import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.3.4.6.16_B2.60.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_3_4_6_16_B2_60 : ℕ := 329891749761029280

private def shortC_A1_1_1_3_4_6_16_B2_60 : Fin 15 → ℕ := ![82472937440257320, 82472937440257320, 27490979146752440, 27490979146752440, 10996391658700976, 578757455721104, 108517022947707, 11391289701693, 3400384985580, 1979002194180, 1152983887044, 526546239164, 1450366886320, 89790895416720, 179940954415106880]

private def shortU_A1_1_1_3_4_6_16_B2_60 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![4, 0, -2, 0, -2, -2, -1, 0, -2, -2, -1, 1, -1, 1, -1], ![0, 4, 0, -2, -2, 0, 1, 0, -2, -2, 1, 0, 1, 1, 0], ![0, 0, 6, 0, 2, -2, -1, 0, -2, -2, -3, -3, -3, -3, -3], ![0, 0, 0, 6, -2, 0, 1, 2, -2, -2, -3, -2, -3, -3, 0], ![0, 0, 0, 0, 10, -2, -5, 1, -3, 3, 3, -4, 3, -3, 0], ![0, 0, 0, 0, 0, 38, -15, 1, 7, -2, 18, -19, 18, -18, 0], ![0, 0, 0, 0, 0, 0, 80, 39, -12, -21, -20, -38, -20, -37, 19], ![0, 0, 0, 0, 0, 0, 0, 181, -68, 81, -60, -2, -60, 17, -39], ![0, 0, 0, 0, 0, 0, 0, 0, 268, -85, -51, 125, -51, -67, -6], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 311, -135, -79, -135, -67, 126], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 460, -157, -162, 44, 89], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 681, -314, 108, -137], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 334, 102, 85], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44, -19], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_3_4_6_16_B2_60 : Fin 15 → ℤ := ![-2, 0, 2, 0, -1, 1, 1, 0, 1, 1, -1, 0, -1, 0, 0]

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_000 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      13 (by decide) 52348092027947760 [-2, -1] = true := by
  decide +kernel

/-- Exact subtree with 1 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_001 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 30034197481914560 [-1, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_002 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 149168443370204544 [-1, 0, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 49 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_003 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 372562530436640676 [0, 0, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 9 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_004 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 107573396661205200 [1, 0, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 65 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_005 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 373005355823777600 [0, -1, -1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (373005355823777600 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (373005355823777600 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 373005355823777600 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]).natAbs) = 149168443370204544 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [-1, 0, -1, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_002
  · have hrem : 373005355823777600 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]).natAbs) = 372562530436640676 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [0, 0, -1, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_003
  · have hrem : 373005355823777600 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, -1]).natAbs) = 107573396661205200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [1, 0, -1, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_004

/-- Exact subtree with 50 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_006 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 349613539148916900 [0, 1, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 34 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_007 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 309811382384270976 [1, 1, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 85 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_008 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 392382257425012800 [1, -1, -1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (392382257425012800 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, -1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (392382257425012800 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, -1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 392382257425012800 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, -1]).natAbs) = 349613539148916900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [0, 1, -1, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_006
  · have hrem : 392382257425012800 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, -1]).natAbs) = 309811382384270976 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [1, 1, -1, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_007

/-- Exact subtree with 4 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_009 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 88164902285620160 [2, -1, -1] = true := by
  decide +kernel

/-- Exact subtree with 156 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_010 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      13 (by decide) 423723235471501680 [-1, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (423723235471501680 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (423723235471501680 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 423723235471501680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs) = 30034197481914560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [-1, -1, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_001
  · have hrem : 423723235471501680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs) = 373005355823777600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [0, -1, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_005
  · have hrem : 423723235471501680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs) = 392382257425012800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [1, -1, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_008
  · have hrem : 423723235471501680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, -1]).natAbs) = 88164902285620160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [2, -1, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_009

/-- Exact subtree with 26 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_011 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 192800170932290240 [-1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 31 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_012 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 281125143274616256 [-1, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_013 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 79555888206036000 [-1, 0, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 39 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_014 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 417933599375709120 [0, 0, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 27 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_015 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 268368529548361440 [1, 0, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 70 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_016 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 427066384744984644 [0, 0, 0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (427066384744984644 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, -1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (427066384744984644 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, -1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 427066384744984644 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, -1]).natAbs) = 79555888206036000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [-1, 0, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_013
  · have hrem : 427066384744984644 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, -1]).natAbs) = 417933599375709120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [0, 0, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_014
  · have hrem : 427066384744984644 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, -1]).natAbs) = 268368529548361440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [1, 0, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_015

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_017 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 84624405373481424 [1, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 107 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_018 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 436949131107853760 [0, 0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (436949131107853760 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (436949131107853760 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 436949131107853760 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 281125143274616256 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [-1, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_012
  · have hrem : 436949131107853760 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 427066384744984644 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [0, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_016
  · have hrem : 436949131107853760 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 84624405373481424 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [1, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_017

/-- Exact subtree with 64 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_019 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 357503834542789440 [1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 198 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_020 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      13 (by decide) 447428031861515760 [0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (447428031861515760 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (447428031861515760 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 447428031861515760 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 192800170932290240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [-1, 0, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_011
  · have hrem : 447428031861515760 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 436949131107853760 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [0, 0, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_018
  · have hrem : 447428031861515760 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 357503834542789440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [1, 0, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_019

/-- Exact subtree with 10 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_021 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      13 (by decide) 123462481197990000 [1, -1] = true := by
  decide +kernel

/-- Exact subtree with 370 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_022 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      14 (by decide) 479842545106951680 [-1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (479842545106951680 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (479842545106951680 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 479842545106951680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 52348092027947760 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        13 (by decide) r [-2, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_000
  · have hrem : 479842545106951680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 423723235471501680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        13 (by decide) r [-1, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_010
  · have hrem : 479842545106951680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 447428031861515760 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        13 (by decide) r [0, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_020
  · have hrem : 479842545106951680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 123462481197990000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        13 (by decide) r [1, -1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_021

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_023 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 210239382373401920 [-1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 10 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_024 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 143072617559402916 [-1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_025 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 171840718525037760 [-1, 0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 64 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_026 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 462484896771089280 [0, 0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 24 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_027 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 265186294020120000 [1, 0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 100 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_028 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 464717073576406464 [0, 0, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (464717073576406464 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (464717073576406464 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 464717073576406464 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs) = 171840718525037760 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [-1, 0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_025
  · have hrem : 464717073576406464 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs) = 462484896771089280 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [0, 0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_026
  · have hrem : 464717073576406464 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, -1, 0]).natAbs) = 265186294020120000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [1, 0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_027

/-- Exact subtree with 38 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_029 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 297978308751538404 [1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 149 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_030 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 470858708910015360 [0, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (470858708910015360 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (470858708910015360 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 470858708910015360 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 143072617559402916 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [-1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_024
  · have hrem : 470858708910015360 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 464717073576406464 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_028
  · have hrem : 470858708910015360 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 297978308751538404 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_029

/-- Exact subtree with 36 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_031 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 314114318250719184 [0, 1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 52 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_032 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 372562530436640676 [1, 1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 89 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_033 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 407883778706000960 [1, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (407883778706000960 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (407883778706000960 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 407883778706000960 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs) = 314114318250719184 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [0, 1, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_031
  · have hrem : 407883778706000960 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs) = 372562530436640676 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [1, 1, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_032

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_034 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 21314591761358720 [2, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 263 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_035 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      13 (by decide) 485948325995288640 [-1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (485948325995288640 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (485948325995288640 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 485948325995288640 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 210239382373401920 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [-1, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_023
  · have hrem : 485948325995288640 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 470858708910015360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [0, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_030
  · have hrem : 485948325995288640 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 407883778706000960 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [1, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_033
  · have hrem : 485948325995288640 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 21314591761358720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [2, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_034

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_036 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 12594986040802880 [-2, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 1 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_037 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 10607451760804800 [-2, -1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 43 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_038 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 404143912086662880 [-1, -1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_039 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 309737591415500160 [0, -1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 68 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_040 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 427066384744984644 [-1, -1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (427066384744984644 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, -1, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (427066384744984644 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, -1, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 427066384744984644 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, -1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, -1, 0, 0]).natAbs) = 10607451760804800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [-2, -1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_037
  · have hrem : 427066384744984644 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, -1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, -1, 0, 0]).natAbs) = 404143912086662880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [-1, -1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_038
  · have hrem : 427066384744984644 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, -1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, -1, 0, 0]).natAbs) = 309737591415500160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [0, -1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_039

/-- Exact subtree with 36 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_041 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 343681437050075520 [-1, 0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 48 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_042 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 415812109023548160 [0, 0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_043 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 0 [1, 0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 96 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_044 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 446071018155130896 [0, -1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (446071018155130896 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (446071018155130896 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 446071018155130896 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs) = 343681437050075520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [-1, 0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_041
  · have hrem : 446071018155130896 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs) = 415812109023548160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [0, 0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_042
  · have hrem : 446071018155130896 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, -1, 0, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [1, 0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_043

/-- Exact subtree with 165 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_045 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 497986371151744640 [-1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (497986371151744640 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (497986371151744640 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 497986371151744640 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 427066384744984644 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [-1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_040
  · have hrem : 497986371151744640 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 446071018155130896 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_044

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_046 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 309737591415500160 [-1, -1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 44 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_047 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 387171989269375200 [0, -1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 68 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_048 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 415591889101122756 [-1, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (415591889101122756 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (415591889101122756 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 415591889101122756 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs) = 309737591415500160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [-1, -1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_046
  · have hrem : 415591889101122756 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs) = 387171989269375200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [0, -1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_047

/-- Exact subtree with 48 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_049 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 415812109023548160 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 26 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_050 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      9 (by decide) 468372428298774780 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_051 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      9 (by decide) 659783499522058560 [0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 26 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_052 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      9 (by decide) 468372428298774780 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 107 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_053 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 659783499522058560 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (659783499522058560 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (659783499522058560 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 468372428298774780 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_050
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 659783499522058560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_051
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 468372428298774780 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_052

/-- Exact subtree with 48 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_054 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 415812109023548160 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 204 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_055 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 659783499522058560 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (659783499522058560 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (659783499522058560 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 415812109023548160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_049
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 659783499522058560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_053
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 415812109023548160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_054

/-- Exact subtree with 44 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_056 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 387171989269375200 [0, 1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_057 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 309737591415500160 [1, 1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 68 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_058 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 415591889101122756 [1, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (415591889101122756 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (415591889101122756 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 415591889101122756 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs) = 387171989269375200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [0, 1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_056
  · have hrem : 415591889101122756 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs) = 309737591415500160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [1, 1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_057

/-- Exact subtree with 341 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_059 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 659783499522058560 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (659783499522058560 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (659783499522058560 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 415591889101122756 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_048
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 659783499522058560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_055
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 415591889101122756 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_058

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_060 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 0 [-1, 0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 48 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_061 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 415812109023548160 [0, 0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 36 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_062 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 343681437050075520 [1, 0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 96 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_063 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 446071018155130896 [0, 1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (446071018155130896 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (446071018155130896 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 446071018155130896 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [-1, 0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_060
  · have hrem : 446071018155130896 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs) = 415812109023548160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [0, 0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_061
  · have hrem : 446071018155130896 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 1, 0, 0]).natAbs) = 343681437050075520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [1, 0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_062

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_064 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 309737591415500160 [0, 1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 43 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_065 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 404143912086662880 [1, 1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 1 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_066 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 10607451760804800 [2, 1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 68 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_067 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 427066384744984644 [1, 1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (427066384744984644 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 1, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (427066384744984644 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 1, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 427066384744984644 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 1, 0, 0]).natAbs) = 309737591415500160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [0, 1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_064
  · have hrem : 427066384744984644 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 1, 0, 0]).natAbs) = 404143912086662880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [1, 1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_065
  · have hrem : 427066384744984644 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 1, 0, 0]).natAbs) = 10607451760804800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [2, 1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_066

/-- Exact subtree with 165 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_068 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 497986371151744640 [1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (497986371151744640 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (497986371151744640 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 497986371151744640 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 446071018155130896 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_063
  · have hrem : 497986371151744640 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 427066384744984644 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_067

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_069 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 12594986040802880 [2, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 678 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_070 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      13 (by decide) 659783499522058560 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (659783499522058560 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (659783499522058560 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 12594986040802880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [-2, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_036
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 497986371151744640 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_045
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 659783499522058560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_059
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 497986371151744640 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_068
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 12594986040802880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [2, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_069

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_071 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 21314591761358720 [-2, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 52 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_072 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 372562530436640676 [-1, -1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 36 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_073 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 314114318250719184 [0, -1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 89 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_074 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 407883778706000960 [-1, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (407883778706000960 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (407883778706000960 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 407883778706000960 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs) = 372562530436640676 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [-1, -1, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_072
  · have hrem : 407883778706000960 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs) = 314114318250719184 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [0, -1, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_073

/-- Exact subtree with 38 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_075 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 297978308751538404 [-1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 24 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_076 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 265186294020120000 [-1, 0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 64 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_077 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 462484896771089280 [0, 0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 11 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_078 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 171840718525037760 [1, 0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 100 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_079 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 464717073576406464 [0, 0, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (464717073576406464 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (464717073576406464 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 464717073576406464 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs) = 265186294020120000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [-1, 0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_076
  · have hrem : 464717073576406464 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs) = 462484896771089280 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [0, 0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_077
  · have hrem : 464717073576406464 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 1, 0]).natAbs) = 171840718525037760 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [1, 0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_078

/-- Exact subtree with 10 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_080 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 143072617559402916 [1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 149 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_081 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 470858708910015360 [0, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (470858708910015360 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (470858708910015360 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 470858708910015360 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 297978308751538404 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [-1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_075
  · have hrem : 470858708910015360 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 464717073576406464 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_079
  · have hrem : 470858708910015360 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 143072617559402916 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_080

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_082 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 210239382373401920 [1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 263 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_083 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      13 (by decide) 485948325995288640 [1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (485948325995288640 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (485948325995288640 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 485948325995288640 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 21314591761358720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [-2, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_071
  · have hrem : 485948325995288640 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 407883778706000960 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [-1, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_074
  · have hrem : 485948325995288640 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 470858708910015360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [0, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_081
  · have hrem : 485948325995288640 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 210239382373401920 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [1, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_082

/-- Exact subtree with 1205 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_084 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      14 (by decide) 659783499522058560 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (659783499522058560 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (659783499522058560 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 485948325995288640 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_035
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 659783499522058560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_070
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 485948325995288640 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_083

/-- Exact subtree with 10 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_085 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      13 (by decide) 123462481197990000 [-1, 1] = true := by
  decide +kernel

/-- Exact subtree with 64 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_086 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 357503834542789440 [-1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_087 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 84624405373481424 [-1, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 27 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_088 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 268368529548361440 [-1, 0, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 39 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_089 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 417933599375709120 [0, 0, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_090 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      10 (by decide) 79555888206036000 [1, 0, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 70 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_091 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 427066384744984644 [0, 0, 0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (427066384744984644 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (427066384744984644 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 427066384744984644 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 1]).natAbs) = 268368529548361440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [-1, 0, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_088
  · have hrem : 427066384744984644 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 1]).natAbs) = 417933599375709120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [0, 0, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_089
  · have hrem : 427066384744984644 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 1]).natAbs) = 79555888206036000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        10 (by decide) r [1, 0, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_090

/-- Exact subtree with 31 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_092 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 281125143274616256 [1, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 107 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_093 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 436949131107853760 [0, 0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (436949131107853760 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (436949131107853760 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 436949131107853760 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 84624405373481424 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [-1, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_087
  · have hrem : 436949131107853760 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 427066384744984644 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [0, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_091
  · have hrem : 436949131107853760 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 281125143274616256 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [1, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_092

/-- Exact subtree with 26 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_094 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 192800170932290240 [1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 198 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_095 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      13 (by decide) 447428031861515760 [0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (447428031861515760 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (447428031861515760 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 447428031861515760 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 357503834542789440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [-1, 0, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_086
  · have hrem : 447428031861515760 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 436949131107853760 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [0, 0, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_093
  · have hrem : 447428031861515760 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 192800170932290240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [1, 0, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_094

/-- Exact subtree with 4 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_096 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 88164902285620160 [-2, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 34 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_097 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 309811382384270976 [-1, -1, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 50 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_098 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 349613539148916900 [0, -1, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 85 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_099 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 392382257425012800 [-1, 1, 1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (392382257425012800 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (392382257425012800 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 392382257425012800 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 1]).natAbs) = 309811382384270976 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [-1, -1, 1, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_097
  · have hrem : 392382257425012800 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 1]).natAbs) = 349613539148916900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [0, -1, 1, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_098

/-- Exact subtree with 9 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_100 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 107573396661205200 [-1, 0, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 49 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_101 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 372562530436640676 [0, 0, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_102 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      11 (by decide) 149168443370204544 [1, 0, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 65 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_103 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 373005355823777600 [0, 1, 1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (373005355823777600 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (373005355823777600 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 373005355823777600 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]).natAbs) = 107573396661205200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [-1, 0, 1, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_100
  · have hrem : 373005355823777600 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]).natAbs) = 372562530436640676 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [0, 0, 1, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_101
  · have hrem : 373005355823777600 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 1]).natAbs) = 149168443370204544 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        11 (by decide) r [1, 0, 1, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_102

/-- Exact subtree with 1 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_104 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      12 (by decide) 30034197481914560 [1, 1, 1] = true := by
  decide +kernel

/-- Exact subtree with 156 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_105 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      13 (by decide) 423723235471501680 [1, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (423723235471501680 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (423723235471501680 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 423723235471501680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs) = 88164902285620160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [-2, 1, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_096
  · have hrem : 423723235471501680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs) = 392382257425012800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [-1, 1, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_099
  · have hrem : 423723235471501680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs) = 373005355823777600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [0, 1, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_103
  · have hrem : 423723235471501680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 1]).natAbs) = 30034197481914560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        12 (by decide) r [1, 1, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_104

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_106 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      13 (by decide) 52348092027947760 [2, 1] = true := by
  decide +kernel

/-- Exact subtree with 370 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_107 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      14 (by decide) 479842545106951680 [1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (479842545106951680 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (479842545106951680 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 479842545106951680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 123462481197990000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        13 (by decide) r [-1, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_085
  · have hrem : 479842545106951680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 447428031861515760 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        13 (by decide) r [0, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_095
  · have hrem : 479842545106951680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 423723235471501680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        13 (by decide) r [1, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_105
  · have hrem : 479842545106951680 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 52348092027947760 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        13 (by decide) r [2, 1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_106

/-- Exact subtree with 1946 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_60_108 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
      15 (by decide) 659783499522058560 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (659783499522058560 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (659783499522058560 / shortC_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 479842545106951680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_022
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 659783499522058560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_084
  · have hrem : 659783499522058560 - (shortC_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 479842545106951680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_60)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_60_107

private theorem shortCheck_A1_1_1_3_4_6_16_B2_60 :
    checkShortVectors shortM_A1_1_1_3_4_6_16_B2_60 shortC_A1_1_1_3_4_6_16_B2_60 shortU_A1_1_1_3_4_6_16_B2_60 shortV_A1_1_1_3_4_6_16_B2_60 = true := by
  exact shortChunk_A1_1_1_3_4_6_16_B2_60_108

/-- Exact cusp certificate: 48 norm-two roots, 1946 DFS nodes. -/
def cert_A1_1_1_3_4_6_16_B2_60 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 31, 28, 25, 24, 24, 24, 25], ![4, 2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 31, 28, 25, 24, 24, 24], ![8, 4, 2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 31, 28, 25, 24, 24], ![12, 8, 4, 2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 31, 28, 25, 24], ![16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 31, 28, 25], ![20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 31, 28], ![24, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 31], ![28, 24, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 24, 28, 31, 32], ![31, 28, 24, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 24, 28, 31], ![32, 31, 28, 24, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 24, 28], ![31, 32, 31, 28, 24, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 24], ![28, 31, 32, 31, 28, 24, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20], ![25, 28, 31, 32, 31, 28, 24, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16], ![24, 25, 28, 31, 32, 31, 28, 24, 20, 16, 12, 8, 4, 2, 4, 8, 12], ![24, 24, 25, 28, 31, 32, 31, 28, 24, 20, 16, 12, 8, 4, 2, 4, 8], ![24, 24, 24, 25, 28, 31, 32, 31, 28, 24, 20, 16, 12, 8, 4, 2, 4], ![25, 24, 24, 24, 25, 28, 31, 32, 31, 28, 24, 20, 16, 12, 8, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 0, 0, 0, 0, -1, -1, 5, 4, 2, -2, -6, 3, 0, 3, -4, -11], ![-1, 0, 0, 0, 0, 0, 2, -6, -6, -2, 2, 9, -4, -1, -4, 6, 11], ![0, 0, 0, 0, -1, 2, -2, 2, 3, 1, 0, -6, 4, 3, 4, -5, -1], ![0, 1, 0, 0, 2, -2, 1, -2, -2, -3, 0, 6, -7, -5, -7, 6, 0], ![0, -2, 1, 0, -2, 1, 0, 2, 1, 3, -1, -5, 7, 7, 9, -6, 0], ![0, 1, -2, 1, 2, 1, 0, -2, 0, -2, 2, 3, -6, -7, -10, 5, 0], ![0, 0, 1, -2, -1, -2, 0, 2, 0, 2, -2, -2, 5, 5, 8, -3, 0], ![0, 0, 0, 1, 0, 2, 0, -2, 0, -2, 2, 2, -3, -3, -5, 2, 0], ![0, 0, 0, 0, 0, -2, 0, 3, 1, 2, -2, -3, 2, 1, 3, -2, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 3, 3, 2, -2, -5, 3, 2, 3, -5, 0], ![0, 0, 0, 0, 0, 0, 0, -3, -4, -2, 2, 7, -5, -3, -5, 7, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 2, 2, -2, -7, 6, 5, 7, -8, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 5, -6, -5, -8, 7, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -3, 4, 4, 7, -5, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -1, -3, -5, 3, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, -1, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![-591, -648, -627, -549, -471, -392, -313, -234, -135, -57, -59, -100, -179, -296, -393, -471, -569], ![-177, -194, -187, -163, -140, -117, -93, -69, -40, -17, -17, -29, -53, -88, -116, -138, -167], ![-373, -409, -396, -347, -298, -249, -200, -150, -86, -36, -38, -64, -113, -186, -247, -296, -358], ![-177, -194, -187, -163, -140, -117, -94, -71, -41, -17, -18, -31, -55, -90, -118, -140, -169], ![-156, -171, -165, -144, -123, -102, -81, -60, -35, -15, -15, -26, -48, -79, -104, -125, -151], ![-259, -284, -275, -240, -205, -170, -135, -100, -58, -25, -26, -44, -79, -131, -174, -209, -252], ![-83, -91, -88, -77, -66, -55, -44, -33, -19, -8, -9, -16, -28, -45, -59, -70, -84], ![-62, -68, -66, -58, -50, -42, -34, -26, -15, -6, -6, -10, -17, -28, -38, -46, -56], ![-83, -91, -88, -77, -66, -55, -44, -33, -19, -8, -7, -12, -23, -39, -52, -62, -75], ![-83, -91, -88, -77, -66, -55, -44, -33, -19, -8, -9, -15, -26, -43, -57, -67, -80], ![42, 46, 44, 38, 32, 26, 20, 14, 8, 4, 4, 6, 12, 21, 28, 34, 41], ![-62, -68, -66, -58, -50, -42, -34, -26, -15, -6, -7, -12, -20, -32, -42, -50, -61], ![-228, -250, -242, -212, -182, -152, -122, -92, -53, -22, -23, -39, -69, -114, -152, -182, -220], ![-21, -23, -22, -19, -16, -13, -10, -7, -4, -2, -2, -3, -6, -10, -13, -16, -19], ![-270, -296, -286, -250, -214, -178, -142, -106, -61, -26, -27, -45, -81, -134, -178, -214, -259], ![30, 33, 32, 28, 24, 20, 16, 12, 7, 3, 3, 5, 9, 15, 20, 24, 29]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![4, 0, -2, 0, -2, -2, -1, 0, -2, -2, -1, 1, -1, 1, -1], ![0, 4, 0, -2, -2, 0, 1, 0, -2, -2, 1, 0, 1, 1, 0], ![-2, 0, 4, 0, 2, 0, 0, 0, 0, 0, -1, -2, -1, -2, -1], ![0, -2, 0, 4, 0, 0, 0, 1, 0, 0, -2, -1, -2, -2, 0], ![-2, -2, 2, 0, 6, 0, -2, 0, 1, 3, 1, -2, 1, -2, 0], ![-2, 0, 0, 0, 0, 4, 0, 0, 2, 1, 2, -1, 2, -1, 1], ![-1, 1, 0, 0, -2, 0, 4, 1, 0, -1, -1, 0, -1, 0, 1], ![0, 0, 0, 1, 0, 0, 1, 2, -1, 0, -1, -1, -1, -1, 0], ![-2, -2, 0, 0, 1, 2, 0, -1, 4, 2, 1, 1, 1, 0, 1], ![-2, -2, 0, 0, 3, 1, -1, 0, 2, 4, 1, 0, 1, 0, 1], ![-1, 1, -1, -2, 1, 2, -1, -1, 1, 1, 4, 0, 3, 1, 1], ![1, 0, -2, -1, -2, -1, 0, -1, 1, 0, 0, 4, 0, 3, 0], ![-1, 1, -1, -2, 1, 2, -1, -1, 1, 1, 3, 0, 4, 1, 1], ![1, 1, -2, -2, -2, -1, 0, -1, 0, 0, 1, 3, 1, 4, 0], ![-1, 0, -1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 2]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![30, 0, 0, 0, 0, -28, 2, 89, 62, 62, -58, -119, 59, 31, 61, -90, 14], ![33, 0, 0, 0, 0, -32, 0, 99, 68, 68, -64, -132, 67, 32, 69, -100, -26], ![32, 0, 0, 0, -2, -32, 0, 96, 65, 67, -62, -127, 67, 31, 69, -98, -46], ![28, 2, 0, 0, -4, -28, -2, 83, 56, 58, -55, -111, 60, 27, 62, -87, -48], ![24, 4, 2, 0, -4, -26, -4, 71, 48, 47, -50, -96, 52, 22, 54, -76, -52], ![20, 2, 4, 2, -4, -22, -4, 60, 40, 38, -43, -80, 43, 18, 45, -64, -56], ![16, 0, 2, 4, -2, -16, -4, 48, 32, 31, -34, -65, 34, 13, 35, -52, -60], ![12, 0, 0, 2, 0, -12, -4, 36, 24, 24, -25, -49, 27, 9, 27, -39, -64], ![7, 0, 0, 0, 0, -7, -3, 21, 14, 14, -14, -28, 17, 5, 17, -23, -57], ![3, 0, 0, 0, 0, -4, -2, 10, 6, 6, -6, -13, 8, 1, 8, -10, -39], ![3, 0, 0, 0, 1, -5, -1, 11, 7, 5, -6, -14, 7, 1, 7, -9, -20], ![5, -1, 0, 0, 2, -6, 1, 18, 12, 9, -10, -21, 9, 4, 9, -14, 1], ![9, -2, -1, 0, 3, -8, 1, 31, 20, 18, -17, -37, 16, 8, 16, -25, 2], ![15, -2, -2, -1, 4, -15, 1, 50, 32, 31, -28, -62, 29, 13, 29, -43, -17], ![20, -2, -2, -2, 2, -21, 2, 66, 42, 42, -37, -81, 40, 19, 41, -58, -25], ![24, 0, -2, -2, 0, -25, 1, 78, 50, 49, -46, -97, 48, 23, 50, -71, -24], ![29, 2, 0, -2, -1, -32, -1, 94, 60, 57, -59, -118, 59, 27, 61, -87, -35]])
    · decide +kernel
    · decide +kernel
  M := 329891749761029280
  M_pos := by decide +kernel
  c := ![82472937440257320, 82472937440257320, 27490979146752440, 27490979146752440, 10996391658700976, 578757455721104, 108517022947707, 11391289701693, 3400384985580, 1979002194180, 1152983887044, 526546239164, 1450366886320, 89790895416720, 179940954415106880]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![4, 0, -2, 0, -2, -2, -1, 0, -2, -2, -1, 1, -1, 1, -1], ![0, 4, 0, -2, -2, 0, 1, 0, -2, -2, 1, 0, 1, 1, 0], ![0, 0, 6, 0, 2, -2, -1, 0, -2, -2, -3, -3, -3, -3, -3], ![0, 0, 0, 6, -2, 0, 1, 2, -2, -2, -3, -2, -3, -3, 0], ![0, 0, 0, 0, 10, -2, -5, 1, -3, 3, 3, -4, 3, -3, 0], ![0, 0, 0, 0, 0, 38, -15, 1, 7, -2, 18, -19, 18, -18, 0], ![0, 0, 0, 0, 0, 0, 80, 39, -12, -21, -20, -38, -20, -37, 19], ![0, 0, 0, 0, 0, 0, 0, 181, -68, 81, -60, -2, -60, 17, -39], ![0, 0, 0, 0, 0, 0, 0, 0, 268, -85, -51, 125, -51, -67, -6], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 311, -135, -79, -135, -67, 126], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 460, -157, -162, 44, 89], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 681, -314, 108, -137], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 334, 102, 85], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44, -19], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![0, 0, 1, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![-2, 0, 2, 0, -1, 1, 1, 0, 1, 1, -1, 0, -1, 0, 0]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_3_4_6_16_B2_60

def target_A1_1_1_3_4_6_16_B2_60 : Fin 17 → ℤ := ![1, -2, 3, -4, 4, -4, 3, -2, 2, -2, 3, -4, 4, -4, 3, -2, 1]

theorem target_A1_1_1_3_4_6_16_B2_60_dual : cert_A1_1_1_3_4_6_16_B2_60.G.mulVec target_A1_1_1_3_4_6_16_B2_60 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_3_4_6_16_B2_60_first : target_A1_1_1_3_4_6_16_B2_60 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_3_4_6_16_B2_60_isotropic : matBilin ℤ cert_A1_1_1_3_4_6_16_B2_60.G target_A1_1_1_3_4_6_16_B2_60 target_A1_1_1_3_4_6_16_B2_60 = 0 := by decide +kernel

theorem target_A1_1_1_3_4_6_16_B2_60_pair_two : matBilin ℤ cert_A1_1_1_3_4_6_16_B2_60.G cert_A1_1_1_3_4_6_16_B2_60.uVec target_A1_1_1_3_4_6_16_B2_60 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
