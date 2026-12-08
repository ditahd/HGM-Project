import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.5.8.10_B2.48.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_5_8_10_B2_48 : ℕ := 3879314806354827840

private def shortC_A1_1_1_4_5_8_10_B2_48 : Fin 15 → ℕ := ![1939657403177413920, 969828701588706960, 277093914739630560, 7291945124727120, 1173416456852640, 415433155531680, 98750504183760, 66245129889939, 6927347868490764, 16431090769665, 5014392823440, 2509577414960, 5774388158560, 1520107682740920, 2424571753971767400]

private def shortU_A1_1_1_4_5_8_10_B2_48 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, 0, -1, 0, -1, 0, -1, -1, -1, -1, 0, 0, 0, 0, 0], ![0, 4, 0, -2, -1, 0, 1, -1, -1, -2, 0, 1, 0, -2, 1], ![0, 0, 7, 2, 3, 2, 3, -3, 3, -1, 0, 0, 2, 2, 0], ![0, 0, 0, 38, -13, -18, 15, -1, -13, -12, -14, 7, -18, 10, -7], ![0, 0, 0, 0, 87, -33, 18, -43, -27, 35, -13, -22, 5, -26, 3], ![0, 0, 0, 0, 0, 161, 73, -2, -8, -53, -35, 1, 9, -70, -70], ![0, 0, 0, 0, 0, 0, 244, 108, 110, -36, 119, -54, -3, -84, -84], ![0, 0, 0, 0, 0, 0, 0, 320, -144, -127, -97, -160, -97, 151, 90], ![0, 0, 0, 0, 0, 0, 0, 0, 28, -1, -1, 0, -1, 13, -10], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 527, 233, -224, 233, 233, 6], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 734, 233, 207, 207, -58], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1053, 233, -501, 34], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 638, 228, -47], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_5_8_10_B2_48 : Fin 15 → ℤ := ![0, -2, -1, -1, -3, 2, -4, 3, 2, 0, 0, 0, 0, 3, 0]

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_000 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      13 (by decide) 3873234375623864160 [-1, -1] = true := by
  decide +kernel

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_001 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      12 (by decide) 3315653680645152000 [-1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 64 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_002 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      12 (by decide) 5319782127612888320 [0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 16 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_003 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      12 (by decide) 2623050467354831360 [1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 102 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_004 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      13 (by decide) 5332537751055147360 [0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (5332537751055147360 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (5332537751055147360 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 5332537751055147360 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 3315653680645152000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        12 (by decide) r [-1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_001
  · have hrem : 5332537751055147360 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 5319782127612888320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        12 (by decide) r [0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_002
  · have hrem : 5332537751055147360 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 2623050467354831360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        12 (by decide) r [1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_003

/-- Exact subtree with 51 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_005 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      13 (by decide) 3678660592233026400 [1, -1] = true := by
  decide +kernel

/-- Exact subtree with 208 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_006 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      14 (by decide) 5334057858737888280 [-1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (5334057858737888280 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (5334057858737888280 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 5334057858737888280 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 3873234375623864160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        13 (by decide) r [-1, -1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_000
  · have hrem : 5334057858737888280 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 5332537751055147360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        13 (by decide) r [0, -1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_004
  · have hrem : 5334057858737888280 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 3678660592233026400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        13 (by decide) r [1, -1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_005

/-- Exact subtree with 16 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_007 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      13 (by decide) 1532268544202847360 [-2, 0] = true := by
  decide +kernel

/-- Exact subtree with 9 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_008 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      12 (by decide) 1871502299741930240 [-1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 47 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_009 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 5137185274900398720 [-1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 43 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_010 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 5271957110815995600 [0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 91 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_011 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      12 (by decide) 5901863551548370560 [0, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (5901863551548370560 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (5901863551548370560 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 5901863551548370560 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 5137185274900398720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [-1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_009
  · have hrem : 5901863551548370560 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 5271957110815995600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_010

/-- Exact subtree with 2 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_012 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 507376323446952960 [-2, 1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 43 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_013 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 4975987588805273040 [-1, 1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 19 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_014 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 3879314806354827840 [0, 1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 65 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_015 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      12 (by decide) 5231364696129017600 [1, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (5231364696129017600 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (5231364696129017600 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 5231364696129017600 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs) = 507376323446952960 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [-2, 1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_012
  · have hrem : 5231364696129017600 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs) = 4975987588805273040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [-1, 1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_013
  · have hrem : 5231364696129017600 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, -1, 0]).natAbs) = 3879314806354827840 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [0, 1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_014

/-- Exact subtree with 166 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_016 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      13 (by decide) 6202039345582953600 [-1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (6202039345582953600 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (6202039345582953600 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 6202039345582953600 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 1871502299741930240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        12 (by decide) r [-1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_008
  · have hrem : 6202039345582953600 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 5901863551548370560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        12 (by decide) r [0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_011
  · have hrem : 6202039345582953600 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 5231364696129017600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        12 (by decide) r [1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_015

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_017 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 1257870468545570880 [-1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 43 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_018 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 5271957110815995600 [0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 20 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_019 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 3720759705277655040 [1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 72 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_020 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      12 (by decide) 5408199559096759040 [-1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (5408199559096759040 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (5408199559096759040 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 5408199559096759040 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 1257870468545570880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [-1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_017
  · have hrem : 5408199559096759040 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 5271957110815995600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_018
  · have hrem : 5408199559096759040 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 3720759705277655040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_019

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_021 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 4975987588805273040 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 25 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_022 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      10 (by decide) 5057095392724415040 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 39 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_023 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      10 (by decide) 7758629612709655680 [0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 25 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_024 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      10 (by decide) 5057095392724415040 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 90 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_025 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 7758629612709655680 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (7758629612709655680 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (7758629612709655680 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 5057095392724415040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_022
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 7758629612709655680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_023
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 5057095392724415040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_024

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_026 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 4975987588805273040 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 181 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_027 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      12 (by decide) 7758629612709655680 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (7758629612709655680 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (7758629612709655680 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 4975987588805273040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_021
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 7758629612709655680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_025
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 4975987588805273040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_026

/-- Exact subtree with 20 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_028 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 3720759705277655040 [-1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 43 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_029 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 5271957110815995600 [0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_030 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 1257870468545570880 [1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 72 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_031 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      12 (by decide) 5408199559096759040 [1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (5408199559096759040 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (5408199559096759040 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 5408199559096759040 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 3720759705277655040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [-1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_028
  · have hrem : 5408199559096759040 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 5271957110815995600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_029
  · have hrem : 5408199559096759040 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 1257870468545570880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_030

/-- Exact subtree with 326 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_032 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      13 (by decide) 7758629612709655680 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (7758629612709655680 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (7758629612709655680 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 5408199559096759040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_020
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 7758629612709655680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_027
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 5408199559096759040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_031

/-- Exact subtree with 19 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_033 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 3879314806354827840 [0, -1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 43 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_034 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 4975987588805273040 [1, -1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 2 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_035 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 507376323446952960 [2, -1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 65 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_036 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      12 (by decide) 5231364696129017600 [-1, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (5231364696129017600 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (5231364696129017600 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 5231364696129017600 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs) = 3879314806354827840 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [0, -1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_033
  · have hrem : 5231364696129017600 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs) = 4975987588805273040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [1, -1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_034
  · have hrem : 5231364696129017600 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [-1, 1, 0]).natAbs) = 507376323446952960 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [2, -1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_035

/-- Exact subtree with 43 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_037 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 5271957110815995600 [0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 47 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_038 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      11 (by decide) 5137185274900398720 [1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 91 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_039 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      12 (by decide) 5901863551548370560 [0, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (5901863551548370560 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (5901863551548370560 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 5901863551548370560 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 5271957110815995600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_037
  · have hrem : 5901863551548370560 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 5137185274900398720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        11 (by decide) r [1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_038

/-- Exact subtree with 9 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_040 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      12 (by decide) 1871502299741930240 [1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 166 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_041 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      13 (by decide) 6202039345582953600 [1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (6202039345582953600 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (6202039345582953600 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 6202039345582953600 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 5231364696129017600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        12 (by decide) r [-1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_036
  · have hrem : 6202039345582953600 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 5901863551548370560 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        12 (by decide) r [0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_039
  · have hrem : 6202039345582953600 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 1871502299741930240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        12 (by decide) r [1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_040

/-- Exact subtree with 16 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_042 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      13 (by decide) 1532268544202847360 [2, 0] = true := by
  decide +kernel

/-- Exact subtree with 691 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_043 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      14 (by decide) 7758629612709655680 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (7758629612709655680 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (7758629612709655680 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 1532268544202847360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        13 (by decide) r [-2, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_007
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 6202039345582953600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_016
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 7758629612709655680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_032
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 6202039345582953600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_041
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 1532268544202847360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        13 (by decide) r [2, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_042

/-- Exact subtree with 51 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_044 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      13 (by decide) 3678660592233026400 [-1, 1] = true := by
  decide +kernel

/-- Exact subtree with 16 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_045 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      12 (by decide) 2623050467354831360 [-1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 64 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_046 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      12 (by decide) 5319782127612888320 [0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_047 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      12 (by decide) 3315653680645152000 [1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 102 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_048 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      13 (by decide) 5332537751055147360 [0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (5332537751055147360 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (5332537751055147360 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 5332537751055147360 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 2623050467354831360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        12 (by decide) r [-1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_045
  · have hrem : 5332537751055147360 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 5319782127612888320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        12 (by decide) r [0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_046
  · have hrem : 5332537751055147360 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 3315653680645152000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        12 (by decide) r [1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_047

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_049 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      13 (by decide) 3873234375623864160 [1, 1] = true := by
  decide +kernel

/-- Exact subtree with 208 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_050 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      14 (by decide) 5334057858737888280 [1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (5334057858737888280 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (5334057858737888280 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 5334057858737888280 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 3678660592233026400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        13 (by decide) r [-1, 1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_044
  · have hrem : 5334057858737888280 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 5332537751055147360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        13 (by decide) r [0, 1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_048
  · have hrem : 5334057858737888280 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 3873234375623864160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        13 (by decide) r [1, 1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_049

/-- Exact subtree with 1108 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_48_051 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
      15 (by decide) 7758629612709655680 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (7758629612709655680 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (7758629612709655680 / shortC_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 5334057858737888280 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_006
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 7758629612709655680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_043
  · have hrem : 7758629612709655680 - (shortC_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 5334057858737888280 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_48)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_48_050

private theorem shortCheck_A1_1_1_4_5_8_10_B2_48 :
    checkShortVectors shortM_A1_1_1_4_5_8_10_B2_48 shortC_A1_1_1_4_5_8_10_B2_48 shortU_A1_1_1_4_5_8_10_B2_48 shortV_A1_1_1_4_5_8_10_B2_48 = true := by
  exact shortChunk_A1_1_1_4_5_8_10_B2_48_051

/-- Exact cusp certificate: 30 norm-two roots, 1108 DFS nodes. -/
def cert_A1_1_1_4_5_8_10_B2_48 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 9, 12, 15, 16, 16, 16, 17], ![4, 2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 9, 12, 15, 16, 16, 16], ![7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 9, 12, 15, 16, 16], ![8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 9, 12, 15, 16], ![8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 9, 12, 15], ![8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 9, 12], ![8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 9], ![8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 8, 8], ![8, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8, 8], ![8, 8, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8, 8], ![9, 8, 8, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 8], ![12, 9, 8, 8, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8], ![15, 12, 9, 8, 8, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8], ![16, 15, 12, 9, 8, 8, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7, 8], ![16, 16, 15, 12, 9, 8, 8, 8, 8, 8, 8, 8, 7, 4, 2, 4, 7], ![16, 16, 16, 15, 12, 9, 8, 8, 8, 8, 8, 8, 8, 7, 4, 2, 4], ![17, 16, 16, 16, 15, 12, 9, 8, 8, 8, 8, 8, 8, 8, 7, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, -2, 3, 0, -5, 3, 0, -2, 4, -3, 5, -3, -5, 0, 5, 0, 2], ![-1, 3, -4, 0, 6, -4, 0, 2, -5, 4, -6, 4, 6, 0, -6, 0, -2], ![0, -2, 2, 0, -3, 2, 0, -1, 3, -2, 3, -2, -3, 0, 3, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -2, 1, 0, -4, 4, 0, -3, 3, -2, 7, -4, -4, 0, 5, -1, 0], ![0, 2, 0, -1, 3, -5, 0, 3, -3, 2, -8, 5, 4, 1, -6, 2, 0], ![0, -2, 0, 2, -2, 5, 0, -3, 2, -2, 8, -6, -3, -2, 7, -3, 0], ![0, 2, 0, -2, 1, -4, 1, 3, -2, 2, -8, 6, 2, 3, -8, 4, 0], ![0, -2, 0, 2, 0, 3, -1, -2, 2, -1, 7, -6, -1, -4, 8, -5, 0], ![0, 2, 0, -2, 0, -2, 0, 1, -2, 0, -6, 5, 0, 4, -7, 6, 0], ![0, -2, 0, 2, 0, 2, 0, 0, 1, 1, 5, -4, 1, -4, 5, -6, 0], ![0, 1, 0, -1, 0, -1, 0, 0, 0, -1, -3, 3, -2, 4, -3, 6, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 2, -4, 2, -5, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 3, -2, 4, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 2, -3, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-3, -6, -6, -3, -3, -5, -5, -4, -4, -5, -6, -7, -7, -6, -6, -7, -9], ![-3, -5, -4, -2, -2, -3, -3, -2, -2, -4, -6, -7, -6, -3, -2, -4, -7], ![-6, -10, -8, -4, -6, -9, -10, -11, -11, -10, -11, -14, -14, -13, -16, -19, -21], ![1, 2, 2, 1, 1, 2, 3, 4, 4, 2, 1, 2, 3, 5, 7, 7, 6], ![0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 0, 1, 3, 3, 2], ![3, 5, 4, 2, 3, 5, 6, 6, 5, 4, 5, 7, 7, 7, 9, 10, 10], ![2, 3, 2, 1, 2, 3, 3, 3, 3, 4, 6, 7, 6, 4, 4, 6, 8], ![-3, -5, -4, -2, -3, -5, -5, -4, -4, -5, -6, -7, -7, -6, -6, -7, -9], ![-1, -2, -2, -1, -1, -2, -2, -1, -1, -2, -3, -4, -4, -3, -3, -4, -5], ![2, 3, 2, 1, 2, 3, 3, 3, 3, 3, 4, 5, 5, 5, 6, 7, 7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0], ![2, 3, 2, 1, 2, 3, 3, 3, 3, 3, 4, 5, 4, 3, 5, 7, 7], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2], ![2, 3, 2, 1, 2, 3, 3, 3, 3, 3, 4, 5, 4, 3, 4, 5, 6], ![2, 3, 2, 1, 2, 3, 3, 3, 3, 3, 4, 5, 4, 3, 4, 5, 5], ![6, 9, 7, 3, 4, 7, 8, 8, 8, 8, 9, 11, 11, 10, 12, 15, 17]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, 0, -1, 0, -1, -1, -1, -1, 0, 0, 0, 0, 0], ![0, 4, 0, -2, -1, 0, 1, -1, -1, -2, 0, 1, 0, -2, 1], ![-1, 0, 4, 1, 2, 1, 2, -1, 2, 0, 0, 0, 1, 1, 0], ![0, -2, 1, 4, 0, -1, 1, 0, 0, 0, -1, 0, -1, 2, -1], ![-1, -1, 2, 0, 4, 0, 1, -1, 1, 2, 0, -1, 1, 0, 0], ![0, 0, 1, -1, 0, 4, 1, 0, 1, -1, 0, 0, 1, -1, -1], ![-1, 1, 2, 1, 1, 1, 4, 0, 1, -1, 0, 0, 0, -1, -1], ![-1, -1, -1, 0, -1, 0, 0, 4, 0, 0, 0, -1, -1, 1, 0], ![-1, -1, 2, 0, 1, 1, 1, 0, 4, 1, 1, 0, 1, 1, -1], ![-1, -2, 0, 0, 2, -1, -1, 0, 1, 4, 1, -1, 1, 1, 0], ![0, 0, 0, -1, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 0], ![0, 1, 0, 0, -1, 0, 0, -1, 0, -1, 0, 2, 0, -1, 0], ![0, 0, 1, -1, 1, 1, 0, -1, 1, 1, 1, 0, 2, 0, 0], ![0, -2, 1, 2, 0, -1, -1, 1, 1, 1, 0, -1, 0, 4, 0], ![0, 1, 0, -1, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 2]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![6, -12, 12, -2, -23, 18, 0, -11, 18, -15, 31, -18, -24, 0, 23, -2, 3], ![9, -17, 20, -1, -36, 27, 0, -16, 26, -21, 45, -26, -36, 1, 35, -2, 8], ![7, -12, 16, 0, -29, 21, 0, -13, 19, -15, 35, -19, -28, 2, 28, -1, 8], ![3, -5, 8, 1, -13, 9, 0, -5, 8, -6, 14, -8, -12, 1, 12, 0, 6], ![4, -8, 8, 2, -15, 13, 0, -6, 13, -8, 19, -12, -17, 0, 17, -1, 7], ![7, -14, 12, 0, -27, 22, -1, -13, 24, -14, 36, -20, -30, 0, 30, -2, 8], ![8, -16, 15, -2, -32, 23, -3, -17, 27, -17, 42, -22, -33, 0, 34, -1, 8], ![8, -16, 16, -1, -33, 23, -2, -18, 25, -18, 42, -22, -32, 1, 33, 0, 8], ![8, -16, 16, 0, -34, 23, 2, -17, 25, -17, 41, -22, -32, 2, 32, -1, 8], ![8, -15, 16, -1, -33, 21, 3, -17, 26, -17, 39, -23, -32, 1, 33, -2, 8], ![9, -16, 19, -2, -37, 24, 1, -20, 28, -20, 43, -27, -36, 0, 37, -2, 10], ![11, -21, 24, 0, -46, 32, 0, -23, 33, -22, 54, -32, -44, 1, 45, -2, 14], ![11, -22, 23, 2, -46, 33, 0, -23, 34, -20, 55, -31, -44, 2, 47, -1, 15], ![10, -20, 20, 1, -42, 29, 0, -22, 33, -19, 49, -29, -40, 1, 43, 0, 14], ![12, -24, 23, 0, -49, 34, 0, -26, 40, -24, 59, -36, -49, 0, 51, -1, 15], ![15, -30, 28, -1, -61, 43, 0, -33, 49, -30, 76, -44, -62, 0, 64, -2, 16], ![17, -34, 34, -2, -71, 48, 0, -38, 55, -35, 86, -49, -69, 0, 71, -1, 18]])
    · decide +kernel
    · decide +kernel
  M := 3879314806354827840
  M_pos := by decide +kernel
  c := ![1939657403177413920, 969828701588706960, 277093914739630560, 7291945124727120, 1173416456852640, 415433155531680, 98750504183760, 66245129889939, 6927347868490764, 16431090769665, 5014392823440, 2509577414960, 5774388158560, 1520107682740920, 2424571753971767400]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, 0, -1, 0, -1, -1, -1, -1, 0, 0, 0, 0, 0], ![0, 4, 0, -2, -1, 0, 1, -1, -1, -2, 0, 1, 0, -2, 1], ![0, 0, 7, 2, 3, 2, 3, -3, 3, -1, 0, 0, 2, 2, 0], ![0, 0, 0, 38, -13, -18, 15, -1, -13, -12, -14, 7, -18, 10, -7], ![0, 0, 0, 0, 87, -33, 18, -43, -27, 35, -13, -22, 5, -26, 3], ![0, 0, 0, 0, 0, 161, 73, -2, -8, -53, -35, 1, 9, -70, -70], ![0, 0, 0, 0, 0, 0, 244, 108, 110, -36, 119, -54, -3, -84, -84], ![0, 0, 0, 0, 0, 0, 0, 320, -144, -127, -97, -160, -97, 151, 90], ![0, 0, 0, 0, 0, 0, 0, 0, 28, -1, -1, 0, -1, 13, -10], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 527, 233, -224, 233, 233, 6], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 734, 233, 207, 207, -58], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1053, 233, -501, 34], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 638, 228, -47], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![0, 1, 0, 1, 0, 1, -2, 1, 1, 0, 0, 0, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, -2, -1, -1, -3, 2, -4, 3, 2, 0, 0, 0, 0, 3, 0]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_5_8_10_B2_48

def target_A1_1_1_4_5_8_10_B2_48 : Fin 17 → ℤ := ![1, -2, 3, -4, 5, -6, 7, -8, 8, -8, 7, -6, 5, -4, 3, -2, 1]

theorem target_A1_1_1_4_5_8_10_B2_48_dual : cert_A1_1_1_4_5_8_10_B2_48.G.mulVec target_A1_1_1_4_5_8_10_B2_48 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_5_8_10_B2_48_first : target_A1_1_1_4_5_8_10_B2_48 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_5_8_10_B2_48_isotropic : matBilin ℤ cert_A1_1_1_4_5_8_10_B2_48.G target_A1_1_1_4_5_8_10_B2_48 target_A1_1_1_4_5_8_10_B2_48 = 0 := by decide +kernel

theorem target_A1_1_1_4_5_8_10_B2_48_pair_two : matBilin ℤ cert_A1_1_1_4_5_8_10_B2_48.G cert_A1_1_1_4_5_8_10_B2_48.uVec target_A1_1_1_4_5_8_10_B2_48 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
