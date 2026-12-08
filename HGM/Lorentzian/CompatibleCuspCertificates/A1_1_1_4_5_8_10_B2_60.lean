import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.5.8.10_B2.60.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_5_8_10_B2_60 : ℕ := 1232205731254750824

private def shortC_A1_1_1_4_5_8_10_B2_60 : Fin 15 → ℕ := ![616102865627375412, 205367621875791804, 308051432813687706, 2775238133456646, 426959712839484, 359034303978657, 89186865319539, 13212868936228, 122024730763988, 326498603936076, 23031021854412, 6571833999588, 11394330891372, 15886719414852, 706641279572616960]

private def shortU_A1_1_1_4_5_8_10_B2_60 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, -1, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, -1, -1], ![0, 3, 0, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 1, -1], ![0, 0, 4, 1, -2, 0, -2, -2, -1, -2, 0, -1, 0, -2, -2], ![0, 0, 0, 37, -10, 16, 14, 14, -9, -18, 12, 15, 12, -14, 2], ![0, 0, 0, 0, 78, 38, -13, 24, -26, 22, 10, -6, 10, 13, -23], ![0, 0, 0, 0, 0, 88, 13, 33, 26, -25, -22, -18, -22, -13, -43], ![0, 0, 0, 0, 0, 0, 157, 77, -38, 67, -22, 6, 66, 19, -59], ![0, 0, 0, 0, 0, 0, 0, 297, -12, 79, -40, 68, 120, 6, 64], ![0, 0, 0, 0, 0, 0, 0, 0, 102, -28, 43, 16, -30, 48, 50], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 74, 26, -1, -13, -37, 16], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 241, -116, -28, 74, 80], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 389, 177, -3, 114], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 278, 81, 34], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 279, -130], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_5_8_10_B2_60 : Fin 15 → ℤ := ![0, 0, 0, -8, -1, -17, -7, -7, 0, 6, 0, 0, 0, 4, 8]

/-- Exact subtree with 55 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_000 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      13 (by decide) 1405069125207755436 [-1, -1] = true := by
  decide +kernel

/-- Exact subtree with 61 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_001 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      13 (by decide) 1489284624825885888 [0, -1] = true := by
  decide +kernel

/-- Exact subtree with 117 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_002 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      14 (by decide) 1757770182936884688 [-1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1757770182936884688 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1757770182936884688 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 1757770182936884688 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 1405069125207755436 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        13 (by decide) r [-1, -1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_000
  · have hrem : 1757770182936884688 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 1489284624825885888 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        13 (by decide) r [0, -1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_001

/-- Exact subtree with 37 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_003 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      13 (by decide) 1227773336538007116 [-1, 0] = true := by
  decide +kernel

/-- Exact subtree with 64 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_004 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      12 (by decide) 1583811993900708000 [-1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 34 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_005 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      11 (by decide) 1469954969857845900 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 17 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_006 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      10 (by decide) 1126746682183398276 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_007 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      9 (by decide) 676505107355549472 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 10 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_008 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      8 (by decide) 1194866163640970496 [-1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_009 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      8 (by decide) 2464411462509501648 [0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 10 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_010 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      8 (by decide) 1194866163640970496 [1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 66 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_011 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      9 (by decide) 2464411462509501648 [0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 8)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2464411462509501648 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2464411462509501648 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 1194866163640970496 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        8 (by decide) r [-1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_008
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 2464411462509501648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        8 (by decide) r [0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_009
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 1194866163640970496 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        8 (by decide) r [1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_010

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_012 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      9 (by decide) 676505107355549472 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 77 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_013 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      10 (by decide) 2464411462509501648 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2464411462509501648 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2464411462509501648 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 676505107355549472 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_007
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 2464411462509501648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_011
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 676505107355549472 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_012

/-- Exact subtree with 17 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_014 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      10 (by decide) 1126746682183398276 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 112 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_015 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      11 (by decide) 2464411462509501648 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2464411462509501648 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2464411462509501648 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 1126746682183398276 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_006
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 2464411462509501648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_013
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 1126746682183398276 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_014

/-- Exact subtree with 34 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_016 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      11 (by decide) 1469954969857845900 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 181 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_017 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      12 (by decide) 2464411462509501648 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2464411462509501648 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2464411462509501648 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 1469954969857845900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_005
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 2464411462509501648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_015
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 1469954969857845900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_016

/-- Exact subtree with 64 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_018 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      12 (by decide) 1583811993900708000 [1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 310 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_019 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      13 (by decide) 2464411462509501648 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2464411462509501648 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2464411462509501648 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 1583811993900708000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_004
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 2464411462509501648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_017
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 1583811993900708000 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_018

/-- Exact subtree with 37 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_020 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      13 (by decide) 1227773336538007116 [1, 0] = true := by
  decide +kernel

/-- Exact subtree with 385 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_021 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      14 (by decide) 2464411462509501648 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2464411462509501648 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2464411462509501648 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 1227773336538007116 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_003
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 2464411462509501648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_019
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 1227773336538007116 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_020

/-- Exact subtree with 61 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_022 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      13 (by decide) 1489284624825885888 [0, 1] = true := by
  decide +kernel

/-- Exact subtree with 55 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_023 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      13 (by decide) 1405069125207755436 [1, 1] = true := by
  decide +kernel

/-- Exact subtree with 117 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_024 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      14 (by decide) 1757770182936884688 [1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1757770182936884688 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1757770182936884688 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 1757770182936884688 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 1489284624825885888 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        13 (by decide) r [0, 1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_022
  · have hrem : 1757770182936884688 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 1405069125207755436 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        13 (by decide) r [1, 1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_023

/-- Exact subtree with 620 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_5_8_10_B2_60_025 :
    checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
      15 (by decide) 2464411462509501648 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (2464411462509501648 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (2464411462509501648 / shortC_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 1757770182936884688 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_002
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 2464411462509501648 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_021
  · have hrem : 2464411462509501648 - (shortC_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_5_8_10_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 1757770182936884688 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 (List.ofFn shortV_A1_1_1_4_5_8_10_B2_60)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_5_8_10_B2_60_024

private theorem shortCheck_A1_1_1_4_5_8_10_B2_60 :
    checkShortVectors shortM_A1_1_1_4_5_8_10_B2_60 shortC_A1_1_1_4_5_8_10_B2_60 shortU_A1_1_1_4_5_8_10_B2_60 shortV_A1_1_1_4_5_8_10_B2_60 = true := by
  exact shortChunk_A1_1_1_4_5_8_10_B2_60_025

/-- Exact cusp certificate: 30 norm-two roots, 620 DFS nodes. -/
def cert_A1_1_1_4_5_8_10_B2_60 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 8, 12, 15, 16, 15, 12, 9, 8, 9, 12, 16, 20, 23, 24, 24], ![4, 2, 4, 8, 12, 15, 16, 15, 12, 9, 8, 9, 12, 16, 20, 23, 24], ![8, 4, 2, 4, 8, 12, 15, 16, 15, 12, 9, 8, 9, 12, 16, 20, 23], ![12, 8, 4, 2, 4, 8, 12, 15, 16, 15, 12, 9, 8, 9, 12, 16, 20], ![15, 12, 8, 4, 2, 4, 8, 12, 15, 16, 15, 12, 9, 8, 9, 12, 16], ![16, 15, 12, 8, 4, 2, 4, 8, 12, 15, 16, 15, 12, 9, 8, 9, 12], ![15, 16, 15, 12, 8, 4, 2, 4, 8, 12, 15, 16, 15, 12, 9, 8, 9], ![12, 15, 16, 15, 12, 8, 4, 2, 4, 8, 12, 15, 16, 15, 12, 9, 8], ![9, 12, 15, 16, 15, 12, 8, 4, 2, 4, 8, 12, 15, 16, 15, 12, 9], ![8, 9, 12, 15, 16, 15, 12, 8, 4, 2, 4, 8, 12, 15, 16, 15, 12], ![9, 8, 9, 12, 15, 16, 15, 12, 8, 4, 2, 4, 8, 12, 15, 16, 15], ![12, 9, 8, 9, 12, 15, 16, 15, 12, 8, 4, 2, 4, 8, 12, 15, 16], ![16, 12, 9, 8, 9, 12, 15, 16, 15, 12, 8, 4, 2, 4, 8, 12, 15], ![20, 16, 12, 9, 8, 9, 12, 15, 16, 15, 12, 8, 4, 2, 4, 8, 12], ![23, 20, 16, 12, 9, 8, 9, 12, 15, 16, 15, 12, 8, 4, 2, 4, 8], ![24, 23, 20, 16, 12, 9, 8, 9, 12, 15, 16, 15, 12, 8, 4, 2, 4], ![24, 24, 23, 20, 16, 12, 9, 8, 9, 12, 15, 16, 15, 12, 8, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 2, 3, 1, 4, -10, -1, -2, -4, -1, -3, -4, 9, -2, -10, -8, -6], ![-1, -2, -4, -2, -5, 12, 0, 3, 5, 1, 4, 5, -10, 3, 12, 10, 5], ![0, 1, 2, 2, 2, -5, 1, -3, -3, 0, -2, -2, 3, -2, -5, -5, 0], ![0, -2, -2, -1, -2, 6, 0, 3, 3, 0, 2, 3, -5, 2, 6, 6, 0], ![0, 2, 2, 0, 2, -7, -1, -2, -3, 0, -2, -4, 7, -2, -7, -6, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 3, 0, 4, -8, 0, -1, -3, -2, -2, -4, 9, -2, -10, -9, 0], ![0, -2, -4, 0, -4, 8, 0, 2, 4, 2, 2, 4, -10, 3, 10, 10, 0], ![0, 2, 4, 0, 4, -8, -1, -2, -5, -2, -2, -4, 10, -4, -10, -10, 0], ![0, -2, -4, 0, -4, 8, 2, 1, 5, 2, 2, 4, -10, 3, 9, 10, 0], ![0, 2, 3, 0, 3, -7, -2, 0, -4, -2, -2, -4, 9, -2, -8, -9, 0], ![0, -2, -2, 0, -2, 6, 2, 0, 4, 2, 2, 3, -7, 2, 7, 8, 0], ![0, 1, 2, 0, 2, -4, -1, 0, -3, -2, -2, -2, 5, -2, -5, -7, 0], ![0, 0, -2, 0, -2, 2, 0, 0, 2, 1, 2, 1, -4, 2, 3, 5, 0], ![0, 0, 2, 0, 2, -2, 0, 0, -2, 0, -2, 0, 3, -2, -2, -3, 0], ![0, 0, -2, 0, -2, 2, 0, 0, 2, 0, 2, 0, -2, 1, 1, 2, 0], ![0, 0, 1, 0, 1, -1, 0, 0, -1, 0, -1, 0, 1, 0, 0, -1, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-10, -12, -12, -10, -6, -2, -2, -3, -5, -8, -10, -12, -11, -8, -7, -7, -8], ![0, 0, 0, 0, 0, 0, -1, -2, -2, -1, 0, 0, 0, 0, -1, -3, -4], ![30, 36, 34, 25, 14, 6, 6, 11, 20, 31, 38, 39, 34, 28, 24, 22, 26], ![-5, -6, -6, -5, -3, -1, 0, 0, -2, -5, -6, -6, -6, -5, -4, -3, -3], ![-5, -6, -6, -5, -3, -1, -1, -2, -4, -6, -7, -8, -8, -7, -6, -6, -7], ![-35, -42, -39, -29, -17, -7, -7, -12, -21, -33, -41, -44, -39, -31, -26, -23, -27], ![-35, -42, -39, -29, -17, -7, -7, -12, -22, -34, -41, -44, -39, -31, -26, -24, -29], ![35, 42, 39, 29, 17, 7, 7, 12, 22, 35, 43, 46, 41, 33, 28, 25, 29], ![-50, -60, -56, -42, -24, -10, -10, -18, -34, -52, -62, -65, -58, -47, -39, -36, -44], ![-35, -42, -39, -29, -17, -7, -7, -12, -22, -35, -42, -44, -39, -31, -26, -23, -28], ![25, 30, 28, 21, 12, 5, 5, 8, 15, 24, 29, 31, 28, 23, 20, 18, 21], ![25, 30, 28, 21, 12, 5, 5, 9, 17, 26, 31, 32, 28, 23, 20, 19, 23], ![0, 0, 0, 0, 0, 0, 0, -1, -2, -2, -2, -2, -2, -2, -2, -2, -2], ![0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 3, 4], ![25, 30, 28, 21, 12, 5, 5, 9, 17, 26, 31, 32, 28, 23, 19, 17, 21], ![14, 17, 16, 12, 7, 3, 3, 5, 9, 14, 17, 18, 16, 13, 11, 10, 12]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, -1, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, -1, -1], ![-1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 4, 1, -2, 0, -2, -2, -1, -2, 0, -1, 0, -2, -2], ![-1, 1, 1, 4, -1, 2, 1, 1, -1, -2, 1, 1, 1, -1, 0], ![-1, 0, -2, -1, 4, 1, 1, 2, 0, 2, 0, 0, 0, 2, 1], ![-1, 1, 0, 2, 1, 4, 1, 2, 0, -1, 0, 0, 0, 0, -1], ![-1, 0, -2, 1, 1, 1, 4, 3, 0, 1, 0, 1, 1, 1, 1], ![-1, 0, -2, 1, 2, 2, 3, 4, 0, 1, 0, 1, 1, 1, 1], ![0, 0, -1, -1, 0, 0, 0, 0, 2, 0, 0, 0, -1, 1, 1], ![0, 0, -2, -2, 2, -1, 1, 1, 0, 4, 0, 0, 0, 1, 1], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1], ![0, 0, -1, 1, 0, 0, 1, 1, 0, 0, 0, 2, 1, 0, 1], ![0, 0, 0, 1, 0, 0, 1, 1, -1, 0, 0, 1, 2, 0, 0], ![-1, 1, -2, -1, 2, 0, 1, 1, 1, 1, 0, 0, 0, 4, 1], ![-1, 0, -2, 0, 1, -1, 1, 1, 1, 1, 1, 1, 0, 1, 4]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![14, 28, 30, -2, 43, -114, -12, -11, -41, -12, -28, -56, 114, -28, -123, -101, 8], ![17, 34, 36, 0, 54, -140, -16, -15, -51, -16, -36, -67, 139, -33, -151, -122, -14], ![16, 33, 33, 0, 52, -132, -16, -15, -48, -16, -35, -62, 132, -30, -143, -114, -28], ![12, 26, 24, 2, 40, -100, -12, -13, -37, -13, -28, -46, 99, -22, -109, -87, -32], ![7, 15, 14, 3, 25, -59, -7, -8, -22, -9, -17, -26, 58, -12, -65, -51, -30], ![3, 6, 6, 2, 11, -26, -4, -4, -10, -4, -8, -11, 25, -5, -28, -21, -21], ![3, 6, 7, 1, 8, -25, -5, -5, -11, -3, -6, -12, 24, -6, -26, -21, -10], ![5, 10, 12, -1, 13, -40, -6, -6, -16, -4, -8, -20, 40, -10, -43, -35, 3], ![9, 18, 20, -1, 25, -73, -10, -9, -28, -7, -16, -36, 72, -18, -79, -64, 6], ![14, 28, 30, -1, 41, -114, -16, -14, -44, -12, -26, -55, 113, -28, -124, -99, -3], ![17, 35, 35, -1, 51, -139, -19, -18, -54, -15, -34, -66, 138, -34, -152, -120, -14], ![18, 38, 36, 1, 55, -148, -20, -20, -58, -17, -38, -70, 147, -35, -163, -128, -27], ![16, 33, 32, 2, 51, -131, -17, -18, -51, -16, -35, -62, 132, -30, -146, -113, -36], ![13, 26, 26, 3, 42, -106, -14, -16, -42, -14, -30, -51, 107, -24, -119, -92, -40], ![11, 22, 23, 3, 35, -90, -13, -15, -37, -13, -25, -44, 90, -20, -101, -78, -38], ![10, 20, 22, 2, 31, -82, -12, -14, -34, -11, -22, -40, 81, -19, -92, -70, -29], ![12, 24, 26, 2, 35, -98, -15, -16, -40, -12, -24, -48, 96, -24, -110, -84, -24]])
    · decide +kernel
    · decide +kernel
  M := 1232205731254750824
  M_pos := by decide +kernel
  c := ![616102865627375412, 205367621875791804, 308051432813687706, 2775238133456646, 426959712839484, 359034303978657, 89186865319539, 13212868936228, 122024730763988, 326498603936076, 23031021854412, 6571833999588, 11394330891372, 15886719414852, 706641279572616960]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, -1, 0, -1, -1, -1, -1, -1, 0, 0, 0, 0, 0, -1, -1], ![0, 3, 0, 1, -1, 1, -1, -1, 0, 0, 0, 0, 0, 1, -1], ![0, 0, 4, 1, -2, 0, -2, -2, -1, -2, 0, -1, 0, -2, -2], ![0, 0, 0, 37, -10, 16, 14, 14, -9, -18, 12, 15, 12, -14, 2], ![0, 0, 0, 0, 78, 38, -13, 24, -26, 22, 10, -6, 10, 13, -23], ![0, 0, 0, 0, 0, 88, 13, 33, 26, -25, -22, -18, -22, -13, -43], ![0, 0, 0, 0, 0, 0, 157, 77, -38, 67, -22, 6, 66, 19, -59], ![0, 0, 0, 0, 0, 0, 0, 297, -12, 79, -40, 68, 120, 6, 64], ![0, 0, 0, 0, 0, 0, 0, 0, 102, -28, 43, 16, -30, 48, 50], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 74, 26, -1, -13, -37, 16], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 241, -116, -28, 74, 80], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 389, 177, -3, 114], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 278, 81, 34], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 279, -130], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![-2, 2, 0, 0, 0, -6, -3, 3, 0, 0, 0, 0, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, -8, -1, -17, -7, -7, 0, 6, 0, 0, 0, 4, 8]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_5_8_10_B2_60

def target_A1_1_1_4_5_8_10_B2_60 : Fin 17 → ℤ := ![1, -2, 3, -4, 5, -6, 7, -8, 8, -8, 7, -6, 5, -4, 3, -2, 1]

theorem target_A1_1_1_4_5_8_10_B2_60_dual : cert_A1_1_1_4_5_8_10_B2_60.G.mulVec target_A1_1_1_4_5_8_10_B2_60 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_5_8_10_B2_60_first : target_A1_1_1_4_5_8_10_B2_60 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_5_8_10_B2_60_isotropic : matBilin ℤ cert_A1_1_1_4_5_8_10_B2_60.G target_A1_1_1_4_5_8_10_B2_60 target_A1_1_1_4_5_8_10_B2_60 = 0 := by decide +kernel

theorem target_A1_1_1_4_5_8_10_B2_60_pair_two : matBilin ℤ cert_A1_1_1_4_5_8_10_B2_60.G cert_A1_1_1_4_5_8_10_B2_60.uVec target_A1_1_1_4_5_8_10_B2_60 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
