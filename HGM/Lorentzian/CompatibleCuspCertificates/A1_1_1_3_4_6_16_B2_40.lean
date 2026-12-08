import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.3.4.6.16_B2.40.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_3_4_6_16_B2_40 : ℕ := 19851223073220

private def shortC_A1_1_1_3_4_6_16_B2_40 : Fin 15 → ℕ := ![9925611536610, 4962805768305, 1985122307322, 17413353573, 29022255955, 10404204965, 643559070, 1930677210, 1547732970, 381534174, 16487726805, 472648168410, 21345401154, 1685163249, 20060183316096]

private def shortU_A1_1_1_3_4_6_16_B2_40 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, 0, -1, -1, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1], ![0, 4, -2, 1, -2, -1, 0, 0, 0, 1, 0, -1, -2, 1, 1], ![0, 0, 5, -2, 1, 1, -1, -2, 1, -1, 1, -1, -1, -1, 2], ![0, 0, 0, 57, 24, -11, 6, 12, -6, -9, -6, 21, -24, 11, -27], ![0, 0, 0, 0, 36, -7, -10, -1, 10, 15, -9, 3, 2, -12, -12], ![0, 0, 0, 0, 0, 53, 2, -25, -2, -21, -9, 3, 14, -24, 24], ![0, 0, 0, 0, 0, 0, 194, -40, -35, 30, 81, -27, 86, -49, -57], ![0, 0, 0, 0, 0, 0, 0, 106, 20, -31, 23, -40, 34, 28, -9], ![0, 0, 0, 0, 0, 0, 0, 0, 121, -10, 57, 23, 52, 21, 33], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 215, 45, 50, 92, -28, 77], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 12, -2, -5, 3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -1, 1, -2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, -4, 11], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 41], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_3_4_6_16_B2_40 : Fin 15 → ℤ := ![0, 5, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0]

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_000 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      14 (by decide) 19642262830344 [-1] = true := by
  decide +kernel

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_001 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      12 (by decide) 8933050382949 [-1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_002 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      11 (by decide) 992561153661 [-1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 59 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_003 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      11 (by decide) 23679673237341 [0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_004 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      11 (by decide) 12336117195501 [1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 78 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_005 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      12 (by decide) 24152321405751 [0, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (24152321405751 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (24152321405751 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 24152321405751 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 992561153661 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        11 (by decide) r [-1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_002
  · have hrem : 24152321405751 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 23679673237341 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        11 (by decide) r [0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_003
  · have hrem : 24152321405751 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 12336117195501 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        11 (by decide) r [1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_004

/-- Exact subtree with 85 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_006 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      13 (by decide) 24493847824215 [-1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (24493847824215 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (24493847824215 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 24493847824215 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 8933050382949 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        12 (by decide) r [-1, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_001
  · have hrem : 24493847824215 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 24152321405751 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        12 (by decide) r [0, -1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_005

/-- Exact subtree with 42 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_007 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      12 (by decide) 19189515637446 [-1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 47 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_008 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      11 (by decide) 22687112083680 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 56 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_009 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      10 (by decide) 26776068331320 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 29 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_010 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      9 (by decide) 22066028953290 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 19 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_011 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      8 (by decide) 17042087732670 [-1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_012 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      7 (by decide) 18009357014880 [-1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 40 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_013 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      7 (by decide) 39702446146440 [0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_014 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      7 (by decide) 18009357014880 [1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 71 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_015 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      8 (by decide) 39702446146440 [0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 7)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 18009357014880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        7 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_012
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 39702446146440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        7 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_013
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 18009357014880 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        7 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_014

/-- Exact subtree with 19 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_016 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      8 (by decide) 17042087732670 [1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 110 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_017 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      9 (by decide) 39702446146440 [0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 8)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 17042087732670 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        8 (by decide) r [-1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_011
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 39702446146440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        8 (by decide) r [0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_015
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 17042087732670 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        8 (by decide) r [1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_016

/-- Exact subtree with 29 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_018 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      9 (by decide) 22066028953290 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 169 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_019 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      10 (by decide) 39702446146440 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 22066028953290 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_010
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 39702446146440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_017
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 22066028953290 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_018

/-- Exact subtree with 56 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_020 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      10 (by decide) 26776068331320 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 282 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_021 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      11 (by decide) 39702446146440 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 26776068331320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_009
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 39702446146440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_019
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 26776068331320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_020

/-- Exact subtree with 47 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_022 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      11 (by decide) 22687112083680 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 377 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_023 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      12 (by decide) 39702446146440 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 22687112083680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_008
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 39702446146440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_021
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 22687112083680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_022

/-- Exact subtree with 42 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_024 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      12 (by decide) 19189515637446 [1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 462 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_025 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      13 (by decide) 39702446146440 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 19189515637446 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_007
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 39702446146440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_023
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 19189515637446 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_024

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_026 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      11 (by decide) 12336117195501 [-1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 59 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_027 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      11 (by decide) 23679673237341 [0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_028 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      11 (by decide) 992561153661 [1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 78 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_029 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      12 (by decide) 24152321405751 [0, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (24152321405751 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (24152321405751 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 24152321405751 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 12336117195501 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        11 (by decide) r [-1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_026
  · have hrem : 24152321405751 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 23679673237341 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        11 (by decide) r [0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_027
  · have hrem : 24152321405751 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 992561153661 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        11 (by decide) r [1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_028

/-- Exact subtree with 6 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_030 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      12 (by decide) 8933050382949 [1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 85 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_031 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      13 (by decide) 24493847824215 [1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (24493847824215 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (24493847824215 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 24493847824215 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 24152321405751 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        12 (by decide) r [0, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_029
  · have hrem : 24493847824215 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 8933050382949 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        12 (by decide) r [1, 1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_030

/-- Exact subtree with 633 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_032 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      14 (by decide) 39702446146440 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 24493847824215 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_006
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 39702446146440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_025
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 24493847824215 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_031

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_033 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      14 (by decide) 19642262830344 [1] = true := by
  decide +kernel

/-- Exact subtree with 742 recursive nodes. -/
private theorem shortChunk_A1_1_1_3_4_6_16_B2_40_034 :
    checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
      15 (by decide) 39702446146440 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (39702446146440 / shortC_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 19642262830344 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_000
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 39702446146440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_032
  · have hrem : 39702446146440 - (shortC_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_3_4_6_16_B2_40 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 19642262830344 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 (List.ofFn shortV_A1_1_1_3_4_6_16_B2_40)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_3_4_6_16_B2_40_033

private theorem shortCheck_A1_1_1_3_4_6_16_B2_40 :
    checkShortVectors shortM_A1_1_1_3_4_6_16_B2_40 shortC_A1_1_1_3_4_6_16_B2_40 shortU_A1_1_1_3_4_6_16_B2_40 shortV_A1_1_1_3_4_6_16_B2_40 = true := by
  exact shortChunk_A1_1_1_3_4_6_16_B2_40_034

/-- Exact cusp certificate: 48 norm-two roots, 742 DFS nodes. -/
def cert_A1_1_1_3_4_6_16_B2_40 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 16, 16, 17, 20, 23, 24, 25], ![4, 2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 16, 16, 17, 20, 23, 24], ![7, 4, 2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 16, 16, 17, 20, 23], ![8, 7, 4, 2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 16, 16, 17, 20], ![8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 16, 16, 17], ![8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 16, 16], ![9, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 16], ![12, 9, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 9, 12, 15, 16], ![15, 12, 9, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 9, 12, 15], ![16, 15, 12, 9, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 9, 12], ![16, 16, 15, 12, 9, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8, 9], ![16, 16, 16, 15, 12, 9, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8, 8], ![17, 16, 16, 16, 15, 12, 9, 8, 8, 8, 7, 4, 2, 4, 7, 8, 8], ![20, 17, 16, 16, 16, 15, 12, 9, 8, 8, 8, 7, 4, 2, 4, 7, 8], ![23, 20, 17, 16, 16, 16, 15, 12, 9, 8, 8, 8, 7, 4, 2, 4, 7], ![24, 23, 20, 17, 16, 16, 16, 15, 12, 9, 8, 8, 8, 7, 4, 2, 4], ![25, 24, 23, 20, 17, 16, 16, 16, 15, 12, 9, 8, 8, 8, 7, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, -2, 3, 3, 2, -3, 0, 2, 0, 0, 0, 0, 2, -5, -3, -4, 2], ![-1, 3, -4, -4, -3, 3, 0, -3, 0, 0, 0, 0, -2, 6, 4, 5, -2], ![0, -2, 2, 2, 2, -1, 0, 2, 0, 0, 0, 0, 1, -3, -2, -3, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -2, 1, 4, 2, -2, 1, 2, 0, 0, -1, 0, 3, -4, -2, -2, 0], ![0, 2, 0, -4, -2, 2, -2, -1, 0, 0, 2, 0, -4, 4, 2, 1, 0], ![0, -2, 0, 3, 2, -2, 2, 0, 1, 0, -2, 0, 3, -3, -1, 1, 0], ![0, 1, 0, -1, -2, 2, -2, 1, -2, 1, 2, 1, -2, 3, 0, -1, 0], ![0, 0, 0, 0, 1, -2, 2, -2, 2, -2, -1, -2, 1, -3, -1, 0, 0], ![0, 0, 0, 0, 0, 1, -2, 2, -2, 2, 0, 3, 0, 2, 2, 1, 0], ![0, 0, 0, 0, 0, 0, 1, -2, 2, -2, 1, -4, 1, -3, -3, -4, 0], ![0, 0, 0, 0, 0, 0, 0, 1, -2, 2, -2, 4, -2, 3, 4, 6, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 2, -4, 3, -3, -4, -6, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 3, -4, 3, 4, 5, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 3, -2, -3, -3, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, 2, 2, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![5, 8, 6, 3, 5, 7, 8, 11, 12, 11, 13, 16, 18, 21, 22, 21, 24], ![-4, -7, -6, -3, -3, -4, -5, -7, -7, -5, -5, -6, -7, -9, -9, -7, -8], ![2, 3, 2, 1, 2, 3, 4, 5, 5, 5, 6, 7, 8, 9, 9, 9, 10], ![2, 4, 4, 2, 2, 3, 4, 6, 7, 6, 6, 7, 8, 10, 11, 10, 10], ![3, 5, 4, 2, 3, 5, 6, 7, 7, 7, 9, 11, 12, 13, 13, 13, 16], ![0, 0, 0, 0, 0, -1, -2, -2, -2, -2, -1, -1, -2, -2, -1, 0, 0], ![3, 5, 4, 2, 3, 4, 4, 5, 5, 4, 5, 7, 8, 9, 9, 8, 10], ![2, 3, 2, 1, 2, 3, 3, 3, 3, 3, 4, 5, 6, 7, 7, 7, 9], ![0, 0, 0, 0, 0, -1, -2, -2, -2, -2, -2, -3, -4, -3, -2, -3, -4], ![3, 5, 4, 2, 3, 4, 4, 5, 5, 4, 5, 6, 6, 7, 8, 8, 9], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2], ![-1, -2, -2, -1, -1, -1, -1, -2, -2, -1, -1, -1, -1, -2, -2, -1, -1], ![-3, -5, -4, -2, -3, -4, -4, -5, -5, -4, -5, -6, -6, -7, -7, -6, -8], ![-1, -2, -2, -1, -1, -2, -3, -4, -4, -3, -3, -4, -5, -6, -6, -5, -6], ![3, 5, 4, 2, 3, 5, 6, 7, 7, 6, 7, 9, 10, 11, 11, 10, 12], ![6, 9, 7, 3, 4, 7, 9, 11, 11, 10, 12, 15, 17, 19, 19, 18, 21]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, -1, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1], ![0, 4, -2, 1, -2, -1, 0, 0, 0, 1, 0, -1, -2, 1, 1], ![-1, -2, 4, -1, 2, 1, 0, -1, 1, -1, 1, 0, 1, -1, 1], ![-1, 1, -1, 4, 1, -1, 1, 1, 0, 0, 0, 1, -1, 1, -1], ![-1, -2, 2, 1, 4, 0, 0, 0, 1, 0, 0, 1, 1, -1, -1], ![0, -1, 1, -1, 0, 2, 0, -1, 0, -1, 0, 0, 1, -1, 1], ![-1, 0, 0, 1, 0, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0], ![0, 0, -1, 1, 0, -1, 0, 2, 0, 0, 0, 0, 0, 1, -1], ![-1, 0, 1, 0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 0, 1], ![0, 1, -1, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1], ![0, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, -1], ![-1, -2, 1, -1, 1, 1, 1, 0, 1, 0, 1, 0, 4, -1, 1], ![0, 1, -1, 1, -1, -1, 0, 1, 0, 0, 0, 0, -1, 2, 0], ![-1, 1, 1, -1, -1, 1, 0, -1, 1, 0, 1, -1, 1, 0, 4]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![6, -12, 12, 19, 15, -9, 0, 12, 0, 0, 0, 0, 14, -25, -14, -20, 3], ![9, -17, 20, 27, 20, -17, 0, 17, 0, 0, 0, 0, 20, -38, -20, -29, 8], ![7, -12, 16, 21, 13, -15, 0, 12, 0, 0, 0, 0, 15, -30, -15, -22, 8], ![3, -5, 8, 8, 5, -8, 0, 5, 0, 0, 0, 0, 6, -13, -6, -9, 6], ![4, -8, 8, 11, 8, -9, 1, 8, 0, 0, -1, 0, 9, -15, -9, -13, 7], ![7, -13, 12, 21, 14, -14, 2, 14, 0, 0, -2, 0, 16, -27, -16, -24, 8], ![9, -16, 18, 25, 19, -19, 1, 18, 1, 0, -1, 0, 20, -37, -19, -31, 10], ![11, -21, 24, 30, 23, -24, 0, 22, 2, 1, 0, 1, 24, -45, -22, -36, 14], ![11, -22, 23, 32, 20, -24, 1, 22, 1, 2, 0, 2, 23, -43, -23, -34, 15], ![10, -20, 20, 29, 17, -23, 2, 21, 0, 1, 0, 2, 20, -38, -22, -30, 14], ![12, -24, 23, 34, 23, -27, 1, 26, 1, 0, 0, 2, 25, -46, -26, -38, 15], ![15, -30, 28, 44, 30, -31, 0, 31, 2, 1, 0, 2, 32, -59, -32, -49, 16], ![17, -34, 34, 50, 34, -35, 0, 34, 1, 2, 1, 2, 36, -69, -36, -54, 18], ![19, -38, 40, 55, 37, -41, 0, 38, 0, 1, 2, 2, 40, -78, -40, -59, 22], ![19, -38, 39, 56, 35, -42, 0, 38, 0, 0, 1, 2, 39, -78, -40, -59, 23], ![18, -36, 36, 53, 33, -40, 0, 36, 0, 0, 0, 1, 36, -74, -38, -56, 22], ![21, -42, 42, 61, 41, -46, 0, 42, 0, 0, 0, 0, 43, -86, -44, -66, 25]])
    · decide +kernel
    · decide +kernel
  M := 19851223073220
  M_pos := by decide +kernel
  c := ![9925611536610, 4962805768305, 1985122307322, 17413353573, 29022255955, 10404204965, 643559070, 1930677210, 1547732970, 381534174, 16487726805, 472648168410, 21345401154, 1685163249, 20060183316096]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, -1, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1], ![0, 4, -2, 1, -2, -1, 0, 0, 0, 1, 0, -1, -2, 1, 1], ![0, 0, 5, -2, 1, 1, -1, -2, 1, -1, 1, -1, -1, -1, 2], ![0, 0, 0, 57, 24, -11, 6, 12, -6, -9, -6, 21, -24, 11, -27], ![0, 0, 0, 0, 36, -7, -10, -1, 10, 15, -9, 3, 2, -12, -12], ![0, 0, 0, 0, 0, 53, 2, -25, -2, -21, -9, 3, 14, -24, 24], ![0, 0, 0, 0, 0, 0, 194, -40, -35, 30, 81, -27, 86, -49, -57], ![0, 0, 0, 0, 0, 0, 0, 106, 20, -31, 23, -40, 34, 28, -9], ![0, 0, 0, 0, 0, 0, 0, 0, 121, -10, 57, 23, 52, 21, 33], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 215, 45, 50, 92, -28, 77], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 12, -2, -5, 3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -1, 1, -2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, -4, 11], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 95, 41], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![2, 3, 1, 1, 2, 2, 0, 1, -1, 0, 1, 0, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 5, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_3_4_6_16_B2_40

def target_A1_1_1_3_4_6_16_B2_40 : Fin 17 → ℤ := ![1, -2, 3, -4, 4, -4, 3, -2, 2, -2, 3, -4, 4, -4, 3, -2, 1]

theorem target_A1_1_1_3_4_6_16_B2_40_dual : cert_A1_1_1_3_4_6_16_B2_40.G.mulVec target_A1_1_1_3_4_6_16_B2_40 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_3_4_6_16_B2_40_first : target_A1_1_1_3_4_6_16_B2_40 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_3_4_6_16_B2_40_isotropic : matBilin ℤ cert_A1_1_1_3_4_6_16_B2_40.G target_A1_1_1_3_4_6_16_B2_40 target_A1_1_1_3_4_6_16_B2_40 = 0 := by decide +kernel

theorem target_A1_1_1_3_4_6_16_B2_40_pair_two : matBilin ℤ cert_A1_1_1_3_4_6_16_B2_40.G cert_A1_1_1_3_4_6_16_B2_40.uVec target_A1_1_1_3_4_6_16_B2_40 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
