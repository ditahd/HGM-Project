import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.9.18_B2.48.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_9_18_B2_48 : ℕ := 696540

private def shortC_A1_1_1_4_9_18_B2_48 : Fin 15 → ℕ := ![348270, 348270, 116090, 116090, 58045, 174135, 58045, 348270, 116090, 4465, 5358, 174135, 1833, 390, 711360]

private def shortU_A1_1_1_4_9_18_B2_48 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, -1, -1, -1, -1], ![0, 2, 0, -1, 0, 0, -1, 0, -1, -1, -1, 0, -1, -1, -1], ![0, 0, 3, 0, 1, 1, 0, 0, 1, 0, 0, 1, -1, 1, -1], ![0, 0, 0, 3, 0, 0, 1, 0, 1, -1, 1, 0, 1, 1, -1], ![0, 0, 0, 0, 4, -2, 0, 0, 1, 0, 0, 1, -1, -2, -1], ![0, 0, 0, 0, 0, 2, 0, 0, -1, 0, 0, -1, -1, 0, -1], ![0, 0, 0, 0, 0, 0, 4, 0, -2, -1, -2, 0, -2, -2, -1], ![0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 0, -1, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 3, -1, 0, 0, 0, -1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 6, 0, -6, 4, 5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 3, -2, 4], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 9, -3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, -3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_9_18_B2_48 : Fin 15 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 1, 1, -2]

/-- Exact subtree with 29 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_000 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      14 (by decide) 681720 [-1] = true := by
  decide +kernel

/-- Exact subtree with 20 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_001 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      13 (by decide) 531570 [-1, 0] = true := by
  decide +kernel

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_002 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      12 (by decide) 731367 [-1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 44 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_003 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      11 (by decide) 696540 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_004 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      10 (by decide) 857280 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 24 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_005 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      9 (by decide) 638495 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_006 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      8 (by decide) 348270 [-1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_007 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      7 (by decide) 0 [-1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_008 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      6 (by decide) 464360 [-1, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 19 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_009 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      5 (by decide) 696540 [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 50 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_010 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      5 (by decide) 1393080 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 19 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_011 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      5 (by decide) 696540 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 89 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_012 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      6 (by decide) 1393080 [0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 5)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 696540 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        5 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_009
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 1393080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        5 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_010
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 696540 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        5 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_011

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_013 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      6 (by decide) 464360 [1, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 116 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_014 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      7 (by decide) 1393080 [0, 0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 6)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 464360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        6 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_008
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 1393080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        6 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_012
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 464360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        6 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_013

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_015 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      7 (by decide) 0 [1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 133 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_016 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      8 (by decide) 1393080 [0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 7)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        7 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_007
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 1393080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        7 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_014
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 0 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        7 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_015

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_017 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      8 (by decide) 348270 [1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 140 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_018 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      9 (by decide) 1393080 [0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 8)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 348270 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        8 (by decide) r [-1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_006
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 1393080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        8 (by decide) r [0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_016
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 348270 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        8 (by decide) r [1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_017

/-- Exact subtree with 24 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_019 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      9 (by decide) 638495 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 189 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_020 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      10 (by decide) 1393080 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 638495 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_005
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 1393080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_018
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 638495 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_019

/-- Exact subtree with 54 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_021 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      10 (by decide) 857280 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 298 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_022 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      11 (by decide) 1393080 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 857280 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_004
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 1393080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_020
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 857280 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_021

/-- Exact subtree with 44 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_023 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      11 (by decide) 696540 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 387 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_024 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      12 (by decide) 1393080 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 696540 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_003
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 1393080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_022
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 696540 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_023

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_025 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      12 (by decide) 731367 [1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 434 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_026 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      13 (by decide) 1393080 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 731367 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_002
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 1393080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_024
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 731367 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_025

/-- Exact subtree with 20 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_027 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      13 (by decide) 531570 [1, 0] = true := by
  decide +kernel

/-- Exact subtree with 475 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_028 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      14 (by decide) 1393080 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 531570 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_001
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 1393080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_026
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 531570 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_027

/-- Exact subtree with 29 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_029 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      14 (by decide) 681720 [1] = true := by
  decide +kernel

/-- Exact subtree with 534 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_48_030 :
    checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
      15 (by decide) 1393080 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1393080 / shortC_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 681720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_000
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 1393080 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_028
  · have hrem : 1393080 - (shortC_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 681720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 (List.ofFn shortV_A1_1_1_4_9_18_B2_48)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_48_029

private theorem shortCheck_A1_1_1_4_9_18_B2_48 :
    checkShortVectors shortM_A1_1_1_4_9_18_B2_48 shortC_A1_1_1_4_9_18_B2_48 shortU_A1_1_1_4_9_18_B2_48 shortV_A1_1_1_4_9_18_B2_48 = true := by
  exact shortChunk_A1_1_1_4_9_18_B2_48_030

/-- Exact cusp certificate: 82 norm-two roots, 534 DFS nodes. -/
def cert_A1_1_1_4_9_18_B2_48 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 8, 12, 17, 24, 31, 36, 40, 44, 47, 48, 48, 48, 48, 48, 49], ![4, 2, 4, 8, 12, 17, 24, 31, 36, 40, 44, 47, 48, 48, 48, 48, 48], ![8, 4, 2, 4, 8, 12, 17, 24, 31, 36, 40, 44, 47, 48, 48, 48, 48], ![12, 8, 4, 2, 4, 8, 12, 17, 24, 31, 36, 40, 44, 47, 48, 48, 48], ![17, 12, 8, 4, 2, 4, 8, 12, 17, 24, 31, 36, 40, 44, 47, 48, 48], ![24, 17, 12, 8, 4, 2, 4, 8, 12, 17, 24, 31, 36, 40, 44, 47, 48], ![31, 24, 17, 12, 8, 4, 2, 4, 8, 12, 17, 24, 31, 36, 40, 44, 47], ![36, 31, 24, 17, 12, 8, 4, 2, 4, 8, 12, 17, 24, 31, 36, 40, 44], ![40, 36, 31, 24, 17, 12, 8, 4, 2, 4, 8, 12, 17, 24, 31, 36, 40], ![44, 40, 36, 31, 24, 17, 12, 8, 4, 2, 4, 8, 12, 17, 24, 31, 36], ![47, 44, 40, 36, 31, 24, 17, 12, 8, 4, 2, 4, 8, 12, 17, 24, 31], ![48, 47, 44, 40, 36, 31, 24, 17, 12, 8, 4, 2, 4, 8, 12, 17, 24], ![48, 48, 47, 44, 40, 36, 31, 24, 17, 12, 8, 4, 2, 4, 8, 12, 17], ![48, 48, 48, 47, 44, 40, 36, 31, 24, 17, 12, 8, 4, 2, 4, 8, 12], ![48, 48, 48, 48, 47, 44, 40, 36, 31, 24, 17, 12, 8, 4, 2, 4, 8], ![48, 48, 48, 48, 48, 47, 44, 40, 36, 31, 24, 17, 12, 8, 4, 2, 4], ![49, 48, 48, 48, 48, 48, 47, 44, 40, 36, 31, 24, 17, 12, 8, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 0, 0, 1, -1, 1, 1, -1, 0, 1, 1, 1, -3, 0, 3, 1, 16], ![-1, 0, 0, -2, 2, -1, -3, 2, -1, 0, -2, 0, 5, 2, -6, 0, -15], ![0, 0, 1, 2, -2, 0, 4, -3, 2, -2, 1, -2, -4, -3, 6, -3, 0], ![0, 0, -2, -2, 2, 0, -3, 4, -1, 1, 0, 2, 4, 1, -6, 3, 0], ![0, 0, 1, 2, 0, 0, 1, -2, 0, 1, 0, 0, -2, 1, 5, -1, 0], ![0, 1, 0, -1, -2, 0, 0, 0, 0, -2, 0, -2, 0, -3, -4, -1, 0], ![0, -2, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, -2, 2, 5, 2, 0], ![0, 2, 0, -1, 0, 0, -4, 0, -1, 1, -2, 2, 4, 2, -6, 0, 0], ![0, -2, 1, 2, -1, 0, 6, -1, 2, -2, 0, -3, -4, -3, 5, -3, 0], ![0, 1, -2, -2, 2, -1, -4, 2, -1, 1, 2, 4, 4, 2, -3, 4, 0], ![0, 0, 1, 2, -1, 2, 1, -1, 0, 1, -1, -1, -2, -1, 1, -2, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, 1, -4, 1, 4, 2, 0], ![0, 0, 0, 0, 0, 1, -3, 2, -1, 1, -2, 0, 6, 1, -6, -1, 0], ![0, 0, 0, 0, 0, -2, 4, -2, 2, -2, 1, -1, -6, -1, 6, -1, 0], ![0, 0, 0, 0, 0, 1, -3, 2, -1, 1, 0, 2, 5, 0, -5, 2, 0], ![0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, -1, -2, 0, 2, -1, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![-1275, -1360, -1333, -1223, -1141, -1059, -865, -614, -447, -336, -197, -85, -113, -226, -339, -479, -703], ![-1050, -1120, -1099, -1009, -941, -873, -713, -507, -369, -277, -162, -70, -93, -185, -277, -392, -577], ![1080, 1152, 1129, 1036, 967, 897, 732, 520, 379, 285, 167, 72, 95, 189, 283, 400, 588], ![690, 736, 721, 661, 616, 571, 466, 331, 241, 181, 106, 46, 60, 119, 179, 254, 374], ![-90, -96, -94, -87, -82, -76, -62, -44, -32, -24, -14, -6, -8, -17, -26, -36, -52], ![-1005, -1072, -1051, -964, -899, -834, -681, -483, -351, -264, -155, -67, -89, -178, -267, -377, -553], ![-960, -1024, -1004, -921, -859, -797, -651, -463, -337, -253, -148, -64, -84, -167, -251, -356, -524], ![-225, -240, -235, -216, -202, -187, -152, -108, -79, -59, -34, -15, -21, -41, -61, -87, -128], ![-1035, -1104, -1082, -992, -925, -858, -700, -497, -362, -272, -159, -69, -92, -182, -272, -385, -566], ![-435, -464, -456, -419, -390, -361, -295, -210, -152, -113, -66, -29, -39, -77, -116, -165, -242], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5], ![-360, -384, -376, -345, -322, -299, -244, -173, -126, -95, -56, -24, -32, -64, -96, -135, -198], ![-270, -288, -283, -260, -242, -224, -183, -130, -94, -70, -41, -18, -24, -48, -73, -104, -152], ![-255, -272, -266, -244, -228, -212, -173, -123, -90, -68, -40, -17, -22, -44, -66, -93, -137], ![165, 176, 173, 159, 148, 137, 112, 80, 58, 43, 25, 11, 14, 27, 41, 59, 87], ![46, 49, 48, 44, 41, 38, 31, 22, 16, 12, 7, 3, 4, 8, 12, 17, 25]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, -1, -1, -1, -1], ![0, 2, 0, -1, 0, 0, -1, 0, -1, -1, -1, 0, -1, -1, -1], ![-1, 0, 2, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0], ![0, -1, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0], ![-1, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], ![-1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, -1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 0, -1, 0, -1], ![-1, -1, 1, 1, 1, 0, 0, -1, 4, 0, 1, 1, 2, 1, 2], ![0, -1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 1], ![0, -1, 0, 1, 0, 0, 0, 0, 1, 1, 2, 0, 1, 1, 1], ![-1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0], ![-1, -1, 0, 1, 0, 0, 0, -1, 2, 0, 1, 0, 4, 2, 2], ![-1, -1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 2, 4, 1], ![-1, -1, 0, 0, 0, 0, 0, -1, 2, 1, 1, 0, 2, 1, 4]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![46, -2, 0, 46, -2, 48, 2, -4, 0, 45, 2, 90, -50, 44, 51, 44, -28], ![49, -1, 0, 48, -2, 50, 2, -4, -1, 49, 2, 96, -54, 47, 54, 47, 34], ![48, 0, 1, 46, -2, 48, 2, -4, -2, 47, 2, 94, -54, 46, 52, 45, 68], ![44, 1, 2, 41, -2, 44, 1, -4, -1, 41, 2, 86, -50, 41, 47, 39, 72], ![41, 2, 2, 37, -1, 41, 0, -3, 0, 38, 1, 80, -47, 37, 43, 35, 92], ![38, 3, 2, 34, 0, 37, 0, -2, -1, 36, 0, 74, -44, 34, 40, 32, 129], ![31, 4, 2, 27, 0, 29, 0, -1, -2, 28, 0, 60, -37, 27, 32, 25, 136], ![22, 4, 2, 18, 0, 20, -1, 0, -1, 18, 0, 42, -27, 18, 22, 16, 111], ![16, 4, 2, 12, 0, 14, -2, 0, 0, 13, -1, 30, -20, 12, 15, 11, 100], ![12, 3, 2, 9, 0, 10, -1, 0, -1, 11, -2, 22, -15, 9, 11, 9, 104], ![7, 2, 1, 5, 0, 5, 0, 0, -2, 7, -1, 13, -9, 6, 7, 6, 92], ![3, 1, 0, 2, 0, 2, 0, 0, -1, 4, 0, 6, -4, 3, 3, 3, 63], ![4, 0, 0, 4, 0, 4, 0, -1, 0, 7, 0, 8, -4, 4, 4, 5, 48], ![8, -1, 0, 9, 0, 9, 1, -2, -1, 13, 0, 16, -8, 9, 9, 11, 48], ![12, -2, -1, 14, 0, 14, 2, -2, -2, 18, 1, 24, -12, 15, 15, 16, 48], ![17, -2, -2, 19, 0, 19, 2, -2, -1, 23, 2, 34, -18, 21, 21, 21, 48], ![25, -2, -1, 27, -1, 27, 2, -3, 0, 31, 2, 49, -27, 28, 29, 29, 64]])
    · decide +kernel
    · decide +kernel
  M := 696540
  M_pos := by decide +kernel
  c := ![348270, 348270, 116090, 116090, 58045, 174135, 58045, 348270, 116090, 4465, 5358, 174135, 1833, 390, 711360]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, -1, -1, -1, -1], ![0, 2, 0, -1, 0, 0, -1, 0, -1, -1, -1, 0, -1, -1, -1], ![0, 0, 3, 0, 1, 1, 0, 0, 1, 0, 0, 1, -1, 1, -1], ![0, 0, 0, 3, 0, 0, 1, 0, 1, -1, 1, 0, 1, 1, -1], ![0, 0, 0, 0, 4, -2, 0, 0, 1, 0, 0, 1, -1, -2, -1], ![0, 0, 0, 0, 0, 2, 0, 0, -1, 0, 0, -1, -1, 0, -1], ![0, 0, 0, 0, 0, 0, 4, 0, -2, -1, -2, 0, -2, -2, -1], ![0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 0, -1, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 3, -1, 0, 0, 0, -1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 6, 0, -6, 4, 5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 3, -2, 4], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 9, -3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47, -3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![-2, -3, 2, 1, 0, -2, -2, -2, -4, -2, 1, 0, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 0, 0, 0, -5, 0, 0, 0, 1, 1, -2]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_9_18_B2_48

def target_A1_1_1_4_9_18_B2_48 : Fin 17 → ℤ := ![1, -2, 2, -2, 1, 0, 1, -2, 2, -2, 1, 0, 1, -2, 2, -2, 1]

theorem target_A1_1_1_4_9_18_B2_48_dual : cert_A1_1_1_4_9_18_B2_48.G.mulVec target_A1_1_1_4_9_18_B2_48 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_9_18_B2_48_first : target_A1_1_1_4_9_18_B2_48 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_9_18_B2_48_isotropic : matBilin ℤ cert_A1_1_1_4_9_18_B2_48.G target_A1_1_1_4_9_18_B2_48 target_A1_1_1_4_9_18_B2_48 = 0 := by decide +kernel

theorem target_A1_1_1_4_9_18_B2_48_pair_two : matBilin ℤ cert_A1_1_1_4_9_18_B2_48.G cert_A1_1_1_4_9_18_B2_48.uVec target_A1_1_1_4_9_18_B2_48 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
