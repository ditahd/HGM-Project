import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.9.18_B2.15.30.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_9_18_B2_15_30 : ℕ := 120

private def shortC_A1_1_1_4_9_18_B2_15_30 : Fin 15 → ℕ := ![60, 60, 60, 30, 20, 10, 6, 30, 6, 30, 5, 45, 40, 120, 120]

private def shortU_A1_1_1_4_9_18_B2_15_30 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, 0, 0, -1, 0, 0, 0, -1, 0, -1, -1, -1, -1, -1, -1], ![0, 2, 0, 0, -1, -1, -1, 0, -1, 0, -1, -1, -1, -1, -1], ![0, 0, 2, -1, 0, 0, 0, -1, 0, 0, -1, -1, -1, -1, -1], ![0, 0, 0, 2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 3, 1, -1, 0, 1, 0, 1, 1, -1, -1, -1], ![0, 0, 0, 0, 0, 4, -1, 0, -2, 0, -2, -2, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 5, 0, -2, 0, -2, 2, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -1, 1, -2, -2, -2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_9_18_B2_15_30 : Fin 15 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 1, 1]

/-- Exact subtree with 38 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_000 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      14 (by decide) 120 [-1] = true := by
  decide +kernel

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_001 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      13 (by decide) 120 [-1, 0] = true := by
  decide +kernel

/-- Exact subtree with 9 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_002 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      12 (by decide) 80 [-1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_003 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      11 (by decide) 60 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_004 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      10 (by decide) 60 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 36 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_005 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      9 (by decide) 120 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 53 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_006 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      8 (by decide) 144 [-1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_007 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      7 (by decide) 120 [-1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 20 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_008 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      6 (by decide) 90 [-1, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_009 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      5 (by decide) 80 [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 50 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_010 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      5 (by decide) 240 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_011 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      5 (by decide) 80 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 77 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_012 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      6 (by decide) 240 [0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 5)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 80 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        5 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_009
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        5 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_010
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 80 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        5 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_011

/-- Exact subtree with 20 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_013 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      6 (by decide) 90 [1, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 118 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_014 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      7 (by decide) 240 [0, 0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 6)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 90 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        6 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_008
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        6 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_012
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 90 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        6 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_013

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_015 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      7 (by decide) 120 [1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 161 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_016 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      8 (by decide) 240 [0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 7)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        7 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_007
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        7 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_014
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        7 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_015

/-- Exact subtree with 53 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_017 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      8 (by decide) 144 [1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 268 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_018 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      9 (by decide) 240 [0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 8)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 144 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        8 (by decide) r [-1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_006
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        8 (by decide) r [0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_016
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 144 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        8 (by decide) r [1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_017

/-- Exact subtree with 36 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_019 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      9 (by decide) 120 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 341 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_020 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      10 (by decide) 240 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_005
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_018
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_019

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_021 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      10 (by decide) 60 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 356 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_022 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      11 (by decide) 240 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 60 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_004
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_020
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 60 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_021

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_023 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      11 (by decide) 60 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 373 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_024 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      12 (by decide) 240 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 60 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_003
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_022
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 60 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_023

/-- Exact subtree with 9 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_025 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      12 (by decide) 80 [1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 392 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_026 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      13 (by decide) 240 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 80 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_002
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_024
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 80 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_025

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_027 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      13 (by decide) 120 [1, 0] = true := by
  decide +kernel

/-- Exact subtree with 435 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_028 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      14 (by decide) 240 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_001
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_026
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_027

/-- Exact subtree with 38 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_029 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      14 (by decide) 120 [1] = true := by
  decide +kernel

/-- Exact subtree with 512 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_9_18_B2_15_30_030 :
    checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
      15 (by decide) 240 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (240 / shortC_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_000
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 240 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_028
  · have hrem : 240 - (shortC_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_9_18_B2_15_30 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 120 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 (List.ofFn shortV_A1_1_1_4_9_18_B2_15_30)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_9_18_B2_15_30_029

private theorem shortCheck_A1_1_1_4_9_18_B2_15_30 :
    checkShortVectors shortM_A1_1_1_4_9_18_B2_15_30 shortC_A1_1_1_4_9_18_B2_15_30 shortU_A1_1_1_4_9_18_B2_15_30 shortV_A1_1_1_4_9_18_B2_15_30 = true := by
  exact shortChunk_A1_1_1_4_9_18_B2_15_30_030

/-- Exact cusp certificate: 82 norm-two roots, 512 DFS nodes. -/
def cert_A1_1_1_4_9_18_B2_15_30 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 7, 8, 9, 12, 15, 16, 17, 20, 24, 28, 32, 36, 40, 44, 48], ![4, 2, 4, 7, 8, 9, 12, 15, 16, 17, 20, 24, 28, 32, 36, 40, 44], ![7, 4, 2, 4, 7, 8, 9, 12, 15, 16, 17, 20, 24, 28, 32, 36, 40], ![8, 7, 4, 2, 4, 7, 8, 9, 12, 15, 16, 17, 20, 24, 28, 32, 36], ![9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 15, 16, 17, 20, 24, 28, 32], ![12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 15, 16, 17, 20, 24, 28], ![15, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 15, 16, 17, 20, 24], ![16, 15, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 15, 16, 17, 20], ![17, 16, 15, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 15, 16, 17], ![20, 17, 16, 15, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 15, 16], ![24, 20, 17, 16, 15, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12, 15], ![28, 24, 20, 17, 16, 15, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9, 12], ![32, 28, 24, 20, 17, 16, 15, 12, 9, 8, 7, 4, 2, 4, 7, 8, 9], ![36, 32, 28, 24, 20, 17, 16, 15, 12, 9, 8, 7, 4, 2, 4, 7, 8], ![40, 36, 32, 28, 24, 20, 17, 16, 15, 12, 9, 8, 7, 4, 2, 4, 7], ![44, 40, 36, 32, 28, 24, 20, 17, 16, 15, 12, 9, 8, 7, 4, 2, 4], ![48, 44, 40, 36, 32, 28, 24, 20, 17, 16, 15, 12, 9, 8, 7, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 0, 0, -1, -2, 0, 2, -1, 1, -5, -1, -4, 1, -5, 6, 5, 2], ![-1, 0, 0, 2, 2, 0, -3, 1, -2, 7, 2, 5, -2, 6, -9, -7, -2], ![0, 0, 0, -1, -1, 0, 2, 0, 1, -4, -1, -3, 1, -3, 5, 3, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 1, -2, 0, 2, -2, -2, -3, 1, -5, -2, -4, -1, -1, 0], ![0, -2, 1, -2, 2, 0, -1, 1, 4, 1, -2, 5, 3, 3, 3, 3, 0], ![0, 2, -2, 1, -1, 0, 0, 0, -3, -1, 0, -3, 0, -3, 1, 1, 0], ![0, -2, 2, 0, 0, 0, 0, -1, 2, 3, 2, 2, -2, 3, -5, -4, 0], ![0, 1, -2, 1, 0, 0, 0, 2, -2, -4, -2, -2, 2, -2, 6, 4, 0], ![0, 0, 1, -2, 0, 1, 1, -1, 2, 4, 2, 2, -1, 2, -5, -4, 0], ![0, 0, 0, 2, 1, -2, -2, 0, -2, -3, -1, -2, -1, -1, 2, 2, 0], ![0, 0, 0, -2, -2, 2, 3, -1, 2, 1, 0, 2, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 2, -2, -4, 2, 0, -1, -2, -1, 2, -1, 3, 3, 0], ![0, 0, 0, 0, -2, 1, 3, -2, -2, 2, 4, 0, -4, 2, -6, -5, 0], ![0, 0, 0, 0, 1, 0, -2, 2, 2, -2, -4, 0, 4, -2, 6, 4, 0], ![0, 0, 0, 0, 0, 0, 1, -1, -2, 2, 4, 0, -3, 2, -5, -4, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -2, 0, 1, -1, 2, 2, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![4, 7, 6, 3, 4, 8, 11, 12, 15, 20, 24, 27, 28, 30, 37, 44, 47], ![1, 2, 2, 1, 1, 2, 3, 4, 5, 7, 10, 13, 14, 15, 19, 23, 24], ![4, 7, 6, 3, 4, 8, 11, 12, 14, 18, 22, 25, 26, 28, 35, 42, 45], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2], ![-3, -6, -6, -3, -3, -6, -7, -6, -7, -10, -12, -13, -14, -15, -17, -20, -22], ![2, 4, 4, 2, 2, 4, 5, 5, 6, 8, 10, 12, 13, 14, 17, 21, 23], ![-4, -7, -6, -3, -5, -10, -12, -11, -13, -18, -21, -22, -24, -28, -33, -37, -40], ![0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 1, 0, 1, 2, 2], ![-1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 1, 1, 1, 2, 3, 3], ![0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 3, 4, 3, 2, 4, 6, 5], ![-1, -2, -2, -1, -2, -4, -5, -5, -6, -8, -9, -10, -12, -14, -16, -18, -20], ![7, 12, 10, 5, 8, 15, 17, 16, 20, 27, 31, 34, 38, 43, 50, 57, 62], ![4, 7, 6, 3, 5, 10, 12, 12, 15, 20, 23, 25, 28, 32, 37, 42, 46], ![-1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1], ![-1, -2, -2, -1, -1, -2, -2, -1, -1, -2, -2, -1, -1, -2, -2, -1, -1], ![6, 9, 7, 3, 5, 10, 11, 10, 13, 18, 20, 21, 24, 28, 32, 36, 40]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, 0, -1, 0, 0, 0, -1, 0, -1, -1, -1, -1, -1, -1], ![0, 2, 0, 0, -1, -1, -1, 0, -1, 0, -1, -1, -1, -1, -1], ![0, 0, 2, -1, 0, 0, 0, -1, 0, 0, -1, -1, -1, -1, -1], ![-1, 0, -1, 2, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1], ![0, -1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0], ![0, -1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 1, 1], ![-1, 0, -1, 1, 0, 0, 0, 2, 0, 0, 1, 1, 1, 1, 1], ![0, -1, 0, 0, 1, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0], ![-1, -1, -1, 1, 1, 0, 0, 1, 1, 0, 4, 2, 2, 2, 2], ![-1, -1, -1, 1, 1, 0, 1, 1, 1, 0, 2, 4, 1, 1, 1], ![-1, -1, -1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 4, 2, 2], ![-1, -1, -1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 2, 4, 3], ![-1, -1, -1, 1, 0, 0, 1, 1, 0, 0, 2, 1, 2, 3, 4]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![6, 0, 0, 0, -12, 0, 12, -6, 0, -24, -2, -25, 1, -22, 19, 13, 3], ![9, 0, 0, 0, -18, 1, 18, -9, 0, -36, -2, -37, 0, -34, 29, 21, 8], ![7, 0, 0, 0, -14, 2, 14, -7, 0, -28, -1, -28, 0, -27, 22, 17, 8], ![3, 0, 0, 0, -6, 1, 6, -3, 0, -12, 0, -12, -1, -12, 10, 8, 6], ![5, 1, 0, 1, -11, 0, 10, -5, -1, -20, -1, -21, -3, -21, 17, 12, 9], ![10, 2, 1, 2, -22, 0, 20, -10, -2, -41, -2, -43, -4, -43, 31, 22, 14], ![11, 2, 2, 1, -23, 0, 22, -11, -2, -46, -2, -47, -3, -48, 33, 24, 15], ![10, 2, 2, 0, -20, 0, 20, -11, -2, -41, -2, -42, -2, -45, 30, 21, 14], ![13, 1, 2, 1, -26, 0, 26, -15, -2, -52, -2, -54, -2, -58, 40, 27, 17], ![18, 0, 1, 2, -36, 1, 37, -19, -2, -72, -2, -74, -1, -78, 56, 39, 22], ![20, 0, 0, 1, -39, 2, 42, -20, -1, -80, -2, -82, 0, -86, 62, 44, 25], ![21, 0, 0, 0, -40, 2, 44, -22, 0, -84, -2, -85, -1, -90, 66, 46, 28], ![24, 0, 0, 1, -47, 2, 50, -26, 0, -96, -2, -96, -2, -103, 76, 52, 32], ![28, 0, 0, 2, -56, 1, 58, -29, 0, -113, -2, -113, -2, -120, 88, 61, 36], ![32, 1, 0, 1, -64, 0, 66, -32, 0, -130, -3, -130, -2, -136, 100, 70, 40], ![36, 2, 1, 0, -72, 0, 73, -37, 0, -146, -4, -146, -2, -153, 112, 77, 44], ![40, 1, 2, 0, -80, 0, 80, -42, 0, -162, -3, -161, -1, -170, 125, 85, 48]])
    · decide +kernel
    · decide +kernel
  M := 120
  M_pos := by decide +kernel
  c := ![60, 60, 60, 30, 20, 10, 6, 30, 6, 30, 5, 45, 40, 120, 120]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, 0, -1, 0, 0, 0, -1, 0, -1, -1, -1, -1, -1, -1], ![0, 2, 0, 0, -1, -1, -1, 0, -1, 0, -1, -1, -1, -1, -1], ![0, 0, 2, -1, 0, 0, 0, -1, 0, 0, -1, -1, -1, -1, -1], ![0, 0, 0, 2, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 3, 1, -1, 0, 1, 0, 1, 1, -1, -1, -1], ![0, 0, 0, 0, 0, 4, -1, 0, -2, 0, -2, -2, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 5, 0, -2, 0, -2, 2, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -1, 1, -2, -2, -2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![4, 4, 3, 1, -2, 3, 2, 1, 1, 2, 4, 0, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 1, 1]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_9_18_B2_15_30

def target_A1_1_1_4_9_18_B2_15_30 : Fin 17 → ℤ := ![1, -2, 2, -2, 1, 0, 1, -2, 2, -2, 1, 0, 1, -2, 2, -2, 1]

theorem target_A1_1_1_4_9_18_B2_15_30_dual : cert_A1_1_1_4_9_18_B2_15_30.G.mulVec target_A1_1_1_4_9_18_B2_15_30 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_9_18_B2_15_30_first : target_A1_1_1_4_9_18_B2_15_30 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_9_18_B2_15_30_isotropic : matBilin ℤ cert_A1_1_1_4_9_18_B2_15_30.G target_A1_1_1_4_9_18_B2_15_30 target_A1_1_1_4_9_18_B2_15_30 = 0 := by decide +kernel

theorem target_A1_1_1_4_9_18_B2_15_30_pair_two : matBilin ℤ cert_A1_1_1_4_9_18_B2_15_30.G cert_A1_1_1_4_9_18_B2_15_30.uVec target_A1_1_1_4_9_18_B2_15_30 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
