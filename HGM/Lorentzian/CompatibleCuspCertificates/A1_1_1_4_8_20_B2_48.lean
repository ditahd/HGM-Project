import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.8.20_B2.48.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_8_20_B2_48 : ℕ := 125580

private def shortC_A1_1_1_4_8_20_B2_48 : Fin 15 → ℕ := ![62790, 62790, 20930, 10465, 20930, 6279, 6279, 10465, 31395, 6279, 966, 690, 598, 182, 174720]

private def shortU_A1_1_1_4_8_20_B2_48 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, 0, 0, 0, -1, 0, 0, -1, 0, -1, -1, -1, -1, -1, -1], ![0, 2, -1, -1, 0, -1, -1, 0, -1, 0, -1, 0, 0, -1, -1], ![0, 0, 3, 1, 0, 1, 1, 0, -1, 0, 1, 0, 0, 1, -1], ![0, 0, 0, 4, 0, 1, -2, 0, -1, 0, -2, 0, 0, -2, -1], ![0, 0, 0, 0, 3, 0, 0, 1, 0, -1, 1, -1, -1, 1, 1], ![0, 0, 0, 0, 0, 5, 2, 0, -1, 0, 2, 0, 0, -2, -1], ![0, 0, 0, 0, 0, 0, 4, 0, -2, 0, -1, 0, 0, 1, -2], ![0, 0, 0, 0, 0, 0, 0, 4, 0, -1, -2, -1, -1, -2, -2], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 1, 1, 2, -2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 4, 4, -2, -3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 1, -7, -4], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 7, -4], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, -11], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_8_20_B2_48 : Fin 15 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -15, 0, 0, 2, 1]

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_000 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      14 (by decide) 76440 [-1] = true := by
  decide +kernel

/-- Exact subtree with 35 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_001 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      13 (by decide) 154882 [-1, 0] = true := by
  decide +kernel

/-- Exact subtree with 53 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_002 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      12 (by decide) 116610 [-1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 40 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_003 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      11 (by decide) 115920 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_004 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      10 (by decide) 87906 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 24 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_005 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      9 (by decide) 94185 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 46 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_006 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      8 (by decide) 125580 [-1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_007 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      7 (by decide) 83720 [-1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 36 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_008 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      6 (by decide) 150696 [-1, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_009 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      5 (by decide) 94185 [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 52 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_010 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      5 (by decide) 251160 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_011 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      5 (by decide) 94185 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 83 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_012 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      6 (by decide) 251160 [0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 5)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 94185 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        5 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_009
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 251160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        5 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_010
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) (⟨5, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨5, by decide⟩ : Fin 15) 6 [0, 0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 94185 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        5 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_011

/-- Exact subtree with 36 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_013 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      6 (by decide) 150696 [1, 0, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 156 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_014 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      7 (by decide) 251160 [0, 0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 6)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 150696 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        6 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_008
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 251160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        6 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_012
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) (⟨6, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨6, by decide⟩ : Fin 15) 7 [0, 0, 0, 0, 0, 0, 0, 0]).natAbs) = 150696 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        6 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_013

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_015 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      7 (by decide) 83720 [1, 0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 185 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_016 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      8 (by decide) 251160 [0, 0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 7)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 83720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        7 (by decide) r [-1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_007
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 251160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        7 (by decide) r [0, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_014
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) (⟨7, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨7, by decide⟩ : Fin 15) 8 [0, 0, 0, 0, 0, 0, 0]).natAbs) = 83720 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        7 (by decide) r [1, 0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_015

/-- Exact subtree with 46 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_017 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      8 (by decide) 125580 [1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 278 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_018 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      9 (by decide) 251160 [0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 8)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 125580 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        8 (by decide) r [-1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_006
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 251160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        8 (by decide) r [0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_016
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 125580 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        8 (by decide) r [1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_017

/-- Exact subtree with 24 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_019 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      9 (by decide) 94185 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 327 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_020 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      10 (by decide) 251160 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 94185 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_005
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 251160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_018
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 94185 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_019

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_021 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      10 (by decide) 87906 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 342 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_022 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      11 (by decide) 251160 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 87906 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_004
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 251160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_020
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 87906 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_021

/-- Exact subtree with 40 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_023 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      11 (by decide) 115920 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 423 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_024 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      12 (by decide) 251160 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 115920 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_003
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 251160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_022
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 115920 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_023

/-- Exact subtree with 53 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_025 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      12 (by decide) 116610 [1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 530 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_026 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      13 (by decide) 251160 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 116610 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_002
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 251160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_024
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 116610 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_025

/-- Exact subtree with 35 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_027 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      13 (by decide) 154882 [1, 0] = true := by
  decide +kernel

/-- Exact subtree with 601 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_028 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      14 (by decide) 251160 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 154882 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_001
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 251160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_026
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 154882 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_027

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_029 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      14 (by decide) 76440 [1] = true := by
  decide +kernel

/-- Exact subtree with 630 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_20_B2_48_030 :
    checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
      15 (by decide) 251160 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (251160 / shortC_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 76440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_000
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 251160 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_028
  · have hrem : 251160 - (shortC_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_20_B2_48 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 76440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 (List.ofFn shortV_A1_1_1_4_8_20_B2_48)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_8_20_B2_48_029

private theorem shortCheck_A1_1_1_4_8_20_B2_48 :
    checkShortVectors shortM_A1_1_1_4_8_20_B2_48 shortC_A1_1_1_4_8_20_B2_48 shortU_A1_1_1_4_8_20_B2_48 shortV_A1_1_1_4_8_20_B2_48 = true := by
  exact shortChunk_A1_1_1_4_8_20_B2_48_030

/-- Exact cusp certificate: 102 norm-two roots, 630 DFS nodes. -/
def cert_A1_1_1_4_8_20_B2_48 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 71, 76, 79, 80, 80, 80, 81], ![4, 2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 71, 76, 79, 80, 80, 80], ![9, 4, 2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 71, 76, 79, 80, 80], ![16, 9, 4, 2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 71, 76, 79, 80], ![24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 71, 76, 79], ![32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 71, 76], ![40, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 71], ![48, 40, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 40, 48, 56, 64], ![56, 48, 40, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 40, 48, 56], ![64, 56, 48, 40, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 40, 48], ![71, 64, 56, 48, 40, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 40], ![76, 71, 64, 56, 48, 40, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32], ![79, 76, 71, 64, 56, 48, 40, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24], ![80, 79, 76, 71, 64, 56, 48, 40, 32, 24, 16, 9, 4, 2, 4, 9, 16], ![80, 80, 79, 76, 71, 64, 56, 48, 40, 32, 24, 16, 9, 4, 2, 4, 9], ![80, 80, 80, 79, 76, 71, 64, 56, 48, 40, 32, 24, 16, 9, 4, 2, 4], ![81, 80, 80, 80, 79, 76, 71, 64, 56, 48, 40, 32, 24, 16, 9, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 0, 0, 1, 1, -1, 0, -2, 1, 3, 1, -2, 1, 1, -4, -2, 21], ![-1, 0, 0, -2, -2, 2, 0, 3, -2, -5, 0, 5, 0, 0, 8, 3, -21], ![0, 0, 0, 2, 2, -1, 0, -1, 1, 2, -1, -3, 0, 0, -4, -3, 0], ![0, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0, -1, -2, -2, 0, 3, 0], ![0, 0, 0, 0, 0, 0, 0, -3, 1, 2, -2, -1, 0, -1, -4, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 3, -2, -4, 4, 5, 2, 4, 8, -2, 1], ![0, 1, 0, 0, 0, -1, -2, -1, 0, 2, -2, -4, -1, -2, -4, 0, 0], ![0, -2, 0, -1, 0, 2, 1, 0, 2, 0, 0, 1, 0, 0, 0, 2, 0], ![0, 1, 0, 2, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1, -1, 0], ![0, 0, 1, -1, 0, -2, 0, 0, 0, -1, 0, -2, 0, 0, -2, -1, 0], ![0, 0, -2, 0, 0, 0, 0, -1, 0, 4, -1, -1, -1, -1, -2, 3, 0], ![0, 0, 1, -1, -1, 2, 0, 2, 0, -5, 2, 5, 2, 2, 7, -3, 0], ![0, 0, 0, 2, 2, -1, 0, -1, 0, 2, 0, -3, 0, 0, -4, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -3, 1, 4, -1, -1, 0, 0, -4, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 3, -2, -5, 4, 4, 2, 2, 8, -2, 0], ![0, 0, 0, 0, 0, 0, 0, -1, 1, 2, -2, -2, -1, -1, -4, 1, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![281, 292, 292, 282, 260, 231, 202, 173, 145, 117, 85, 53, 27, 11, 14, 31, 60], ![1535, 1595, 1595, 1536, 1417, 1260, 1103, 946, 789, 632, 454, 277, 139, 60, 80, 177, 334], ![-436, -453, -453, -436, -402, -357, -312, -267, -222, -178, -128, -78, -39, -17, -23, -51, -96], ![2582, 2683, 2684, 2585, 2386, 2121, 1856, 1591, 1326, 1062, 764, 466, 234, 101, 134, 299, 564], ![-1915, -1990, -1991, -1918, -1771, -1575, -1379, -1183, -987, -791, -569, -347, -174, -75, -99, -221, -417], ![-1633, -1697, -1698, -1636, -1511, -1344, -1177, -1009, -841, -673, -484, -295, -148, -64, -85, -190, -358], ![666, 692, 692, 666, 614, 546, 478, 410, 342, 274, 197, 120, 60, 26, 35, 78, 147], ![1096, 1139, 1140, 1099, 1015, 903, 791, 679, 567, 455, 328, 201, 101, 43, 56, 125, 237], ![666, 692, 692, 666, 614, 546, 478, 410, 342, 274, 197, 120, 60, 26, 35, 77, 145], ![-665, -691, -691, -665, -614, -546, -478, -410, -342, -274, -197, -120, -60, -26, -34, -76, -144], ![2223, 2310, 2311, 2226, 2055, 1827, 1599, 1371, 1143, 915, 658, 401, 201, 87, 116, 259, 488], ![-304, -316, -317, -306, -283, -252, -220, -188, -156, -124, -89, -54, -27, -12, -16, -36, -68], ![-667, -693, -693, -667, -615, -546, -478, -410, -342, -274, -197, -120, -60, -26, -35, -78, -146], ![51, 53, 53, 51, 47, 42, 37, 32, 27, 22, 16, 10, 5, 2, 2, 4, 8], ![587, 610, 610, 588, 543, 483, 423, 363, 303, 243, 175, 107, 54, 23, 30, 67, 127], ![78, 81, 81, 78, 72, 64, 56, 48, 40, 32, 23, 14, 7, 3, 4, 9, 17]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, 0, 0, -1, 0, 0, -1, 0, -1, -1, -1, -1, -1, -1], ![0, 2, -1, -1, 0, -1, -1, 0, -1, 0, -1, 0, 0, -1, -1], ![0, -1, 2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0], ![0, -1, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1], ![0, -1, 1, 1, 0, 2, 1, 0, 0, 0, 1, 0, 0, 0, 0], ![0, -1, 1, 0, 0, 1, 2, 0, 0, 0, 1, 0, 0, 1, 0], ![-1, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1], ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 0], ![-1, -1, 1, 0, 1, 1, 1, 0, 0, 1, 4, 1, 1, 2, 1], ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 0], ![-1, -1, 1, 0, 1, 0, 1, 0, 0, 1, 2, 0, 1, 4, 1], ![-1, -1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 4]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![78, 0, -2, 78, 78, -2, 0, -80, 4, 84, 152, 75, 154, 154, -14, -153, -10], ![81, 0, -1, 80, 80, -2, 0, -83, 4, 87, 158, 76, 160, 160, -15, -160, 66], ![81, 0, 0, 79, 79, -2, 0, -83, 3, 87, 158, 75, 161, 160, -16, -160, 121], ![78, 0, 0, 76, 76, -2, 1, -79, 2, 84, 152, 72, 156, 154, -16, -155, 156], ![72, 1, 0, 70, 70, -2, 2, -72, 1, 78, 140, 66, 144, 141, -16, -144, 172], ![64, 2, 0, 62, 63, -2, 3, -64, 0, 69, 124, 58, 128, 124, -16, -129, 170], ![56, 3, 0, 54, 56, -2, 4, -56, -1, 60, 108, 50, 111, 108, -15, -114, 172], ![48, 4, 1, 45, 48, -2, 3, -49, -2, 51, 92, 41, 94, 92, -14, -99, 177], ![40, 3, 2, 36, 40, -1, 2, -42, -2, 42, 77, 33, 78, 77, -12, -83, 184], ![32, 2, 3, 28, 31, 0, 1, -34, -2, 33, 62, 26, 62, 62, -9, -67, 192], ![23, 1, 4, 19, 21, 0, 0, -25, -2, 23, 45, 18, 45, 45, -7, -49, 179], ![14, 0, 3, 11, 12, 0, 0, -15, -2, 14, 28, 11, 28, 28, -4, -30, 145], ![7, 0, 2, 5, 5, 0, 0, -7, -1, 7, 14, 5, 14, 14, -2, -16, 111], ![3, 0, 1, 2, 2, 0, 0, -3, 0, 3, 6, 1, 6, 6, -1, -7, 77], ![4, 0, 0, 4, 4, 0, 0, -4, 1, 4, 7, 1, 7, 8, 0, -8, 64], ![9, 0, 0, 9, 9, 0, -1, -10, 2, 10, 16, 4, 16, 18, 0, -17, 71], ![17, -1, 0, 17, 17, 0, -2, -19, 3, 19, 32, 10, 32, 34, 0, -32, 97]])
    · decide +kernel
    · decide +kernel
  M := 125580
  M_pos := by decide +kernel
  c := ![62790, 62790, 20930, 10465, 20930, 6279, 6279, 10465, 31395, 6279, 966, 690, 598, 182, 174720]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, 0, 0, -1, 0, 0, -1, 0, -1, -1, -1, -1, -1, -1], ![0, 2, -1, -1, 0, -1, -1, 0, -1, 0, -1, 0, 0, -1, -1], ![0, 0, 3, 1, 0, 1, 1, 0, -1, 0, 1, 0, 0, 1, -1], ![0, 0, 0, 4, 0, 1, -2, 0, -1, 0, -2, 0, 0, -2, -1], ![0, 0, 0, 0, 3, 0, 0, 1, 0, -1, 1, -1, -1, 1, 1], ![0, 0, 0, 0, 0, 5, 2, 0, -1, 0, 2, 0, 0, -2, -1], ![0, 0, 0, 0, 0, 0, 4, 0, -2, 0, -1, 0, 0, 1, -2], ![0, 0, 0, 0, 0, 0, 0, 4, 0, -1, -2, -1, -1, -2, -2], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 1, 1, 2, -2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 4, 4, -2, -3], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 1, -7, -4], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 7, -4], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, -11], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![2, -14, 7, -14, 10, 7, -7, -4, -7, 4, -14, 4, 4, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -15, 0, 0, 2, 1]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_8_20_B2_48

def target_A1_1_1_4_8_20_B2_48 : Fin 17 → ℤ := ![1, -2, 1, 0, 1, -2, 1, 0, 0, 0, 1, -2, 1, 0, 1, -2, 1]

theorem target_A1_1_1_4_8_20_B2_48_dual : cert_A1_1_1_4_8_20_B2_48.G.mulVec target_A1_1_1_4_8_20_B2_48 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_8_20_B2_48_first : target_A1_1_1_4_8_20_B2_48 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_8_20_B2_48_isotropic : matBilin ℤ cert_A1_1_1_4_8_20_B2_48.G target_A1_1_1_4_8_20_B2_48 target_A1_1_1_4_8_20_B2_48 = 0 := by decide +kernel

theorem target_A1_1_1_4_8_20_B2_48_pair_two : matBilin ℤ cert_A1_1_1_4_8_20_B2_48.G cert_A1_1_1_4_8_20_B2_48.uVec target_A1_1_1_4_8_20_B2_48 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
