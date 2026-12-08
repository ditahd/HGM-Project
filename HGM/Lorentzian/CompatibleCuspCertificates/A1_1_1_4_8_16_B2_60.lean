import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.8.16_B2.60.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_8_16_B2_60 : ℕ := 75805722720

private def shortC_A1_1_1_4_8_16_B2_60 : Fin 15 → ℕ := ![37902861360, 18951430680, 7580572272, 1895143068, 350952420, 3527160, 1175720, 66848080, 60163272, 9255888, 1735479, 714609, 583120944, 117346320, 51069118464]

private def shortU_A1_1_1_4_8_16_B2_60 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, 0, -1, 0, 0, -1, -1, -1, 0, 0, -1, 0, -1, 0, -1], ![0, 4, -2, 0, 0, 1, -2, 1, -2, -1, -2, -2, 0, -1, -2], ![0, 0, 5, 2, 2, 2, -1, -2, -2, -1, -1, 0, -1, -1, -1], ![0, 0, 0, 8, 3, 3, -4, -3, 2, 1, -4, 0, -4, -4, -4], ![0, 0, 0, 0, 27, -13, 4, 13, 10, 1, 12, 0, 4, -4, 12], ![0, 0, 0, 0, 0, 199, 80, -37, -70, 47, 24, 54, 26, -53, 24], ![0, 0, 0, 0, 0, 0, 324, -120, 15, -138, 137, -40, -34, 54, 137], ![0, 0, 0, 0, 0, 0, 0, 42, 15, -3, 2, -13, -7, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 45, -16, -15, 10, 0, -14, 13], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 91, 45, 35, -15, -16, -13], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 160, -7, -23, 24, 65], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 221, -51, -72, 5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, -5, -2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 6], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_8_16_B2_60 : Fin 15 → ℤ := ![0, 0, 13, 0, -7, 13, -9, -2, -15, 0, -9, 0, 0, 0, -9]

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_000 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      13 (by decide) 27200876976 [-1, -1] = true := by
  decide +kernel

/-- Exact subtree with 25 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_001 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      12 (by decide) 58998119040 [-1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_002 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 57486006396 [-1, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 50 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_003 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 93967510455 [0, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_004 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 60644578176 [1, 0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 85 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_005 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      12 (by decide) 93985375680 [0, 0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (93985375680 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (93985375680 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 93985375680 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 57486006396 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [-1, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_002
  · have hrem : 93985375680 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 93967510455 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [0, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_003
  · have hrem : 93985375680 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, -1]).natAbs) = 60644578176 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [1, 0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_004

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_006 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      12 (by decide) 12348443520 [1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 114 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_007 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      13 (by decide) 96317859456 [0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (96317859456 / shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (96317859456 / shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 96317859456 - (shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 58998119040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        12 (by decide) r [-1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_001
  · have hrem : 96317859456 - (shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 93985375680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        12 (by decide) r [0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_005
  · have hrem : 96317859456 - (shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 12348443520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        12 (by decide) r [1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_006

/-- Exact subtree with 60 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_008 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      13 (by decide) 80710798896 [1, -1] = true := by
  decide +kernel

/-- Exact subtree with 183 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_009 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      14 (by decide) 100542326976 [-1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (100542326976 / shortC_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (100542326976 / shortC_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 100542326976 - (shortC_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 27200876976 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        13 (by decide) r [-1, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_000
  · have hrem : 100542326976 - (shortC_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 96317859456 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        13 (by decide) r [0, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_007
  · have hrem : 100542326976 - (shortC_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 80710798896 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        13 (by decide) r [1, -1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_008

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_010 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 21952073871 [-2, -1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 32 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_011 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 87808295484 [-1, -1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 30 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_012 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 83860080759 [0, -1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 4 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_013 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 10107429696 [1, -1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 72 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_014 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      12 (by decide) 94671400320 [-1, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (94671400320 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (94671400320 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 94671400320 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs) = 21952073871 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [-2, -1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_010
  · have hrem : 94671400320 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs) = 87808295484 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [-1, -1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_011
  · have hrem : 94671400320 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs) = 83860080759 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [0, -1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_012
  · have hrem : 94671400320 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, -1, 0]).natAbs) = 10107429696 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [1, -1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_013

/-- Exact subtree with 33 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_015 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 78806365911 [-1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 36 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_016 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 90966867264 [0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_017 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 33322932279 [1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 77 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_018 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      12 (by decide) 94671400320 [0, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (94671400320 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (94671400320 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 94671400320 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 78806365911 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [-1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_015
  · have hrem : 94671400320 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 90966867264 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_016
  · have hrem : 94671400320 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 33322932279 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_017

/-- Exact subtree with 150 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_019 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      13 (by decide) 109249423920 [-1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (109249423920 / shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (109249423920 / shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 109249423920 - (shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 94671400320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        12 (by decide) r [-1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_014
  · have hrem : 109249423920 - (shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 94671400320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        12 (by decide) r [0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_018

/-- Exact subtree with 20 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_020 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 72647150940 [-1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 38 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_021 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 91440653031 [0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_022 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 40429718784 [1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 71 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_023 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      12 (by decide) 93299351040 [-1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (93299351040 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (93299351040 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 93299351040 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 72647150940 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [-1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_020
  · have hrem : 93299351040 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 91440653031 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_021
  · have hrem : 93299351040 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 40429718784 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_022

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_024 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 12002572764 [-2, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_025 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      10 (by decide) 76083399360 [-1, -1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 41 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_026 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      10 (by decide) 116624188800 [0, -1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_027 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      10 (by decide) 68308453440 [1, -1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 72 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_028 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 116709227271 [-1, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (116709227271 / shortC_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (116709227271 / shortC_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 116709227271 - (shortC_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs) = 76083399360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        10 (by decide) r [-1, -1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_025
  · have hrem : 116709227271 - (shortC_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs) = 116624188800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        10 (by decide) r [0, -1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_026
  · have hrem : 116709227271 - (shortC_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [-1, 0, 0, 0]).natAbs) = 68308453440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        10 (by decide) r [1, -1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_027

/-- Exact subtree with 32 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_029 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      10 (by decide) 107183183040 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_030 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      9 (by decide) 74963436912 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 40 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_031 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      9 (by decide) 151611445440 [0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 14 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_032 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      9 (by decide) 74963436912 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 69 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_033 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      10 (by decide) 151611445440 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (151611445440 / shortC_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (151611445440 / shortC_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 74963436912 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_030
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 151611445440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_031
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 74963436912 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_032

/-- Exact subtree with 32 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_034 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      10 (by decide) 107183183040 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 134 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_035 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 151611445440 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (151611445440 / shortC_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (151611445440 / shortC_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 107183183040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_029
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 151611445440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_033
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 107183183040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_034

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_036 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      10 (by decide) 68308453440 [-1, 1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 41 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_037 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      10 (by decide) 116624188800 [0, 1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 15 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_038 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      10 (by decide) 76083399360 [1, 1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 72 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_039 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 116709227271 [1, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (116709227271 / shortC_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (116709227271 / shortC_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 116709227271 - (shortC_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs) = 68308453440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        10 (by decide) r [-1, 1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_036
  · have hrem : 116709227271 - (shortC_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs) = 116624188800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        10 (by decide) r [0, 1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_037
  · have hrem : 116709227271 - (shortC_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [1, 0, 0, 0]).natAbs) = 76083399360 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        10 (by decide) r [1, 1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_038

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_040 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 12002572764 [2, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 289 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_041 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      12 (by decide) 151611445440 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (151611445440 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-2 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (151611445440 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-2 : ℤ) ∨ w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-2 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 12002572764 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [-2, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_024
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 116709227271 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_028
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 151611445440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_035
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 116709227271 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_039
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 12002572764 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [2, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_040

/-- Exact subtree with 12 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_042 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 40429718784 [-1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 38 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_043 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 91440653031 [0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 20 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_044 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 72647150940 [1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 71 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_045 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      12 (by decide) 93299351040 [1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (93299351040 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (93299351040 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 93299351040 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 40429718784 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [-1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_042
  · have hrem : 93299351040 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 91440653031 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_043
  · have hrem : 93299351040 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 72647150940 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_044

/-- Exact subtree with 432 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_046 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      13 (by decide) 151611445440 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (151611445440 / shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (151611445440 / shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 93299351040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_023
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 151611445440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_041
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 93299351040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_045

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_047 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 33322932279 [-1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 36 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_048 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 90966867264 [0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 33 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_049 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 78806365911 [1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 77 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_050 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      12 (by decide) 94671400320 [0, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (94671400320 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (94671400320 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 94671400320 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 33322932279 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [-1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_047
  · have hrem : 94671400320 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 90966867264 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_048
  · have hrem : 94671400320 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 78806365911 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_049

/-- Exact subtree with 4 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_051 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 10107429696 [-1, 1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 30 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_052 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 83860080759 [0, 1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 32 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_053 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 87808295484 [1, 1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_054 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 21952073871 [2, 1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 72 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_055 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      12 (by decide) 94671400320 [1, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (94671400320 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (94671400320 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (2 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) ∨ w = (2 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl | rfl
  · have hrem : 94671400320 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs) = 10107429696 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [-1, 1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_051
  · have hrem : 94671400320 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs) = 83860080759 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [0, 1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_052
  · have hrem : 94671400320 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs) = 87808295484 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [1, 1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_053
  · have hrem : 94671400320 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (2 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 1, 0]).natAbs) = 21952073871 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [2, 1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_054

/-- Exact subtree with 150 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_056 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      13 (by decide) 109249423920 [1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (109249423920 / shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (109249423920 / shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 109249423920 - (shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 94671400320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        12 (by decide) r [0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_050
  · have hrem : 109249423920 - (shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 94671400320 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        12 (by decide) r [1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_055

/-- Exact subtree with 733 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_057 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      14 (by decide) 151611445440 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (151611445440 / shortC_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (151611445440 / shortC_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 109249423920 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_019
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 151611445440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_046
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 109249423920 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_056

/-- Exact subtree with 60 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_058 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      13 (by decide) 80710798896 [-1, 1] = true := by
  decide +kernel

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_059 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      12 (by decide) 12348443520 [-1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 21 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_060 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 60644578176 [-1, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 50 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_061 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 93967510455 [0, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 13 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_062 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      11 (by decide) 57486006396 [1, 0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 85 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_063 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      12 (by decide) 93985375680 [0, 0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (93985375680 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (93985375680 / shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]) / shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 93985375680 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 60644578176 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [-1, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_060
  · have hrem : 93985375680 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 93967510455 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [0, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_061
  · have hrem : 93985375680 - (shortC_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 1]).natAbs) = 57486006396 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        11 (by decide) r [1, 0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_062

/-- Exact subtree with 25 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_064 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      12 (by decide) 58998119040 [1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 114 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_065 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      13 (by decide) 96317859456 [0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (96317859456 / shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (96317859456 / shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 96317859456 - (shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 12348443520 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        12 (by decide) r [-1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_059
  · have hrem : 96317859456 - (shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 93985375680 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        12 (by decide) r [0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_063
  · have hrem : 96317859456 - (shortC_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 58998119040 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        12 (by decide) r [1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_064

/-- Exact subtree with 8 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_066 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      13 (by decide) 27200876976 [1, 1] = true := by
  decide +kernel

/-- Exact subtree with 183 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_067 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      14 (by decide) 100542326976 [1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (100542326976 / shortC_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (100542326976 / shortC_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 100542326976 - (shortC_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 80710798896 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        13 (by decide) r [-1, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_058
  · have hrem : 100542326976 - (shortC_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 96317859456 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        13 (by decide) r [0, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_065
  · have hrem : 100542326976 - (shortC_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 27200876976 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        13 (by decide) r [1, 1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_066

/-- Exact subtree with 1100 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_8_16_B2_60_068 :
    checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
      15 (by decide) 151611445440 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (151611445440 / shortC_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (151611445440 / shortC_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 100542326976 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_009
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 151611445440 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_057
  · have hrem : 151611445440 - (shortC_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_8_16_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 100542326976 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 (List.ofFn shortV_A1_1_1_4_8_16_B2_60)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_8_16_B2_60_067

private theorem shortCheck_A1_1_1_4_8_16_B2_60 :
    checkShortVectors shortM_A1_1_1_4_8_16_B2_60 shortC_A1_1_1_4_8_16_B2_60 shortU_A1_1_1_4_8_16_B2_60 shortV_A1_1_1_4_8_16_B2_60 = true := by
  exact shortChunk_A1_1_1_4_8_16_B2_60_068

/-- Exact cusp certificate: 58 norm-two roots, 1100 DFS nodes. -/
def cert_A1_1_1_4_8_16_B2_60 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 47, 44, 40, 36, 33, 32, 34], ![4, 2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 47, 44, 40, 36, 33, 32], ![9, 4, 2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 47, 44, 40, 36, 33], ![16, 9, 4, 2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 47, 44, 40, 36], ![24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 47, 44, 40], ![32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 47, 44], ![39, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 47], ![44, 39, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 39, 44, 47, 48], ![47, 44, 39, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 39, 44, 47], ![48, 47, 44, 39, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 39, 44], ![47, 48, 47, 44, 39, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32, 39], ![44, 47, 48, 47, 44, 39, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24, 32], ![40, 44, 47, 48, 47, 44, 39, 32, 24, 16, 9, 4, 2, 4, 9, 16, 24], ![36, 40, 44, 47, 48, 47, 44, 39, 32, 24, 16, 9, 4, 2, 4, 9, 16], ![33, 36, 40, 44, 47, 48, 47, 44, 39, 32, 24, 16, 9, 4, 2, 4, 9], ![32, 33, 36, 40, 44, 47, 48, 47, 44, 39, 32, 24, 16, 9, 4, 2, 4], ![34, 32, 33, 36, 40, 44, 47, 48, 47, 44, 39, 32, 24, 16, 9, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, 0, 0, 1, 1, 0, 2, 1, -2, -3, 1, 2, 3, -4, -1, 5, 16], ![-1, 0, 0, -1, -2, -1, -3, -1, 2, 3, -2, -3, -4, 6, 2, -7, -15], ![0, 0, 0, 1, 2, 3, 1, 0, 0, 0, 1, 2, 2, -4, -2, 4, 0], ![0, 0, 1, -2, -1, -3, 1, -1, 0, 0, 0, -3, -2, 3, 1, -5, 0], ![0, 0, -2, 2, 0, 1, -1, 2, -1, 0, 0, 3, 2, -2, 0, 6, 0], ![0, 1, 1, -2, 0, 0, -1, -2, 1, 0, 0, -2, -2, 2, 0, -6, 0], ![0, -2, 1, 1, 0, 0, 2, 1, 1, -1, 0, 2, 1, -2, 0, 5, 0], ![0, 1, -2, 0, -1, 0, -2, 1, -1, 2, 0, -1, 0, 3, 1, -3, 0], ![0, 0, 1, 1, 2, 0, 2, -1, -1, -2, 0, 0, 1, -4, -2, 2, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, -2, -2, 1, 2, 2, -2, 0, 4, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, -2, -2, -2, 3, 0, -4, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, -4, 0, 4, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 3, 1, -4, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, -2, -2, 4, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 1, -4, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 2, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![-900, -960, -961, -903, -786, -630, -454, -277, -139, -60, -59, -116, -232, -387, -562, -737, -893], ![-120, -128, -129, -122, -107, -86, -62, -38, -19, -8, -7, -14, -28, -47, -69, -91, -111], ![-345, -368, -369, -347, -302, -242, -174, -106, -53, -23, -23, -45, -89, -148, -215, -282, -342], ![840, 896, 897, 843, 734, 588, 423, 258, 130, 56, 56, 111, 221, 369, 535, 702, 851], ![-270, -288, -288, -271, -236, -189, -136, -83, -42, -18, -18, -36, -72, -120, -174, -228, -276], ![-525, -560, -560, -526, -458, -367, -264, -161, -81, -35, -35, -69, -138, -230, -333, -436, -528], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 4, 4, 4], ![-165, -176, -176, -165, -143, -114, -82, -50, -25, -11, -11, -21, -42, -70, -102, -134, -162], ![165, 176, 176, 165, 143, 114, 82, 50, 25, 11, 11, 22, 44, 73, 106, 139, 168], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2], ![-30, -32, -32, -30, -26, -20, -14, -8, -4, -2, -2, -4, -8, -13, -18, -23, -27], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2], ![15, 16, 16, 15, 13, 10, 7, 4, 2, 1, 1, 2, 4, 7, 10, 13, 16], ![46, 49, 49, 46, 40, 32, 23, 14, 7, 3, 3, 6, 12, 20, 29, 38, 46]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, -1, 0, 0, -1, -1, -1, 0, 0, -1, 0, -1, 0, -1], ![0, 4, -2, 0, 0, 1, -2, 1, -2, -1, -2, -2, 0, -1, -2], ![-1, -2, 4, 1, 1, 1, 1, -1, 0, 0, 1, 1, 0, 0, 1], ![0, 0, 1, 2, 1, 1, -1, -1, 0, 0, -1, 0, -1, -1, -1], ![0, 0, 1, 1, 4, -1, 0, 1, 1, 0, 1, 0, 0, -1, 1], ![-1, 1, 1, 1, -1, 4, 0, -1, -2, 0, -1, 0, 0, -1, -1], ![-1, -2, 1, -1, 0, 0, 4, 0, 1, 0, 3, 1, 1, 1, 3], ![-1, 1, -1, -1, 1, -1, 0, 4, 1, 0, 1, -1, 1, 0, 1], ![0, -2, 0, 0, 1, -2, 1, 1, 4, 0, 1, 1, 0, 0, 2], ![0, -1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0], ![-1, -2, 1, -1, 1, -1, 3, 1, 1, 1, 4, 1, 1, 1, 3], ![0, -2, 1, 0, 0, 0, 1, -1, 1, 1, 1, 2, 0, 0, 1], ![-1, 0, 0, -1, 0, 0, 1, 1, 0, 0, 1, 0, 2, 0, 1], ![0, -1, 0, -1, -1, -1, 1, 0, 0, 0, 1, 0, 0, 2, 1], ![-1, -2, 1, -1, 1, -1, 3, 1, 2, 0, 3, 1, 1, 1, 4]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![46, -2, -2, 45, 46, -1, 45, 49, -90, -89, 2, 51, 96, -140, -44, 147, -28], ![49, -1, -1, 48, 48, -1, 49, 52, -96, -97, 2, 54, 102, -149, -47, 156, 34], ![49, 0, 1, 48, 47, -1, 49, 51, -96, -99, 1, 53, 101, -149, -47, 155, 84], ![46, 1, 3, 45, 44, 1, 46, 47, -90, -94, 0, 49, 94, -140, -45, 145, 121], ![40, 2, 5, 38, 38, 1, 41, 40, -79, -83, -1, 41, 81, -122, -40, 125, 144], ![32, 3, 5, 30, 30, 1, 33, 32, -64, -67, -2, 32, 64, -98, -32, 100, 152], ![23, 4, 5, 20, 21, 1, 23, 22, -46, -49, -2, 22, 45, -71, -23, 71, 144], ![14, 3, 5, 11, 12, 1, 14, 13, -27, -31, -2, 13, 26, -43, -14, 43, 119], ![7, 2, 3, 5, 5, 1, 7, 7, -13, -16, -1, 7, 13, -21, -7, 22, 92], ![3, 1, 1, 3, 2, 0, 4, 3, -6, -8, 0, 3, 6, -9, -3, 9, 63], ![3, 0, -1, 5, 3, 0, 4, 2, -6, -7, 1, 3, 7, -9, -3, 9, 32], ![6, -1, -2, 9, 7, 0, 7, 4, -13, -13, 2, 6, 14, -18, -6, 18, -1], ![12, -2, -3, 16, 14, 0, 14, 10, -26, -25, 2, 12, 27, -36, -12, 37, -20], ![20, -2, -4, 24, 22, -1, 22, 18, -43, -41, 2, 20, 44, -61, -19, 62, -24], ![29, -2, -4, 33, 31, -1, 31, 27, -61, -60, 2, 29, 62, -89, -27, 90, -12], ![38, -2, -3, 41, 39, -1, 40, 36, -78, -79, 2, 38, 80, -116, -36, 118, 17], ![46, -2, -2, 49, 46, -1, 49, 45, -94, -97, 2, 47, 96, -140, -44, 143, 64]])
    · decide +kernel
    · decide +kernel
  M := 75805722720
  M_pos := by decide +kernel
  c := ![37902861360, 18951430680, 7580572272, 1895143068, 350952420, 3527160, 1175720, 66848080, 60163272, 9255888, 1735479, 714609, 583120944, 117346320, 51069118464]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, -1, 0, 0, -1, -1, -1, 0, 0, -1, 0, -1, 0, -1], ![0, 4, -2, 0, 0, 1, -2, 1, -2, -1, -2, -2, 0, -1, -2], ![0, 0, 5, 2, 2, 2, -1, -2, -2, -1, -1, 0, -1, -1, -1], ![0, 0, 0, 8, 3, 3, -4, -3, 2, 1, -4, 0, -4, -4, -4], ![0, 0, 0, 0, 27, -13, 4, 13, 10, 1, 12, 0, 4, -4, 12], ![0, 0, 0, 0, 0, 199, 80, -37, -70, 47, 24, 54, 26, -53, 24], ![0, 0, 0, 0, 0, 0, 324, -120, 15, -138, 137, -40, -34, 54, 137], ![0, 0, 0, 0, 0, 0, 0, 42, 15, -3, 2, -13, -7, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 45, -16, -15, 10, 0, -14, 13], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 91, 45, 35, -15, -16, -13], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 160, -7, -23, 24, 65], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 221, -51, -72, 5], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, -5, -2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 6], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![3, -5, 4, -5, 0, 4, -4, 4, -4, -2, -2, 1, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 13, 0, -7, 13, -9, -2, -15, 0, -9, 0, 0, 0, -9]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_8_16_B2_60

def target_A1_1_1_4_8_16_B2_60 : Fin 17 → ℤ := ![1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1]

theorem target_A1_1_1_4_8_16_B2_60_dual : cert_A1_1_1_4_8_16_B2_60.G.mulVec target_A1_1_1_4_8_16_B2_60 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_8_16_B2_60_first : target_A1_1_1_4_8_16_B2_60 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_8_16_B2_60_isotropic : matBilin ℤ cert_A1_1_1_4_8_16_B2_60.G target_A1_1_1_4_8_16_B2_60 target_A1_1_1_4_8_16_B2_60 = 0 := by decide +kernel

theorem target_A1_1_1_4_8_16_B2_60_pair_two : matBilin ℤ cert_A1_1_1_4_8_16_B2_60.G cert_A1_1_1_4_8_16_B2_60.uVec target_A1_1_1_4_8_16_B2_60 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
