import HGM.Core.Hyperbolic.HoroballShortChunks
import HGM.Core.Hyperbolic.HoroballDataReduction

/-! Exact finite certificate for A1.1.1.4.7.14_B2.60.
Split by case to bound kernel-checking memory. -/

set_option maxHeartbeats 2000000

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Exact short-vector data checked before elaborating the larger lattice certificate. -/

private def shortM_A1_1_1_4_7_14_B2_60 : ℕ := 753432327900

private def shortC_A1_1_1_4_7_14_B2_60 : Fin 15 → ℕ := ![376716163950, 376716163950, 188358081975, 62786027325, 2165035425, 564791850, 259983550, 597962165, 246219715, 7034849, 358777299, 527613675, 19909950, 11905950, 424042315200]

private def shortU_A1_1_1_4_7_14_B2_60 : Fin 15 → Fin 15 → ℤ := Matrix.of ![![2, 0, 0, -1, -1, 0, 0, -1, 0, -1, -1, -1, -1, -1, -1], ![0, 2, 0, -1, -1, 0, 0, 0, -1, -1, -1, 0, -1, -1, -1], ![0, 0, 4, 0, 1, 0, 0, -2, -2, -2, -2, -2, -2, -2, -2], ![0, 0, 0, 6, 2, 0, 0, -1, -3, 2, -2, -3, 2, 0, 2], ![0, 0, 0, 0, 29, -12, -12, -10, -6, -10, 10, 6, 14, 6, 14], ![0, 0, 0, 0, 0, 46, 17, 19, -6, -10, 10, 6, 14, -23, -15], ![0, 0, 0, 0, 0, 0, 63, -27, -6, -10, 10, 6, 14, -23, -15], ![0, 0, 0, 0, 0, 0, 0, 45, -11, 12, 16, -17, 0, 22, 4], ![0, 0, 0, 0, 0, 0, 0, 0, 68, -6, 17, -34, 15, -16, 8], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 350, -119, 102, 77, -98, -36], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42, 14, -11, -11, -2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, -7, -7, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 159, 40, 76], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 199, 76], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def shortV_A1_1_1_4_7_14_B2_60 : Fin 15 → ℤ := ![0, 0, 4, -2, 2, 0, 0, -2, -1, -5, 1, -1, -2, -2, -2]

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_000 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      13 (by decide) 182434871850 [-1, -1] = true := by
  decide +kernel

/-- Exact subtree with 43 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_001 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 899053702200 [0, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_002 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 876893927850 [1, 0, -1] = true := by
  decide +kernel

/-- Exact subtree with 89 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_003 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      13 (by decide) 1014053573400 [0, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1014053573400 / shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (0 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1014053573400 / shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]) / shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 1014053573400 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 899053702200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [0, 0, -1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_001
  · have hrem : 1014053573400 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, -1]).natAbs) = 876893927850 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [1, 0, -1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_002

/-- Exact subtree with 4 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_004 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 145621374300 [-1, 1, -1] = true := by
  decide +kernel

/-- Exact subtree with 42 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_005 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 876893927850 [0, 1, -1] = true := by
  decide +kernel

/-- Exact subtree with 25 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_006 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 601479589500 [1, 1, -1] = true := by
  decide +kernel

/-- Exact subtree with 72 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_007 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      13 (by decide) 902697223050 [1, -1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (902697223050 / shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]) / shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (902697223050 / shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]) / shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 902697223050 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs) = 145621374300 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [-1, 1, -1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_004
  · have hrem : 902697223050 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs) = 876893927850 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [0, 1, -1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_005
  · have hrem : 902697223050 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, -1]).natAbs) = 601479589500 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [1, 1, -1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_006

/-- Exact subtree with 167 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_008 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      14 (by decide) 1082822340600 [-1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1082822340600 / shortC_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1082822340600 / shortC_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]) / shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1082822340600 - (shortC_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 182434871850 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        13 (by decide) r [-1, -1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_000
  · have hrem : 1082822340600 - (shortC_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 1014053573400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        13 (by decide) r [0, -1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_003
  · have hrem : 1082822340600 - (shortC_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [-1]).natAbs) = 902697223050 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        13 (by decide) r [1, -1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_007

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_009 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 246923199900 [-1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 18 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_010 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      11 (by decide) 618890840775 [-1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 52 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_011 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      11 (by decide) 977668139775 [0, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_012 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      11 (by decide) 116602622175 [1, 0, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 74 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_013 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 1003521209850 [0, -1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1003521209850 / shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1003521209850 / shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1003521209850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 618890840775 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        11 (by decide) r [-1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_010
  · have hrem : 1003521209850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 977668139775 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        11 (by decide) r [0, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_011
  · have hrem : 1003521209850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, -1, 0]).natAbs) = 116602622175 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        11 (by decide) r [1, 0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_012

/-- Exact subtree with 31 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_014 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 753432327900 [1, -1, 0] = true := by
  decide +kernel

/-- Exact subtree with 111 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_015 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      13 (by decide) 1035377129850 [-1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1035377129850 / shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1035377129850 / shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1035377129850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 246923199900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [-1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_009
  · have hrem : 1035377129850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 1003521209850 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [0, -1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_013
  · have hrem : 1035377129850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 0]).natAbs) = 753432327900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [1, -1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_014

/-- Exact subtree with 18 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_016 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      11 (by decide) 618890840775 [-1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_017 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      11 (by decide) 977668139775 [0, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 2 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_018 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      11 (by decide) 116602622175 [1, -1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 66 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_019 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 1003521209850 [-1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1003521209850 / shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1003521209850 / shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1003521209850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 618890840775 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        11 (by decide) r [-1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_016
  · have hrem : 1003521209850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 977668139775 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        11 (by decide) r [0, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_017
  · have hrem : 1003521209850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [-1, 0, 0]).natAbs) = 116602622175 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        11 (by decide) r [1, -1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_018

/-- Exact subtree with 36 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_020 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      11 (by decide) 896943247500 [-1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_021 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      10 (by decide) 873981500364 [-1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_022 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      9 (by decide) 645095653300 [-1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_023 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      8 (by decide) 368344693640 [-1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 57 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_024 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      8 (by decide) 1506864655800 [0, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_025 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      8 (by decide) 368344693640 [1, 0, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 68 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_026 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      9 (by decide) 1506864655800 [0, 0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 8)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1506864655800 / shortC_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1506864655800 / shortC_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 368344693640 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        8 (by decide) r [-1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_023
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 1506864655800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        8 (by decide) r [0, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_024
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) (⟨8, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨8, by decide⟩ : Fin 15) 9 [0, 0, 0, 0, 0, 0]).natAbs) = 368344693640 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        8 (by decide) r [1, 0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_025

/-- Exact subtree with 7 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_027 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      9 (by decide) 645095653300 [1, 0, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 83 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_028 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      10 (by decide) 1506864655800 [0, 0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 9)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1506864655800 / shortC_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1506864655800 / shortC_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 645095653300 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        9 (by decide) r [-1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_022
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 1506864655800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        9 (by decide) r [0, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_026
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) (⟨9, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨9, by decide⟩ : Fin 15) 10 [0, 0, 0, 0, 0]).natAbs) = 645095653300 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        9 (by decide) r [1, 0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_027

/-- Exact subtree with 23 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_029 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      10 (by decide) 873981500364 [1, 0, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 130 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_030 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      11 (by decide) 1506864655800 [0, 0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 10)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1506864655800 / shortC_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1506864655800 / shortC_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 873981500364 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        10 (by decide) r [-1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_021
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 1506864655800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        10 (by decide) r [0, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_028
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) (⟨10, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨10, by decide⟩ : Fin 15) 11 [0, 0, 0, 0]).natAbs) = 873981500364 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        10 (by decide) r [1, 0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_029

/-- Exact subtree with 36 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_031 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      11 (by decide) 896943247500 [1, 0, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 203 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_032 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 1506864655800 [0, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1506864655800 / shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1506864655800 / shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 896943247500 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        11 (by decide) r [-1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_020
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 1506864655800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        11 (by decide) r [0, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_030
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 0, 0]).natAbs) = 896943247500 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        11 (by decide) r [1, 0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_031

/-- Exact subtree with 2 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_033 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      11 (by decide) 116602622175 [-1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_034 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      11 (by decide) 977668139775 [0, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 18 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_035 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      11 (by decide) 618890840775 [1, 1, 0, 0] = true := by
  decide +kernel

/-- Exact subtree with 66 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_036 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 1003521209850 [1, 0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1003521209850 / shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1003521209850 / shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1003521209850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 116602622175 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        11 (by decide) r [-1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_033
  · have hrem : 1003521209850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 977668139775 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        11 (by decide) r [0, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_034
  · have hrem : 1003521209850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [1, 0, 0]).natAbs) = 618890840775 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        11 (by decide) r [1, 1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_035

/-- Exact subtree with 336 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_037 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      13 (by decide) 1506864655800 [0, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1506864655800 / shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1506864655800 / shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 1003521209850 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [-1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_019
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 1506864655800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [0, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_032
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 0]).natAbs) = 1003521209850 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [1, 0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_036

/-- Exact subtree with 31 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_038 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 753432327900 [-1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 3 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_039 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      11 (by decide) 116602622175 [-1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 52 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_040 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      11 (by decide) 977668139775 [0, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 18 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_041 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      11 (by decide) 618890840775 [1, 0, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 74 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_042 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 1003521209850 [0, 1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 11)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1003521209850 / shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1003521209850 / shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1003521209850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 116602622175 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        11 (by decide) r [-1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_039
  · have hrem : 1003521209850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 977668139775 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        11 (by decide) r [0, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_040
  · have hrem : 1003521209850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) (⟨11, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨11, by decide⟩ : Fin 15) 12 [0, 1, 0]).natAbs) = 618890840775 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        11 (by decide) r [1, 0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_041

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_043 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 246923199900 [1, 1, 0] = true := by
  decide +kernel

/-- Exact subtree with 111 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_044 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      13 (by decide) 1035377129850 [1, 0] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1035377129850 / shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1035377129850 / shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1035377129850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 753432327900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [-1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_038
  · have hrem : 1035377129850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 1003521209850 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [0, 1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_042
  · have hrem : 1035377129850 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [1, 0]).natAbs) = 246923199900 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [1, 1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_043

/-- Exact subtree with 559 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_045 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      14 (by decide) 1506864655800 [0] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1506864655800 / shortC_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1506864655800 / shortC_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]) / shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 1035377129850 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        13 (by decide) r [-1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_015
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 1506864655800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        13 (by decide) r [0, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_037
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [0]).natAbs) = 1035377129850 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        13 (by decide) r [1, 0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_044

/-- Exact subtree with 25 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_046 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 601479589500 [-1, -1, 1] = true := by
  decide +kernel

/-- Exact subtree with 42 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_047 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 876893927850 [0, -1, 1] = true := by
  decide +kernel

/-- Exact subtree with 4 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_048 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 145621374300 [1, -1, 1] = true := by
  decide +kernel

/-- Exact subtree with 72 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_049 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      13 (by decide) 902697223050 [-1, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (902697223050 / shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]) / shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (902697223050 / shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]) / shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 902697223050 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs) = 601479589500 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [-1, -1, 1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_046
  · have hrem : 902697223050 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs) = 876893927850 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [0, -1, 1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_047
  · have hrem : 902697223050 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [-1, 1]).natAbs) = 145621374300 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [1, -1, 1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_048

/-- Exact subtree with 45 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_050 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 876893927850 [-1, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 43 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_051 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      12 (by decide) 899053702200 [0, 0, 1] = true := by
  decide +kernel

/-- Exact subtree with 89 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_052 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      13 (by decide) 1014053573400 [0, 1] = true := by
  apply checkTail_eq_true_of_children (k := 12)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1014053573400 / shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1014053573400 / shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]) / shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15)) = (0 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) := by omega
  rcases hw with rfl | rfl
  · have hrem : 1014053573400 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 876893927850 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [-1, 0, 1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_050
  · have hrem : 1014053573400 - (shortC_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) (⟨12, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨12, by decide⟩ : Fin 15) 13 [0, 1]).natAbs) = 899053702200 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        12 (by decide) r [0, 0, 1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_051

/-- Exact subtree with 5 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_053 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      13 (by decide) 182434871850 [1, 1] = true := by
  decide +kernel

/-- Exact subtree with 167 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_054 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      14 (by decide) 1082822340600 [1] = true := by
  apply checkTail_eq_true_of_children (k := 13)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1082822340600 / shortC_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1082822340600 / shortC_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]) / shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1082822340600 - (shortC_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 902697223050 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        13 (by decide) r [-1, 1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_049
  · have hrem : 1082822340600 - (shortC_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 1014053573400 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        13 (by decide) r [0, 1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_052
  · have hrem : 1082822340600 - (shortC_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) (⟨13, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨13, by decide⟩ : Fin 15) 14 [1]).natAbs) = 182434871850 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        13 (by decide) r [1, 1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_053

/-- Exact subtree with 894 recursive nodes. -/
private theorem shortChunk_A1_1_1_4_7_14_B2_60_055 :
    checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
      15 (by decide) 1506864655800 [] = true := by
  apply checkTail_eq_true_of_children (k := 14)
  dsimp only
  intro w hwlo hwhi hterm
  have hLower : (-((((Nat.sqrt (1506864655800 / shortC_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15))) = (-1 : ℤ) := by decide +kernel
  have hUpper : ((((Nat.sqrt (1506864655800 / shortC_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15)) : ℕ) : ℤ) - upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []) / shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15)) = (1 : ℤ) := by decide +kernel
  rw [hLower] at hwlo
  rw [hUpper] at hwhi
  have hw : w = (-1 : ℤ) ∨ w = (0 : ℤ) ∨ w = (1 : ℤ) := by omega
  rcases hw with rfl | rfl | rfl
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (-1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 1082822340600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        14 (by decide) r [-1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_008
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (0 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 1506864655800 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        14 (by decide) r [0]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_045
  · have hrem : 1506864655800 - (shortC_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) * (shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs * (shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) (⟨14, by decide⟩ : Fin 15) * (1 : ℤ) + upperShift shortU_A1_1_1_4_7_14_B2_60 (⟨14, by decide⟩ : Fin 15) 15 []).natAbs) = 1082822340600 := by decide +kernel
    exact (congrArg (fun r : ℕ =>
      checkTail shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 (List.ofFn shortV_A1_1_1_4_7_14_B2_60)
        14 (by decide) r [1]) hrem).trans shortChunk_A1_1_1_4_7_14_B2_60_054

private theorem shortCheck_A1_1_1_4_7_14_B2_60 :
    checkShortVectors shortM_A1_1_1_4_7_14_B2_60 shortC_A1_1_1_4_7_14_B2_60 shortU_A1_1_1_4_7_14_B2_60 shortV_A1_1_1_4_7_14_B2_60 = true := by
  exact shortChunk_A1_1_1_4_7_14_B2_60_055

/-- Exact cusp certificate: 42 norm-two roots, 894 DFS nodes. -/
def cert_A1_1_1_4_7_14_B2_60 : HoroballCert 17 where
  hn := by decide +kernel
  G := Matrix.of ![![2, 4, 8, 12, 16, 20, 23, 24, 24, 24, 23, 20, 17, 16, 17, 20, 25], ![4, 2, 4, 8, 12, 16, 20, 23, 24, 24, 24, 23, 20, 17, 16, 17, 20], ![8, 4, 2, 4, 8, 12, 16, 20, 23, 24, 24, 24, 23, 20, 17, 16, 17], ![12, 8, 4, 2, 4, 8, 12, 16, 20, 23, 24, 24, 24, 23, 20, 17, 16], ![16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 23, 24, 24, 24, 23, 20, 17], ![20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 23, 24, 24, 24, 23, 20], ![23, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 23, 24, 24, 24, 23], ![24, 23, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 23, 24, 24, 24], ![24, 24, 23, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 23, 24, 24], ![24, 24, 24, 23, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 23, 24], ![23, 24, 24, 24, 23, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20, 23], ![20, 23, 24, 24, 24, 23, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16, 20], ![17, 20, 23, 24, 24, 24, 23, 20, 16, 12, 8, 4, 2, 4, 8, 12, 16], ![16, 17, 20, 23, 24, 24, 24, 23, 20, 16, 12, 8, 4, 2, 4, 8, 12], ![17, 16, 17, 20, 23, 24, 24, 24, 23, 20, 16, 12, 8, 4, 2, 4, 8], ![20, 17, 16, 17, 20, 23, 24, 24, 24, 23, 20, 16, 12, 8, 4, 2, 4], ![25, 20, 17, 16, 17, 20, 23, 24, 24, 24, 23, 20, 16, 12, 8, 4, 2]]
  G_symm_entry := by decide +kernel
  U_basis := Matrix.of ![![1, -2, -2, 0, 1, 4, 3, -3, -2, 3, 5, 7, 8, 6, 4, 9, 8], ![-1, 3, 3, 0, -1, -5, -4, 4, 2, -4, -7, -9, -11, -7, -6, -11, -7], ![0, -2, -2, 1, 0, 2, 2, -2, -1, 2, 4, 4, 6, 3, 4, 5, 0], ![0, 2, 3, -2, -1, -3, -2, 2, 2, -3, -5, -5, -6, -5, -4, -7, 0], ![0, -2, -4, 1, 2, 4, 1, -2, -2, 4, 6, 7, 7, 6, 5, 9, 0], ![0, 2, 3, 0, -2, -4, 0, 2, 2, -3, -5, -7, -7, -6, -6, -10, 0], ![0, -2, -2, 0, 2, 4, 1, -2, -2, 2, 4, 6, 6, 6, 5, 9, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -2, -2, 0, 2, 3, 2, -1, -2, 2, 6, 6, 8, 6, 4, 8, 0], ![0, 2, 2, 0, -2, -2, -2, 0, 1, -2, -6, -6, -7, -6, -4, -8, 0], ![0, -2, -2, 0, 2, 2, 2, -1, 0, 2, 6, 6, 6, 5, 4, 8, 0], ![0, 2, 2, 0, -2, -2, -2, 2, 0, -2, -6, -6, -6, -4, -5, -8, 0], ![0, -2, -2, 0, 2, 2, 2, -2, 0, 2, 6, 6, 6, 5, 6, 8, 0], ![0, 2, 2, 0, -2, -2, -2, 2, 0, -3, -6, -6, -6, -6, -5, -8, 0], ![0, -2, -2, 0, 2, 2, 1, -1, 0, 3, 5, 6, 6, 5, 4, 7, 0], ![0, 1, 1, 0, -1, -1, 0, 0, 0, -1, -2, -4, -4, -3, -3, -5, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 0]]
  U_inv := Matrix.of ![![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-35, -40, -39, -32, -25, -19, -12, -5, -5, -11, -16, -18, -23, -31, -36, -39, -41], ![-112, -128, -124, -104, -84, -63, -37, -16, -20, -40, -55, -64, -83, -108, -123, -134, -145], ![-14, -16, -16, -14, -11, -8, -5, -2, -2, -4, -6, -7, -9, -12, -14, -16, -17], ![112, 128, 123, 103, 83, 63, 37, 16, 21, 41, 55, 65, 86, 112, 128, 138, 149], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 6, 6, 6], ![7, 8, 8, 7, 6, 5, 3, 1, 1, 2, 3, 4, 6, 8, 9, 10, 11], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 4, 4, 4], ![77, 88, 85, 71, 57, 43, 25, 11, 15, 30, 41, 48, 62, 80, 91, 98, 106], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 4, 4], ![-56, -64, -62, -52, -42, -32, -19, -8, -10, -20, -27, -32, -42, -55, -63, -68, -74], ![-175, -200, -193, -161, -129, -97, -57, -25, -33, -65, -89, -105, -137, -178, -203, -220, -237], ![77, 88, 85, 71, 57, 43, 25, 11, 15, 29, 39, 46, 60, 78, 89, 96, 104], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -2, -2, -2, -2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2], ![49, 56, 54, 45, 36, 27, 16, 7, 9, 18, 25, 29, 38, 50, 57, 62, 67], ![22, 25, 24, 20, 16, 12, 7, 3, 4, 8, 11, 13, 17, 22, 25, 27, 29]]
  U_mul_inv_entry := by decide +kernel
  u_iso_int := by decide +kernel
  b_orth_int := by decide +kernel
  estar_ne_int := by decide +kernel
  G_red := Matrix.of ![![2, 0, 0, -1, -1, 0, 0, -1, 0, -1, -1, -1, -1, -1, -1], ![0, 2, 0, -1, -1, 0, 0, 0, -1, -1, -1, 0, -1, -1, -1], ![0, 0, 4, 0, 1, 0, 0, -2, -2, -2, -2, -2, -2, -2, -2], ![-1, -1, 0, 4, 2, 0, 0, 0, -1, 2, 0, -1, 2, 1, 2], ![-1, -1, 1, 2, 4, -1, -1, -1, -1, 0, 1, 0, 2, 1, 2], ![0, 0, 0, 0, -1, 2, 1, 1, 0, 0, 0, 0, 0, -1, -1], ![0, 0, 0, 0, -1, 1, 2, 0, 0, 0, 0, 0, 0, -1, -1], ![-1, 0, -2, 0, -1, 1, 0, 4, 1, 2, 2, 1, 1, 2, 1], ![0, -1, -2, -1, -1, 0, 0, 1, 4, 1, 2, 1, 1, 1, 1], ![-1, -1, -2, 2, 0, 0, 0, 2, 1, 4, 1, 1, 2, 2, 2], ![-1, -1, -2, 0, 1, 0, 0, 2, 2, 1, 4, 2, 2, 2, 2], ![-1, 0, -2, -1, 0, 0, 0, 1, 1, 1, 2, 4, 1, 1, 1], ![-1, -1, -2, 2, 2, 0, 0, 1, 1, 2, 2, 1, 4, 2, 3], ![-1, -1, -2, 1, 1, -1, -1, 2, 1, 2, 2, 1, 2, 4, 3], ![-1, -1, -2, 2, 2, -1, -1, 1, 1, 2, 2, 1, 3, 3, 4]]
  G_red_eq_int := by
    apply reducedGram_of_mul (W := Matrix.of ![![22, -44, -44, 0, 46, 90, 46, -46, -42, 43, 111, 131, 153, 136, 90, 182, -12], ![25, -49, -49, 0, 49, 101, 52, -52, -48, 50, 124, 150, 174, 153, 101, 205, 18], ![24, -46, -46, 2, 46, 97, 49, -50, -48, 47, 117, 143, 165, 145, 95, 195, 36], ![20, -39, -37, 4, 37, 81, 40, -42, -41, 38, 96, 118, 137, 119, 78, 161, 40], ![16, -32, -28, 2, 28, 64, 31, -34, -32, 31, 77, 95, 111, 95, 63, 129, 44], ![12, -23, -21, 0, 19, 47, 22, -26, -24, 25, 58, 72, 84, 71, 48, 97, 48], ![7, -12, -12, 0, 9, 26, 13, -15, -14, 15, 33, 42, 49, 40, 27, 55, 44], ![3, -5, -5, 0, 3, 11, 6, -6, -6, 7, 13, 19, 21, 17, 11, 23, 31], ![4, -8, -8, -1, 6, 14, 9, -7, -7, 11, 19, 26, 28, 24, 16, 32, 24], ![8, -15, -16, -2, 14, 28, 18, -14, -16, 20, 39, 49, 56, 48, 31, 64, 24], ![11, -20, -22, -1, 21, 40, 24, -21, -24, 25, 53, 65, 76, 65, 42, 88, 16], ![13, -25, -26, 0, 27, 49, 28, -26, -28, 27, 64, 76, 90, 77, 50, 105, -1], ![17, -34, -34, -1, 35, 66, 36, -35, -35, 35, 85, 101, 120, 103, 67, 139, -4], ![22, -43, -44, -2, 44, 86, 46, -46, -44, 45, 110, 132, 155, 134, 88, 180, 9], ![25, -48, -50, 0, 49, 99, 52, -52, -51, 49, 123, 150, 175, 151, 99, 203, 24], ![27, -53, -53, 2, 52, 108, 56, -56, -55, 52, 131, 163, 189, 162, 106, 218, 41], ![29, -58, -56, 2, 55, 116, 59, -60, -59, 57, 141, 176, 203, 174, 114, 234, 60]])
    · decide +kernel
    · decide +kernel
  M := 753432327900
  M_pos := by decide +kernel
  c := ![376716163950, 376716163950, 188358081975, 62786027325, 2165035425, 564791850, 259983550, 597962165, 246219715, 7034849, 358777299, 527613675, 19909950, 11905950, 424042315200]
  c_pos := by decide +kernel
  U_tri := Matrix.of ![![2, 0, 0, -1, -1, 0, 0, -1, 0, -1, -1, -1, -1, -1, -1], ![0, 2, 0, -1, -1, 0, 0, 0, -1, -1, -1, 0, -1, -1, -1], ![0, 0, 4, 0, 1, 0, 0, -2, -2, -2, -2, -2, -2, -2, -2], ![0, 0, 0, 6, 2, 0, 0, -1, -3, 2, -2, -3, 2, 0, 2], ![0, 0, 0, 0, 29, -12, -12, -10, -6, -10, 10, 6, 14, 6, 14], ![0, 0, 0, 0, 0, 46, 17, 19, -6, -10, 10, 6, 14, -23, -15], ![0, 0, 0, 0, 0, 0, 63, -27, -6, -10, 10, 6, 14, -23, -15], ![0, 0, 0, 0, 0, 0, 0, 45, -11, 12, 16, -17, 0, 22, 4], ![0, 0, 0, 0, 0, 0, 0, 0, 68, -6, 17, -34, 15, -16, 8], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 350, -119, 102, 77, -98, -36], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42, 14, -11, -11, -2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, -7, -7, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 159, 40, 76], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 199, 76], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
  U_tri_diag := by decide +kernel
  U_tri_upper := by decide +kernel
  ldlt_eq := by decide +kernel
  v_coords := ![0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0]
  v_ne := by decide +kernel
  v_tilde := ![0, 0, 4, -2, 2, 0, 0, -2, -1, -5, 1, -1, -2, -2, -2]
  v_tilde_eq := by decide +kernel
  short_check := shortCheck_A1_1_1_4_7_14_B2_60

def target_A1_1_1_4_7_14_B2_60 : Fin 17 → ℤ := ![1, -2, 3, -4, 4, -4, 4, -4, 4, -4, 4, -4, 4, -4, 3, -2, 1]

theorem target_A1_1_1_4_7_14_B2_60_dual : cert_A1_1_1_4_7_14_B2_60.G.mulVec target_A1_1_1_4_7_14_B2_60 = (fun _ => 2) := by decide +kernel

theorem target_A1_1_1_4_7_14_B2_60_first : target_A1_1_1_4_7_14_B2_60 ⟨0, by decide⟩ = 1 := by decide +kernel

theorem target_A1_1_1_4_7_14_B2_60_isotropic : matBilin ℤ cert_A1_1_1_4_7_14_B2_60.G target_A1_1_1_4_7_14_B2_60 target_A1_1_1_4_7_14_B2_60 = 0 := by decide +kernel

theorem target_A1_1_1_4_7_14_B2_60_pair_two : matBilin ℤ cert_A1_1_1_4_7_14_B2_60.G cert_A1_1_1_4_7_14_B2_60.uVec target_A1_1_1_4_7_14_B2_60 = 2 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
