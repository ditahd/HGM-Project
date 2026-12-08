import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_36_B2_60
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_36_B2_48
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_36_B2_40
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_28_B2_48
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_28_B2_40
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_28_B2_15_30
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_12_24_B2_40
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_12_24_B2_15_30
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_8_24_B2_60
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_8_24_B2_15_30
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_3_4_6_24_B2_60
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_3_4_6_24_B2_40
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_12_20_B2_15_30
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_8_20_B2_48
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_8_20_B2_15_30
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_9_18_B2_48
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_9_18_B2_40
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_9_18_B2_15_30
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_12_16_B2_40
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_12_16_B2_15_30
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_8_16_B2_60
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_8_16_B2_15_30
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_3_4_6_16_B2_60
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_3_4_6_16_B2_40
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_7_14_B2_60
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_7_14_B2_48
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_7_14_B2_40
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_5_8_10_B2_60
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_5_8_10_B2_48
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_3_4_5_6_10_B2_60
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_4_12_B2_24
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_6_8_B2_20
import HGM.Lorentzian.CompatibleCuspCertificates.A1_1_1_3_4_6_B2_24
import HGM.Lorentzian.Vertical.OrbitBridge

/-! Aggregate import and exact orbit-Gram identifications for the 33 cusp certificates.
The finite certificate modules avoid the heavier orbit-bridge import. -/

namespace HGM.Lorentzian.CompatibleCuspData

def latticeGram_A1_1_1_4_36_B2_60 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 9, 16, 25, 36, 49, 64, 81, 100, 120, 140, 160, 180, 200, 220, 240].getD i.val 0)

theorem cert_A1_1_1_4_36_B2_60_gram_eq : cert_A1_1_1_4_36_B2_60.G = latticeGram_A1_1_1_4_36_B2_60 := by decide +kernel


def latticeGram_A1_1_1_4_36_B2_48 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 12, 17, 24, 33, 44, 56, 68, 81, 96, 112, 128, 144, 160, 177].getD i.val 0)

theorem cert_A1_1_1_4_36_B2_48_gram_eq : cert_A1_1_1_4_36_B2_48.G = latticeGram_A1_1_1_4_36_B2_48 := by decide +kernel


def latticeGram_A1_1_1_4_36_B2_40 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 12, 16, 20, 25, 32, 41, 52, 64, 76, 88, 100, 113, 128, 145].getD i.val 0)

theorem cert_A1_1_1_4_36_B2_40_gram_eq : cert_A1_1_1_4_36_B2_40.G = latticeGram_A1_1_1_4_36_B2_40 := by decide +kernel


def latticeGram_A1_1_1_4_28_B2_48 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 9, 16, 25, 36, 49, 64, 80, 96, 112, 128, 144, 160, 175, 188, 200].getD i.val 0)

theorem cert_A1_1_1_4_28_B2_48_gram_eq : cert_A1_1_1_4_28_B2_48.G = latticeGram_A1_1_1_4_28_B2_48 := by decide +kernel


def latticeGram_A1_1_1_4_28_B2_40 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 9, 16, 24, 32, 40, 48, 57, 68, 81, 96, 112, 128, 143, 156, 168].getD i.val 0)

theorem cert_A1_1_1_4_28_B2_40_gram_eq : cert_A1_1_1_4_28_B2_40.G = latticeGram_A1_1_1_4_28_B2_40 := by decide +kernel


def latticeGram_A1_1_1_4_28_B2_15_30 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 12, 16, 20, 25, 32, 40, 48, 57, 68, 81, 96, 111, 124, 137].getD i.val 0)

theorem cert_A1_1_1_4_28_B2_15_30_gram_eq : cert_A1_1_1_4_28_B2_15_30.G = latticeGram_A1_1_1_4_28_B2_15_30 := by decide +kernel


def latticeGram_A1_1_1_4_12_24_B2_40 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 9, 16, 25, 36, 48, 60, 72, 84, 96, 108, 120, 132, 144, 156, 168].getD i.val 0)

theorem cert_A1_1_1_4_12_24_B2_40_gram_eq : cert_A1_1_1_4_12_24_B2_40.G = latticeGram_A1_1_1_4_12_24_B2_40 := by decide +kernel


def latticeGram_A1_1_1_4_12_24_B2_15_30 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 12, 17, 24, 32, 40, 48, 56, 65, 76, 88, 100, 113, 128, 144].getD i.val 0)

theorem cert_A1_1_1_4_12_24_B2_15_30_gram_eq : cert_A1_1_1_4_12_24_B2_15_30.G = latticeGram_A1_1_1_4_12_24_B2_15_30 := by decide +kernel


def latticeGram_A1_1_1_4_8_24_B2_60 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 9, 16, 25, 36, 48, 60, 72, 84, 95, 104, 111, 116, 119, 120, 120].getD i.val 0)

theorem cert_A1_1_1_4_8_24_B2_60_gram_eq : cert_A1_1_1_4_8_24_B2_60.G = latticeGram_A1_1_1_4_8_24_B2_60 := by decide +kernel


def latticeGram_A1_1_1_4_8_24_B2_15_30 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 7, 8, 9, 12, 16, 20, 24, 28, 33, 40, 47, 52, 57, 64, 72].getD i.val 0)

theorem cert_A1_1_1_4_8_24_B2_15_30_gram_eq : cert_A1_1_1_4_8_24_B2_15_30.G = latticeGram_A1_1_1_4_8_24_B2_15_30 := by decide +kernel


def latticeGram_A1_1_1_3_4_6_24_B2_60 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 12, 17, 24, 32, 40, 48, 56, 63, 68, 72, 76, 79, 80, 80].getD i.val 0)

theorem cert_A1_1_1_3_4_6_24_B2_60_gram_eq : cert_A1_1_1_3_4_6_24_B2_60.G = latticeGram_A1_1_1_3_4_6_24_B2_60 := by decide +kernel


def latticeGram_A1_1_1_3_4_6_24_B2_40 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 7, 8, 9, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56].getD i.val 0)

theorem cert_A1_1_1_3_4_6_24_B2_40_gram_eq : cert_A1_1_1_3_4_6_24_B2_40.G = latticeGram_A1_1_1_3_4_6_24_B2_40 := by decide +kernel


def latticeGram_A1_1_1_4_12_20_B2_15_30 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 72, 80, 89, 100, 113, 128, 144].getD i.val 0)

theorem cert_A1_1_1_4_12_20_B2_15_30_gram_eq : cert_A1_1_1_4_12_20_B2_15_30.G = latticeGram_A1_1_1_4_12_20_B2_15_30 := by decide +kernel


def latticeGram_A1_1_1_4_8_20_B2_48 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 9, 16, 24, 32, 40, 48, 56, 64, 71, 76, 79, 80, 80, 80, 81].getD i.val 0)

theorem cert_A1_1_1_4_8_20_B2_48_gram_eq : cert_A1_1_1_4_8_20_B2_48.G = latticeGram_A1_1_1_4_8_20_B2_48 := by decide +kernel


def latticeGram_A1_1_1_4_8_20_B2_15_30 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 12, 15, 16, 17, 20, 25, 32, 39, 44, 48, 52, 57, 64, 72].getD i.val 0)

theorem cert_A1_1_1_4_8_20_B2_15_30_gram_eq : cert_A1_1_1_4_8_20_B2_15_30.G = latticeGram_A1_1_1_4_8_20_B2_15_30 := by decide +kernel


def latticeGram_A1_1_1_4_9_18_B2_48 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 12, 17, 24, 31, 36, 40, 44, 47, 48, 48, 48, 48, 48, 49].getD i.val 0)

theorem cert_A1_1_1_4_9_18_B2_48_gram_eq : cert_A1_1_1_4_9_18_B2_48.G = latticeGram_A1_1_1_4_9_18_B2_48 := by decide +kernel


def latticeGram_A1_1_1_4_9_18_B2_40 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 12, 16, 20, 23, 24, 25, 28, 32, 36, 40, 44, 47, 48, 49].getD i.val 0)

theorem cert_A1_1_1_4_9_18_B2_40_gram_eq : cert_A1_1_1_4_9_18_B2_40.G = latticeGram_A1_1_1_4_9_18_B2_40 := by decide +kernel


def latticeGram_A1_1_1_4_9_18_B2_15_30 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 7, 8, 9, 12, 15, 16, 17, 20, 24, 28, 32, 36, 40, 44, 48].getD i.val 0)

theorem cert_A1_1_1_4_9_18_B2_15_30_gram_eq : cert_A1_1_1_4_9_18_B2_15_30.G = latticeGram_A1_1_1_4_9_18_B2_15_30 := by decide +kernel


def latticeGram_A1_1_1_4_12_16_B2_40 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 48, 48, 49, 52, 57, 64, 73].getD i.val 0)

theorem cert_A1_1_1_4_12_16_B2_40_gram_eq : cert_A1_1_1_4_12_16_B2_40.G = latticeGram_A1_1_1_4_12_16_B2_40 := by decide +kernel


def latticeGram_A1_1_1_4_12_16_B2_15_30 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 33, 36, 41, 48, 56, 64, 73].getD i.val 0)

theorem cert_A1_1_1_4_12_16_B2_15_30_gram_eq : cert_A1_1_1_4_12_16_B2_15_30.G = latticeGram_A1_1_1_4_12_16_B2_15_30 := by decide +kernel


def latticeGram_A1_1_1_4_8_16_B2_60 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 9, 16, 24, 32, 39, 44, 47, 48, 47, 44, 40, 36, 33, 32, 34].getD i.val 0)

theorem cert_A1_1_1_4_8_16_B2_60_gram_eq : cert_A1_1_1_4_8_16_B2_60.G = latticeGram_A1_1_1_4_8_16_B2_60 := by decide +kernel


def latticeGram_A1_1_1_4_8_16_B2_15_30 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 17, 20, 24, 28, 31, 32, 34].getD i.val 0)

theorem cert_A1_1_1_4_8_16_B2_15_30_gram_eq : cert_A1_1_1_4_8_16_B2_15_30.G = latticeGram_A1_1_1_4_8_16_B2_15_30 := by decide +kernel


def latticeGram_A1_1_1_3_4_6_16_B2_60 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 12, 16, 20, 24, 28, 31, 32, 31, 28, 25, 24, 24, 24, 25].getD i.val 0)

theorem cert_A1_1_1_3_4_6_16_B2_60_gram_eq : cert_A1_1_1_3_4_6_16_B2_60.G = latticeGram_A1_1_1_3_4_6_16_B2_60 := by decide +kernel


def latticeGram_A1_1_1_3_4_6_16_B2_40 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 7, 8, 8, 8, 9, 12, 15, 16, 16, 16, 17, 20, 23, 24, 25].getD i.val 0)

theorem cert_A1_1_1_3_4_6_16_B2_40_gram_eq : cert_A1_1_1_3_4_6_16_B2_40.G = latticeGram_A1_1_1_3_4_6_16_B2_40 := by decide +kernel


def latticeGram_A1_1_1_4_7_14_B2_60 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 12, 16, 20, 23, 24, 24, 24, 23, 20, 17, 16, 17, 20, 25].getD i.val 0)

theorem cert_A1_1_1_4_7_14_B2_60_gram_eq : cert_A1_1_1_4_7_14_B2_60.G = latticeGram_A1_1_1_4_7_14_B2_60 := by decide +kernel


def latticeGram_A1_1_1_4_7_14_B2_48 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 7, 8, 9, 12, 15, 16, 16, 16, 16, 16, 16, 16, 17, 20, 24].getD i.val 0)

theorem cert_A1_1_1_4_7_14_B2_48_gram_eq : cert_A1_1_1_4_7_14_B2_48.G = latticeGram_A1_1_1_4_7_14_B2_48 := by decide +kernel


def latticeGram_A1_1_1_4_7_14_B2_40 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 7, 8, 8, 8, 8, 8, 9, 12, 15, 16, 16, 16, 17, 20, 24].getD i.val 0)

theorem cert_A1_1_1_4_7_14_B2_40_gram_eq : cert_A1_1_1_4_7_14_B2_40.G = latticeGram_A1_1_1_4_7_14_B2_40 := by decide +kernel


def latticeGram_A1_1_1_4_5_8_10_B2_60 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 8, 12, 15, 16, 15, 12, 9, 8, 9, 12, 16, 20, 23, 24, 24].getD i.val 0)

theorem cert_A1_1_1_4_5_8_10_B2_60_gram_eq : cert_A1_1_1_4_5_8_10_B2_60.G = latticeGram_A1_1_1_4_5_8_10_B2_60 := by decide +kernel


def latticeGram_A1_1_1_4_5_8_10_B2_48 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 9, 12, 15, 16, 16, 16, 17].getD i.val 0)

theorem cert_A1_1_1_4_5_8_10_B2_48_gram_eq : cert_A1_1_1_4_5_8_10_B2_48.G = latticeGram_A1_1_1_4_5_8_10_B2_48 := by decide +kernel


def latticeGram_A1_1_1_3_4_5_6_10_B2_60 : Matrix (Fin 17) (Fin 17) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 12, 15, 16, 16].getD i.val 0)

theorem cert_A1_1_1_3_4_5_6_10_B2_60_gram_eq : cert_A1_1_1_3_4_5_6_10_B2_60.G = latticeGram_A1_1_1_3_4_5_6_10_B2_60 := by decide +kernel


def latticeGram_A1_1_1_4_12_B2_24 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 9, 16, 24, 32, 39, 44, 48].getD i.val 0)

theorem cert_A1_1_1_4_12_B2_24_gram_eq : cert_A1_1_1_4_12_B2_24.G = latticeGram_A1_1_1_4_12_B2_24 := by decide +kernel


def latticeGram_A1_1_1_6_8_B2_20 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 5, 12, 19, 23, 24, 25, 29, 37].getD i.val 0)

theorem cert_A1_1_1_6_8_B2_20_gram_eq : cert_A1_1_1_6_8_B2_20.G = latticeGram_A1_1_1_6_8_B2_20 := by decide +kernel


def latticeGram_A1_1_1_3_4_6_B2_24 : Matrix (Fin 9) (Fin 9) ℤ :=
  HGM.Lorentzian.OrbitBridge.orbGramMat (fun i => [2, 4, 7, 8, 8, 8, 9, 12, 16].getD i.val 0)

theorem cert_A1_1_1_3_4_6_B2_24_gram_eq : cert_A1_1_1_3_4_6_B2_24.G = latticeGram_A1_1_1_3_4_6_B2_24 := by decide +kernel

end HGM.Lorentzian.CompatibleCuspData
