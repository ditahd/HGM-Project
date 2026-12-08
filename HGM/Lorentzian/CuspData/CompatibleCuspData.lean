import HGM.Core.Hyperbolic.CompatibleCusp
import HGM.Lorentzian.CuspData.CompatibleCuspCertificates
import HGM.Lorentzian.CuspData.CuspReflection

/-! Direct cusp-stabilizer index applications for the 33 finite records in
CompatibleCuspCertificates. No external non-Borcherds classification is assumed. -/

namespace HGM.Lorentzian.CompatibleCuspData

open HGM.Core.HoroballCusp

/-- Transfer a compatible finite cusp certificate to the precise orbit lattice and cusp. -/
private theorem cusp_index_of_horoball {n : ℕ} (C : HoroballCert n)
    (target : Fin n → ℤ)
    (hc0 : matBilin ℤ C.G target target = 0)
    (huc : matBilin ℤ C.G C.uVec target = 2)
    (hdual : C.G.mulVec target = (fun _ => 2))
    (i0 : Fin n) (hfirst : target i0 = 1)
    {G : Matrix (Fin n) (Fin n) ℤ} (hG : G.transpose = G) (hCG : C.G = G)
    {c : Fin n → ℤ} (hct : c = target) :
    (HGM.Lorentzian.CuspReflection.CuspStab G c ⊔ reflSubgroup hG).index = 0 := by
  subst G
  subst c
  apply C.cusp_sup_reflections_index_eq_zero target hc0 huc
  · intro r hr
    have h := C.compatible_cusp_no_separating_root target
      (by rw [← C.matBilin_int_eq_intPair]; exact hc0)
      (by rw [← C.matBilin_int_eq_intPair]; exact huc)
      (fun i => by simpa only [Matrix.mulVec, dotProduct] using congrFun hdual i)
      i0 hfirst r (by rw [← C.matBilin_int_eq_intPair]; exact hr)
    simpa only [C.matBilin_int_eq_intPair] using h
  · intro g hg
    exact hg

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_36_B2_60 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -2, 2, -1, 0, 1, -2, 2, -2, 1, 0, -1, 2, -2, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_36_B2_60_eq : orbitTarget_A1_1_1_4_36_B2_60 = target_A1_1_1_4_36_B2_60 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_36_B2_60
    (hG : latticeGram_A1_1_1_4_36_B2_60.transpose = latticeGram_A1_1_1_4_36_B2_60) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_36_B2_60 orbitTarget_A1_1_1_4_36_B2_60 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_36_B2_60 target_A1_1_1_4_36_B2_60
    target_A1_1_1_4_36_B2_60_isotropic target_A1_1_1_4_36_B2_60_pair_two target_A1_1_1_4_36_B2_60_dual
    ⟨0, by decide⟩ target_A1_1_1_4_36_B2_60_first hG cert_A1_1_1_4_36_B2_60_gram_eq orbitTarget_A1_1_1_4_36_B2_60_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_36_B2_48 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -2, 2, -1, 0, 1, -2, 2, -2, 1, 0, -1, 2, -2, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_36_B2_48_eq : orbitTarget_A1_1_1_4_36_B2_48 = target_A1_1_1_4_36_B2_48 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_36_B2_48
    (hG : latticeGram_A1_1_1_4_36_B2_48.transpose = latticeGram_A1_1_1_4_36_B2_48) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_36_B2_48 orbitTarget_A1_1_1_4_36_B2_48 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_36_B2_48 target_A1_1_1_4_36_B2_48
    target_A1_1_1_4_36_B2_48_isotropic target_A1_1_1_4_36_B2_48_pair_two target_A1_1_1_4_36_B2_48_dual
    ⟨0, by decide⟩ target_A1_1_1_4_36_B2_48_first hG cert_A1_1_1_4_36_B2_48_gram_eq orbitTarget_A1_1_1_4_36_B2_48_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_36_B2_40 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -2, 2, -1, 0, 1, -2, 2, -2, 1, 0, -1, 2, -2, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_36_B2_40_eq : orbitTarget_A1_1_1_4_36_B2_40 = target_A1_1_1_4_36_B2_40 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_36_B2_40
    (hG : latticeGram_A1_1_1_4_36_B2_40.transpose = latticeGram_A1_1_1_4_36_B2_40) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_36_B2_40 orbitTarget_A1_1_1_4_36_B2_40 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_36_B2_40 target_A1_1_1_4_36_B2_40
    target_A1_1_1_4_36_B2_40_isotropic target_A1_1_1_4_36_B2_40_pair_two target_A1_1_1_4_36_B2_40_dual
    ⟨0, by decide⟩ target_A1_1_1_4_36_B2_40_first hG cert_A1_1_1_4_36_B2_40_gram_eq orbitTarget_A1_1_1_4_36_B2_40_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_28_B2_48 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_28_B2_48_eq : orbitTarget_A1_1_1_4_28_B2_48 = target_A1_1_1_4_28_B2_48 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_28_B2_48
    (hG : latticeGram_A1_1_1_4_28_B2_48.transpose = latticeGram_A1_1_1_4_28_B2_48) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_28_B2_48 orbitTarget_A1_1_1_4_28_B2_48 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_28_B2_48 target_A1_1_1_4_28_B2_48
    target_A1_1_1_4_28_B2_48_isotropic target_A1_1_1_4_28_B2_48_pair_two target_A1_1_1_4_28_B2_48_dual
    ⟨0, by decide⟩ target_A1_1_1_4_28_B2_48_first hG cert_A1_1_1_4_28_B2_48_gram_eq orbitTarget_A1_1_1_4_28_B2_48_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_28_B2_40 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_28_B2_40_eq : orbitTarget_A1_1_1_4_28_B2_40 = target_A1_1_1_4_28_B2_40 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_28_B2_40
    (hG : latticeGram_A1_1_1_4_28_B2_40.transpose = latticeGram_A1_1_1_4_28_B2_40) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_28_B2_40 orbitTarget_A1_1_1_4_28_B2_40 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_28_B2_40 target_A1_1_1_4_28_B2_40
    target_A1_1_1_4_28_B2_40_isotropic target_A1_1_1_4_28_B2_40_pair_two target_A1_1_1_4_28_B2_40_dual
    ⟨0, by decide⟩ target_A1_1_1_4_28_B2_40_first hG cert_A1_1_1_4_28_B2_40_gram_eq orbitTarget_A1_1_1_4_28_B2_40_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_28_B2_15_30 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_28_B2_15_30_eq : orbitTarget_A1_1_1_4_28_B2_15_30 = target_A1_1_1_4_28_B2_15_30 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_28_B2_15_30
    (hG : latticeGram_A1_1_1_4_28_B2_15_30.transpose = latticeGram_A1_1_1_4_28_B2_15_30) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_28_B2_15_30 orbitTarget_A1_1_1_4_28_B2_15_30 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_28_B2_15_30 target_A1_1_1_4_28_B2_15_30
    target_A1_1_1_4_28_B2_15_30_isotropic target_A1_1_1_4_28_B2_15_30_pair_two target_A1_1_1_4_28_B2_15_30_dual
    ⟨0, by decide⟩ target_A1_1_1_4_28_B2_15_30_first hG cert_A1_1_1_4_28_B2_15_30_gram_eq orbitTarget_A1_1_1_4_28_B2_15_30_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_12_24_B2_40 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -1, 0, 1, -2, 0, 2, -2, 2, 0, -2, 1, 0, -1, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_12_24_B2_40_eq : orbitTarget_A1_1_1_4_12_24_B2_40 = target_A1_1_1_4_12_24_B2_40 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_12_24_B2_40
    (hG : latticeGram_A1_1_1_4_12_24_B2_40.transpose = latticeGram_A1_1_1_4_12_24_B2_40) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_12_24_B2_40 orbitTarget_A1_1_1_4_12_24_B2_40 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_12_24_B2_40 target_A1_1_1_4_12_24_B2_40
    target_A1_1_1_4_12_24_B2_40_isotropic target_A1_1_1_4_12_24_B2_40_pair_two target_A1_1_1_4_12_24_B2_40_dual
    ⟨0, by decide⟩ target_A1_1_1_4_12_24_B2_40_first hG cert_A1_1_1_4_12_24_B2_40_gram_eq orbitTarget_A1_1_1_4_12_24_B2_40_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_12_24_B2_15_30 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -1, 0, 1, -2, 0, 2, -2, 2, 0, -2, 1, 0, -1, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_12_24_B2_15_30_eq : orbitTarget_A1_1_1_4_12_24_B2_15_30 = target_A1_1_1_4_12_24_B2_15_30 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_12_24_B2_15_30
    (hG : latticeGram_A1_1_1_4_12_24_B2_15_30.transpose = latticeGram_A1_1_1_4_12_24_B2_15_30) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_12_24_B2_15_30 orbitTarget_A1_1_1_4_12_24_B2_15_30 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_12_24_B2_15_30 target_A1_1_1_4_12_24_B2_15_30
    target_A1_1_1_4_12_24_B2_15_30_isotropic target_A1_1_1_4_12_24_B2_15_30_pair_two target_A1_1_1_4_12_24_B2_15_30_dual
    ⟨0, by decide⟩ target_A1_1_1_4_12_24_B2_15_30_first hG cert_A1_1_1_4_12_24_B2_15_30_gram_eq orbitTarget_A1_1_1_4_12_24_B2_15_30_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_8_24_B2_60 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -2, 2, -1, 0, 0, 0, 0, 0, 0, 0, -1, 2, -2, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_8_24_B2_60_eq : orbitTarget_A1_1_1_4_8_24_B2_60 = target_A1_1_1_4_8_24_B2_60 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_8_24_B2_60
    (hG : latticeGram_A1_1_1_4_8_24_B2_60.transpose = latticeGram_A1_1_1_4_8_24_B2_60) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_8_24_B2_60 orbitTarget_A1_1_1_4_8_24_B2_60 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_8_24_B2_60 target_A1_1_1_4_8_24_B2_60
    target_A1_1_1_4_8_24_B2_60_isotropic target_A1_1_1_4_8_24_B2_60_pair_two target_A1_1_1_4_8_24_B2_60_dual
    ⟨0, by decide⟩ target_A1_1_1_4_8_24_B2_60_first hG cert_A1_1_1_4_8_24_B2_60_gram_eq orbitTarget_A1_1_1_4_8_24_B2_60_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_8_24_B2_15_30 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -2, 2, -1, 0, 0, 0, 0, 0, 0, 0, -1, 2, -2, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_8_24_B2_15_30_eq : orbitTarget_A1_1_1_4_8_24_B2_15_30 = target_A1_1_1_4_8_24_B2_15_30 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_8_24_B2_15_30
    (hG : latticeGram_A1_1_1_4_8_24_B2_15_30.transpose = latticeGram_A1_1_1_4_8_24_B2_15_30) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_8_24_B2_15_30 orbitTarget_A1_1_1_4_8_24_B2_15_30 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_8_24_B2_15_30 target_A1_1_1_4_8_24_B2_15_30
    target_A1_1_1_4_8_24_B2_15_30_isotropic target_A1_1_1_4_8_24_B2_15_30_pair_two target_A1_1_1_4_8_24_B2_15_30_dual
    ⟨0, by decide⟩ target_A1_1_1_4_8_24_B2_15_30_first hG cert_A1_1_1_4_8_24_B2_15_30_gram_eq orbitTarget_A1_1_1_4_8_24_B2_15_30_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_3_4_6_24_B2_60 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -3, 4, -3, 2, 0, -2, 2, -2, 0, 2, -3, 4, -3, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_3_4_6_24_B2_60_eq : orbitTarget_A1_1_1_3_4_6_24_B2_60 = target_A1_1_1_3_4_6_24_B2_60 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_3_4_6_24_B2_60
    (hG : latticeGram_A1_1_1_3_4_6_24_B2_60.transpose = latticeGram_A1_1_1_3_4_6_24_B2_60) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_3_4_6_24_B2_60 orbitTarget_A1_1_1_3_4_6_24_B2_60 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_3_4_6_24_B2_60 target_A1_1_1_3_4_6_24_B2_60
    target_A1_1_1_3_4_6_24_B2_60_isotropic target_A1_1_1_3_4_6_24_B2_60_pair_two target_A1_1_1_3_4_6_24_B2_60_dual
    ⟨0, by decide⟩ target_A1_1_1_3_4_6_24_B2_60_first hG cert_A1_1_1_3_4_6_24_B2_60_gram_eq orbitTarget_A1_1_1_3_4_6_24_B2_60_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_3_4_6_24_B2_40 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -3, 4, -3, 2, 0, -2, 2, -2, 0, 2, -3, 4, -3, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_3_4_6_24_B2_40_eq : orbitTarget_A1_1_1_3_4_6_24_B2_40 = target_A1_1_1_3_4_6_24_B2_40 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_3_4_6_24_B2_40
    (hG : latticeGram_A1_1_1_3_4_6_24_B2_40.transpose = latticeGram_A1_1_1_3_4_6_24_B2_40) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_3_4_6_24_B2_40 orbitTarget_A1_1_1_3_4_6_24_B2_40 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_3_4_6_24_B2_40 target_A1_1_1_3_4_6_24_B2_40
    target_A1_1_1_3_4_6_24_B2_40_isotropic target_A1_1_1_3_4_6_24_B2_40_pair_two target_A1_1_1_3_4_6_24_B2_40_dual
    ⟨0, by decide⟩ target_A1_1_1_3_4_6_24_B2_40_first hG cert_A1_1_1_3_4_6_24_B2_40_gram_eq orbitTarget_A1_1_1_3_4_6_24_B2_40_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_12_20_B2_15_30 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, 0, -2, 0, 2, -1, 0, 0, 0, -1, 2, 0, -2, 0, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_12_20_B2_15_30_eq : orbitTarget_A1_1_1_4_12_20_B2_15_30 = target_A1_1_1_4_12_20_B2_15_30 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_12_20_B2_15_30
    (hG : latticeGram_A1_1_1_4_12_20_B2_15_30.transpose = latticeGram_A1_1_1_4_12_20_B2_15_30) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_12_20_B2_15_30 orbitTarget_A1_1_1_4_12_20_B2_15_30 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_12_20_B2_15_30 target_A1_1_1_4_12_20_B2_15_30
    target_A1_1_1_4_12_20_B2_15_30_isotropic target_A1_1_1_4_12_20_B2_15_30_pair_two target_A1_1_1_4_12_20_B2_15_30_dual
    ⟨0, by decide⟩ target_A1_1_1_4_12_20_B2_15_30_first hG cert_A1_1_1_4_12_20_B2_15_30_gram_eq orbitTarget_A1_1_1_4_12_20_B2_15_30_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_8_20_B2_48 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -1, 0, -1, 2, -1, 0, 0, 0, -1, 2, -1, 0, -1, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_8_20_B2_48_eq : orbitTarget_A1_1_1_4_8_20_B2_48 = target_A1_1_1_4_8_20_B2_48 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_8_20_B2_48
    (hG : latticeGram_A1_1_1_4_8_20_B2_48.transpose = latticeGram_A1_1_1_4_8_20_B2_48) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_8_20_B2_48 orbitTarget_A1_1_1_4_8_20_B2_48 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_8_20_B2_48 target_A1_1_1_4_8_20_B2_48
    target_A1_1_1_4_8_20_B2_48_isotropic target_A1_1_1_4_8_20_B2_48_pair_two target_A1_1_1_4_8_20_B2_48_dual
    ⟨0, by decide⟩ target_A1_1_1_4_8_20_B2_48_first hG cert_A1_1_1_4_8_20_B2_48_gram_eq orbitTarget_A1_1_1_4_8_20_B2_48_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_8_20_B2_15_30 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -1, 0, -1, 2, -1, 0, 0, 0, -1, 2, -1, 0, -1, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_8_20_B2_15_30_eq : orbitTarget_A1_1_1_4_8_20_B2_15_30 = target_A1_1_1_4_8_20_B2_15_30 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_8_20_B2_15_30
    (hG : latticeGram_A1_1_1_4_8_20_B2_15_30.transpose = latticeGram_A1_1_1_4_8_20_B2_15_30) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_8_20_B2_15_30 orbitTarget_A1_1_1_4_8_20_B2_15_30 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_8_20_B2_15_30 target_A1_1_1_4_8_20_B2_15_30
    target_A1_1_1_4_8_20_B2_15_30_isotropic target_A1_1_1_4_8_20_B2_15_30_pair_two target_A1_1_1_4_8_20_B2_15_30_dual
    ⟨0, by decide⟩ target_A1_1_1_4_8_20_B2_15_30_first hG cert_A1_1_1_4_8_20_B2_15_30_gram_eq orbitTarget_A1_1_1_4_8_20_B2_15_30_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_9_18_B2_48 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -2, 2, -1, 0, -1, 2, -2, 2, -1, 0, -1, 2, -2, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_9_18_B2_48_eq : orbitTarget_A1_1_1_4_9_18_B2_48 = target_A1_1_1_4_9_18_B2_48 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_9_18_B2_48
    (hG : latticeGram_A1_1_1_4_9_18_B2_48.transpose = latticeGram_A1_1_1_4_9_18_B2_48) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_9_18_B2_48 orbitTarget_A1_1_1_4_9_18_B2_48 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_9_18_B2_48 target_A1_1_1_4_9_18_B2_48
    target_A1_1_1_4_9_18_B2_48_isotropic target_A1_1_1_4_9_18_B2_48_pair_two target_A1_1_1_4_9_18_B2_48_dual
    ⟨0, by decide⟩ target_A1_1_1_4_9_18_B2_48_first hG cert_A1_1_1_4_9_18_B2_48_gram_eq orbitTarget_A1_1_1_4_9_18_B2_48_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_9_18_B2_40 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -2, 2, -1, 0, -1, 2, -2, 2, -1, 0, -1, 2, -2, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_9_18_B2_40_eq : orbitTarget_A1_1_1_4_9_18_B2_40 = target_A1_1_1_4_9_18_B2_40 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_9_18_B2_40
    (hG : latticeGram_A1_1_1_4_9_18_B2_40.transpose = latticeGram_A1_1_1_4_9_18_B2_40) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_9_18_B2_40 orbitTarget_A1_1_1_4_9_18_B2_40 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_9_18_B2_40 target_A1_1_1_4_9_18_B2_40
    target_A1_1_1_4_9_18_B2_40_isotropic target_A1_1_1_4_9_18_B2_40_pair_two target_A1_1_1_4_9_18_B2_40_dual
    ⟨0, by decide⟩ target_A1_1_1_4_9_18_B2_40_first hG cert_A1_1_1_4_9_18_B2_40_gram_eq orbitTarget_A1_1_1_4_9_18_B2_40_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_9_18_B2_15_30 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -2, 2, -1, 0, -1, 2, -2, 2, -1, 0, -1, 2, -2, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_9_18_B2_15_30_eq : orbitTarget_A1_1_1_4_9_18_B2_15_30 = target_A1_1_1_4_9_18_B2_15_30 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_9_18_B2_15_30
    (hG : latticeGram_A1_1_1_4_9_18_B2_15_30.transpose = latticeGram_A1_1_1_4_9_18_B2_15_30) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_9_18_B2_15_30 orbitTarget_A1_1_1_4_9_18_B2_15_30 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_9_18_B2_15_30 target_A1_1_1_4_9_18_B2_15_30
    target_A1_1_1_4_9_18_B2_15_30_isotropic target_A1_1_1_4_9_18_B2_15_30_pair_two target_A1_1_1_4_9_18_B2_15_30_dual
    ⟨0, by decide⟩ target_A1_1_1_4_9_18_B2_15_30_first hG cert_A1_1_1_4_9_18_B2_15_30_gram_eq orbitTarget_A1_1_1_4_9_18_B2_15_30_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_12_16_B2_40 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -1, 0, 0, 0, -1, 2, -2, 2, -1, 0, 0, 0, -1, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_12_16_B2_40_eq : orbitTarget_A1_1_1_4_12_16_B2_40 = target_A1_1_1_4_12_16_B2_40 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_12_16_B2_40
    (hG : latticeGram_A1_1_1_4_12_16_B2_40.transpose = latticeGram_A1_1_1_4_12_16_B2_40) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_12_16_B2_40 orbitTarget_A1_1_1_4_12_16_B2_40 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_12_16_B2_40 target_A1_1_1_4_12_16_B2_40
    target_A1_1_1_4_12_16_B2_40_isotropic target_A1_1_1_4_12_16_B2_40_pair_two target_A1_1_1_4_12_16_B2_40_dual
    ⟨0, by decide⟩ target_A1_1_1_4_12_16_B2_40_first hG cert_A1_1_1_4_12_16_B2_40_gram_eq orbitTarget_A1_1_1_4_12_16_B2_40_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_12_16_B2_15_30 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -1, 0, 0, 0, -1, 2, -2, 2, -1, 0, 0, 0, -1, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_12_16_B2_15_30_eq : orbitTarget_A1_1_1_4_12_16_B2_15_30 = target_A1_1_1_4_12_16_B2_15_30 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_12_16_B2_15_30
    (hG : latticeGram_A1_1_1_4_12_16_B2_15_30.transpose = latticeGram_A1_1_1_4_12_16_B2_15_30) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_12_16_B2_15_30 orbitTarget_A1_1_1_4_12_16_B2_15_30 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_12_16_B2_15_30 target_A1_1_1_4_12_16_B2_15_30
    target_A1_1_1_4_12_16_B2_15_30_isotropic target_A1_1_1_4_12_16_B2_15_30_pair_two target_A1_1_1_4_12_16_B2_15_30_dual
    ⟨0, by decide⟩ target_A1_1_1_4_12_16_B2_15_30_first hG cert_A1_1_1_4_12_16_B2_15_30_gram_eq orbitTarget_A1_1_1_4_12_16_B2_15_30_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_8_16_B2_60 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_8_16_B2_60_eq : orbitTarget_A1_1_1_4_8_16_B2_60 = target_A1_1_1_4_8_16_B2_60 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_8_16_B2_60
    (hG : latticeGram_A1_1_1_4_8_16_B2_60.transpose = latticeGram_A1_1_1_4_8_16_B2_60) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_8_16_B2_60 orbitTarget_A1_1_1_4_8_16_B2_60 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_8_16_B2_60 target_A1_1_1_4_8_16_B2_60
    target_A1_1_1_4_8_16_B2_60_isotropic target_A1_1_1_4_8_16_B2_60_pair_two target_A1_1_1_4_8_16_B2_60_dual
    ⟨0, by decide⟩ target_A1_1_1_4_8_16_B2_60_first hG cert_A1_1_1_4_8_16_B2_60_gram_eq orbitTarget_A1_1_1_4_8_16_B2_60_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_8_16_B2_15_30 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_8_16_B2_15_30_eq : orbitTarget_A1_1_1_4_8_16_B2_15_30 = target_A1_1_1_4_8_16_B2_15_30 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_8_16_B2_15_30
    (hG : latticeGram_A1_1_1_4_8_16_B2_15_30.transpose = latticeGram_A1_1_1_4_8_16_B2_15_30) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_8_16_B2_15_30 orbitTarget_A1_1_1_4_8_16_B2_15_30 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_8_16_B2_15_30 target_A1_1_1_4_8_16_B2_15_30
    target_A1_1_1_4_8_16_B2_15_30_isotropic target_A1_1_1_4_8_16_B2_15_30_pair_two target_A1_1_1_4_8_16_B2_15_30_dual
    ⟨0, by decide⟩ target_A1_1_1_4_8_16_B2_15_30_first hG cert_A1_1_1_4_8_16_B2_15_30_gram_eq orbitTarget_A1_1_1_4_8_16_B2_15_30_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_3_4_6_16_B2_60 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -3, 4, -4, 4, -3, 2, -2, 2, -3, 4, -4, 4, -3, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_3_4_6_16_B2_60_eq : orbitTarget_A1_1_1_3_4_6_16_B2_60 = target_A1_1_1_3_4_6_16_B2_60 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_3_4_6_16_B2_60
    (hG : latticeGram_A1_1_1_3_4_6_16_B2_60.transpose = latticeGram_A1_1_1_3_4_6_16_B2_60) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_3_4_6_16_B2_60 orbitTarget_A1_1_1_3_4_6_16_B2_60 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_3_4_6_16_B2_60 target_A1_1_1_3_4_6_16_B2_60
    target_A1_1_1_3_4_6_16_B2_60_isotropic target_A1_1_1_3_4_6_16_B2_60_pair_two target_A1_1_1_3_4_6_16_B2_60_dual
    ⟨0, by decide⟩ target_A1_1_1_3_4_6_16_B2_60_first hG cert_A1_1_1_3_4_6_16_B2_60_gram_eq orbitTarget_A1_1_1_3_4_6_16_B2_60_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_3_4_6_16_B2_40 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -3, 4, -4, 4, -3, 2, -2, 2, -3, 4, -4, 4, -3, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_3_4_6_16_B2_40_eq : orbitTarget_A1_1_1_3_4_6_16_B2_40 = target_A1_1_1_3_4_6_16_B2_40 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_3_4_6_16_B2_40
    (hG : latticeGram_A1_1_1_3_4_6_16_B2_40.transpose = latticeGram_A1_1_1_3_4_6_16_B2_40) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_3_4_6_16_B2_40 orbitTarget_A1_1_1_3_4_6_16_B2_40 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_3_4_6_16_B2_40 target_A1_1_1_3_4_6_16_B2_40
    target_A1_1_1_3_4_6_16_B2_40_isotropic target_A1_1_1_3_4_6_16_B2_40_pair_two target_A1_1_1_3_4_6_16_B2_40_dual
    ⟨0, by decide⟩ target_A1_1_1_3_4_6_16_B2_40_first hG cert_A1_1_1_3_4_6_16_B2_40_gram_eq orbitTarget_A1_1_1_3_4_6_16_B2_40_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_7_14_B2_60 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -3, 4, -4, 4, -4, 4, -4, 4, -4, 4, -4, 4, -3, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_7_14_B2_60_eq : orbitTarget_A1_1_1_4_7_14_B2_60 = target_A1_1_1_4_7_14_B2_60 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_7_14_B2_60
    (hG : latticeGram_A1_1_1_4_7_14_B2_60.transpose = latticeGram_A1_1_1_4_7_14_B2_60) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_7_14_B2_60 orbitTarget_A1_1_1_4_7_14_B2_60 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_7_14_B2_60 target_A1_1_1_4_7_14_B2_60
    target_A1_1_1_4_7_14_B2_60_isotropic target_A1_1_1_4_7_14_B2_60_pair_two target_A1_1_1_4_7_14_B2_60_dual
    ⟨0, by decide⟩ target_A1_1_1_4_7_14_B2_60_first hG cert_A1_1_1_4_7_14_B2_60_gram_eq orbitTarget_A1_1_1_4_7_14_B2_60_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_7_14_B2_48 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -3, 4, -4, 4, -4, 4, -4, 4, -4, 4, -4, 4, -3, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_7_14_B2_48_eq : orbitTarget_A1_1_1_4_7_14_B2_48 = target_A1_1_1_4_7_14_B2_48 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_7_14_B2_48
    (hG : latticeGram_A1_1_1_4_7_14_B2_48.transpose = latticeGram_A1_1_1_4_7_14_B2_48) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_7_14_B2_48 orbitTarget_A1_1_1_4_7_14_B2_48 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_7_14_B2_48 target_A1_1_1_4_7_14_B2_48
    target_A1_1_1_4_7_14_B2_48_isotropic target_A1_1_1_4_7_14_B2_48_pair_two target_A1_1_1_4_7_14_B2_48_dual
    ⟨0, by decide⟩ target_A1_1_1_4_7_14_B2_48_first hG cert_A1_1_1_4_7_14_B2_48_gram_eq orbitTarget_A1_1_1_4_7_14_B2_48_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_7_14_B2_40 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -3, 4, -4, 4, -4, 4, -4, 4, -4, 4, -4, 4, -3, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_7_14_B2_40_eq : orbitTarget_A1_1_1_4_7_14_B2_40 = target_A1_1_1_4_7_14_B2_40 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_7_14_B2_40
    (hG : latticeGram_A1_1_1_4_7_14_B2_40.transpose = latticeGram_A1_1_1_4_7_14_B2_40) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_7_14_B2_40 orbitTarget_A1_1_1_4_7_14_B2_40 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_7_14_B2_40 target_A1_1_1_4_7_14_B2_40
    target_A1_1_1_4_7_14_B2_40_isotropic target_A1_1_1_4_7_14_B2_40_pair_two target_A1_1_1_4_7_14_B2_40_dual
    ⟨0, by decide⟩ target_A1_1_1_4_7_14_B2_40_first hG cert_A1_1_1_4_7_14_B2_40_gram_eq orbitTarget_A1_1_1_4_7_14_B2_40_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_5_8_10_B2_60 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -3, 4, -5, 6, -7, 8, -8, 8, -7, 6, -5, 4, -3, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_5_8_10_B2_60_eq : orbitTarget_A1_1_1_4_5_8_10_B2_60 = target_A1_1_1_4_5_8_10_B2_60 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_5_8_10_B2_60
    (hG : latticeGram_A1_1_1_4_5_8_10_B2_60.transpose = latticeGram_A1_1_1_4_5_8_10_B2_60) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_5_8_10_B2_60 orbitTarget_A1_1_1_4_5_8_10_B2_60 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_5_8_10_B2_60 target_A1_1_1_4_5_8_10_B2_60
    target_A1_1_1_4_5_8_10_B2_60_isotropic target_A1_1_1_4_5_8_10_B2_60_pair_two target_A1_1_1_4_5_8_10_B2_60_dual
    ⟨0, by decide⟩ target_A1_1_1_4_5_8_10_B2_60_first hG cert_A1_1_1_4_5_8_10_B2_60_gram_eq orbitTarget_A1_1_1_4_5_8_10_B2_60_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_5_8_10_B2_48 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -3, 4, -5, 6, -7, 8, -8, 8, -7, 6, -5, 4, -3, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_5_8_10_B2_48_eq : orbitTarget_A1_1_1_4_5_8_10_B2_48 = target_A1_1_1_4_5_8_10_B2_48 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_5_8_10_B2_48
    (hG : latticeGram_A1_1_1_4_5_8_10_B2_48.transpose = latticeGram_A1_1_1_4_5_8_10_B2_48) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_5_8_10_B2_48 orbitTarget_A1_1_1_4_5_8_10_B2_48 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_5_8_10_B2_48 target_A1_1_1_4_5_8_10_B2_48
    target_A1_1_1_4_5_8_10_B2_48_isotropic target_A1_1_1_4_5_8_10_B2_48_pair_two target_A1_1_1_4_5_8_10_B2_48_dual
    ⟨0, by decide⟩ target_A1_1_1_4_5_8_10_B2_48_first hG cert_A1_1_1_4_5_8_10_B2_48_gram_eq orbitTarget_A1_1_1_4_5_8_10_B2_48_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_3_4_5_6_10_B2_60 : Fin 17 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -4, 6, -8, 10, -11, 12, -12, 12, -11, 10, -8, 6, -4, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_3_4_5_6_10_B2_60_eq : orbitTarget_A1_1_1_3_4_5_6_10_B2_60 = target_A1_1_1_3_4_5_6_10_B2_60 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_3_4_5_6_10_B2_60
    (hG : latticeGram_A1_1_1_3_4_5_6_10_B2_60.transpose = latticeGram_A1_1_1_3_4_5_6_10_B2_60) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_3_4_5_6_10_B2_60 orbitTarget_A1_1_1_3_4_5_6_10_B2_60 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_3_4_5_6_10_B2_60 target_A1_1_1_3_4_5_6_10_B2_60
    target_A1_1_1_3_4_5_6_10_B2_60_isotropic target_A1_1_1_3_4_5_6_10_B2_60_pair_two target_A1_1_1_3_4_5_6_10_B2_60_dual
    ⟨0, by decide⟩ target_A1_1_1_3_4_5_6_10_B2_60_first hG cert_A1_1_1_3_4_5_6_10_B2_60_gram_eq orbitTarget_A1_1_1_3_4_5_6_10_B2_60_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_4_12_B2_24 : Fin 9 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -1, 0, 0, 0, -1, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_4_12_B2_24_eq : orbitTarget_A1_1_1_4_12_B2_24 = target_A1_1_1_4_12_B2_24 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_4_12_B2_24
    (hG : latticeGram_A1_1_1_4_12_B2_24.transpose = latticeGram_A1_1_1_4_12_B2_24) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_4_12_B2_24 orbitTarget_A1_1_1_4_12_B2_24 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_4_12_B2_24 target_A1_1_1_4_12_B2_24
    target_A1_1_1_4_12_B2_24_isotropic target_A1_1_1_4_12_B2_24_pair_two target_A1_1_1_4_12_B2_24_dual
    ⟨0, by decide⟩ target_A1_1_1_4_12_B2_24_first hG cert_A1_1_1_4_12_B2_24_gram_eq orbitTarget_A1_1_1_4_12_B2_24_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_6_8_B2_20 : Fin 9 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 3, -4, 3, -2, 3, -4, 3, -1].getD i.val 0

theorem orbitTarget_A1_1_1_6_8_B2_20_eq : orbitTarget_A1_1_1_6_8_B2_20 = target_A1_1_1_6_8_B2_20 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_6_8_B2_20
    (hG : latticeGram_A1_1_1_6_8_B2_20.transpose = latticeGram_A1_1_1_6_8_B2_20) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_6_8_B2_20 orbitTarget_A1_1_1_6_8_B2_20 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_6_8_B2_20 target_A1_1_1_6_8_B2_20
    target_A1_1_1_6_8_B2_20_isotropic target_A1_1_1_6_8_B2_20_pair_two target_A1_1_1_6_8_B2_20_dual
    ⟨0, by decide⟩ target_A1_1_1_6_8_B2_20_first hG cert_A1_1_1_6_8_B2_20_gram_eq orbitTarget_A1_1_1_6_8_B2_20_eq

/-- The exact target cusp in the existing cusp/reflection bridge. -/
def orbitTarget_A1_1_1_3_4_6_B2_24 : Fin 9 → ℤ :=
  fun i => (if i.val = 0 then (1 : ℤ) else 0) - [0, 2, -3, 4, -4, 4, -3, 2, -1].getD i.val 0

theorem orbitTarget_A1_1_1_3_4_6_B2_24_eq : orbitTarget_A1_1_1_3_4_6_B2_24 = target_A1_1_1_3_4_6_B2_24 := by decide +kernel

/-- Direct infinite index for the concrete cusp stabilizer and all root reflections. -/
theorem lattice_cusp_index_A1_1_1_3_4_6_B2_24
    (hG : latticeGram_A1_1_1_3_4_6_B2_24.transpose = latticeGram_A1_1_1_3_4_6_B2_24) :
    (HGM.Lorentzian.CuspReflection.CuspStab latticeGram_A1_1_1_3_4_6_B2_24 orbitTarget_A1_1_1_3_4_6_B2_24 ⊔
      reflSubgroup hG).index = 0 :=
  cusp_index_of_horoball cert_A1_1_1_3_4_6_B2_24 target_A1_1_1_3_4_6_B2_24
    target_A1_1_1_3_4_6_B2_24_isotropic target_A1_1_1_3_4_6_B2_24_pair_two target_A1_1_1_3_4_6_B2_24_dual
    ⟨0, by decide⟩ target_A1_1_1_3_4_6_B2_24_first hG cert_A1_1_1_3_4_6_B2_24_gram_eq orbitTarget_A1_1_1_3_4_6_B2_24_eq

end HGM.Lorentzian.CompatibleCuspData
