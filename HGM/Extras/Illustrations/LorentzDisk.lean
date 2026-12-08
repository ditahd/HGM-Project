import HGM.Extras.Illustrations.LightCones
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The three-dimensional disk sections in `fig:lightcone`

A normalized Lorentz form admits a rank-three linear section through the
seed whose `μ=1` affine section is a Euclidean closed unit disk centered at
`e/2`. The choice of its two spatial axes is schematic; the decimal plotting
coordinates of the manuscript are not asserted to be exact.
-/

noncomputable section

namespace HGM.IllustrationLorentzDisk

open HGM.Triple
open scoped Topology

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Two coordinate spatial directions, embedded in the Lorentz normal form. -/
def spatialAxes (n : ℕ) (hn : 2 ≤ n) : Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.projₗ (0 : Fin 2)).smulRight
      (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) +
    (EuclideanSpace.projₗ (1 : Fin 2)).smulRight
      (EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℝ))

theorem spatialAxes_norm_sq (n : ℕ) (hn : 2 ≤ n) (z : Plane) :
    ‖spatialAxes n hn z‖ ^ 2 = ‖z‖ ^ 2 := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have hh := congrArg Fin.val h
    norm_num at hh
  have hz : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  change ‖z 0 • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) +
    z 1 • EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℝ)‖ ^ 2 = ‖z‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, hz]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, h01,
    Ne.symm h01, pow_two]

/-- The two spatial coordinates of a normalized disk section. -/
structure DiskSection (T : HGM.Triple) where
  axes : Plane →ₗ[ℝ] T.ModelSpace
  mu_axes : ∀ z, T.system.μ (axes z) = 0
  quadratic_axes : ∀ z, T.orthogonalForm (axes z) (axes z) = -(‖z‖ ^ 2) / 2

namespace DiskSection

variable {T : HGM.Triple} (D : DiskSection T)

/-- The three-dimensional linear section, with the seed as its time axis. -/
def linearSection : (ℝ × Plane) →ₗ[ℝ] T.ModelSpace :=
  (LinearMap.fst ℝ ℝ Plane).smulRight T.e + D.axes.comp (LinearMap.snd ℝ ℝ Plane)

/-- The affine `μ=1` slice centered at the marked seed midpoint. -/
def point (z : Plane) : T.ModelSpace := (1 / 2 : ℝ) • T.e + D.axes z

@[simp] theorem point_zero : D.point 0 = (1 / 2 : ℝ) • T.e := by
  simp [point]

theorem mu_linearSection (ho : Odd T.d) (v : ℝ × Plane) :
    T.system.μ (D.linearSection v) = 2 * v.1 := by
  have he : T.system.μ T.e = 2 := by
    rw [← T.orthogonalForm_e_left, T.orthogonalForm_e_e ho]
  simp [linearSection, map_add, map_smul, D.mu_axes, he, mul_comm]

theorem mu_point (ho : Odd T.d) (z : Plane) : T.system.μ (D.point z) = 1 := by
  have hh := D.mu_linearSection ho (1 / 2, z)
  simpa [linearSection, point] using hh

theorem axes_injective : Function.Injective D.axes := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm
  · intro z hz
    have hzero : D.axes z = 0 := hz
    have hq := D.quadratic_axes z
    rw [hzero] at hq
    simp only [map_zero] at hq
    have hn : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
    exact norm_eq_zero.mp hn
  · exact bot_le

theorem linearSection_injective (ho : Odd T.d) : Function.Injective D.linearSection := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm
  · rintro ⟨t, z⟩ hv
    have hv0 : D.linearSection (t, z) = 0 := hv
    have hm := D.mu_linearSection ho (t, z)
    rw [hv0, map_zero] at hm
    have ht : t = 0 := by dsimp at hm; linarith
    have hz : D.axes z = 0 := by simpa [linearSection, ht] using hv0
    have hzz : z = 0 := D.axes_injective (by simpa using hz)
    exact Prod.ext ht hzz
  · exact bot_le

/-- The linear section has exactly the three dimensions drawn in the figure. -/
theorem rank_three (ho : Odd T.d) :
    Module.finrank ℝ (LinearMap.range D.linearSection) = 3 := by
  rw [LinearMap.finrank_range_of_inj (D.linearSection_injective ho)]
  simp [Module.finrank_prod]

theorem seed_mem_section : T.e ∈ LinearMap.range D.linearSection := by
  refine ⟨(1, 0), ?_⟩
  simp [linearSection]

/-- The affine parameterization is exactly the `μ=1` slice of the section. -/
theorem point_range (ho : Odd T.d) :
    Set.range D.point = {v ∈ LinearMap.range D.linearSection | T.system.μ v = 1} := by
  ext v
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨(1 / 2, z), rfl⟩, D.mu_point ho z⟩
  · rintro ⟨⟨⟨t, z⟩, rfl⟩, hmu⟩
    have ht : t = 1 / 2 := by
      rw [D.mu_linearSection ho] at hmu
      dsimp at hmu
      linarith
    exact ⟨z, by simp [linearSection, point, ht]⟩

theorem point_quadratic (ho : Odd T.d) (z : Plane) :
    T.orthogonalForm (D.point z) (D.point z) = (1 - ‖z‖ ^ 2) / 2 := by
  have hee := T.orthogonalForm_e_e ho
  have hez : T.orthogonalForm T.e (D.axes z) = 0 := by
    rw [T.orthogonalForm_e_left, D.mu_axes]
  have hze : T.orthogonalForm (D.axes z) T.e = 0 := by
    have hs : T.orthogonalForm (D.axes z) T.e = T.orthogonalForm T.e (D.axes z) :=
      (T.system.orthogonalForm_symmetric T.modelLaurentCyclic
        (T.system_sign_odd ho)).eq _ _
    exact hs.trans hez
  simp only [point, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hee, hez, hze, D.quadratic_axes]
  ring

/-- Membership in the actual half light cone is exactly the closed unit disk. -/
theorem point_mem_lightCone_iff (ho : Odd T.d) (z : Plane) :
    D.point z ∈ T.lightCone ↔ ‖z‖ ≤ 1 := by
  have hμ : T.orthogonalForm (D.point z) T.e = 1 := by
    have hs : T.orthogonalForm (D.point z) T.e = T.orthogonalForm T.e (D.point z) :=
      (T.system.orthogonalForm_symmetric T.modelLaurentCyclic
        (T.system_sign_odd ho)).eq _ _
    rw [hs, T.orthogonalForm_e_left, D.mu_point ho]
  change 0 ≤ T.orthogonalForm (D.point z) (D.point z) ∧
    0 ≤ T.orthogonalForm (D.point z) T.e ↔ _
  rw [D.point_quadratic ho, hμ]
  constructor
  · intro h
    nlinarith [norm_nonneg z]
  · intro h
    constructor <;> nlinarith [norm_nonneg z]

/-- The disk is precisely the light-cone slice in this rank-three section. -/
theorem disk_eq_slice (ho : Odd T.d) :
    D.point '' Metric.closedBall (0 : Plane) 1 =
      {v ∈ LinearMap.range D.linearSection | T.system.μ v = 1 ∧ v ∈ T.lightCone} := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨(1 / 2, z), rfl⟩, D.mu_point ho z, (D.point_mem_lightCone_iff ho z).mpr ?_⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  · rintro ⟨hsection, hmu, hcone⟩
    have hv : v ∈ Set.range D.point := by
      rw [D.point_range ho]
      exact ⟨hsection, hmu⟩
    obtain ⟨z, rfl⟩ := hv
    refine ⟨z, ?_, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (D.point_mem_lightCone_iff ho z).mp hcone

end DiskSection

/-! The construction projects two standard spatial axes onto the seed's
Lorentz-orthogonal hyperplane. The correction vector is `e+t`, where the
future time axis `t` has the same Lorentz square `2` as the seed. -/

theorem diskSection_of_coordinates (T : HGM.Triple) (ho : Odd T.d) (hd : 3 ≤ T.d)
    (F : T.LorentzCoordinates) : Nonempty (DiskSection T) := by
  let Q := T.orthogonalForm
  let r := Real.sqrt (2 : ℝ)
  have hr : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrpos : 0 < r := Real.sqrt_pos.2 (by norm_num)
  let t := F.coords.symm (r, 0)
  let q := T.e + t
  let a := (F.coords T.e).1
  let c := 2 + a * r
  have ha : 0 < a := (norm_nonneg (F.coords T.e).2).trans_lt F.seed_future
  have hc : 0 < c := by dsimp [c]; positivity
  have hsymm (v w : T.ModelSpace) : Q v w = Q w v :=
    (T.system.orthogonalForm_symmetric T.modelLaurentCyclic (T.system_sign_odd ho)).eq v w
  have hee : Q T.e T.e = 2 := T.orthogonalForm_e_e ho
  have htt : Q t t = 2 := by
    rw [show Q t t = HGM.Lorentz.pairing (F.coords t) (F.coords t) from F.form t t]
    simp [t, HGM.Lorentz.pairing, ← pow_two, hr]
  have het : Q T.e t = a * r := by
    rw [show Q T.e t = HGM.Lorentz.pairing (F.coords T.e) (F.coords t) from F.form T.e t]
    simp [t, a, HGM.Lorentz.pairing]
  have heq : Q T.e q = c := by simp [q, map_add, hee, het, c]
  have hqq : Q q q = 2 * c := by
    have hte := hsymm t T.e
    simp only [q, map_add, LinearMap.add_apply]
    rw [hee, htt, hte, het]
    dsimp [c]
    ring
  let W : Plane →ₗ[ℝ] T.ModelSpace := F.coords.symm.toLinearMap.comp
    ((0 : Plane →ₗ[ℝ] ℝ).prod (spatialAxes (T.d - 1) (by omega)))
  have hW (z : Plane) : F.coords (W z) = (0, spatialAxes (T.d - 1) (by omega) z) := by
    simp [W]
  have htw (z : Plane) : Q t (W z) = 0 := by
    rw [show Q t (W z) = HGM.Lorentz.pairing (F.coords t) (F.coords (W z)) from F.form t (W z), hW]
    simp [t, HGM.Lorentz.pairing]
  have hww (z : Plane) : Q (W z) (W z) = -‖z‖ ^ 2 := by
    rw [show Q (W z) (W z) = HGM.Lorentz.pairing (F.coords (W z)) (F.coords (W z)) from F.form (W z) (W z), hW]
    simp only [HGM.Lorentz.pairing, zero_mul, real_inner_self_eq_norm_sq, zero_sub,
      spatialAxes_norm_sq]
  let f : Plane →ₗ[ℝ] ℝ := c⁻¹ • ((Q T.e).comp W)
  let M : Plane →ₗ[ℝ] T.ModelSpace := W - f.smulRight q
  have hf (z : Plane) : f z = Q T.e (W z) / c := by simp [f, div_eq_mul_inv, mul_comm]
  have hmu (z : Plane) : Q T.e (M z) = 0 := by
    simp only [M, LinearMap.sub_apply, LinearMap.smulRight_apply, map_sub, map_smul,
      smul_eq_mul, heq, hf]
    field_simp [hc.ne']
    ring
  have hmm (z : Plane) : Q (M z) (M z) = -‖z‖ ^ 2 := by
    have hqw : Q q (W z) = Q T.e (W z) := by simp [q, map_add, htw z]
    have hwq : Q (W z) q = Q T.e (W z) := (hsymm _ _).trans hqw
    simp only [M, LinearMap.sub_apply, LinearMap.smulRight_apply, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hqw, hwq, hqq, hww, hf]
    field_simp
    ring
  let L := Real.sqrt (1 / 2 : ℝ) • M
  refine ⟨⟨L, ?_, ?_⟩⟩
  · intro z
    rw [← T.orthogonalForm_e_left]
    change Q T.e (L z) = 0
    simp [L, hmu]
  · intro z
    change Q (L z) (L z) = _
    simp only [L, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hmm]
    have hs : (Real.sqrt (1 / 2 : ℝ)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    nlinarith

/-- Every normalized Lorentzian model of dimension at least three admits
the displayed kind of disk section, without an extra geometric assumption. -/
theorem exists_diskSection (T : HGM.Triple) (hT : T.Lorentzian) (hd : 3 ≤ T.d) :
    Nonempty (DiskSection T) := by
  obtain ⟨F, hF⟩ := hT.2.2.1
  have hform : ∀ v w, T.orthogonalForm v w = HGM.Lorentz.pairing (F v) (F w) := by
    simpa only [one_mul] using hF
  have hnorm : (F T.e).1 ^ 2 - ‖(F T.e).2‖ ^ 2 = 2 := by
    have hh := T.orthogonalForm_e_e hT.2.1
    rw [hform] at hh
    simpa [HGM.Lorentz.pairing, pow_two] using hh
  by_cases ha : 0 < (F T.e).1
  · have hfut : ‖(F T.e).2‖ < (F T.e).1 := by nlinarith [norm_nonneg (F T.e).2]
    exact diskSection_of_coordinates T hT.2.1 hd ⟨F, hform, hfut⟩
  · let G := F.trans (LinearEquiv.neg ℝ)
    have hgform : ∀ v w, T.orthogonalForm v w = HGM.Lorentz.pairing (G v) (G w) := by
      intro v w
      rw [hform]
      change HGM.Lorentz.pairing (F v) (F w) = HGM.Lorentz.pairing (-(F v)) (-(F w))
      simp
    have hgfut : ‖(G T.e).2‖ < (G T.e).1 := by
      change ‖(-(F T.e)).2‖ < (-(F T.e)).1
      simp only [Prod.snd_neg, Prod.fst_neg, norm_neg]
      nlinarith [norm_nonneg (F T.e).2]
    exact diskSection_of_coordinates T hT.2.1 hd ⟨G, hgform, hgfut⟩

open HGM.IllustrationLightCones

/-- A schematic exact disk section for the first actual five-dimensional model. -/
def H₁_disk : DiskSection H₁ := Classical.choice
  (exists_diskSection H₁ H₁_block.lorentzian (by decide))

/-- A schematic exact disk section for the second actual five-dimensional model. -/
def H₂_disk : DiskSection H₂ := Classical.choice
  (exists_diskSection H₂ H₂_block.lorentzian (by decide))

theorem H₁_disk_in_strip (z : Plane) (hz : ‖z‖ ≤ 1) :
    0 ≤ H₁.system.c (H₁_disk.point z) ∧ H₁.system.c (H₁_disk.point z) ≤ 1 ∧
      H₁.system.h (H₁_disk.point z) = 1 - H₁.system.c (H₁_disk.point z) :=
  H₁_lightCone.slice_in_strip _
    ((H₁_disk.point_mem_lightCone_iff H₁_block.dimension_odd z).mpr hz)
    (H₁_disk.mu_point H₁_block.dimension_odd z)

theorem H₂_disk_in_strip (z : Plane) (hz : ‖z‖ ≤ 1) :
    0 ≤ H₂.system.c (H₂_disk.point z) ∧ H₂.system.c (H₂_disk.point z) ≤ 1 ∧
      H₂.system.h (H₂_disk.point z) = 1 - H₂.system.c (H₂_disk.point z) :=
  H₂_lightCone.slice_in_strip _
    ((H₂_disk.point_mem_lightCone_iff H₂_block.dimension_odd z).mpr hz)
    (H₂_disk.mu_point H₂_block.dimension_odd z)

end HGM.IllustrationLorentzDisk
