import HGM.Lorentzian.OriginInterlace.SurgeryShape

/-! # The moment identity of Theorem 8.2(a) in the power series ring -/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial McKeeSmyth

variable {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool}
  {a : E D} {G : LinearMap.BilinForm ℚ (E D)} (C : Euclidean D b a G)

/-- The two series with their constant 1 subtracted, as on p. 48. -/
def Euclidean.ambientSeries : PowerSeries ℝ :=
  PowerSeries.mk (fun k => Q2R D.m (eHatR D.m)
    (((XHatR C.R C.hR C.vertical.β) ^ k) (eHatR D.m))) - 1

def Euclidean.coreSeries : PowerSeries ℝ :=
  PowerSeries.mk (fun k => inner ℝ (C.emb a) ((C.R ^ k) (C.emb a))) - 1

/-- This is the determinant quotient of the ordered rational companions,
read coefficientwise over the reals. In particular, switching the companion
order interchanges numerator and denominator. -/
theorem Model.coreSeries_eq_det (M : Model D b a)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι ℚ (E D)) :
    let A := LinearMap.toMatrix e e (S D b).toLinearMap
    let B := LinearMap.toMatrix e e (S D (!b)).toLinearMap
    let t : PowerSeries ℚ := PowerSeries.X
    M.space.coreSeries = PowerSeries.map (Rat.castHom ℝ)
      ((1 + t • B.map PowerSeries.C).det * (1 + t • A.map PowerSeries.C).det⁻¹) := by
  have he : ∃ x, x - S D (!b) ((S D b).symm x) = a := by
    refine ⟨(1 / 2 : ℚ) • a, ?_⟩
    rw [M.reflection, sub_sub_cancel, map_smul, M.normalized.norm]
    norm_num
  obtain ⟨h₁, h₂⟩ := core_moment_resolvent D b M.normalized he e
  have h := h₁.trans h₂
  dsimp only
  rw [eq_sub_iff_add_eq'.mpr h, map_sub, map_one]
  unfold Euclidean.coreSeries
  congr 1
  ext k
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hk := M.space.map_rotation_zpow (k : ℤ) a
  simp only [zpow_natCast] at hk
  rw [← hk]
  exact M.space.pairing _ _

/-- The Cayley factor is expanded at zero. -/
def cayleySeries : PowerSeries ℝ := (1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹

theorem OrbitShape.series {T : HGM.Triple} (h : OrbitShape C T) :
    C.ambientSeries = cayleySeries ^ 2 * C.coreSeries ∧ C.ambientSeries = T.functionSeries := by
  let t : PowerSeries ℝ := PowerSeries.X
  have hunit : (1 - t)⁻¹ * (1 - t) = 1 := PowerSeries.inv_mul_cancel _ (by simp [t])
  have hprod : (1 - t) ^ 2 * C.ambientSeries = (1 + t) ^ 2 * C.coreSeries :=
    UniversalADE.universal_ade_moment_series C.R C.hR (C.emb a) C.ha
  constructor
  · calc
      C.ambientSeries = ((1 - t)⁻¹ * (1 - t)) ^ 2 * C.ambientSeries := by rw [hunit, one_pow, one_mul]
      _ = (1 - t)⁻¹ ^ 2 * ((1 - t) ^ 2 * C.ambientSeries) := by rw [mul_pow, mul_assoc]
      _ = cayleySeries ^ 2 * C.coreSeries := by rw [hprod]; unfold cayleySeries; dsimp only [t]; ring
  · unfold Euclidean.ambientSeries
    rw [sub_eq_iff_eq_add, add_comm T.functionSeries]
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_mk]
    exact h.realization.moments k

end HGM.Lorentzian.RationalCore
