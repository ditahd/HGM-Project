import HGM.Core.Companion.Coordinates
import HGM.Core.Companion.Charpoly
import HGM.Core.Reversible.Positivity
import HGM.Core.Reversible.Rigidity
import HGM.Core.Model.Response
import HGM.Core.Model.Minimal
import HGM.Core.Reversible.Realization

/-! # Finite certificates in the explicit companion coordinates

The standard companion matrices, their coefficient vector, and the normalized
sum observation are identified with the actual canonical sequence system.
-/

noncomputable section

namespace HGM.CompanionCoordinates

open Polynomial

/-- The actual characteristic polynomial of `B_c`. -/
theorem system_B_charpoly (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    (system T hd).B.toLinearMap.charpoly = T.g := by
  rw [system_B]
  exact companion_charpoly T.g T.g_monic (T.g_natDegree.trans hd)

/-- The actual characteristic polynomial of `A_c`. -/
theorem system_A_charpoly (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    (system T hd).A.toLinearMap.charpoly = T.f := by
  rw [system_A]
  exact companion_charpoly T.f T.f_monic (T.f_natDegree.trans hd)

/-- The explicit companion realization has the prescribed spectral response. -/
theorem system_response (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    (system T hd).response = T.responseSeries := by
  let S := system T hd
  have hAB : S.A.toLinearMap = S.B.toLinearMap +
      (S.φ.smulRight S.e).comp S.B.toLinearMap := by
    apply LinearMap.ext
    intro v
    simp only [LinearEquiv.coe_toLinearMap, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smulRight_apply, RankOneSystem.A_apply, RankOneSystem.B_apply,
      RankOneSystem.U_apply, map_neg, neg_add]
  have hcA : S.c.comp (S.B.toLinearMap + (S.φ.smulRight S.e).comp S.B.toLinearMap) = S.c := by
    rw [← hAB]
    apply LinearMap.ext
    exact S.c_A
  have hresp := Rigidity.response_eq_of_charpoly T S.B.toLinearMap S.e S.c S.φ
    S.c_e hcA (by rw [← hAB]; exact system_A_charpoly T hd) (system_B_charpoly T hd)
  have hXB : -S.B.toLinearMap = S.X.toLinearMap := by
    apply LinearMap.ext
    intro v
    change -S.B v = S.X v
    rw [RankOneSystem.B_apply, neg_neg]
  rw [hXB] at hresp
  rw [← hresp]
  apply PowerSeries.ext
  intro k
  simp only [RankOneSystem.coeff_response, PowerSeries.coeff_mk,
    LinearEquiv.pow_apply, Module.End.pow_apply, LinearEquiv.coe_coe]
  rfl

/-- The actual companion-coordinate response equals the actual canonical response. -/
theorem response_eq_model (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    (system T hd).response = T.system.response := by
  rw [system_response, T.system_response]

/-- The explicit coordinate realization has the same dimension as the actual model. -/
theorem system_finrank_eq_model (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    Module.finrank ℝ (Coordinates n) = Module.finrank ℝ T.ModelSpace := by
  simp only [Coordinates, Module.finrank_fin_fun, T.model_finrank, hd]

/-- The actual dictionary `sigma_c` of `lem:companion`(b).
It is constructed from the proven characteristic polynomials and response,
with no isomorphism or recognition hypothesis. -/
def sigma (T : Triple) {n : ℕ} (hd : T.d = n + 1) : Coordinates n ≃ₗ[ℝ] T.ModelSpace :=
  Realization.equivOfFinrankEq (system T hd) T.system
    T.system_reachable T.system_observable rfl (response_eq_model T hd)
    (system_finrank_eq_model T hd)

/-- The dictionary is precisely the bilateral observation formula in the paper. -/
theorem sigma_apply (T : Triple) {n : ℕ} (hd : T.d = n + 1)
    (v : Coordinates n) (k : ℤ) :
    sigma T hd v k = (system T hd).c (((system T hd).X ^ k) v) := by
  have h := Realization.equivOfFinrankEq_observation (system T hd) T.system
    T.system_reachable T.system_observable rfl (response_eq_model T hd)
    (system_finrank_eq_model T hd) v
  rw [T.system_observation] at h
  exact congrFun h k

theorem sigma_e (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    sigma T hd (system T hd).e = T.system.e :=
  Realization.equivOfFinrankEq_e (system T hd) T.system
    T.system_reachable T.system_observable rfl (response_eq_model T hd)
    (system_finrank_eq_model T hd)

theorem sigma_X (T : Triple) {n : ℕ} (hd : T.d = n + 1) (v : Coordinates n) :
    sigma T hd ((system T hd).X v) = T.system.X (sigma T hd v) :=
  Realization.equivOfFinrankEq_X (system T hd) T.system
    T.system_reachable T.system_observable rfl (response_eq_model T hd)
    (system_finrank_eq_model T hd) v

theorem sigma_E (T : Triple) {n : ℕ} (hd : T.d = n + 1) (v : Coordinates n) :
    sigma T hd ((system T hd).E v) = T.system.E (sigma T hd v) :=
  Realization.equivOfFinrankEq_E (system T hd) T.system
    T.system_reachable T.system_observable rfl (response_eq_model T hd)
    (system_finrank_eq_model T hd) v

theorem sigma_U (T : Triple) {n : ℕ} (hd : T.d = n + 1) (v : Coordinates n) :
    sigma T hd ((system T hd).U v) = T.system.U (sigma T hd v) :=
  Realization.equivOfFinrankEq_U (system T hd) T.system
    T.system_reachable T.system_observable rfl (response_eq_model T hd)
    (system_finrank_eq_model T hd) v

theorem sigma_c (T : Triple) {n : ℕ} (hd : T.d = n + 1) (v : Coordinates n) :
    T.system.c (sigma T hd v) = (system T hd).c v :=
  Realization.equivOfFinrankEq_c (system T hd) T.system
    T.system_reachable T.system_observable rfl (response_eq_model T hd)
    (system_finrank_eq_model T hd) v

theorem sigma_h (T : Triple) {n : ℕ} (hd : T.d = n + 1) (v : Coordinates n) :
    T.system.h (sigma T hd v) = (system T hd).h v :=
  Realization.equivOfFinrankEq_h (system T hd) T.system
    T.system_reachable T.system_observable rfl (response_eq_model T hd)
    (system_finrank_eq_model T hd) v

theorem sigma_phi (T : Triple) {n : ℕ} (hd : T.d = n + 1) (v : Coordinates n) :
    T.system.φ (sigma T hd v) = (system T hd).φ v :=
  Realization.equivOfFinrankEq_φ (system T hd) T.system
    T.system_reachable T.system_observable rfl (response_eq_model T hd)
    (system_finrank_eq_model T hd) v

theorem sigma_A (T : Triple) {n : ℕ} (hd : T.d = n + 1) (v : Coordinates n) :
    sigma T hd ((system T hd).A v) = T.system.A (sigma T hd v) :=
  Realization.equivOfFinrankEq_A (system T hd) T.system
    T.system_reachable T.system_observable rfl (response_eq_model T hd)
    (system_finrank_eq_model T hd) v

theorem sigma_B (T : Triple) {n : ℕ} (hd : T.d = n + 1) (v : Coordinates n) :
    sigma T hd ((system T hd).B v) = T.system.B (sigma T hd v) :=
  Realization.equivOfFinrankEq_B (system T hd) T.system
    T.system_reachable T.system_observable rfl (response_eq_model T hd)
    (system_finrank_eq_model T hd) v

/-- F1–F4 written with the concrete companion operators and observations.
Every component is defined by its explicit coordinate formula. -/
abbrev Certificate (T : Triple) {n : ℕ} (M M₁ : Finset (Coordinates n)) (η : ℕ) :=
  FiniteCertificates.Certificate (-companion (coefficients T.g n))
    (correction (seed T.f T.g n)) (Elinear (coefficients T.g n)) (seed T.f T.g n)
    (observation (T.g.eval 1)) (-observation (T.g.eval 1) - first) first M M₁ η

/-- A finite certificate in the original companion coordinates gives the
actual paired system on the canonical recurrence space. -/
def certificateSystem (T : Triple) {n : ℕ} (hd : T.d = n + 1)
    {M M₁ : Finset (Coordinates n)} {η : ℕ} (F : Certificate T M M₁ η) :
    T.EvenPairedSystem := by
  have F' : FiniteCertificates.Certificate (system T hd).X.toLinearMap
      (system T hd).U.toLinearMap (system T hd).E.toLinearMap
      (system T hd).e (system T hd).c (system T hd).h (system T hd).φ M M₁ η := by
    rw [system_X, system_U, system_E, system_e, system_c, system_h, system_phi]
    exact F
  exact FiniteCertificates.finite_certificates_in_coordinates (sigma T hd)
    (sigma_X T hd) (sigma_U T hd) (sigma_E T hd) (sigma_e T hd)
    (sigma_c T hd) (sigma_h T hd) (sigma_phi T hd) F'

/-- `cor:companion-certificate`: the finite tests in the original companion
coordinates certify positivity of the actual admissible even triple. -/
theorem positiveAdmissible_of_certificate (T : Triple) {n : ℕ} (hd : T.d = n + 1)
    (ha : T.Admissible) (he : Even T.d)
    {M M₁ : Finset (Coordinates n)} {η : ℕ} (F : Certificate T M M₁ η) :
    T.PositiveAdmissible :=
  ⟨ha, Or.inl ⟨he, ⟨certificateSystem T hd F⟩⟩⟩

theorem companion_certificate (T : Triple) {n : ℕ} (hd : T.d = n + 1)
    (ha : T.Admissible) (he : Even T.d)
    {M M₁ : Finset (Coordinates n)} {η : ℕ} (F : Certificate T M M₁ η) :
    T.Positive :=
  Or.inl (positiveAdmissible_of_certificate T hd ha he F)

/-- The same certificate conclusion with the dimension index inferred directly
from the triple, so no dimension-identification premise is needed. -/
theorem companion_certificate_of_standard_data (T : Triple)
    (ha : T.Admissible) (he : Even T.d)
    {M M₁ : Finset (Coordinates (T.d - 1))} {η : ℕ} (F : Certificate T M M₁ η) :
    T.Positive :=
  companion_certificate T (by have h := T.dimension_pos; omega) ha he F

end HGM.CompanionCoordinates


