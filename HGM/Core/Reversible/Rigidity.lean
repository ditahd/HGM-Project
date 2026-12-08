import HGM.Core.Companion.Basic
import HGM.Core.Model.Basic
import HGM.Core.Reversible.Observation
import HGM.Core.Model.Response
import HGM.Core.Model.Minimal
import HGM.Core.Reversible.Realization
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Recognition of a realization from characteristic polynomials

The determinant calculation is converted to the actual response of a triple;
the observation map then identifies its canonical recurrence model.
-/

noncomputable section

namespace HGM.Rigidity

open Polynomial

variable {K ι V : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The reciprocal characteristic polynomial is the determinant of the
formal-series pencil `I + tM`. -/
theorem det_series_pencil (M : Matrix ι ι K) :
    (1 + (PowerSeries.X : PowerSeries K) • M.map PowerSeries.C).det =
      ((M.charpoly.reverse.comp (-X) : K[X]) : PowerSeries K) := by
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K))
    (Companion.det_one_add_X_eq_reverse_charpoly_neg M)
  rw [RingHom.map_det] at h
  have hm : (Polynomial.coeToPowerSeries.ringHom (R := K)).mapMatrix
      (1 + (X : K[X]) • M.map C) =
      1 + (PowerSeries.X : PowerSeries K) • M.map PowerSeries.C := by
    ext i j
    by_cases hij : i = j <;>
      simp only [RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul, map_add, map_mul, Matrix.one_apply,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C,
        Polynomial.coe_one, Polynomial.coe_zero, hij, if_true, if_false]
  simpa only [RingHom.mapMatrix_apply, hm] using h

/-- The rank-one determinant identity stated directly in terms of the two
characteristic polynomials, for any finite basis. -/
theorem model_SM_charpoly (b : Module.Basis ι K V)
    (M : V →ₗ[K] V) (e : V) (c φ : Module.Dual K V)
    (hce : c e = 1) (hcA : c.comp (M + (φ.smulRight e).comp M) = c) :
    (((M + (φ.smulRight e).comp M).charpoly.reverse.comp (-X) : K[X]) : PowerSeries K) =
      (1 + PowerSeries.X) *
        ((M.charpoly.reverse.comp (-X) : K[X]) : PowerSeries K) *
          PowerSeries.mk (fun n => c (((-M) ^ n) e)) := by
  have h := Companion.model_SM_endomorphism b M e c φ hce hcA
  rw [det_series_pencil, det_series_pencil,
    LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix] at h
  exact h


/-- Basis-free version of the preceding formal-series identity. -/
theorem model_SM_charpoly' (M : V →ₗ[K] V) (e : V) (c φ : Module.Dual K V)
    (hce : c e = 1) (hcA : c.comp (M + (φ.smulRight e).comp M) = c) :
    (((M + (φ.smulRight e).comp M).charpoly.reverse.comp (-X) : K[X]) : PowerSeries K) =
      (1 + PowerSeries.X) *
        ((M.charpoly.reverse.comp (-X) : K[X]) : PowerSeries K) *
          PowerSeries.mk (fun n => c (((-M) ^ n) e)) :=
  model_SM_charpoly (Module.finBasis K V) M e c φ hce hcA

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The characteristic polynomials force precisely the normalized response
`W/(1+t)`; no response or cyclicity assumption is made. -/
theorem response_eq_of_charpoly (T : HGM.Triple)
    (M : V →ₗ[ℝ] V) (e : V) (c φ : Module.Dual ℝ V)
    (hce : c e = 1) (hcA : c.comp (M + (φ.smulRight e).comp M) = c)
    (hf : (M + (φ.smulRight e).comp M).charpoly = T.f)
    (hg : M.charpoly = T.g) :
    PowerSeries.mk (fun n => c (((-M) ^ n) e)) = T.responseSeries := by
  have h := model_SM_charpoly' M e c φ hce hcA
  rw [hf, hg, T.f_reverse, T.g_reverse, Polynomial.mul_comp, Polynomial.C_comp] at h
  have hcanon : ((C T.nu * T.f.comp (-X) : ℝ[X]) : PowerSeries ℝ) =
      (1 + PowerSeries.X) * (T.delta : PowerSeries ℝ) * T.responseSeries := by
    rw [mul_assoc, T.delta_mul_responseSeries]
    have hp := congrArg (fun P : ℝ[X] => (P : PowerSeries ℝ)) T.responseNumerator_mul
    simpa only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_X] using hp.symm
  change ((C T.nu * T.f.comp (-X) : ℝ[X]) : PowerSeries ℝ) =
    (1 + PowerSeries.X) * (T.delta : PowerSeries ℝ) *
      PowerSeries.mk (fun n => c (((-M) ^ n) e)) at h
  have hfactor : (1 + PowerSeries.X) * (T.delta : PowerSeries ℝ) ≠ 0 := by
    apply mul_ne_zero
    · intro hz
      have hz0 := congrArg PowerSeries.constantCoeff hz
      simp at hz0
    · intro hz
      have hz0 := congrArg PowerSeries.constantCoeff hz
      simp at hz0
  exact mul_left_cancel₀ hfactor (h.symm.trans hcanon)

end HGM.Rigidity

namespace HGM.Rigidity

open Polynomial

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The pre-system data in `lem:rigidity`. In particular, the eigenvector
condition for `E e` is deliberately absent. -/
structure Data (T : HGM.Triple) (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] where
  X : V ≃ₗ[ℝ] V
  E : V ≃ₗ[ℝ] V
  e : V
  c : Module.Dual ℝ V
  φ : Module.Dual ℝ V
  c_e : c e = 1
  c_A : c.comp (-X.toLinearMap + (φ.smulRight e).comp (-X.toLinearMap)) = c
  E_involutive : ∀ v, E (E v) = v
  reverse : ∀ v, E (X (E v)) = X.symm v
  c_E : ∀ v, c (E v) = c v + φ v
  charpoly_A : (-X.toLinearMap + (φ.smulRight e).comp (-X.toLinearMap)).charpoly = T.f
  charpoly_B : (-X.toLinearMap).charpoly = T.g

namespace Data

variable {T : HGM.Triple} (D : Data T V)

def A : V →ₗ[ℝ] V := -D.X.toLinearMap + (D.φ.smulRight D.e).comp (-D.X.toLinearMap)
def B : V →ₗ[ℝ] V := -D.X.toLinearMap

@[simp] theorem A_apply (v : V) : D.A v = -D.X v - D.φ (D.X v) • D.e := by
  simp [A, sub_eq_add_neg]

@[simp] theorem B_apply (v : V) : D.B v = -D.X v := rfl

/-- Preservation of `c` by `A` forces the correction functional. -/
theorem φ_eq (v : V) : D.φ v = -(D.c v + D.c (D.X.symm v)) := by
  have hc := LinearMap.congr_fun D.c_A (D.X.symm v)
  change D.c (D.A (D.X.symm v)) = D.c (D.X.symm v) at hc
  rw [D.A_apply, D.X.apply_symm_apply, map_sub, map_neg, map_smul, D.c_e] at hc
  change -D.c v - D.φ v * 1 = D.c (D.X.symm v) at hc
  linarith

theorem c_E' (v : V) : D.c (D.E v) = -D.c (D.X.symm v) := by
  rw [D.c_E, D.φ_eq]
  ring

theorem E_X (v : V) : D.E (D.X v) = D.X.symm (D.E v) := by
  simpa only [D.E_involutive] using D.reverse (D.E v)

theorem E_zpow (n : ℤ) (v : V) : D.E ((D.X ^ n) v) = (D.X ^ (-n)) (D.E v) := by
  have hc : SemiconjBy D.E D.X D.X⁻¹ := by ext v; exact D.E_X v
  have hn : D.E * D.X ^ n = (D.X⁻¹) ^ n * D.E := hc.zpow_right n
  have hv := congrArg (fun f : V ≃ₗ[ℝ] V => f v) hn
  simpa [inv_zpow, zpow_neg] using hv

theorem X_zpow_E (n : ℤ) (v : V) : (D.X ^ n) (D.E v) = D.E ((D.X ^ (-n)) v) := by
  simpa using (D.E_zpow (-n) v).symm

/-- Reversal already intertwines before the missing `E e` identity has
been proved. -/
theorem observation_E (v : V) (n : ℤ) :
    Observation.observation D.X D.c (D.E v) n =
      -Observation.observation D.X D.c v (-1 - n) := by
  change D.c ((D.X ^ n) (D.E v)) = -D.c ((D.X ^ (-1 - n)) v)
  rw [D.X_zpow_E, D.c_E']
  congr 1
  rw [show -1 - n = -1 + -n by omega, zpow_add]
  simp

theorem φ_zero_of_invisible {v : V} (hv : v ∈ Observation.invisible D.X D.c) :
    D.φ v = 0 := by
  rw [D.φ_eq]
  have h := (Observation.mem_invisible D.X D.c v).mp hv
  have h0 := h 0
  have hm := h (-1)
  simpa using congrArg (fun r : ℝ => -r) (congrArg₂ (· + ·) h0 hm)

theorem rank_one_difference (v : V) :
    D.A v - D.B v = (D.φ.comp D.B) v • D.e := by
  change D.B v + D.φ (D.B v) • D.e - D.B v = _
  abel

/-- Coprime characteristic polynomials make invisible states vanish. -/
theorem invisible_eq_bot : Observation.invisible D.X D.c = ⊥ := by
  let N := Observation.invisible D.X D.c
  have hB : ∀ v ∈ N, D.B v ∈ N := by
    intro v hv
    exact N.neg_mem (Observation.shift_mem_invisible D.X D.c hv)
  have hA : ∀ v ∈ N, D.A v ∈ N := by
    intro v hv
    have hb := hB v hv
    have hz := D.φ_zero_of_invisible hb
    change D.B v + D.φ (D.B v) • D.e ∈ N
    rw [hz, zero_smul, add_zero]
    exact hb
  have hca : aeval D.A T.f = 0 := by
    rw [← D.charpoly_A]
    exact D.A.aeval_self_charpoly
  have hcb : aeval D.B T.g = 0 := by
    rw [← D.charpoly_B]
    exact D.B.aeval_self_charpoly
  rcases Companion.invariant_eq_bot_or_top_of_rank_one D.A D.B D.e
      (D.φ.comp D.B) D.rank_one_difference T.f_g_coprime hca hcb N hA hB with hn | hn
  · exact hn
  · have he : D.e ∈ N := by rw [hn]; trivial
    have hc := (Observation.mem_invisible D.X D.c D.e).mp he 0
    simp [D.c_e] at hc

/-- Therefore the actual bilateral observation is injective. -/
theorem observation_injective : Function.Injective (Observation.observation D.X D.c) :=
  LinearMap.ker_eq_bot.mp D.invisible_eq_bot

/-- Coprime characteristic polynomials also make the distinguished vector
reachable, with no cyclicity assumption. -/
theorem reachable_eq_top : Observation.reachable D.X D.e = ⊤ := by
  let R := Observation.reachable D.X D.e
  have hB : ∀ v ∈ R, D.B v ∈ R := by
    intro v hv
    exact R.neg_mem (Observation.shift_mem_reachable D.X D.e hv)
  have hA : ∀ v ∈ R, D.A v ∈ R := by
    intro v hv
    change D.B v + D.φ (D.B v) • D.e ∈ R
    exact R.add_mem (hB v hv) (R.smul_mem _ (Observation.e_mem_reachable D.X D.e))
  have hca : aeval D.A T.f = 0 := by
    rw [← D.charpoly_A]
    exact D.A.aeval_self_charpoly
  have hcb : aeval D.B T.g = 0 := by
    rw [← D.charpoly_B]
    exact D.B.aeval_self_charpoly
  rcases Companion.invariant_eq_bot_or_top_of_rank_one D.A D.B D.e
      (D.φ.comp D.B) D.rank_one_difference T.f_g_coprime hca hcb R hA hB with hr | hr
  · have he : D.e = 0 := by
      have he_mem : D.e ∈ R := Observation.e_mem_reachable D.X D.e
      rw [hr] at he_mem
      exact he_mem
    have hc := D.c_e
    simp [he] at hc
  · exact hr

/-- The formal response forced by the two characteristic polynomials. -/
theorem response : PowerSeries.mk (fun n => D.c (((D.X.toLinearMap) ^ n) D.e)) =
    T.responseSeries := by
  have h := response_eq_of_charpoly T D.B D.e D.c D.φ D.c_e D.c_A
    D.charpoly_A D.charpoly_B
  simpa only [B, neg_neg] using h

end Data
end HGM.Rigidity

namespace HGM.Rigidity.Data

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {T : HGM.Triple} (D : HGM.Rigidity.Data T V)

/-- The prescribed forward response agrees with the canonical response. -/
theorem forward_response (n : ℕ) :
    D.c ((D.X ^ n) D.e) = T.system.c ((T.system.X ^ n) T.system.e) := by
  have h := congrArg (PowerSeries.coeff n) D.response
  rw [← T.system_response, RankOneSystem.coeff_response] at h
  simp only [PowerSeries.coeff_mk] at h
  have hp := (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := ℝ) (M := V)).map_pow D.X n
  change (D.X ^ n).toLinearMap = D.X.toLinearMap ^ n at hp
  rw [← hp] at h
  exact h

/-- Invertibility and finite dimension extend equality of the forward responses
to every bilateral index, before any eigenvector condition is known. -/
theorem observation_e : Observation.observation D.X D.c D.e = (T.e : ℤ → ℝ) := by
  rw [← T.system_observation T.e]
  exact Observation.observation_ext_forward D.X D.c D.e T.system.X T.system.c T.e
    D.forward_response

/-- The missing eigenvector identity is a conclusion of recognition, not an
extra primitive hypothesis. -/
theorem E_e : D.E D.e = T.nu • D.e := by
  apply D.observation_injective
  ext n
  rw [D.observation_E, D.observation_e, map_smul]
  change -T.e (-1 - n) = T.nu * Observation.observation D.X D.c D.e n
  rw [D.observation_e, T.e_negative]
  ring

/-- The pre-system data become a genuine rank-one system as a theorem. -/
def system : HGM.RankOneSystem V where
  ν := T.nu
  ν_sq := by nlinarith [T.nu_sq]
  X := D.X
  E := D.E
  e := D.e
  c := D.c
  E_involutive := D.E_involutive
  reverse := D.reverse
  c_E := D.c_E'
  c_e := D.c_e
  E_e := D.E_e

@[simp] theorem system_φ : D.system.φ = D.φ := by
  ext v
  exact (D.φ_eq v).symm

@[simp] theorem system_reachable : D.system.reachable = ⊤ := D.reachable_eq_top
@[simp] theorem system_observable : D.system.invisible = ⊥ := D.invisible_eq_bot

@[simp] theorem system_response : D.system.response = T.system.response := by
  apply PowerSeries.ext
  intro n
  simpa only [RankOneSystem.coeff_response] using D.forward_response n

/-- The actual observation isomorphism in `lem:rigidity`. Its source data have
only the manuscript hypotheses (i)--(iii) and the two characteristic polynomials. -/
def recognize : V ≃ₗ[ℝ] T.ModelSpace :=
  (Realization.minimalObservationEquiv D.system D.system_reachable D.system_observable).trans
    ((LinearEquiv.ofEq D.system.observedReachable T.system.observedReachable
      (Realization.observedReachable_eq D.system T.system rfl D.system_response)).trans
      (Realization.minimalObservationEquiv T.system T.system_reachable T.system_observable).symm)

/-- Recognition is the observation map itself, with its codomain restricted
to the canonical recurrence space. -/
theorem recognize_apply (v : V) :
    (D.recognize v : ℤ → ℝ) = Observation.observation D.X D.c v := by
  rw [← T.system_observation]
  change (Realization.minimalObservationEquiv T.system T.system_reachable T.system_observable
    ((Realization.minimalObservationEquiv T.system T.system_reachable T.system_observable).symm
      ((LinearEquiv.ofEq D.system.observedReachable T.system.observedReachable
        (Realization.observedReachable_eq D.system T.system rfl D.system_response))
        (Realization.minimalObservationEquiv D.system D.system_reachable D.system_observable v))) :
      ℤ → ℝ) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

@[simp] theorem recognize_e : D.recognize D.e = T.e := by
  apply Subtype.ext
  rw [D.recognize_apply, D.observation_e]

/-- Compatibility with the shift in the manuscript dictionary. -/
theorem recognize_X (v : V) : D.recognize (D.X v) = T.system.X (D.recognize v) := by
  apply Subtype.ext
  funext n
  rw [D.recognize_apply]
  change Observation.observation D.X D.c (D.X v) n = (D.recognize v) (n + 1)
  rw [Observation.observation_shift, ← D.recognize_apply]

/-- Compatibility with signed reversal. -/
theorem recognize_E (v : V) : D.recognize (D.E v) = T.system.E (D.recognize v) := by
  apply Subtype.ext
  funext n
  rw [D.recognize_apply]
  change Observation.observation D.X D.c (D.E v) n = -(D.recognize v) (-1 - n)
  rw [D.observation_E, ← D.recognize_apply]

/-- Compatibility with current observation. -/
theorem recognize_c (v : V) : T.system.c (D.recognize v) = D.c v := by
  change (D.recognize v) 0 = D.c v
  rw [D.recognize_apply]
  simp

/-- Compatibility with previous observation. -/
theorem recognize_h (v : V) : T.system.h (D.recognize v) = D.c (D.X.symm v) := by
  have h := congrFun (D.recognize_apply v) (-1)
  simpa only [← T.system_observation, RankOneSystem.observation_at_neg_one,
    Observation.observation_neg_one] using h

/-- Compatibility with the correction functional. -/
theorem recognize_φ (v : V) : T.system.φ (D.recognize v) = D.φ v := by
  rw [RankOneSystem.φ_apply, D.recognize_c, D.recognize_h, D.φ_eq]

/-- Compatibility with the rank-one operator. -/
theorem recognize_U (v : V) :
    D.recognize (v + D.φ v • D.e) = T.system.U (D.recognize v) := by
  rw [map_add, map_smul, D.recognize_e, RankOneSystem.U_apply, D.recognize_φ,
    T.system_e]

/-- Compatibility with `B=-X`. -/
theorem recognize_B (v : V) : D.recognize (D.B v) = T.system.B (D.recognize v) := by
  rw [D.B_apply, map_neg, D.recognize_X, RankOneSystem.B_apply]

/-- Compatibility with `A=-UX`. -/
theorem recognize_A (v : V) : D.recognize (D.A v) = T.system.A (D.recognize v) := by
  have hA : D.A v = -(D.X v + D.φ (D.X v) • D.e) := by
    rw [D.A_apply]
    abel
  rw [hA, map_neg, D.recognize_U, D.recognize_X, RankOneSystem.A_apply]

end HGM.Rigidity.Data

namespace HGM.Rigidity.Data

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {T : HGM.Triple} (D : HGM.Rigidity.Data T V)

/-- The characteristic-polynomial hypotheses also force the expected dimension. -/
theorem finrank_eq (D : HGM.Rigidity.Data T V) : Module.finrank ℝ V = T.d :=
  (LinearEquiv.finrank_eq D.recognize).trans T.model_finrank

/-- The manuscript's initially derived form `h=-c-φ` is transported as well. -/
theorem recognize_h_derived (v : V) :
    T.system.h (D.recognize v) = -D.c v - D.φ v := by
  rw [D.recognize_h, D.φ_eq]
  ring

end HGM.Rigidity.Data
