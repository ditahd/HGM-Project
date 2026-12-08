import HGM.Core.Reversible.FiniteCertificates
import HGM.Core.Reversible.Spectral
import HGM.Core.Reversible.RankOne
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Explicit companion coordinates

Concrete vector formulas in the manuscript's standard companion convention.
The coordinates are indexed from zero, so the space in dimension `n+1` is
`Fin (n+1) → ℝ` and the manuscript's first coordinate is coordinate zero.
-/

noncomputable section

namespace HGM.CompanionCoordinates

open Polynomial Finset

abbrev Coordinates (n : ℕ) := Fin (n + 1) → ℝ

/-- The companion map with lower coefficients `a₀,…,aₙ`. -/
def companion {n : ℕ} (a : Coordinates n) : Coordinates n →ₗ[ℝ] Coordinates n where
  toFun v := Fin.cons (-a 0 * v (Fin.last n))
    (fun i => v i.castSucc - a i.succ * v (Fin.last n))
  map_add' v w := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp <;> ring
  map_smul' r v := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp <;> ring

@[simp] theorem companion_zero {n : ℕ} (a v : Coordinates n) :
    companion a v 0 = -a 0 * v (Fin.last n) := rfl

@[simp] theorem companion_succ {n : ℕ} (a v : Coordinates n) (i : Fin n) :
    companion a v i.succ = v i.castSucc - a i.succ * v (Fin.last n) := by
  simp [companion]

/-- The antidiagonal reversal matrix. -/
def reversal {n : ℕ} : Coordinates n ≃ₗ[ℝ] Coordinates n where
  toFun v i := v i.rev
  invFun v i := v i.rev
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem reversal_apply {n : ℕ} (v : Coordinates n) (i : Fin (n + 1)) :
    reversal v i = v i.rev := rfl

@[simp] theorem reversal_reversal {n : ℕ} (v : Coordinates n) :
    reversal (reversal v) = v := reversal.apply_symm_apply v

/-- The explicit involution `E_c=B_c J`. -/
def Elinear {n : ℕ} (a : Coordinates n) : Coordinates n →ₗ[ℝ] Coordinates n :=
  (companion a).comp reversal.toLinearMap

@[simp] theorem Elinear_zero {n : ℕ} (a v : Coordinates n) :
    Elinear a v 0 = -a 0 * v 0 := by simp [Elinear]

@[simp] theorem Elinear_succ {n : ℕ} (a v : Coordinates n) (i : Fin n) :
    Elinear a v i.succ = v i.rev.succ - a i.succ * v 0 := by
  simp [Elinear, Fin.rev_castSucc]

/-- Palindromic coefficients make `B_c J` an actual involution. -/
theorem Elinear_involutive {n : ℕ} (a : Coordinates n) (ha0 : a 0 = 1)
    (ha : ∀ i : Fin n, a i.rev.succ = a i.succ) :
    Function.Involutive (Elinear a) := by
  intro v
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [ha0]
  · simp [ha0, ha]

/-- Reversibility constructs the inverse of the companion map explicitly. -/
def companionEquiv {n : ℕ} (a : Coordinates n) (ha0 : a 0 = 1)
    (ha : ∀ i : Fin n, a i.rev.succ = a i.succ) :
    Coordinates n ≃ₗ[ℝ] Coordinates n where
  toLinearMap := companion a
  invFun v := reversal (companion a (reversal v))
  left_inv v := by
    have h := congrArg (fun w : Coordinates n => reversal w)
      (Elinear_involutive a ha0 ha (reversal v))
    simpa [Elinear] using h
  right_inv v := Elinear_involutive a ha0 ha v

@[simp] theorem companionEquiv_apply {n : ℕ} (a : Coordinates n) (ha0 ha)
    (v : Coordinates n) : companionEquiv a ha0 ha v = companion a v := rfl

/-- The first coordinate observation. -/
def first {n : ℕ} : Coordinates n →ₗ[ℝ] ℝ := LinearMap.proj 0

/-- Sum of the coordinates. -/
def total {n : ℕ} : Coordinates n →ₗ[ℝ] ℝ :=
  ∑ i : Fin (n + 1), LinearMap.proj i

@[simp] theorem total_apply {n : ℕ} (v : Coordinates n) : total v = ∑ i, v i := by
  simp [total]

@[simp] theorem total_reversal {n : ℕ} (v : Coordinates n) : total (reversal v) = total v := by
  simpa only [total_apply, reversal_apply] using Equiv.sum_comp Fin.revPerm v

/-- The sum of entries of a companion image. -/
theorem total_companion {n : ℕ} (a v : Coordinates n) :
    total (companion a v) = total v - (1 + total a) * v (Fin.last n) := by
  have hB : total (companion a v) = -a 0 * v (Fin.last n) +
      (∑ i : Fin n, v i.castSucc) - (∑ i : Fin n, a i.succ) * v (Fin.last n) := by
    simp only [total_apply, Fin.sum_univ_succ, companion_zero, companion_succ,
      sum_sub_distrib, sum_mul]
    ring
  rw [hB, show total v = (∑ i : Fin n, v i.castSucc) + v (Fin.last n) by
    simpa only [total_apply] using Fin.sum_univ_castSucc v,
    show total a = a 0 + ∑ i : Fin n, a i.succ by
    simpa only [total_apply] using Fin.sum_univ_succ a]
  ring

/-- The coefficient vector of a monic polynomial, omitting its leading term. -/
def coefficients (P : ℝ[X]) (n : ℕ) : Coordinates n := fun i => P.coeff i

/-- The sum of the lower coefficients is the value at one minus the leading coefficient. -/
theorem total_coefficients (P : ℝ[X]) {n : ℕ} (hP : P.Monic)
    (hd : P.natDegree = n + 1) : total (coefficients P n) = P.eval 1 - 1 := by
  have he := P.eval_eq_sum_range (1 : ℝ)
  rw [hd, sum_range_succ] at he
  simp only [one_pow, mul_one, ← hd, hP.coeff_natDegree] at he
  rw [hd] at he
  rw [total_apply]
  change (∑ i : Fin (n + 1), P.coeff i) = P.eval 1 - 1
  rw [Fin.sum_univ_eq_sum_range]
  linear_combination -he

/-- Reciprocity gives the trailing coefficient symmetry needed by reversal. -/
theorem coefficients_palindromic (P : ℝ[X]) {n : ℕ}
    (hd : P.natDegree = n + 1) (hP : P.reverse = P) (i : Fin n) :
    coefficients P n i.rev.succ = coefficients P n i.succ := by
  have hi : i.val + 1 ≤ P.natDegree := by rw [hd]; omega
  have h := congrArg (fun Q : ℝ[X] => Q.coeff (i.val + 1)) hP
  change P.reverse.coeff (i.val + 1) = P.coeff (i.val + 1) at h
  rw [coeff_reverse, revAt_le hi, hd] at h
  have hr : (i.rev.succ).val = n + 1 - (i.val + 1) := by
    simp only [Fin.val_succ, Fin.val_rev]
    omega
  change i.rev.val + 1 = n + 1 - (i.val + 1) at hr
  change P.coeff (i.rev.val + 1) = P.coeff (i.val + 1)
  rw [hr]
  exact h

/-- The manuscript's first-coordinate functional. -/
@[simp] theorem first_apply {n : ℕ} (v : Coordinates n) : first v = v 0 := rfl

/-- The manuscript's normalized sum observation `c_c`. -/
def observation {n : ℕ} (g1 : ℝ) : Coordinates n →ₗ[ℝ] ℝ := -(g1⁻¹ • total)

@[simp] theorem observation_apply {n : ℕ} (g1 : ℝ) (v : Coordinates n) :
    observation g1 v = -(total v) / g1 := by simp [observation, div_eq_mul_inv, mul_comm]

/-- The distinguished coefficient vector `f-g`. -/
def seed (f g : ℝ[X]) (n : ℕ) : Coordinates n := coefficients f n - coefficients g n

/-- The rank-one coordinate correction `I+e_c phi_c`. -/
def correction {n : ℕ} (e : Coordinates n) : Coordinates n →ₗ[ℝ] Coordinates n :=
  LinearMap.id + first.smulRight e

@[simp] theorem correction_apply {n : ℕ} (e v : Coordinates n) :
    correction e v = v + v 0 • e := rfl

/-- The two actual companion matrices satisfy `U_c B_c = A_c`. -/
theorem correction_companion {n : ℕ} (f g : ℝ[X]) (hg0 : g.coeff 0 = 1) :
    (correction (seed f g n)).comp (companion (coefficients g n)) =
      companion (coefficients f n) := by
  ext v i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [correction, seed, coefficients, first, hg0, companion] <;> ring

/-- Normalization of the actual distinguished companion-coordinate vector. -/
theorem observation_seed {n : ℕ} (f g : ℝ[X]) (hf : f.Monic) (hg : g.Monic)
    (hdf : f.natDegree = n + 1) (hdg : g.natDegree = n + 1)
    (hf1 : f.eval 1 = 0) (hg1 : g.eval 1 ≠ 0) :
    observation (g.eval 1) (seed f g n) = 1 := by
  rw [observation_apply, seed, map_sub, total_coefficients f hf hdf,
    total_coefficients g hg hdg, hf1]
  field_simp
  ring

/-- The sum observation is fixed by `A_c` when `f(1)=0`. -/
theorem observation_companion_f {n : ℕ} (f g : ℝ[X]) (hf : f.Monic)
    (hdf : f.natDegree = n + 1) (hf1 : f.eval 1 = 0) (v : Coordinates n) :
    observation (g.eval 1) (companion (coefficients f n) v) = observation (g.eval 1) v := by
  rw [observation_apply, total_companion, total_coefficients f hf hdf, hf1]
  simp

/-- The companion-coordinate sum identity needed for the reversing observation. -/
theorem observation_companion_g {n : ℕ} (g : ℝ[X]) (hg : g.Monic)
    (hdg : g.natDegree = n + 1) (hg1 : g.eval 1 ≠ 0) (v : Coordinates n) :
    observation (g.eval 1) (companion (coefficients g n) v) =
      observation (g.eval 1) v + v (Fin.last n) := by
  simp only [observation_apply, total_companion, total_coefficients g hg hdg]
  field_simp
  ring

/-- The explicit coordinate equation `c_c E_c = c_c + phi_c`. -/
theorem observation_Elinear {n : ℕ} (g : ℝ[X]) (hg : g.Monic)
    (hdg : g.natDegree = n + 1) (hg1 : g.eval 1 ≠ 0) (v : Coordinates n) :
    observation (g.eval 1) (Elinear (coefficients g n) v) =
      observation (g.eval 1) v + first v := by
  change observation (g.eval 1) (companion (coefficients g n) (reversal v)) = _
  rw [observation_companion_g g hg hdg hg1]
  simp only [observation_apply, total_reversal, reversal_apply, Fin.rev_last, first_apply]

/-- The explicit reversing map, bundled as an automorphism. -/
def Eequiv {n : ℕ} (a : Coordinates n) (ha0 : a 0 = 1)
    (ha : ∀ i : Fin n, a i.rev.succ = a i.succ) : Coordinates n ≃ₗ[ℝ] Coordinates n :=
  { Elinear a with
    invFun := Elinear a
    left_inv := Elinear_involutive a ha0 ha
    right_inv := Elinear_involutive a ha0 ha }

@[simp] theorem Eequiv_apply {n : ℕ} (a : Coordinates n) (ha0 ha) (v : Coordinates n) :
    Eequiv a ha0 ha v = Elinear a v := rfl

/-- The actual model shift in companion coordinates is `-B_c`. -/
def Xequiv {n : ℕ} (a : Coordinates n) (ha0 : a 0 = 1)
    (ha : ∀ i : Fin n, a i.rev.succ = a i.succ) : Coordinates n ≃ₗ[ℝ] Coordinates n :=
  (companionEquiv a ha0 ha).trans (LinearEquiv.neg ℝ)

@[simp] theorem Xequiv_apply {n : ℕ} (a : Coordinates n) (ha0 ha) (v : Coordinates n) :
    Xequiv a ha0 ha v = -companion a v := rfl

/-- The companion reversing equation `E_c B_c E_c = B_c⁻¹`. -/
theorem E_companion_E {n : ℕ} (a : Coordinates n) (ha0 : a 0 = 1)
    (ha : ∀ i : Fin n, a i.rev.succ = a i.succ) (v : Coordinates n) :
    Elinear a (companion a (Elinear a v)) = (companionEquiv a ha0 ha).symm v := by
  have hBJB (w : Coordinates n) : companion a (reversal (companion a w)) = reversal w := by
    simpa only [Elinear, LinearMap.comp_apply, LinearEquiv.coe_coe,
      reversal_reversal] using Elinear_involutive a ha0 ha (reversal w)
  change companion a (reversal (companion a (companion a (reversal v)))) = _
  rw [hBJB]
  rfl

/-- The companion reversing equation for the signed shift. -/
theorem E_X_E {n : ℕ} (a : Coordinates n) (ha0 : a 0 = 1)
    (ha : ∀ i : Fin n, a i.rev.succ = a i.succ) (v : Coordinates n) :
    Eequiv a ha0 ha (Xequiv a ha0 ha (Eequiv a ha0 ha v)) =
      (Xequiv a ha0 ha).symm v := by
  simp only [Eequiv_apply, Xequiv_apply, map_neg]
  rw [E_companion_E a ha0 ha]
  change -((companionEquiv a ha0 ha).symm v) =
    (companionEquiv a ha0 ha).symm (-v)
  rw [map_neg]

/-- Reversal leaves the coordinate sum observation fixed. -/
theorem observation_reversal {n : ℕ} (g1 : ℝ) (v : Coordinates n) :
    observation g1 (reversal v) = observation g1 v := by
  simp only [observation_apply, total_reversal]

/-- The primitive equation `c E=-c X⁻¹` holds in companion coordinates. -/
theorem observation_E_eq_neg_inverse {n : ℕ} (a : Coordinates n) (ha0 : a 0 = 1)
    (ha : ∀ i : Fin n, a i.rev.succ = a i.succ) (g1 : ℝ) (v : Coordinates n) :
    observation g1 (Eequiv a ha0 ha v) =
      -observation g1 ((Xequiv a ha0 ha).symm v) := by
  change observation g1 (companion a (reversal v)) =
    -observation g1 (reversal (companion a (reversal (-v))))
  rw [observation_reversal]
  simp only [map_neg, neg_neg]

/-- Signed reciprocity of the numerator polynomial in finite coefficients. -/
theorem coefficients_signed_palindromic (P : ℝ[X]) {n : ℕ} (ν : ℝ)
    (hd : P.natDegree = n + 1) (hP : P.reverse = C ν * P) (i : Fin n) :
    coefficients P n i.rev.succ = ν * coefficients P n i.succ := by
  have hi : i.val + 1 ≤ P.natDegree := by rw [hd]; omega
  have h := congrArg (fun Q : ℝ[X] => Q.coeff (i.val + 1)) hP
  change P.reverse.coeff (i.val + 1) = (C ν * P).coeff (i.val + 1) at h
  rw [coeff_reverse, revAt_le hi, hd, coeff_C_mul] at h
  have hr : i.rev.val + 1 = n + 1 - (i.val + 1) := by
    simp only [Fin.val_rev]
    omega
  change P.coeff (i.rev.val + 1) = ν * P.coeff (i.val + 1)
  rw [hr]
  exact h

/-- The companion-coordinate seed has precisely the manuscript reversal sign. -/
theorem Elinear_seed {n : ℕ} (f g : ℝ[X]) (ν : ℝ) (hν : ν * ν = 1)
    (hdf : f.natDegree = n + 1) (hdg : g.natDegree = n + 1)
    (hf0 : f.coeff 0 = ν) (hg0 : g.coeff 0 = 1)
    (hf : f.reverse = C ν * f) (hg : g.reverse = g) :
    Elinear (coefficients g n) (seed f g n) = ν • seed f g n := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Elinear_zero, coefficients, seed, Pi.sub_apply, Fin.val_zero,
      Pi.smul_apply, smul_eq_mul, hf0, hg0]
    nlinarith
  · simp only [Elinear_succ, seed, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [coefficients_signed_palindromic f ν hdf hf j,
      coefficients_palindromic g hdg hg j]
    simp only [coefficients, Fin.val_zero, hf0, hg0]
    ring

/-- A concrete rank-one system for the exact companion data of a triple.
The equality `T.d=n+1` only makes the standard positive-dimensional index
convention explicit. -/
def system (T : Triple) {n : ℕ} (hd : T.d = n + 1) : RankOneSystem (Coordinates n) where
  ν := T.nu
  ν_sq := by nlinarith [T.nu_sq]
  X := Xequiv (coefficients T.g n)
    (by simpa only [coefficients, Fin.val_zero, coeff_zero_eq_eval_zero] using T.g_eval_zero)
    (coefficients_palindromic T.g (T.g_natDegree.trans hd) T.g_reverse)
  E := Eequiv (coefficients T.g n)
    (by simpa only [coefficients, Fin.val_zero, coeff_zero_eq_eval_zero] using T.g_eval_zero)
    (coefficients_palindromic T.g (T.g_natDegree.trans hd) T.g_reverse)
  e := seed T.f T.g n
  c := observation (T.g.eval 1)
  E_involutive := Elinear_involutive (coefficients T.g n)
    (by simpa only [coefficients, Fin.val_zero, coeff_zero_eq_eval_zero] using T.g_eval_zero)
    (coefficients_palindromic T.g (T.g_natDegree.trans hd) T.g_reverse)
  reverse := E_X_E _ _ _
  c_E := observation_E_eq_neg_inverse _ _ _ _
  c_e := observation_seed T.f T.g T.f_monic T.g_monic
    (T.f_natDegree.trans hd) (T.g_natDegree.trans hd) T.f_eval_one T.g_eval_one_ne_zero
  E_e := Elinear_seed T.f T.g T.nu (by nlinarith [T.nu_sq])
    (T.f_natDegree.trans hd) (T.g_natDegree.trans hd)
    (by simpa only [coeff_zero_eq_eval_zero] using T.f_eval_zero)
    (by simpa only [coeff_zero_eq_eval_zero] using T.g_eval_zero)
    T.f_reverse T.g_reverse

/-- The correction functional derived from the rank-one primitives equals
exactly the manuscript's first-coordinate observation. -/
theorem system_phi (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    (system T hd).φ = first := by
  apply LinearMap.ext
  intro v
  rw [RankOneSystem.φ_apply, RankOneSystem.h_eq_neg_c_E]
  change -(observation (T.g.eval 1) v +
    -observation (T.g.eval 1) (Elinear (coefficients T.g n) v)) = first v
  rw [observation_Elinear T.g T.g_monic (T.g_natDegree.trans hd) T.g_eval_one_ne_zero]
  ring

/-- The derived rank-one correction is the explicit coordinate correction. -/
theorem system_U (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    (system T hd).U.toLinearMap = correction (seed T.f T.g n) := by
  apply LinearMap.ext
  intro v
  change (system T hd).U v = correction (seed T.f T.g n) v
  rw [RankOneSystem.U_apply, system_phi, correction_apply, first_apply]
  rfl

@[simp] theorem system_X_apply (T : Triple) {n : ℕ} (hd : T.d = n + 1) (v : Coordinates n) :
    (system T hd).X v = -companion (coefficients T.g n) v := rfl

@[simp] theorem system_E_apply (T : Triple) {n : ℕ} (hd : T.d = n + 1) (v : Coordinates n) :
    (system T hd).E v = Elinear (coefficients T.g n) v := rfl

@[simp] theorem system_c (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    (system T hd).c = observation (T.g.eval 1) := rfl

@[simp] theorem system_e (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    (system T hd).e = seed T.f T.g n := rfl

/-- The previous-coordinate observation is exactly `-c_c-phi_c`. -/
theorem system_h (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    (system T hd).h = -observation (T.g.eval 1) - first := by
  apply LinearMap.ext
  intro v
  rw [RankOneSystem.h_eq_neg_c_E]
  change -observation (T.g.eval 1) (Elinear (coefficients T.g n) v) =
    -observation (T.g.eval 1) v - first v
  rw [observation_Elinear T.g T.g_monic (T.g_natDegree.trans hd) T.g_eval_one_ne_zero]
  ring

/-- The derived companion generator is precisely `Comp g`. -/
theorem system_B (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    (system T hd).B.toLinearMap = companion (coefficients T.g n) := by
  apply LinearMap.ext
  intro v
  change (system T hd).B v = companion (coefficients T.g n) v
  rw [RankOneSystem.B_apply, system_X_apply, neg_neg]

/-- The derived companion generator is precisely `Comp f`. -/
theorem system_A (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    (system T hd).A.toLinearMap = companion (coefficients T.f n) := by
  apply LinearMap.ext
  intro v
  change (system T hd).A v = companion (coefficients T.f n) v
  rw [RankOneSystem.A_apply, system_X_apply, map_neg, neg_neg]
  change (system T hd).U.toLinearMap (companion (coefficients T.g n) v) = _
  rw [system_U]
  exact congrArg (fun L : Coordinates n →ₗ[ℝ] Coordinates n => L v)
    (correction_companion T.f T.g (by simpa only [coeff_zero_eq_eval_zero] using T.g_eval_zero))

/-- The concrete shift as a real linear map. -/
theorem system_X (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    (system T hd).X.toLinearMap = -companion (coefficients T.g n) := by
  apply LinearMap.ext
  intro v
  rfl

/-- The concrete reversing involution as a real linear map. -/
theorem system_E (T : Triple) {n : ℕ} (hd : T.d = n + 1) :
    (system T hd).E.toLinearMap = Elinear (coefficients T.g n) := rfl

end HGM.CompanionCoordinates



