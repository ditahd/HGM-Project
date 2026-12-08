import HGM.Core.Reversible.Realization
import HGM.Core.Model.Basic
import HGM.Core.Model.Minimal
import HGM.Core.Model.Response
import HGM.Core.Model.Form
import HGM.Core.Signature.UnitCircle
import HGM.Core.Reversible.FiniteCertificates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Part III, §§13.1–13.2: Lagrangian mirrors, `Sp_2(End(A), σ)` realization, and the flag chamber

For an arbitrary finite ordered set of angles `θ : Fin r → ℝ` in `(0, π)` (`1 ≤ r`),
this module formalizes:
- The algebra `A = Fin r → ℝ`, spectral weights `w_i = 2 + 2 cos(θ_i)`, and interpolation
  state `λ_Θ : A →ₗ[ℝ] ℝ` via Lagrange interpolation at `w_i⁻¹`.
- **Proposition 13.1 (`prop:realization`)**: the `2 × 2` realization on `A × A` as a
  `RankOneSystem`, exact response match with the base triple `T_Θ = (1, q_Θ, 2r)` via
  homogenized Lagrange interpolation, the intertwining isomorphism
  `realizationEquiv : (A × A) ≃ₗ[ℝ] (baseTriple θ).ModelSpace`, alternating-sign weights
  `weight_sign`, and the invariant nondegenerate symplectic form
  `Ω((x, y), (x', y')) = λ_Θ(y x' - x y')`.
- Chebyshev kernels `Uk j`, `Dk j`, exact power formula `X^j`, and factored returns
  `-U X^j` and `-U X^j E`.
- **Lemma 13.2 (`lem:flag`)**: Newton partial units `one_s`, differences `e_s`, interval and
  tail states `λ_{[i,s]}`, `λ_i`, dual basis identities, and `∂ x = ∑ (λ_1(x) - λ_i(x)) e_i`.
- **Proposition 13.3 (`prop:flag-chamber`)**: the simplicial flag chamber `C_0 = M_0^u × M_0^e`
  and its preservation by `u_+(w)` and `u_-(∂)`.
-/

noncomputable section

namespace HGM.Dwork

open Polynomial BigOperators Real

/-- Ordered spectral angle configuration `0 < θ_0 < ⋯ < θ_{r-1} < π` with `1 ≤ r`. -/
structure AngleConfig (r : ℕ) where
  hr : 1 ≤ r
  θ : Fin r → ℝ
  bounds : ∀ i : Fin r, 0 < θ i ∧ θ i < π
  strictMono : StrictMono θ

namespace AngleConfig

variable {r : ℕ} (C : AngleConfig r)

/-- Spectral weight `w_i = 2 + 2 cos(θ_i) ∈ (0, 4)`. -/
def w (i : Fin r) : ℝ := 2 + 2 * cos (C.θ i)

/-- The unit vector `1 ∈ A = Fin r → ℝ`. -/
def oneA (_C : AngleConfig r) : Fin r → ℝ := fun _ => 1

theorem w_pos (i : Fin r) : 0 < C.w i := by
  have hlt : -1 < cos (C.θ i) := by
    have hcos := cos_lt_cos_of_nonneg_of_le_pi (C.bounds i).1.le le_rfl (C.bounds i).2
    rwa [cos_pi] at hcos
  unfold w; linarith

theorem w_lt_four (i : Fin r) : C.w i < 4 := by
  have hlt : cos (C.θ i) < 1 := by
    have hcos := cos_lt_cos_of_nonneg_of_le_pi le_rfl (C.bounds i).2.le (C.bounds i).1
    rwa [cos_zero] at hcos
  unfold w; linarith

theorem w_strictAnti : StrictAnti C.w := by
  intro i j hij
  unfold w
  have hcos := cos_lt_cos_of_nonneg_of_le_pi (C.bounds i).1.le (C.bounds j).2.le (C.strictMono hij)
  linarith

theorem w_injective : Function.Injective C.w := C.w_strictAnti.injective

/-- Quadratic spectral factor `x^2 + 2 cos(θ_i) x + 1` of `q_Θ`. -/
def quadFactor (i : Fin r) : ℝ[X] :=
  X ^ 2 + Polynomial.C (2 * cos (C.θ i)) * X + 1

/-- Reversed recurrence factor `Δ_{θ_i}(t) = 1 - 2 cos(θ_i) t + t^2 = (1 + t)^2 - w_i t`. -/
def deltaFactor (i : Fin r) : ℝ[X] :=
  1 - Polynomial.C (2 * cos (C.θ i)) * X + X ^ 2

theorem deltaFactor_eq (i : Fin r) :
    C.deltaFactor i = (1 + X) ^ 2 - Polynomial.C (C.w i) * X := by
  unfold deltaFactor w
  simp only [map_add, map_mul, map_ofNat]
  ring

theorem quadFactor_comp_neg_X (i : Fin r) :
    (C.quadFactor i).comp (-X) = C.deltaFactor i := by
  unfold quadFactor deltaFactor
  simp [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp]
  ring

/-- Core denominator polynomial `q_Θ(x) = ∏_i (x^2 + 2 cos(θ_i) x + 1)`. -/
def qPoly : ℝ[X] := ∏ i : Fin r, C.quadFactor i

/-- Recurrence denominator `Δ_Θ(t) = ∏_i Δ_{θ_i}(t) = q_Θ(-t)`. -/
def deltaPoly : ℝ[X] := ∏ i : Fin r, C.deltaFactor i

theorem qPoly_comp_neg_X : C.qPoly.comp (-X) = C.deltaPoly := by
  unfold qPoly deltaPoly
  rw [Polynomial.prod_comp]
  exact Finset.prod_congr rfl fun i _ => C.quadFactor_comp_neg_X i

theorem quadFactor_monic (i : Fin r) : (C.quadFactor i).Monic := by
  unfold quadFactor
  have h1 : (X ^ 2 + Polynomial.C (2 * cos (C.θ i)) * X + 1 : ℝ[X]) =
      X ^ 2 + (Polynomial.C (2 * cos (C.θ i)) * X + 1) := by ring
  rw [h1]
  apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
  rw [Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num)
  · exact lt_of_le_of_lt Polynomial.degree_one_le (by norm_num)

theorem quadFactor_natDegree (i : Fin r) : (C.quadFactor i).natDegree = 2 := by
  unfold quadFactor
  have hdeg : (X ^ 2 + (Polynomial.C (2 * cos (C.θ i)) * X + 1) : ℝ[X]).degree = 2 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt]
    · simp
    · rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num)
      · exact lt_of_le_of_lt Polynomial.degree_one_le (by norm_num)
  have heq : X ^ 2 + Polynomial.C (2 * cos (C.θ i)) * X + 1 =
      X ^ 2 + (Polynomial.C (2 * cos (C.θ i)) * X + 1) := by ring
  rw [heq]
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

theorem quadFactor_eval_one (i : Fin r) : (C.quadFactor i).eval 1 = C.w i := by
  simp [quadFactor, w]; ring

theorem quadFactor_eval_neg_one (i : Fin r) : (C.quadFactor i).eval (-1) = 4 - C.w i := by
  simp [quadFactor, w]; ring

theorem quadFactor_reverse (i : Fin r) : (C.quadFactor i).reverse = C.quadFactor i := by
  ext k
  rw [Polynomial.coeff_reverse, C.quadFactor_natDegree]
  by_cases hk : k ≤ 2
  · interval_cases k <;> simp [Polynomial.revAt, quadFactor, Polynomial.coeff_one, Polynomial.coeff_X]
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]

theorem quadFactor_unitCircleRoots (i : Fin r) : HGM.UnitCircle.UnitCircleRoots (C.quadFactor i) := by
  intro z hz
  have hfact : z ^ 2 + (2 * cos (C.θ i) : ℂ) * z + 1 =
      (z + Complex.exp (Complex.I * C.θ i)) * (z + Complex.exp (-(Complex.I * C.θ i))) := by
    have hsum : Complex.exp (Complex.I * C.θ i) + Complex.exp (-(Complex.I * C.θ i)) =
        (2 * cos (C.θ i) : ℂ) := by
      rw [mul_comm Complex.I (C.θ i : ℂ), Complex.exp_mul_I,
        show -((C.θ i : ℂ) * Complex.I) = ((-(C.θ i) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
    have hprod : Complex.exp (Complex.I * C.θ i) * Complex.exp (-(Complex.I * C.θ i)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination -z * hsum - hprod
  have hz' : z ^ 2 + (2 * cos (C.θ i) : ℂ) * z + 1 = 0 := by
    simpa [quadFactor] using hz
  rw [hfact, mul_eq_zero] at hz'
  rcases hz' with h1 | h2
  · have hzeq : z = -Complex.exp (Complex.I * C.θ i) := eq_neg_of_add_eq_zero_left h1
    rw [hzeq, norm_neg, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  · have hzeq : z = -Complex.exp (-(Complex.I * C.θ i)) := eq_neg_of_add_eq_zero_left h2
    rw [hzeq, norm_neg, show -(Complex.I * (C.θ i : ℂ)) = (-(C.θ i) : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

theorem qPoly_natDegree : C.qPoly.natDegree = 2 * r := by
  rw [qPoly, Polynomial.natDegree_prod_of_monic _ _ fun i _ => C.quadFactor_monic i]
  simp [C.quadFactor_natDegree, mul_comm]

theorem qPoly_unitCircleRoots : HGM.UnitCircle.UnitCircleRoots C.qPoly := by
  intro z hz
  rw [qPoly, map_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, _, hi⟩ := hz
  exact C.quadFactor_unitCircleRoots i z hi

/-- `q_Θ` packaged as an `HGM.CorePoly`. -/
def qDefect : HGM.CorePoly where
  poly := C.qPoly
  monic := Polynomial.monic_prod_of_monic _ _ fun i _ => C.quadFactor_monic i
  reciprocal := by
    unfold qPoly
    induction (Finset.univ : Finset (Fin r)) using Finset.induction with
    | empty => rw [Finset.prod_empty, ← Polynomial.C_1, Polynomial.reverse_C]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Polynomial.reverse_mul_of_domain, C.quadFactor_reverse a, ih]
  even_degree := ⟨r, by rw [C.qPoly_natDegree]; ring⟩
  at_one_ne_zero := by
    rw [qPoly, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by rw [C.quadFactor_eval_one]; exact (C.w_pos i).ne'
  at_neg_one_ne_zero := by
    rw [qPoly, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      rw [C.quadFactor_eval_neg_one]; linarith [C.w_lt_four i]

@[simp] theorem qDefect_poly : C.qDefect.poly = C.qPoly := rfl

/-- The `2r`-dimensional symplectic base triple `T_Θ = (1, q_Θ, 2r)`. -/
def baseTriple : HGM.Triple where
  p := HGM.CorePoly.one
  q := C.qDefect
  d := 2 * r
  coprime := by simp only [HGM.CorePoly.one_poly]; exact isCoprime_one_left
  p_degree_lt := by have := C.hr; simp [HGM.CorePoly.one]; omega
  q_degree_le := by rw [C.qDefect_poly, C.qPoly_natDegree]

@[simp] theorem baseTriple_d : C.baseTriple.d = 2 * r := rfl
@[simp] theorem baseTriple_p : C.baseTriple.p.poly = 1 := rfl
@[simp] theorem baseTriple_q : C.baseTriple.q.poly = C.qPoly := C.qDefect_poly

theorem baseTriple_isBase : C.baseTriple.Base := by
  rw [HGM.Triple.base_iff, C.baseTriple_q, C.qPoly_natDegree, C.baseTriple_d]

/-! ### Lagrange weights and the interpolation state `λ_Θ` -/

/-- Interval Lagrange weight on a subset `S : Finset (Fin r)` at node `i ∈ S`:
`w_i^{|S| - 1} / ∏_{j ∈ S \ {i}} (w_i - w_j)`. -/
def subWeight (S : Finset (Fin r)) (i : Fin r) : ℝ :=
  if i ∈ S then (C.w i) ^ (S.card - 1) / ∏ j ∈ S.erase i, (C.w i - C.w j) else 0

/-- Full-grid Lagrange weight `λ_Θ(δ_i)` (Eq. 2.4). -/
def weight (i : Fin r) : ℝ := C.subWeight Finset.univ i

/-- Interval interpolation state `λ_S(f) = ∑_{i ∈ S} subWeight S i * f i`. -/
def subState (S : Finset (Fin r)) : (Fin r → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i ∈ S, C.subWeight S i * f i
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a f := by simp [Finset.mul_sum]; congr 1; ext i; ring

/-- The full-grid interpolation state `λ_Θ = subState univ`. -/
def lambdaTheta : (Fin r → ℝ) →ₗ[ℝ] ℝ := C.subState Finset.univ

theorem subState_apply (S : Finset (Fin r)) (f : Fin r → ℝ) :
    C.subState S f = ∑ i ∈ S, C.subWeight S i * f i := rfl

theorem lambdaTheta_apply (f : Fin r → ℝ) :
    C.lambdaTheta f = ∑ i : Fin r, C.weight i * f i := rfl

/-- Core Lagrange interpolation identity on any nonempty subset `S ⊆ Fin r`:
for any polynomial `P` of degree `< |S|`, `∑_{i ∈ S} P(w_i) / ∏_{j ∈ S \ {i}} (w_i - w_j)`
equals the coefficient of `X^{|S|-1}` in `P`! Equivalently, `∑_{i ∈ S} P(w_i) * basis_i(Z) = P(Z)`. -/
theorem lagrange_sum_basis (S : Finset (Fin r)) (P : ℝ[X]) (hdeg : P.degree < S.card) :
    ∑ i ∈ S, Polynomial.C (P.eval (C.w i)) * Lagrange.basis S C.w i = P := by
  have hinj : Set.InjOn C.w (S : Set (Fin r)) := C.w_injective.injOn
  have h := Lagrange.eq_interpolate hinj hdeg
  simpa only [Lagrange.interpolate_apply] using h.symm

/-- Taking `P(Z) = Z^{|S| - 1}` in `lagrange_sum_basis` yields the fundamental identity
`∑_{i ∈ S} subWeight S i * ∏_{j ∈ S \ {i}} (Z - w_j) = Z^{|S| - 1}`. -/
theorem subWeight_lagrange_poly (S : Finset (Fin r)) (hS : S.Nonempty) :
    ∑ i ∈ S, Polynomial.C (C.subWeight S i) * ∏ j ∈ S.erase i, (X - Polynomial.C (C.w j)) =
      X ^ (S.card - 1) := by
  have hcard : 0 < S.card := Finset.card_pos.mpr hS
  have hdeg : (X ^ (S.card - 1) : ℝ[X]).degree < S.card := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast (show S.card - 1 < S.card by omega)
  have h := C.lagrange_sum_basis S (X ^ (S.card - 1)) hdeg
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  unfold Lagrange.basis Lagrange.basisDivisor subWeight
  rw [if_pos hi, Polynomial.eval_pow, Polynomial.eval_X, div_eq_mul_inv,
    Polynomial.C_mul, mul_assoc]
  congr 1
  rw [Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_inv_distrib, map_prod]

/-- Evaluating `subWeight_lagrange_poly` at `Z = 0` or comparing leading terms gives `subState S 1 = 1`! -/
theorem subState_one (S : Finset (Fin r)) (hS : S.Nonempty) :
    C.subState S C.oneA = 1 := by
  have h := congrArg (fun P : ℝ[X] => P.coeff (S.card - 1)) (C.subWeight_lagrange_poly S hS)
  dsimp only at h
  rw [Polynomial.coeff_X_pow_self, Polynomial.finset_sum_coeff] at h
  rw [subState_apply]
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  have hmonic : (∏ j ∈ S.erase i, (X - Polynomial.C (C.w j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hdeg : (∏ j ∈ S.erase i, (X - Polynomial.C (C.w j))).natDegree = S.card - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    simp [Finset.card_erase_of_mem hi]
  rw [Polynomial.coeff_C_mul, ← hdeg, Polynomial.coeff_natDegree, hmonic.leadingCoeff]
  simp [oneA]

theorem lambdaTheta_one : C.lambdaTheta C.oneA = 1 :=
  C.subState_one Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, C.hr⟩⟩)

/-- **Homogenized Lagrange identity (the heart of Proposition 13.1)**:
`∑_i weight i * ∏_{j ≠ i} Δ_{θ_j}(t) = (1 + t)^{2(r - 1)}` in `ℝ[X]`. -/
theorem lagrange_delta_identity :
    ∑ i : Fin r, Polynomial.C (C.weight i) * ∏ j ∈ Finset.univ.erase i, C.deltaFactor j =
      (1 + X) ^ (2 * (r - 1)) := by
  have hcard : (Finset.univ : Finset (Fin r)).card = r := Fintype.card_fin r
  have hpoly := C.subWeight_lagrange_poly Finset.univ ⟨⟨0, C.hr⟩, Finset.mem_univ _⟩
  rw [hcard] at hpoly
  apply Polynomial.funext
  intro t
  by_cases ht : t = 0
  · subst ht
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, deltaFactor, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow, mul_zero, sub_zero,
      zero_pow (by norm_num : 2 ≠ 0), add_zero, Finset.prod_const_one, mul_one, one_pow]
    simpa [lambdaTheta_apply, oneA] using C.lambdaTheta_one
  · have hev := congrArg (fun P : ℝ[X] => P.eval ((1 + t) ^ 2 / t)) hpoly
    dsimp only at hev
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow] at hev
    have hmul := congrArg (fun y : ℝ => t ^ (r - 1) * y) hev
    dsimp only at hmul
    have hrhs : t ^ (r - 1) * ((1 + t) ^ 2 / t) ^ (r - 1) = (1 + t) ^ (2 * (r - 1)) := by
      rw [div_pow, ← mul_div_assoc, mul_comm (t ^ (r - 1)), mul_div_cancel_right₀ _ (pow_ne_zero _ ht),
        ← pow_mul]
    rw [hrhs, Finset.mul_sum] at hmul
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X]
    rw [← hmul]
    apply Finset.sum_congr rfl
    intro i _
    have hcard_er : (Finset.univ.erase i : Finset (Fin r)).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), hcard]
    have hprod_eq :
        t ^ (r - 1) * ∏ j ∈ Finset.univ.erase i, ((1 + t) ^ 2 / t - C.w j) =
        ∏ j ∈ Finset.univ.erase i, (C.deltaFactor j).eval t := by
      rw [← hcard_er, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [C.deltaFactor_eq j]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
      field_simp [ht]
    change C.weight i * ∏ j ∈ Finset.univ.erase i, (C.deltaFactor j).eval t =
      t ^ (r - 1) * (C.weight i * ∏ j ∈ Finset.univ.erase i, ((1 + t) ^ 2 / t - C.w j))
    rw [← hprod_eq]; ring

/-- Dividing a polynomial identity on `S` by removing one node `a ∈ S`:
for `a ∈ S` with `S.erase a` nonempty, `subState S ((1 - w_a w⁻¹) * f) = subState (S.erase a) f`. -/
theorem subState_mul_factor_remove (S : Finset (Fin r)) (a : Fin r) (ha : a ∈ S)
    (hrest : (S.erase a).Nonempty) (f : Fin r → ℝ) :
    C.subState S (fun i => (1 - C.w a / C.w i) * f i) = C.subState (S.erase a) f := by
  rw [subState_apply, subState_apply, ← Finset.add_sum_erase _ _ ha]
  have ha0 : C.subWeight S a * ((1 - C.w a / C.w a) * f a) = 0 := by
    rw [div_self (C.w_pos a).ne', sub_self, zero_mul, mul_zero]
  rw [ha0, zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
  have hia : i ≠ a := (Finset.mem_erase.mp hi).1
  unfold subWeight
  rw [if_pos hiS, if_pos hi]
  have hcard : S.card - 1 = (S.erase a).card - 1 + 1 := by
    have hpos : 1 ≤ (S.erase a).card := Finset.card_pos.mpr hrest
    have h1 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
    omega
  have her : S.erase i = insert a ((S.erase a).erase i) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_insert]
    by_cases hja : j = a
    · subst hja; simp [hia.symm, ha]
    · simp [hja]
  have ha_not : a ∉ (S.erase a).erase i := by simp
  rw [her, Finset.prod_insert ha_not, hcard, pow_succ]
  have hwi : C.w i ≠ 0 := (C.w_pos i).ne'
  have hdiff : C.w i - C.w a ≠ 0 := sub_ne_zero.mpr (fun h => hia (C.w_injective h))
  field_simp [hwi, hdiff]

/-- Alternating signs of the full-grid Lagrange weights: `sgn(weight i) = (-1)^i`. -/
theorem weight_sign (i : Fin r) : 0 < (-1 : ℝ) ^ i.val * C.weight i := by
  unfold weight subWeight
  rw [if_pos (Finset.mem_univ i)]
  have hnum : 0 < C.w i ^ ((Finset.univ : Finset (Fin r)).card - 1) := pow_pos (C.w_pos i) _
  -- Count negative factors: j < i gives w_i - w_j < 0 (since w is strictly decreasing!)
  -- So (-1)^i * ∏_{j ≠ i} (w_i - w_j) = (∏_{j < i} (w_j - w_i)) * (∏_{j > i} (w_i - w_j)) > 0!
  let Slt := Finset.univ.filter (fun j : Fin r => j.val < i.val)
  let Sgt := Finset.univ.filter (fun j : Fin r => i.val < j.val)
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Slt, Sgt, Finset.mem_filter] at hj1 hj2; omega
  have hunion : Finset.univ.erase i = Slt ∪ Sgt := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, Slt, Sgt]
    omega
  have hcard_lt : Slt.card = i.val := by
    have hbij : Slt.card = (Finset.range i.val).card := by
      apply Finset.card_bij (fun j _ => j.val)
      · intro j hj; simp only [Slt, Finset.mem_filter] at hj; exact Finset.mem_range.mpr hj.2
      · intro a _ b _ hab; exact Fin.ext hab
      · intro k hk; refine ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i.isLt⟩, ?_, rfl⟩
        simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.mem_range.mp hk
    rw [hbij, Finset.card_range]
  have hden_pos : 0 < (-1 : ℝ) ^ i.val * ∏ j ∈ Finset.univ.erase i, (C.w i - C.w j) := by
    rw [hunion, Finset.prod_union hdisj, ← mul_assoc, ← hcard_lt, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine mul_pos (Finset.prod_pos fun j hj => ?_) (Finset.prod_pos fun j hj => ?_)
    · simp only [Slt, Finset.mem_filter] at hj
      have hlt := C.w_strictAnti (show j < i from hj.2)
      linarith
    · simp only [Sgt, Finset.mem_filter] at hj
      have hlt := C.w_strictAnti (show i < j from hj.2)
      linarith
  have hsq : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val = 1 := by
    rw [← mul_pow]; norm_num
  have hrew : (-1 : ℝ) ^ i.val * (C.w i ^ ((Finset.univ : Finset (Fin r)).card - 1) /
      ∏ j ∈ Finset.univ.erase i, (C.w i - C.w j)) =
      C.w i ^ ((Finset.univ : Finset (Fin r)).card - 1) /
      ((-1 : ℝ) ^ i.val * ∏ j ∈ Finset.univ.erase i, (C.w i - C.w j)) := by
    have hne : ∏ j ∈ Finset.univ.erase i, (C.w i - C.w j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
        (Finset.mem_erase.mp hj).1 (C.w_injective h).symm
    have hm1 : (-1 : ℝ) ^ i.val ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hne, hm1]
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hrew]
  exact div_pos hnum hden_pos

/-! ### Section 13.1: The `2 × 2` realization on `A × A` (Proposition 13.1) -/

/-- Rank-one projection `P = 1 · λ_Θ : A →ₗ[ℝ] A`. -/
def projP : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun x := C.lambdaTheta x • C.oneA
  map_add' x y := by simp [map_add, add_smul]
  map_smul' a x := by simp [map_smul, smul_smul]

/-- Coupling operator `∂ = P - I : A →ₗ[ℝ] A`. -/
def dOp : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) := C.projP - LinearMap.id

@[simp] theorem projP_apply (x : Fin r → ℝ) (i : Fin r) : C.projP x i = C.lambdaTheta x := by
  simp [projP, oneA]

@[simp] theorem dOp_apply (x : Fin r → ℝ) (i : Fin r) : C.dOp x i = C.lambdaTheta x - x i := by
  simp [dOp, projP, oneA]

theorem lambdaTheta_dOp (x : Fin r → ℝ) : C.lambdaTheta (C.dOp x) = 0 := by
  change C.lambdaTheta (C.lambdaTheta x • C.oneA - x) = 0
  rw [map_sub, map_smul, C.lambdaTheta_one, smul_eq_mul, mul_one, sub_self]

/-- Upper/lower unipotent `2 × 2` block matrices over `End_ℝ(A)`. -/
def uPlus (_C : AngleConfig r) (T : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)) :
    ((Fin r → ℝ) × (Fin r → ℝ)) →ₗ[ℝ] ((Fin r → ℝ) × (Fin r → ℝ)) where
  toFun v := (v.1 + T v.2, v.2)
  map_add' v w := by ext i <;> simp [map_add]; ring
  map_smul' a v := by ext i <;> simp [map_smul]

def uMinus (_C : AngleConfig r) (T : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)) :
    ((Fin r → ℝ) × (Fin r → ℝ)) →ₗ[ℝ] ((Fin r → ℝ) × (Fin r → ℝ)) where
  toFun v := (v.1, T v.1 + v.2)
  map_add' v w := by ext i <;> simp [map_add]; ring
  map_smul' a v := by ext i <;> simp [map_smul]

/-- Multiplication by `w` as a linear map on `A`. -/
def mulW : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun x i := C.w i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp; ring

/-- The shift `X = [[-I, -w], [I, w - I]]` on `A × A`. -/
def XEquiv : ((Fin r → ℝ) × (Fin r → ℝ)) ≃ₗ[ℝ] ((Fin r → ℝ) × (Fin r → ℝ)) where
  toFun v := (-v.1 - C.mulW v.2, v.1 + C.mulW v.2 - v.2)
  invFun v := (C.mulW v.1 - v.1 + C.mulW v.2, -v.1 - v.2)
  left_inv v := by
    ext i
    · simp [mulW]; ring
    · simp [mulW]; ring
  right_inv v := by
    ext i
    · simp [mulW]; ring
    · simp [mulW]; ring
  map_add' v w := by ext i <;> simp [mulW] <;> ring
  map_smul' a v := by ext i <;> simp [mulW] <;> ring

/-- The reversing involution `E = [[-I, 0], [I, I]]` on `A × A`. -/
def EEquiv (_C : AngleConfig r) : ((Fin r → ℝ) × (Fin r → ℝ)) ≃ₗ[ℝ] ((Fin r → ℝ) × (Fin r → ℝ)) where
  toFun v := (-v.1, v.1 + v.2)
  invFun v := (-v.1, v.1 + v.2)
  left_inv v := by ext i <;> simp
  right_inv v := by ext i <;> simp
  map_add' v w := by ext i <;> simp <;> ring
  map_smul' a v := by ext i <;> simp

/-- Distinguished seed `e = (0, 1) ∈ A × A`. -/
def eVec : (Fin r → ℝ) × (Fin r → ℝ) := (0, C.oneA)

/-- Observation functional `c(x, y) = λ_Θ(y)`. -/
def cLin : ((Fin r → ℝ) × (Fin r → ℝ)) →ₗ[ℝ] ℝ :=
  C.lambdaTheta.comp (LinearMap.snd ℝ (Fin r → ℝ) (Fin r → ℝ))

/-- The `RankOneSystem` on `A × A` (Proposition 13.1, Eq. 2.5). -/
def lagrangianSystem : HGM.RankOneSystem ((Fin r → ℝ) × (Fin r → ℝ)) where
  ν := 1
  ν_sq := one_mul 1
  X := C.XEquiv
  E := C.EEquiv
  e := C.eVec
  c := C.cLin
  E_involutive v := C.EEquiv.left_inv v
  reverse v := by
    ext i <;> simp [XEquiv, EEquiv, mulW] <;> ring
  c_E v := by
    change C.lambdaTheta (v.1 + v.2) = -C.lambdaTheta (-v.1 - v.2)
    have : -v.1 - v.2 = -(v.1 + v.2) := by ext i; simp; ring
    rw [this, map_neg, neg_neg]
  c_e := C.lambdaTheta_one
  E_e := by ext i <;> simp [EEquiv, eVec, oneA]

@[simp] theorem lagrangianSystem_U_apply (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.lagrangianSystem.U v = C.uMinus C.projP v := by
  have hphi : C.lagrangianSystem.φ v = C.lambdaTheta v.1 := by
    change -(C.lambdaTheta v.2 + C.lambdaTheta (-v.1 - v.2)) = C.lambdaTheta v.1
    rw [show -v.1 - v.2 = -(v.1 + v.2) by ext i; simp; ring, map_neg, map_add]; ring
  ext i
  · simp [HGM.RankOneSystem.U_apply, lagrangianSystem, eVec, uMinus]
  · rw [HGM.RankOneSystem.U_apply, hphi]
    simp [lagrangianSystem, eVec, uMinus, oneA, add_comm]

@[simp] theorem lagrangianSystem_A_apply (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.lagrangianSystem.A v = C.uMinus C.dOp (C.uPlus C.mulW v) := by
  rw [HGM.RankOneSystem.A_apply, C.lagrangianSystem_U_apply]
  ext i
  · simp [uMinus, uPlus, lagrangianSystem, XEquiv, mulW]; ring
  · simp only [Prod.snd_neg, uMinus, uPlus, LinearMap.coe_mk, AddHom.coe_mk, lagrangianSystem,
      XEquiv, LinearEquiv.coe_mk, dOp_apply, projP_apply, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, mulW]
    have hlin : C.lambdaTheta (-v.1 - fun j => C.w j * v.2 j) = -C.lambdaTheta (v.1 + fun j => C.w j * v.2 j) := by
      rw [show (-v.1 - fun j => C.w j * v.2 j) = -(v.1 + fun j => C.w j * v.2 j) by ext j; simp; ring, map_neg]
    rw [hlin]; ring

/-- The symplectic form `Ω((x, y), (x', y')) = λ_Θ(y x' - x y')` (Eq. 2.7). -/
def sympForm : LinearMap.BilinForm ℝ ((Fin r → ℝ) × (Fin r → ℝ)) :=
  LinearMap.mk₂ ℝ (fun v w => C.lambdaTheta (fun i => v.2 i * w.1 i - v.1 i * w.2 i))
    (fun v₁ v₂ w => by
      change C.lambdaTheta (fun i => (v₁.2 i + v₂.2 i) * w.1 i - (v₁.1 i + v₂.1 i) * w.2 i) = _
      have : (fun i => (v₁.2 i + v₂.2 i) * w.1 i - (v₁.1 i + v₂.1 i) * w.2 i) =
          (fun i => v₁.2 i * w.1 i - v₁.1 i * w.2 i) + (fun i => v₂.2 i * w.1 i - v₂.1 i * w.2 i) := by
        ext i; simp; ring
      rw [this, map_add])
    (fun a v w => by
      change C.lambdaTheta (fun i => (a * v.2 i) * w.1 i - (a * v.1 i) * w.2 i) = _
      have : (fun i => (a * v.2 i) * w.1 i - (a * v.1 i) * w.2 i) =
          a • (fun i => v.2 i * w.1 i - v.1 i * w.2 i) := by ext i; simp; ring
      rw [this, map_smul, smul_eq_mul])
    (fun v w₁ w₂ => by
      change C.lambdaTheta (fun i => v.2 i * (w₁.1 i + w₂.1 i) - v.1 i * (w₁.2 i + w₂.2 i)) = _
      have : (fun i => v.2 i * (w₁.1 i + w₂.1 i) - v.1 i * (w₁.2 i + w₂.2 i)) =
          (fun i => v.2 i * w₁.1 i - v.1 i * w₁.2 i) + (fun i => v.2 i * w₂.1 i - v.1 i * w₂.2 i) := by
        ext i; simp; ring
      rw [this, map_add])
    (fun a v w => by
      change C.lambdaTheta (fun i => v.2 i * (a * w.1 i) - v.1 i * (a * w.2 i)) = _
      have : (fun i => v.2 i * (a * w.1 i) - v.1 i * (a * w.2 i)) =
          a • (fun i => v.2 i * w.1 i - v.1 i * w.2 i) := by ext i; simp; ring
      rw [this, map_smul, smul_eq_mul])

theorem sympForm_isAlt : C.sympForm.IsAlt := by
  intro v
  change C.lambdaTheta (fun i => v.2 i * v.1 i - v.1 i * v.2 i) = 0
  have : (fun i => v.2 i * v.1 i - v.1 i * v.2 i) = 0 := by ext i; simp; ring
  rw [this, map_zero]

theorem lagrangianSystem_B_apply (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.lagrangianSystem.B v = C.uMinus (-LinearMap.id) (C.uPlus C.mulW v) := by
  rw [HGM.RankOneSystem.B_apply]
  change -C.XEquiv v = _
  ext i <;> simp [XEquiv, uMinus, uPlus, mulW] <;> ring

theorem sympForm_nondegenerate : C.sympForm.Nondegenerate := by
  have hleft : ∀ v : (Fin r → ℝ) × (Fin r → ℝ), (∀ w, C.sympForm v w = 0) → v = 0 := by
    intro v hv
    have h1 : v.1 = 0 := by
      ext i
      have h := hv (0, Pi.single i 1)
      change C.lambdaTheta (fun j => v.2 j * 0 - v.1 j * (Pi.single i (1 : ℝ) : Fin r → ℝ) j) = 0 at h
      rw [C.lambdaTheta_apply] at h
      simp only [mul_zero, zero_sub, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h
      have hsum : ∑ j : Fin r, C.weight j * (v.1 j * (Pi.single i (1 : ℝ) : Fin r → ℝ) j) =
          C.weight i * v.1 i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsum] at h
      exact (mul_eq_zero.mp h).resolve_left (right_ne_zero_of_mul (C.weight_sign i).ne')
    have h2 : v.2 = 0 := by
      ext i
      have h := hv (Pi.single i 1, 0)
      change C.lambdaTheta (fun j => v.2 j * (Pi.single i (1 : ℝ) : Fin r → ℝ) j - v.1 j * 0) = 0 at h
      rw [C.lambdaTheta_apply] at h
      simp only [mul_zero, sub_zero] at h
      have hsum : ∑ j : Fin r, C.weight j * (v.2 j * (Pi.single i (1 : ℝ) : Fin r → ℝ) j) =
          C.weight i * v.2 i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsum] at h
      exact (mul_eq_zero.mp h).resolve_left (right_ne_zero_of_mul (C.weight_sign i).ne')
    exact Prod.ext h1 h2
  refine ⟨hleft, fun v hv => hleft v fun w => ?_⟩
  have h := hv w
  have halt : C.sympForm v w = -C.sympForm w v := by
    have h0 := C.sympForm_isAlt (v + w)
    simp only [map_add, LinearMap.add_apply, C.sympForm_isAlt v, C.sympForm_isAlt w,
      zero_add, add_zero] at h0
    linarith
  rw [halt, h, neg_zero]

theorem sympForm_X (v w : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.sympForm (C.XEquiv v) (C.XEquiv w) = C.sympForm v w := by
  change C.lambdaTheta _ = C.lambdaTheta _
  congr 1; ext i; simp [XEquiv, mulW]; ring

theorem sympForm_U (v w : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.sympForm (C.lagrangianSystem.U v) (C.lagrangianSystem.U w) = C.sympForm v w := by
  rw [C.lagrangianSystem_U_apply, C.lagrangianSystem_U_apply]
  simp only [sympForm, LinearMap.mk₂_apply, uMinus, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, projP_apply]
  have hsplit : (fun i => (C.lambdaTheta v.1 + v.2 i) * w.1 i - v.1 i * (C.lambdaTheta w.1 + w.2 i)) =
      (fun i => v.2 i * w.1 i - v.1 i * w.2 i) + (C.lambdaTheta v.1 • w.1 - C.lambdaTheta w.1 • v.1) := by
    ext i; simp; ring
  rw [hsplit, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem sympForm_E (v w : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.sympForm (C.EEquiv v) (C.EEquiv w) = -C.sympForm v w := by
  simp only [sympForm, LinearMap.mk₂_apply, EEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.neg_apply, Pi.add_apply]
  rw [← map_neg]
  congr 1; ext i; simp; ring

/-! ### Chebyshev kernels, exact powers `X^j`, and factored returns -/

/-- Chebyshev kernel `U_j(θ_i) = sin(j θ_i) / sin(θ_i)` (Eq. 2.8). -/
def Uk (j : ℤ) (i : Fin r) : ℝ := sin ((j : ℝ) * C.θ i) / sin (C.θ i)

/-- Shifted Chebyshev kernel `D_j = U_j + U_{j + 1}`. -/
def Dk (j : ℤ) (i : Fin r) : ℝ := C.Uk j i + C.Uk (j + 1) i

@[simp] theorem Uk_zero : C.Uk 0 = 0 := by ext i; simp [Uk]

@[simp] theorem Uk_one : C.Uk 1 = C.oneA := by
  ext i
  have hsin : sin (C.θ i) ≠ 0 := (sin_pos_of_pos_of_lt_pi (C.bounds i).1 (C.bounds i).2).ne'
  simp [Uk, oneA, div_self hsin]

theorem Uk_two (i : Fin r) : C.Uk 2 i = 2 * cos (C.θ i) := by
  have hsin : sin (C.θ i) ≠ 0 := (sin_pos_of_pos_of_lt_pi (C.bounds i).1 (C.bounds i).2).ne'
  unfold Uk
  have h2 : ((2 : ℤ) : ℝ) * C.θ i = 2 * C.θ i := by norm_num
  rw [h2, sin_two_mul]
  field_simp [hsin]

theorem w_eq_two_one_add_Uk_two : C.w = (2 : ℝ) • C.oneA + C.Uk 2 := by
  ext i; simp [w, oneA, Uk_two]

theorem Uk_recurrence (j : ℤ) (i : Fin r) :
    C.Uk (j + 1) i = (C.w i - 2) * C.Uk j i - C.Uk (j - 1) i := by
  have hsin : sin (C.θ i) ≠ 0 := (sin_pos_of_pos_of_lt_pi (C.bounds i).1 (C.bounds i).2).ne'
  unfold Uk w
  have htrig : sin (((j + 1 : ℤ) : ℝ) * C.θ i) + sin (((j - 1 : ℤ) : ℝ) * C.θ i) =
      2 * cos (C.θ i) * sin ((j : ℝ) * C.θ i) := by
    push_cast
    rw [add_mul, sub_mul, one_mul, sin_add, sin_sub]
    ring
  apply mul_right_cancel₀ hsin
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hsin, div_mul_cancel₀ _ hsin, div_mul_cancel₀ _ hsin]
  linarith

theorem Dk_recurrence (j : ℤ) (i : Fin r) :
    C.Dk (j + 1) i = (C.w i - 2) * C.Dk j i - C.Dk (j - 1) i := by
  unfold Dk
  have h1 := C.Uk_recurrence j i
  have h2 := C.Uk_recurrence (j + 1) i
  have h3 : j + 1 - 1 = j := by ring
  have h4 : j - 1 + 1 = j := by ring
  rw [h3] at h2
  rw [h4]
  linarith

theorem Dk_zero (i : Fin r) : C.Dk 0 i = 1 := by
  simp [Dk, Uk_zero, Uk_one, oneA]

theorem Uk_neg (j : ℤ) (i : Fin r) : C.Uk (-j) i = -C.Uk j i := by
  unfold Uk; simp [neg_div]

theorem Dk_neg_one_eq (i : Fin r) : C.Dk (-1) i = -1 := by
  unfold Dk
  have h0 : (-1 : ℤ) + 1 = 0 := by norm_num
  rw [h0, C.Uk_neg 1 i, C.Uk_one, C.Uk_zero]; simp [oneA]

theorem Dk_one_eq (i : Fin r) : C.Dk 1 i = C.w i - 1 := by
  unfold Dk
  have h2 : (1 : ℤ) + 1 = 2 := by norm_num
  rw [h2, C.Uk_one, C.Uk_two]; simp [w, oneA]; ring

theorem w_mul_Uk_eq_Dk_add (j : ℤ) (i : Fin r) :
    C.w i * C.Uk j i = C.Dk (j - 1) i + C.Dk j i := by
  unfold Dk
  have h := C.Uk_recurrence j i
  have h1 : j - 1 + 1 = j := by ring
  rw [h1]; linarith

/-- **Exact power formula (Eq. 2.9)**: for every `k : ℕ`,
`X^k (x, y) = (-D_{k-1} x - w U_k y, U_k x + D_k y)`. -/
theorem XEquiv_pow_apply (k : ℕ) (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    (C.XEquiv ^ k) v =
      (fun i => -C.Dk ((k : ℤ) - 1) i * v.1 i - C.w i * C.Uk k i * v.2 i,
       fun i => C.Uk k i * v.1 i + C.Dk k i * v.2 i) := by
  induction k with
  | zero =>
    ext i <;> simp [C.Dk_neg_one_eq, C.Dk_zero, C.Uk_zero]
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih]
    ext i
    · change -(-C.Dk ((k : ℤ) - 1) i * v.1 i - C.w i * C.Uk k i * v.2 i) -
          C.w i * (C.Uk k i * v.1 i + C.Dk k i * v.2 i) =
        -C.Dk ((k + 1 : ℕ) - 1 : ℤ) i * v.1 i - C.w i * C.Uk (k + 1 : ℕ) i * v.2 i
      have hDk : C.Dk ((k + 1 : ℕ) - 1 : ℤ) i = C.Dk k i := by push_cast; ring_nf
      rw [hDk]
      have h1 := C.w_mul_Uk_eq_Dk_add k i
      have h2 := C.Uk_recurrence k i
      have h3 : C.Dk k i = C.Uk k i + C.Uk ((k : ℤ) + 1) i := rfl
      have h4 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [h4]
      linear_combination -(v.1 i) * h1 - (C.w i * v.2 i) * h3
    · change (-C.Dk ((k : ℤ) - 1) i * v.1 i - C.w i * C.Uk k i * v.2 i) +
          C.w i * (C.Uk k i * v.1 i + C.Dk k i * v.2 i) -
          (C.Uk k i * v.1 i + C.Dk k i * v.2 i) =
        C.Uk (k + 1 : ℕ) i * v.1 i + C.Dk (k + 1 : ℕ) i * v.2 i
      have h4 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [h4]
      have h1 := C.w_mul_Uk_eq_Dk_add k i
      have h3 : C.Dk k i = C.Uk k i + C.Uk ((k : ℤ) + 1) i := rfl
      have h5 := C.Dk_recurrence k i
      linear_combination (v.1 i) * (h1 + h3) + (v.2 i) * (-h5 - h1)

/-- **Factored returns (Eq. 2.11)**: `-U X^k` and `-U X^k E` factor cleanly through `u_-(∂)`. -/
theorem neg_U_X_pow_apply (k : ℕ) (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    -(C.lagrangianSystem.U ((C.XEquiv ^ k) v)) =
      C.uMinus C.dOp
        (fun i => C.Dk ((k : ℤ) - 1) i * v.1 i + C.w i * C.Uk k i * v.2 i,
         fun i => C.Uk ((k : ℤ) - 1) i * v.1 i + C.Dk ((k : ℤ) - 1) i * v.2 i) := by
  rw [C.lagrangianSystem_U_apply, C.XEquiv_pow_apply]
  ext i
  · simp [uMinus]; ring
  · simp only [Prod.snd_neg, uMinus, LinearMap.coe_mk, AddHom.coe_mk, projP_apply, dOp_apply,
      Pi.add_apply, Pi.neg_apply]
    have hneg : C.lambdaTheta (fun j => -C.Dk ((k : ℤ) - 1) j * v.1 j - C.w j * C.Uk k j * v.2 j) =
        -C.lambdaTheta (fun j => C.Dk ((k : ℤ) - 1) j * v.1 j + C.w j * C.Uk k j * v.2 j) := by
      rw [← map_neg]; congr 1; ext j; simp; ring
    rw [hneg]
    have h1 : C.Dk ((k : ℤ) - 1) i = C.Uk ((k : ℤ) - 1) i + C.Uk k i := by
      unfold Dk; congr 2; ring
    have h2 := C.w_mul_Uk_eq_Dk_add k i
    linear_combination (v.1 i) * h1 + (v.2 i) * h2

theorem neg_U_X_pow_E_apply (k : ℕ) (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    -(C.lagrangianSystem.U ((C.XEquiv ^ k) (C.EEquiv v))) =
      C.uMinus C.dOp
        (fun i => C.Dk k i * v.1 i + C.w i * C.Uk k i * v.2 i,
         fun i => C.Uk k i * v.1 i + C.Dk ((k : ℤ) - 1) i * v.2 i) := by
  rw [C.neg_U_X_pow_apply]
  congr 1
  ext i
  · simp only [EEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply,
      Pi.add_apply]
    have h2 := C.w_mul_Uk_eq_Dk_add k i
    linear_combination (v.1 i) * h2
  · simp only [EEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply,
      Pi.add_apply]
    have h1 : C.Dk ((k : ℤ) - 1) i = C.Uk ((k : ℤ) - 1) i + C.Uk k i := by
      unfold Dk; congr 2; ring
    linear_combination (v.1 i) * h1

/-! ### Exact response match and realization isomorphism (Proposition 13.1) -/

/-- For each angle `θ_i`, the power series `∑_k D_k(θ_i) t^k` satisfies `Δ_{θ_i}(t) * S_i = 1 + t`. -/
theorem deltaFactor_mul_Dk_series (i : Fin r) :
    (C.deltaFactor i : PowerSeries ℝ) * PowerSeries.mk (fun k => C.Dk k i) = (1 + Polynomial.X : ℝ[X]) := by
  ext k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  -- Extract coefficients of deltaFactor i = 1 - 2 cos(θ_i) X + X^2
  have hc0 : (C.deltaFactor i).coeff 0 = 1 := by
    simp [deltaFactor]
  have hc1 : (C.deltaFactor i).coeff 1 = -(C.w i - 2) := by
    simp [deltaFactor, w, Polynomial.coeff_one]
  have hc2 : (C.deltaFactor i).coeff 2 = 1 := by
    simp [deltaFactor, Polynomial.coeff_one]
  have hcgt : ∀ m, 3 ≤ m → (C.deltaFactor i).coeff m = 0 := by
    intro m hm
    have hdeg : (C.deltaFactor i).natDegree ≤ 2 := by
      unfold deltaFactor
      have hcx : (Polynomial.C (2 * cos (C.θ i)) * X : ℝ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      exact le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (by simp) (by omega)))
          (by simp))
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  cases k with
  | zero =>
    simp [hc0, C.Dk_zero]
  | succ k =>
    cases k with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
        Nat.sub_self, Polynomial.coeff_coe, PowerSeries.coeff_mk, hc0, hc1,
        Nat.cast_zero, Nat.cast_one, C.Dk_zero, C.Dk_one_eq,
        Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      simp; ring
    | succ k =>
      have hsum : (∑ j ∈ Finset.range (k + 2 + 1),
          PowerSeries.coeff j (C.deltaFactor i : PowerSeries ℝ) *
          PowerSeries.coeff (k + 2 - j) (PowerSeries.mk fun m => C.Dk m i)) =
          (C.deltaFactor i).coeff 0 * C.Dk (k + 2) i +
          (C.deltaFactor i).coeff 1 * C.Dk (k + 1) i +
          (C.deltaFactor i).coeff 2 * C.Dk k i := by
        rw [Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 2 + 1),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 2 + 1),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < k + 2 + 1)]
        have htail : ∑ j ∈ Finset.Ico 3 (k + 2 + 1),
            PowerSeries.coeff j (C.deltaFactor i : PowerSeries ℝ) *
            PowerSeries.coeff (k + 2 - j) (PowerSeries.mk fun m => C.Dk m i) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Polynomial.coeff_coe, hcgt j (Finset.mem_Ico.mp hj).1, zero_mul]
        rw [htail, add_zero]
        simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk, Nat.sub_zero,
          show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
        push_cast; ring
      rw [hsum, hc0, hc1, hc2]
      have hrec := C.Dk_recurrence (k + 1 : ℕ) i
      have h1 : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
      have h2 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      rw [h1, h2] at hrec
      have hrhs : PowerSeries.coeff (k + 2) ((1 + Polynomial.X : ℝ[X]) : PowerSeries ℝ) = 0 := by
        rw [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
        simp
      rw [hrhs]
      have hdk1 : C.Dk ((k : ℤ) + 1) i = C.Dk ((k + 1 : ℕ) : ℤ) i := by push_cast; rfl
      have hdk2 : C.Dk ((k : ℤ) + 2) i = C.Dk ((k + 2 : ℕ) : ℤ) i := by push_cast; rfl
      rw [hdk1, hdk2]
      linarith

/-- Exact response series match: `(lagrangianSystem C).response = C.baseTriple.system.response`! -/
theorem lagrangianSystem_response_eq :
    C.lagrangianSystem.response = C.baseTriple.system.response := by
  rw [C.baseTriple.system_response]
  have hdelta_eq : C.baseTriple.delta = C.deltaPoly := by
    rw [HGM.Triple.delta, HGM.Triple.g, C.baseTriple_q, HGM.Triple.kappa2, C.baseTriple_d,
      C.baseTriple_q, C.qPoly_natDegree, Nat.sub_self, pow_zero, one_mul]
    exact C.qPoly_comp_neg_X
  have hnum_eq : C.baseTriple.responseNumerator = (1 + Polynomial.X) ^ (2 * r - 1) := by
    rw [HGM.Triple.responseNumerator, C.baseTriple_p, Polynomial.one_comp, mul_one,
      HGM.Triple.kappa1, C.baseTriple_d, C.baseTriple_p, Polynomial.natDegree_one, Nat.sub_zero,
      add_comm]
  have hunit : IsUnit (C.baseTriple.delta : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, C.baseTriple.delta_series_constantCoeff]
    exact isUnit_one
  apply hunit.mul_left_cancel
  rw [C.baseTriple.delta_mul_responseSeries, hdelta_eq, hnum_eq]
  have hresp : C.lagrangianSystem.response =
      ∑ i : Fin r, PowerSeries.C (C.weight i) * PowerSeries.mk (fun k => C.Dk k i) := by
    ext k
    rw [HGM.RankOneSystem.coeff_response, map_sum]
    simp only [lagrangianSystem, cLin, LinearMap.comp_apply, LinearMap.snd_apply,
      C.XEquiv_pow_apply, eVec, lambdaTheta_apply, oneA,
      Pi.zero_apply, mul_zero, zero_add, mul_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  rw [hresp, Finset.mul_sum]
  have hterm : ∀ i : Fin r,
      (C.deltaPoly : PowerSeries ℝ) * (PowerSeries.C (C.weight i) * PowerSeries.mk (fun k => C.Dk k i)) =
      ((Polynomial.C (C.weight i) * ∏ j ∈ Finset.univ.erase i, C.deltaFactor j : ℝ[X]) : PowerSeries ℝ) *
        ((1 + Polynomial.X : ℝ[X]) : PowerSeries ℝ) := by
    intro i
    have hsplit : C.deltaPoly = (∏ j ∈ Finset.univ.erase i, C.deltaFactor j) * C.deltaFactor i := by
      rw [deltaPoly, mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [hsplit]
    push_cast
    calc ((∏ j ∈ Finset.univ.erase i, C.deltaFactor j : ℝ[X]) : PowerSeries ℝ) *
          (C.deltaFactor i : PowerSeries ℝ) *
          (PowerSeries.C (C.weight i) * PowerSeries.mk (fun k => C.Dk k i))
        = (PowerSeries.C (C.weight i) * ((∏ j ∈ Finset.univ.erase i, C.deltaFactor j : ℝ[X]) : PowerSeries ℝ)) *
          ((C.deltaFactor i : PowerSeries ℝ) * PowerSeries.mk (fun k => C.Dk k i)) := by ring
      _ = _ := by rw [C.deltaFactor_mul_Dk_series i]; simp
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum_coe : (∑ i : Fin r,
      ((Polynomial.C (C.weight i) * ∏ j ∈ Finset.univ.erase i, C.deltaFactor j : ℝ[X]) : PowerSeries ℝ)) =
      ((∑ i : Fin r, Polynomial.C (C.weight i) * ∏ j ∈ Finset.univ.erase i, C.deltaFactor j : ℝ[X]) : PowerSeries ℝ) :=
    (map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) _ _).symm
  rw [hsum_coe, C.lagrange_delta_identity]
  have hr := C.hr
  have hexp : 2 * (r - 1) + 1 = 2 * r - 1 := by omega
  push_cast
  rw [← pow_succ, hexp]

/-- **Proposition 13.1 (`prop:realization`)**: the canonical intertwining isomorphism
`((Fin r → ℝ) × (Fin r → ℝ)) ≃ₗ[ℝ] C.baseTriple.ModelSpace` sending `(0, 1) ↦ e` and
intertwining `(X, E, U, A, B, c, h, φ)`! -/
def realizationEquiv : ((Fin r → ℝ) × (Fin r → ℝ)) ≃ₗ[ℝ] C.baseTriple.ModelSpace :=
  HGM.Realization.equivOfFinrankEq C.lagrangianSystem C.baseTriple.system
    C.baseTriple.system_reachable C.baseTriple.system_observable
    (by
      change (1 : ℝ) = C.baseTriple.nu
      rw [HGM.Triple.nu, C.baseTriple_d, Even.neg_one_pow (even_two_mul r)])
    C.lagrangianSystem_response_eq
    (by
      rw [C.baseTriple.model_finrank, C.baseTriple_d, Module.finrank_prod, Module.finrank_pi,
        Fintype.card_fin]
      omega)

theorem realizationEquiv_e : C.realizationEquiv C.eVec = C.baseTriple.e :=
  HGM.Realization.equivOfFinrankEq_e _ _ _ _ _ _ _

theorem realizationEquiv_X (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.realizationEquiv (C.XEquiv v) = C.baseTriple.system.X (C.realizationEquiv v) :=
  HGM.Realization.equivOfFinrankEq_X _ _ _ _ _ _ _ v

theorem realizationEquiv_E (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.realizationEquiv (C.EEquiv v) = C.baseTriple.system.E (C.realizationEquiv v) :=
  HGM.Realization.equivOfFinrankEq_E _ _ _ _ _ _ _ v

theorem realizationEquiv_U (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.realizationEquiv (C.lagrangianSystem.U v) = C.baseTriple.system.U (C.realizationEquiv v) :=
  HGM.Realization.equivOfFinrankEq_U _ _ _ _ _ _ _ v

theorem realizationEquiv_A (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.realizationEquiv (C.lagrangianSystem.A v) = C.baseTriple.system.A (C.realizationEquiv v) :=
  HGM.Realization.equivOfFinrankEq_A _ _ _ _ _ _ _ v

theorem realizationEquiv_B (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.realizationEquiv (C.lagrangianSystem.B v) = C.baseTriple.system.B (C.realizationEquiv v) :=
  HGM.Realization.equivOfFinrankEq_B _ _ _ _ _ _ _ v

theorem realizationEquiv_c (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.baseTriple.system.c (C.realizationEquiv v) = C.lagrangianSystem.c v :=
  HGM.Realization.equivOfFinrankEq_c _ _ _ _ _ _ _ v

theorem realizationEquiv_h (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.baseTriple.system.h (C.realizationEquiv v) = C.lagrangianSystem.h v :=
  HGM.Realization.equivOfFinrankEq_h _ _ _ _ _ _ _ v

theorem realizationEquiv_φ (v : (Fin r → ℝ) × (Fin r → ℝ)) :
    C.baseTriple.system.φ (C.realizationEquiv v) = C.lagrangianSystem.φ v :=
  HGM.Realization.equivOfFinrankEq_φ _ _ _ _ _ _ _ v

/-! ### Section 13.2: Newton partial units, tail states, and the flag chamber (Lemma 13.2 & Prop. 13.3) -/

/-- Newton partial unit `1_s(θ_k) = ∏_{j > s} (1 - w_j / w_k)` for `s : Fin r`. -/
def partialUnit (s : Fin r) (k : Fin r) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin r => s.val < j.val), (1 - C.w j / C.w k)

/-- Flag difference basis `e_s = 1_s - 1_{s-1}` (with `1_{-1} = 0`). -/
def flagE (s : Fin r) : Fin r → ℝ :=
  if h0 : s.val = 0 then C.partialUnit s
  else C.partialUnit s - C.partialUnit ⟨s.val - 1, by omega⟩

/-- Interval index set `[i, s] ⊆ Fin r`. -/
def intervalSet (_C : AngleConfig r) (i s : Fin r) : Finset (Fin r) :=
  Finset.univ.filter (fun k : Fin r => i.val ≤ k.val ∧ k.val ≤ s.val)

/-- Tail index set `[i, r - 1] ⊆ Fin r`. -/
def tailSet (_C : AngleConfig r) (i : Fin r) : Finset (Fin r) :=
  Finset.univ.filter (fun k : Fin r => i.val ≤ k.val)

/-- Interval state `λ_{[i, s]}`. -/
def intervalState (i s : Fin r) : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
  C.subState (C.intervalSet i s)

/-- Tail state `λ_i = λ_{[i, r - 1]}`. -/
def tailState (i : Fin r) : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
  C.subState (C.tailSet i)

theorem tailState_zero : C.tailState ⟨0, C.hr⟩ = C.lambdaTheta := by
  ext f; simp [tailState, lambdaTheta, tailSet]

theorem partialUnit_last : C.partialUnit ⟨r - 1, by have := C.hr; omega⟩ = C.oneA := by
  ext k
  have hemp : Finset.univ.filter (fun j : Fin r => r - 1 < j.val) = ∅ := by
    ext j; simp; omega
  simp [partialUnit, hemp, oneA]

theorem partialUnit_zero_of_gt {s k : Fin r} (h : s.val < k.val) : C.partialUnit s k = 0 := by
  unfold partialUnit
  apply Finset.prod_eq_zero (i := k)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h
  · rw [div_self (C.w_pos k).ne', sub_self]

theorem partialUnit_step {s : Fin r} (hs : 0 < s.val) (k : Fin r) :
    C.partialUnit ⟨s.val - 1, by omega⟩ k = (1 - C.w s / C.w k) * C.partialUnit s k := by
  unfold partialUnit
  have hins : Finset.univ.filter (fun j : Fin r => s.val - 1 < j.val) =
      insert s (Finset.univ.filter (fun j : Fin r => s.val < j.val)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hins, Finset.prod_insert (by simp)]

/-- **Lemma 13.2(a) (`lem:flag`)**: `w * e_s = w_s * 1_s`. -/
theorem w_mul_flagE (s : Fin r) : C.mulW (C.flagE s) = C.w s • C.partialUnit s := by
  ext k
  simp only [mulW, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, flagE]
  split_ifs with h0
  · by_cases hks : k = s
    · subst hks; rfl
    · have hgt : s.val < k.val := by
        have : k.val ≠ 0 := fun h => hks (Fin.ext (by omega))
        omega
      rw [C.partialUnit_zero_of_gt hgt, mul_zero, mul_zero]
  · simp only [Pi.sub_apply]
    rw [C.partialUnit_step (by omega) k]
    have hwk : C.w k ≠ 0 := (C.w_pos k).ne'
    field_simp [hwk]; ring

/-- **Lemma 13.2(b) (`lem:flag`)**: `λ_i(1_s · f) = λ_{[i, s]}(f)` for `i ≤ s`, and `0` for `i > s`. -/
theorem tailState_mul_partialUnit (i s : Fin r) (f : Fin r → ℝ) :
    C.tailState i (fun k => C.partialUnit s k * f k) =
      if i.val ≤ s.val then C.intervalState i s f else 0 := by
  split_ifs with his
  · -- Induct downward from r - 1 to s removing one node at a time using subState_mul_factor_remove!
    have hgen : ∀ (m : ℕ) (hm : s.val + m ≤ r - 1),
        C.subState (Finset.univ.filter fun k : Fin r => i.val ≤ k.val ∧ k.val ≤ s.val + m)
          (fun k => (∏ j ∈ Finset.univ.filter (fun j : Fin r => s.val < j.val ∧ j.val ≤ s.val + m),
            (1 - C.w j / C.w k)) * f k) = C.intervalState i s f := by
      intro m
      induction m with
      | zero =>
        intro _
        have hemp : Finset.univ.filter (fun j : Fin r => s.val < j.val ∧ j.val ≤ s.val + 0) = ∅ := by
          ext j; simp
        rw [hemp]
        simp only [Finset.prod_empty, one_mul, add_zero]
        rfl
      | succ m ih =>
        intro hm
        have hr := C.hr
        let a : Fin r := ⟨s.val + m + 1, by omega⟩
        let S := Finset.univ.filter (fun k : Fin r => i.val ≤ k.val ∧ k.val ≤ s.val + (m + 1))
        have haS : a ∈ S := by
          simp only [S, a, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have her : S.erase a =
            Finset.univ.filter (fun k : Fin r => i.val ≤ k.val ∧ k.val ≤ s.val + m) := by
          ext k; simp only [S, a, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            ne_eq, Fin.ext_iff]
          omega
        have hrest : (S.erase a).Nonempty := by
          refine ⟨i, ?_⟩; rw [her]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hprod : Finset.univ.filter (fun j : Fin r => s.val < j.val ∧ j.val ≤ s.val + (m + 1)) =
            insert a (Finset.univ.filter (fun j : Fin r => s.val < j.val ∧ j.val ≤ s.val + m)) := by
          ext j; simp only [a, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have ha_not : a ∉ Finset.univ.filter (fun j : Fin r => s.val < j.val ∧ j.val ≤ s.val + m) := by
          simp [a]
        have hfun : (fun k => (∏ j ∈ Finset.univ.filter (fun j : Fin r => s.val < j.val ∧ j.val ≤ s.val + (m + 1)),
            (1 - C.w j / C.w k)) * f k) =
            fun k => (1 - C.w a / C.w k) *
              ((∏ j ∈ Finset.univ.filter (fun j : Fin r => s.val < j.val ∧ j.val ≤ s.val + m),
                (1 - C.w j / C.w k)) * f k) := by
          ext k; rw [hprod, Finset.prod_insert ha_not, mul_assoc]
        rw [hfun, C.subState_mul_factor_remove S a haS hrest, her]
        exact ih (by omega)
    have hspec := hgen (r - 1 - s.val) (by omega)
    have hS_eq : Finset.univ.filter (fun k : Fin r => i.val ≤ k.val ∧ k.val ≤ s.val + (r - 1 - s.val)) =
        C.tailSet i := by
      ext k; simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hP_eq : Finset.univ.filter (fun j : Fin r => s.val < j.val ∧ j.val ≤ s.val + (r - 1 - s.val)) =
        Finset.univ.filter (fun j : Fin r => s.val < j.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hS_eq, hP_eq] at hspec
    exact hspec
  · rw [tailState, subState_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have hgt : s.val < k.val := by
      simp only [tailSet, Finset.mem_filter] at hk; omega
    rw [C.partialUnit_zero_of_gt hgt, zero_mul, mul_zero]

theorem tailState_partialUnit (i s : Fin r) :
    C.tailState i (C.partialUnit s) = if i.val ≤ s.val then 1 else 0 := by
  have h := C.tailState_mul_partialUnit i s C.oneA
  simp only [oneA, mul_one] at h
  rw [h]
  split_ifs with his
  · unfold intervalState
    exact C.subState_one (C.intervalSet i s) ⟨i, by
      simp only [intervalSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨le_rfl, his⟩⟩
  · rfl

/-- **Lemma 13.2(c) (`lem:flag`)**: `λ_i(e_s) = δ_{is}` (dual basis). -/
theorem tailState_flagE (i s : Fin r) :
    C.tailState i (C.flagE s) = if i = s then 1 else 0 := by
  unfold flagE
  by_cases h0 : s.val = 0
  · simp only [h0, ↓reduceDIte]
    rw [C.tailState_partialUnit]
    by_cases heq : i = s
    · subst heq; simp
    · have hne : ¬ i.val ≤ s.val := by
        have : i.val ≠ s.val := fun h => heq (Fin.ext h)
        omega
      simp [heq, hne]
  · simp only [h0, ↓reduceDIte, map_sub, C.tailState_partialUnit]
    by_cases heq : i = s
    · subst heq; simp [show ¬ i.val ≤ i.val - 1 by omega]
    · have hne : i.val ≠ s.val := fun h => heq (Fin.ext h)
      have hiff : i.val ≤ s.val ↔ i.val ≤ s.val - 1 := by omega
      simp [heq, hiff]

/-- Every `x ∈ A` expands in the `e_s` basis as `x = ∑_s λ_s(x) e_s`. -/
theorem expand_flagE (x : Fin r → ℝ) :
    x = ∑ s : Fin r, C.tailState s x • C.flagE s := by
  have hlin_ind : LinearIndependent ℝ C.flagE := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrArg (C.tailState i) hg
    simp only [map_sum, map_smul, smul_eq_mul, map_zero, C.tailState_flagE, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
    exact hi
  have hspan : Submodule.span ℝ (Set.range C.flagE) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hlin_ind, Module.finrank_pi, Fintype.card_fin]
  let b : Module.Basis (Fin r) ℝ (Fin r → ℝ) := Module.Basis.mk hlin_ind hspan.ge
  have hbe : ∀ k, b k = C.flagE k := fun k => Module.Basis.mk_apply _ _ k
  have hx := (b.sum_repr x).symm
  conv_lhs => rw [hx]
  apply Finset.sum_congr rfl
  intro s _
  rw [hbe s]
  congr 1
  have hs := congrArg (C.tailState s) hx
  simp only [map_sum, map_smul, smul_eq_mul, hbe, C.tailState_flagE,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hs
  exact hs.symm

/-- **Lemma 13.2(d) (`lem:flag`, Eq. 2.13)**: `∂ x = ∑_i (λ_1(x) - λ_i(x)) e_i`. -/
theorem dOp_expand_flagE (x : Fin r → ℝ) :
    C.dOp x = ∑ i : Fin r, (C.lambdaTheta x - C.tailState i x) • C.flagE i := by
  have hone : C.oneA = ∑ i : Fin r, C.flagE i := by
    have h := C.expand_flagE C.oneA
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    have hi : C.tailState i C.oneA = 1 :=
      C.subState_one (C.tailSet i) ⟨i, by simp [tailSet]⟩
    rw [hi, one_smul]
  calc
    C.dOp x = C.lambdaTheta x • C.oneA - x := rfl
    _ = C.lambdaTheta x • (∑ i : Fin r, C.flagE i) - ∑ i : Fin r, C.tailState i x • C.flagE i := by
          rw [hone]; conv_lhs => arg 2; rw [C.expand_flagE x]
    _ = ∑ i : Fin r, (C.lambdaTheta x - C.tailState i x) • C.flagE i := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _; rw [sub_smul]

/-- **Lemma 13.2(e) (`lem:flag`)**: `w_i λ_i(w⁻¹ f) = λ_i(f) - λ_{i+1}(f)` (with `λ_r = 0`). -/
theorem w_mul_tailState_inv (i : Fin r) (f : Fin r → ℝ) :
    C.w i * C.tailState i (fun k => (C.w k)⁻¹ * f k) =
      C.tailState i f - (if hi : i.val + 1 < r then C.tailState ⟨i.val + 1, hi⟩ f else 0) := by
  split_ifs with hi
  · have hrest : ((C.tailSet i).erase i).Nonempty := by
      refine ⟨⟨i.val + 1, hi⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩⟩
      simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have her : (C.tailSet i).erase i = C.tailSet ⟨i.val + 1, hi⟩ := by
      ext k; simp only [tailSet, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        ne_eq, Fin.ext_iff]
      omega
    have h := C.subState_mul_factor_remove (C.tailSet i) i (by simp [tailSet]) hrest f
    rw [her] at h
    have hlin : (fun k => (1 - C.w i / C.w k) * f k) =
        f - C.w i • (fun k => (C.w k)⁻¹ * f k) := by
      ext k; simp [div_eq_mul_inv]; ring
    rw [hlin, map_sub, map_smul, smul_eq_mul] at h
    change C.tailState i f - C.w i * C.tailState i (fun k => (C.w k)⁻¹ * f k) =
      C.tailState ⟨i.val + 1, hi⟩ f at h
    linarith
  · have hlast : i.val = r - 1 := by omega
    have hsing : C.tailSet i = {i} := by
      ext k; simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]; omega
    simp only [tailState, hsing, subState_apply, Finset.sum_singleton, subWeight,
      Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.sub_self, pow_zero,
      Finset.erase_singleton, Finset.prod_empty, div_one, one_mul, sub_zero]
    rw [← mul_assoc, mul_inv_cancel₀ (C.w_pos i).ne', one_mul]

/-- `λ_Θ(w) = ∑_s w_s > 0`. -/
theorem lambdaTheta_w : C.lambdaTheta C.w = ∑ s : Fin r, C.w s := by
  have hone : C.oneA = ∑ s : Fin r, C.flagE s := by
    have h := C.expand_flagE C.oneA
    rw [h]; apply Finset.sum_congr rfl; intro s _
    have hs : C.tailState s C.oneA = 1 := C.subState_one (C.tailSet s) ⟨s, by simp [tailSet]⟩
    rw [hs, one_smul]
  have hw : C.w = ∑ s : Fin r, C.w s • C.partialUnit s := by
    have h1 : C.w = C.mulW C.oneA := by ext i; simp [mulW, oneA]
    conv_lhs => rw [h1, hone, map_sum]
    apply Finset.sum_congr rfl; intro s _
    exact C.w_mul_flagE s
  conv_lhs => rw [hw, map_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [map_smul, smul_eq_mul, ← C.tailState_zero, C.tailState_partialUnit]
  simp

theorem lambdaTheta_w_pos : 0 < C.lambdaTheta C.w := by
  rw [C.lambdaTheta_w]
  exact Finset.sum_pos (fun s _ => C.w_pos s) ⟨⟨0, C.hr⟩, Finset.mem_univ _⟩

/-- Elementary simplicial flag cones `M_0^e = cone{e_s}` and `M_0^u = cone{1_s}` (Eq. 2.14). -/
def M0e : PointedCone ℝ (Fin r → ℝ) :=
  PointedCone.span ℝ (Set.range C.flagE)

def M0u : PointedCone ℝ (Fin r → ℝ) :=
  PointedCone.span ℝ (Set.range C.partialUnit)

theorem mem_M0e_iff (f : Fin r → ℝ) :
    f ∈ C.M0e ↔ ∀ i : Fin r, 0 ≤ C.tailState i f := by
  constructor
  · intro hf i
    have hle : C.M0e ≤ HGM.FiniteCertificates.nonnegative (C.tailState i) := by
      rw [M0e, Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      change 0 ≤ C.tailState i (C.flagE s)
      rw [C.tailState_flagE]; split_ifs <;> norm_num
    exact hle hf
  · intro hnn
    rw [C.expand_flagE f]
    refine Submodule.sum_mem C.M0e fun s _ => ?_
    exact C.M0e.smul_mem (hnn s) (Submodule.subset_span ⟨s, rfl⟩)

theorem mulW_M0e_eq_M0u : C.M0e.map C.mulW = C.M0u := by
  rw [M0e, HGM.FiniteCertificates.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    change C.mulW (C.flagE s) ∈ C.M0u
    rw [C.w_mul_flagE s]
    exact C.M0u.smul_mem (C.w_pos s).le (Submodule.subset_span ⟨s, rfl⟩)
  · rw [M0u, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    have h : C.partialUnit s = (C.w s)⁻¹ • C.mulW (C.flagE s) := by
      rw [C.w_mul_flagE s, smul_smul, inv_mul_cancel₀ (C.w_pos s).ne', one_smul]
    rw [h]
    exact PointedCone.smul_mem _ (inv_nonneg.mpr (C.w_pos s).le)
      (Submodule.subset_span ⟨C.flagE s, ⟨s, rfl⟩, rfl⟩)

/-- **Proposition 13.3 (`prop:flag-chamber`)**: both `u_+(w)` and `u_-(∂)` preserve the flag
chamber `C_0 = M_0^u × M_0^e`. -/
theorem flagChamber_preserved (v : (Fin r → ℝ) × (Fin r → ℝ))
    (hu : v.1 ∈ C.M0u) (he : v.2 ∈ C.M0e) :
    (C.uPlus C.mulW v).1 ∈ C.M0u ∧ (C.uPlus C.mulW v).2 ∈ C.M0e ∧
    (C.uMinus C.dOp v).1 ∈ C.M0u ∧ (C.uMinus C.dOp v).2 ∈ C.M0e := by
  have hmul : C.mulW v.2 ∈ C.M0u := by
    rw [← C.mulW_M0e_eq_M0u]; exact ⟨v.2, he, rfl⟩
  have hdOp : C.dOp v.1 ∈ C.M0e := by
    rw [C.mem_M0e_iff]
    intro i
    have hle : C.M0u ≤ HGM.FiniteCertificates.nonnegative (C.lambdaTheta - C.tailState i) := by
      rw [M0u, Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      change 0 ≤ C.lambdaTheta (C.partialUnit s) - C.tailState i (C.partialUnit s)
      rw [← C.tailState_zero, C.tailState_partialUnit, C.tailState_partialUnit]
      simp; split_ifs <;> norm_num
    have hdiff : 0 ≤ C.lambdaTheta v.1 - C.tailState i v.1 := hle hu
    rw [C.dOp_expand_flagE, map_sum]
    simp only [map_smul, smul_eq_mul, C.tailState_flagE, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hdiff
  exact ⟨C.M0u.add_mem hu hmul, he, hu, C.M0e.add_mem hdOp he⟩

end AngleConfig

end HGM.Dwork
