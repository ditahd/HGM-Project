import HGM.Core.Model.Form
import HGM.Core.Model.Response
import HGM.Core.Model.Arithmetic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The concrete Lorentzian triple `(1,1,3)`

Exact quadratic-sequence coordinates, the canonical form and the binary
quadratic representation underlying the arithmetic example in
Part I, Remark `rem:thin-lorentz`. The finite-index assertion is kept
separate from these computations and is not assumed here.
-/

noncomputable section
open Polynomial Finset

namespace HGM.ArithmeticLThree

/-- The triple with two constant defects in dimension three. -/
def triple : Triple := Triple.elementary.lift.lift

@[simp] theorem triple_d : triple.d = 3 := rfl
@[simp] theorem triple_f : triple.f = (X - 1) ^ 3 := by
  simp [triple, Triple.f, Triple.kappa1, Triple.lift, Triple.elementary]
@[simp] theorem triple_g : triple.g = (X + 1) ^ 3 := by
  simp [triple, Triple.g, Triple.kappa2, Triple.lift, Triple.elementary]
@[simp] theorem triple_nu : triple.nu = -1 := by
  norm_num [triple, Triple.nu, Triple.lift, Triple.elementary]

@[simp] theorem triple_delta : triple.delta = (1 - X) ^ 3 := by
  rw [Triple.delta, triple_g, pow_comp]
  simp only [add_comp, X_comp, one_comp]
  ring

lemma delta_expanded : triple.delta = 1 - C 3 * X + C 3 * X ^ 2 - X ^ 3 := by
  rw [triple_delta, Polynomial.C_ofNat]
  ring

@[simp] lemma delta_zero : triple.delta.coeff 0 = 1 := by rw [delta_expanded]; norm_num [Polynomial.coeff_one]
@[simp] lemma delta_one : triple.delta.coeff 1 = -3 := by rw [delta_expanded]; norm_num [Polynomial.coeff_one]
@[simp] lemma delta_two : triple.delta.coeff 2 = 3 := by rw [delta_expanded]; norm_num [Polynomial.coeff_one]
@[simp] lemma delta_three : triple.delta.coeff 3 = -1 := by rw [delta_expanded]; norm_num [Polynomial.coeff_one]

lemma mem_space (a : ℤ → ℝ) : a ∈ triple.ModelSpace ↔
    ∀ n : ℤ, a n - 3 * a (n-1) + 3 * a (n-2) - a (n-3) = 0 := by
  change (∀ n : ℤ, ∑ i ∈ range 4, triple.delta.coeff i * a (n-i) = 0) ↔ _
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, sub_zero, delta_zero, delta_one, delta_two, delta_three,
    one_mul, neg_mul]
  norm_num
  constructor <;> intro h n <;> linarith [h n]

abbrev Coordinates := Fin 3 → ℝ

@[simp] lemma vector_zero (a b c : ℝ) : (![a,b,c] : Coordinates) 0 = a := rfl
@[simp] lemma vector_one (a b c : ℝ) : (![a,b,c] : Coordinates) 1 = b := rfl
@[simp] lemma vector_two (a b c : ℝ) : (![a,b,c] : Coordinates) 2 = c := rfl

/-- The sequence with quadratic coefficients `(α,β,γ)`. -/
def quadratic (v : Coordinates) : triple.ModelSpace :=
  ⟨fun n : ℤ => v 0 + v 1 * n + v 2 * (n : ℝ)^2,
    (mem_space _).mpr (by
      intro n
      push_cast
      ring)⟩

@[simp] theorem quadratic_apply (v : Coordinates) (n : ℤ) :
    quadratic v n = v 0 + v 1 * n + v 2 * (n : ℝ)^2 := rfl

/-- Every actual recurrence sequence is quadratic, with coefficients recovered
from its first three terms. -/
def quadraticEquiv : Coordinates ≃ₗ[ℝ] triple.ModelSpace where
  toFun := quadratic
  invFun a := ![a 0, (4*a 1-a 2-3*a 0)/2, (a 2-2*a 1+a 0)/2]
  left_inv v := by
    funext i
    fin_cases i <;> simp [quadratic] <;> ring
  right_inv a := by
    apply triple.modelInitialEquiv.injective
    ext i
    change quadratic ![a 0, (4*a 1-a 2-3*a 0)/2, (a 2-2*a 1+a 0)/2] i = a i
    fin_cases i <;> norm_num [quadratic] <;> ring
  map_add' v w := by ext n; simp [quadratic]; ring
  map_smul' r v := by ext n; simp [quadratic]; ring

/-- The shift in these exact coordinates. -/
def Xcoords (v : Coordinates) : Coordinates := ![v 0+v 1+v 2, v 1+2*v 2, v 2]
/-- The signed reversal in these exact coordinates. -/
def Ecoords (v : Coordinates) : Coordinates := ![-v 0+v 1-v 2, v 1-2*v 2, -v 2]
/-- The rank-one reflection in these exact coordinates. -/
def Ucoords (v : Coordinates) : Coordinates :=
  ![-v 0+v 1-v 2, -4*v 0+3*v 1-2*v 2, -4*v 0+2*v 1-v 2]
/-- The determinant-one generator in these exact coordinates. -/
def Acoords (v : Coordinates) : Coordinates := ![v 0, 4*v 0+v 1, 4*v 0+2*v 1+v 2]
/-- The inverse of the determinant-one generator. -/
def AinvCoords (v : Coordinates) : Coordinates := ![v 0, -4*v 0+v 1, 4*v 0-2*v 1+v 2]

@[simp] theorem X_quadratic (v : Coordinates) :
    triple.system.X (quadratic v) = quadratic (Xcoords v) := by
  ext n
  change v 0 + v 1 * ((n+1 : ℤ) : ℝ) + v 2 * (((n+1 : ℤ) : ℝ)^2) = _
  simp [quadratic, Xcoords]
  ring

@[simp] theorem E_quadratic (v : Coordinates) :
    triple.system.E (quadratic v) = quadratic (Ecoords v) := by
  ext n
  change -(v 0 + v 1 * ((-1-n : ℤ) : ℝ) + v 2 * (((-1-n : ℤ) : ℝ)^2)) = _
  simp [quadratic, Ecoords]
  ring

@[simp] theorem c_quadratic (v : Coordinates) : triple.system.c (quadratic v) = v 0 := by
  rw [Triple.system_c]
  simp [Sequence.c, quadratic]

@[simp] theorem h_quadratic (v : Coordinates) :
    triple.system.h (quadratic v) = v 0-v 1+v 2 := by
  rw [RankOneSystem.h_eq_neg_c_E, E_quadratic, c_quadratic]
  simp [Ecoords]
  ring

@[simp] theorem mu_quadratic (v : Coordinates) :
    triple.system.μ (quadratic v) = 2*v 0-v 1+v 2 := by
  rw [RankOneSystem.μ_apply, c_quadratic, h_quadratic]
  ring

@[simp] theorem phi_quadratic (v : Coordinates) :
    triple.system.φ (quadratic v) = -(2*v 0-v 1+v 2) := by
  rw [RankOneSystem.φ_apply, c_quadratic, h_quadratic]
  ring

@[simp] theorem responseNumerator : triple.responseNumerator = (X + 1)^2 := by
  simp [triple, Triple.responseNumerator, Triple.kappa1, Triple.lift, Triple.elementary]

lemma responseNumerator_expanded : triple.responseNumerator = X^2+C 2*X+1 := by
  rw [responseNumerator, Polynomial.C_ofNat]
  ring

@[simp] theorem distinguished_sequence : triple.e = quadratic ![1,2,2] := by
  let a : ℤ → ℝ := (triple.e : ℤ → ℝ)
  have he0 : triple.e 0 = 1 := triple.model_c_e
  have hn1 := congrArg (fun p : Polynomial.degreeLT ℝ triple.d => (p : ℝ[X]).coeff 1)
    triple.numerator_e
  change (Sequence.numerator 3 triple.delta.coeff triple.e : ℝ[X]).coeff 1 =
    triple.responseNumerator.coeff 1 at hn1
  rw [Sequence.numerator_coeff _ _ _ 1 (by decide)] at hn1
  change Sequence.convolution triple.delta.coeff (fun k => a k) 1 = triple.responseNumerator.coeff 1 at hn1
  rw [delta_expanded, responseNumerator_expanded] at hn1
  norm_num [a, Sequence.convolution, sum_range_succ, he0, Polynomial.coeff_one] at hn1
  have he1 : triple.e 1 = 5 := by linarith
  have hn2 := congrArg (fun p : Polynomial.degreeLT ℝ triple.d => (p : ℝ[X]).coeff 2)
    triple.numerator_e
  change (Sequence.numerator 3 triple.delta.coeff triple.e : ℝ[X]).coeff 2 =
    triple.responseNumerator.coeff 2 at hn2
  rw [Sequence.numerator_coeff _ _ _ 2 (by decide)] at hn2
  change Sequence.convolution triple.delta.coeff (fun k => a k) 2 = triple.responseNumerator.coeff 2 at hn2
  rw [delta_expanded, responseNumerator_expanded] at hn2
  norm_num [a, Sequence.convolution, sum_range_succ, he0, he1, Polynomial.coeff_one, Polynomial.coeff_X] at hn2
  have he2 : triple.e 2 = 13 := by linarith
  apply triple.modelInitialEquiv.injective
  ext i
  change triple.e i = quadratic ![1,2,2] i
  fin_cases i <;> norm_num [quadratic, he0, he1, he2]

@[simp] theorem U_quadratic (v : Coordinates) :
    triple.system.U (quadratic v) = quadratic (Ucoords v) := by
  rw [RankOneSystem.U_apply, triple.system_e, distinguished_sequence, phi_quadratic]
  ext n
  simp [quadratic, Ucoords]
  ring

@[simp] theorem A_quadratic (v : Coordinates) :
    triple.system.A (quadratic v) = quadratic (Acoords v) := by
  rw [RankOneSystem.A_apply, X_quadratic, U_quadratic]
  ext n
  simp [quadratic, Xcoords, Ucoords, Acoords]
  ring

@[simp] theorem B_quadratic (v : Coordinates) :
    triple.system.B (quadratic v) = -quadratic (Xcoords v) := by
  rw [RankOneSystem.B_apply, X_quadratic]

@[simp] theorem Ainv_quadratic (v : Coordinates) :
    triple.system.A.symm (quadratic v) = quadratic (AinvCoords v) := by
  apply triple.system.A.injective
  rw [LinearEquiv.apply_symm_apply, A_quadratic]
  congr 1
  funext i
  fin_cases i <;> simp [Acoords, AinvCoords]; ring

/-- The exact coordinate Gram pairing `Q=-disc/2`. -/
def gram (u v : Coordinates) : ℝ := u 0*v 2 + u 2*v 0-u 1*v 1/2

lemma Q_A (u v : triple.ModelSpace) :
    triple.orthogonalForm (triple.system.A u) (triple.system.A v) = triple.orthogonalForm u v := by
  change -triple.omegaForm (triple.system.A u) (triple.system.A v) = -triple.omegaForm u v
  rw [triple.omegaForm_A]

lemma Q_Ae (v : Coordinates) :
    triple.orthogonalForm (triple.system.A triple.e) (quadratic v) =
      10*v 0-3*v 1+v 2 := by
  have h := Q_A triple.e (triple.system.A.symm (quadratic v))
  rw [LinearEquiv.apply_symm_apply, triple.orthogonalForm_e_left, Ainv_quadratic,
    mu_quadratic] at h
  rw [h]
  simp [AinvCoords]
  ring

lemma Q_AAe (v : Coordinates) :
    triple.orthogonalForm (triple.system.A (triple.system.A triple.e)) (quadratic v) =
      26*v 0-5*v 1+v 2 := by
  have h := Q_A (triple.system.A triple.e) (triple.system.A.symm (quadratic v))
  rw [LinearEquiv.apply_symm_apply, Ainv_quadratic, Q_Ae] at h
  rw [h]
  simp [AinvCoords]
  ring

lemma orbit_decomposition (u : Coordinates) :
    quadratic u = ((14*u 0-4*u 1+u 2)/8) • triple.e +
      ((3*u 1-4*u 0-u 2)/4) • triple.system.A triple.e +
      ((u 2-2*u 1+2*u 0)/8) • triple.system.A (triple.system.A triple.e) := by
  simp only [distinguished_sequence, A_quadratic]
  ext n
  simp [quadratic, Acoords]
  ring

/-- The displayed Gram formula is the canonical form, rather than a separately
assumed invariant quadratic form. -/
theorem canonical_gram (u v : Coordinates) :
    triple.orthogonalForm (quadratic u) (quadratic v) = gram u v := by
  rw [orbit_decomposition]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    triple.orthogonalForm_e_left, mu_quadratic, Q_Ae, Q_AAe]
  unfold gram
  ring

/-- In the canonical integer initial-value coordinates, eight times the
canonical form has the following literal integral Gram matrix. -/
def initialGramMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-1,4,1; 4,-16,4; 1,4,-1]

/-- The full initial-coordinate Gram calculation, before any commensurable
lattice replacement. -/
theorem canonical_gram_initial (a b : triple.ModelSpace) :
    8 * triple.orthogonalForm a b =
      -a 0*b 0+4*a 0*b 1+a 0*b 2 +
      4*a 1*b 0-16*a 1*b 1+4*a 1*b 2 +
      a 2*b 0+4*a 2*b 1-a 2*b 2 := by
  obtain ⟨u,rfl⟩ := quadraticEquiv.surjective a
  obtain ⟨v,rfl⟩ := quadraticEquiv.surjective b
  change 8 * triple.orthogonalForm (quadratic u) (quadratic v) = _
  rw [canonical_gram]
  norm_num [quadraticEquiv, quadratic, gram]
  ring

/-- Binary-quadratic coefficients acted on by `M Q Mᵀ`. This convention is
covariant, so multiplication agrees with composition. -/
def binaryAction (M : Matrix (Fin 2) (Fin 2) ℝ) : Coordinates →ₗ[ℝ] Coordinates where
  toFun v := ![M 0 0^2*v 0 + M 0 0*M 0 1*v 1 + M 0 1^2*v 2,
    2*M 0 0*M 1 0*v 0 + (M 0 0*M 1 1+M 0 1*M 1 0)*v 1 + 2*M 0 1*M 1 1*v 2,
    M 1 0^2*v 0 + M 1 0*M 1 1*v 1 + M 1 1^2*v 2]
  map_add' v w := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by funext i; fin_cases i <;> simp <;> ring

@[simp] theorem binaryAction_one : binaryAction 1 = LinearMap.id := by
  ext v i
  fin_cases i <;> simp [binaryAction]

theorem binaryAction_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    binaryAction (M*N) = (binaryAction M).comp (binaryAction N) := by
  ext v i
  fin_cases i <;> simp [binaryAction, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The concrete symmetric-square representation. -/
def binaryRepresentation : Matrix (Fin 2) (Fin 2) ℝ →* Module.End ℝ Coordinates where
  toFun := binaryAction
  map_one' := binaryAction_one
  map_mul' := binaryAction_mul

/-- The discriminant Gram pairing transforms by the square determinant. -/
theorem binaryAction_gram (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Coordinates) :
    gram (binaryAction M u) (binaryAction M v) = M.det^2 * gram u v := by
  simp [gram, binaryAction, Matrix.det_fin_two]
  ring

/-- Upper and lower unipotents in dimension two. -/
def upper (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1,t;0,1]
def lower (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;t,1]

@[simp] theorem upper_det (t : ℝ) : (upper t).det = 1 := by simp [upper, Matrix.det_fin_two]
@[simp] theorem lower_det (t : ℝ) : (lower t).det = 1 := by simp [lower, Matrix.det_fin_two]

/-- The exact two-dimensional source of the canonical shift. -/
theorem X_binaryAction (v : Coordinates) :
    triple.system.X (quadratic v) = quadratic (binaryAction (upper 1) v) := by
  rw [X_quadratic]
  congr 1
  funext i
  fin_cases i <;> simp [Xcoords, binaryAction, upper]

/-- The exact two-dimensional source of the canonical generator `A`. -/
theorem A_binaryAction (v : Coordinates) :
    triple.system.A (quadratic v) = quadratic (binaryAction (lower 2) v) := by
  rw [A_quadratic]
  congr 1
  funext i
  fin_cases i <;> simp [Acoords, binaryAction, lower] <;> ring_nf <;> simp

/-- The determinant-negative generator is the negative of the symmetric-square
image of the upper unipotent. -/
theorem B_binaryAction (v : Coordinates) :
    triple.system.B (quadratic v) = -quadratic (binaryAction (upper 1) v) := by
  rw [RankOneSystem.B_apply, X_binaryAction]

/-- The canonical integral lattice has a half-integral coefficient description.
This records the actual sequence lattice, not an arbitrarily chosen lattice
for the same rational quadratic form. -/
theorem integral_sequence_iff (v : Coordinates) :
    triple.IntegralSequence (quadratic v) ↔
      (∃ a : ℤ, (a : ℝ) = v 0) ∧
      (∃ b : ℤ, (b : ℝ) = v 1+v 2) ∧
      (∃ c : ℤ, (c : ℝ) = 2*v 2) := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, hb⟩ := h 1
    obtain ⟨c, hc⟩ := h 2
    norm_num [quadratic] at ha hb hc
    refine ⟨⟨a, ha⟩, ⟨b-a, ?_⟩, ⟨c-2*b+a, ?_⟩⟩ <;> push_cast <;> linarith
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    have hQ : (1 : ℤ[X]).map (Int.castRingHom ℝ) = triple.q.poly := by
      simp [triple, Triple.lift, Triple.elementary]
    apply (triple.integral_iff_initial 1 hQ _).mpr
    intro i
    fin_cases i
    · exact ⟨a, by simpa [quadratic] using ha⟩
    · refine ⟨a+b, ?_⟩
      norm_num [quadratic]
      linarith
    · refine ⟨a+2*b+c, ?_⟩
      norm_num [quadratic]
      linarith

/-- Standard integral quadratic coefficients give an integral model sequence. -/
theorem integer_coefficients_integral (v : Coordinates)
    (hv : ∀ i, ∃ z : ℤ, (z : ℝ) = v i) : triple.IntegralSequence (quadratic v) := by
  obtain ⟨a, ha⟩ := hv 0
  obtain ⟨b, hb⟩ := hv 1
  obtain ⟨c, hc⟩ := hv 2
  rw [integral_sequence_iff]
  exact ⟨⟨a,ha⟩, ⟨b+c, by push_cast; rw [hb,hc]⟩, ⟨2*c, by push_cast; rw [hc]⟩⟩

/-- The actual integral model lattice lies between the standard coefficient
lattice and its half dilation; thus all later lattice comparisons are explicit. -/
theorem integral_half_coefficients (v : Coordinates)
    (hv : triple.IntegralSequence (quadratic v)) :
    ∀ i, ∃ z : ℤ, (z : ℝ) = 2*v i := by
  obtain ⟨⟨a,ha⟩, ⟨b,hb⟩, ⟨c,hc⟩⟩ := integral_sequence_iff v |>.mp hv
  intro i
  fin_cases i
  · exact ⟨2*a, by push_cast; rw [ha]⟩
  · exact ⟨2*b-c, by push_cast; linarith⟩
  · exact ⟨c,hc⟩

end HGM.ArithmeticLThree
