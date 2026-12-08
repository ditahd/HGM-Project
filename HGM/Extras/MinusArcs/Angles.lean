import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Functions on sets of angles

The definitions and angle identities of the minus-arc flag construction, “Functions on sets of angles”, used by the
minus Dwork floor proof. Integer indices include the manuscript's negative
index conventions. The finite-set weights vanish outside their supporting set.
-/

noncomputable section
namespace HGM.Dwork

open Polynomial

/-- The positive interpolation coordinate of an angle in `(0,π)`. -/
def w (θ : ℝ) : ℝ := 2 + 2 * Real.cos θ

def U (n : ℤ) (θ : ℝ) : ℝ := Real.sin ((n : ℝ) * θ) / Real.sin θ

def D (n : ℤ) (θ : ℝ) : ℝ :=
  Real.sin (((n : ℝ) + 1 / 2) * θ) / Real.sin (θ / 2)

def S (n : ℤ) (θ : ℝ) : ℝ :=
  Real.sin ((n : ℝ) * θ / 2) * Real.sin (((n : ℝ) + 1) * θ / 2) /
    (Real.sin (θ / 2) * Real.sin θ)

def F (n : ℤ) (θ : ℝ) : ℝ :=
  Real.sin ((n : ℝ) * θ / 2) ^ 2 / Real.sin (θ / 2) ^ 2

/-- The reciprocal quadratic with roots `exp(± i θ)`. -/
def delta (θ : ℝ) : ℝ[X] := 1 - C (2 * Real.cos θ) * X + X ^ 2

def deltaSet (T : Finset ℝ) : ℝ[X] := ∏ θ ∈ T, delta θ

/-- The explicit partial-fraction weight, extended by zero outside its nodes. -/
def epsilon (T : Finset ℝ) (θ : ℝ) : ℝ :=
  if θ ∈ T then w θ ^ (T.card - 1) / (∏ φ ∈ T.erase θ, (w θ - w φ)) else 0

def average (T : Finset ℝ) (H : ℝ → ℝ) : ℝ := ∑ θ ∈ T, epsilon T θ * H θ

@[simp] theorem epsilon_of_mem {T : Finset ℝ} {θ : ℝ} (h : θ ∈ T) :
    epsilon T θ = w θ ^ (T.card - 1) / (∏ φ ∈ T.erase θ, (w θ - w φ)) := by
  simp [epsilon, h]

@[simp] theorem epsilon_of_not_mem {T : Finset ℝ} {θ : ℝ} (h : θ ∉ T) :
    epsilon T θ = 0 := by simp [epsilon, h]

@[simp] theorem average_empty (H : ℝ → ℝ) : average ∅ H = 0 := by simp [average]

theorem sin_pos_of_angle {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2

theorem sin_half_pos_of_angle {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])

theorem w_pos {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) : 0 < w θ := by
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
  rw [Real.cos_pi] at hc
  dsimp [w]
  linarith

theorem w_injOn {T : Finset ℝ} (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi) :
    Set.InjOn w (T : Set ℝ) := by
  intro x hx y hy hxy
  apply Real.strictAntiOn_cos.injOn
    ⟨(hT x hx).1.le, (hT x hx).2.le⟩ ⟨(hT y hy).1.le, (hT y hy).2.le⟩
  dsimp [w] at hxy
  linarith

@[simp] theorem U_zero (θ : ℝ) : U 0 θ = 0 := by simp [U]
@[simp] theorem U_one {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) : U 1 θ = 1 := by
  simp [U, (sin_pos_of_angle hθ).ne']
@[simp] theorem U_neg (n : ℤ) (θ : ℝ) : U (-n) θ = -U n θ := by simp [U, neg_div]
@[simp] theorem S_zero (θ : ℝ) : S 0 θ = 0 := by simp [S]
@[simp] theorem F_zero (θ : ℝ) : F 0 θ = 0 := by simp [F]
@[simp] theorem F_neg (n : ℤ) (θ : ℝ) : F (-n) θ = F n θ := by simp [F, neg_div]

@[simp] theorem D_zero {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) : D 0 θ = 1 := by
  simpa [D, mul_comm, div_eq_mul_inv] using div_self (sin_half_pos_of_angle hθ).ne'

theorem D_neg_one_sub (n : ℤ) (θ : ℝ) : D (-1 - n) θ = -D n θ := by
  unfold D
  push_cast
  rw [show (-1 - (n : ℝ) + 1 / 2) * θ = -(((n : ℝ) + 1 / 2) * θ) by ring]
  rw [Real.sin_neg, neg_div]

@[simp] theorem D_neg_one {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) : D (-1) θ = -1 := by
  simpa using D_neg_one_sub 0 θ |>.trans (congrArg Neg.neg (D_zero hθ))

theorem sin_add_step (x θ : ℝ) :
    Real.sin (x + θ) + Real.sin (x - θ) = 2 * Real.cos θ * Real.sin x := by
  rw [Real.sin_add, Real.sin_sub]
  ring

theorem U_recurrence (n : ℤ) (θ : ℝ) :
    U (n + 1) θ + U (n - 1) θ = (w θ - 2) * U n θ := by
  unfold U w
  push_cast
  rw [show ((n : ℝ) + 1) * θ = (n : ℝ) * θ + θ by ring,
    show ((n : ℝ) - 1) * θ = (n : ℝ) * θ - θ by ring,
    ← add_div, sin_add_step]
  ring

theorem D_recurrence (n : ℤ) (θ : ℝ) :
    D (n + 1) θ + D (n - 1) θ = (w θ - 2) * D n θ := by
  unfold D w
  push_cast
  rw [show ((n : ℝ) + 1 + 1 / 2) * θ = ((n : ℝ) + 1 / 2) * θ + θ by ring,
    show ((n : ℝ) - 1 + 1 / 2) * θ = ((n : ℝ) + 1 / 2) * θ - θ by ring,
    ← add_div, sin_add_step]
  ring

theorem D_eq_U_add_U_succ (n : ℤ) {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    D n θ = U n θ + U (n + 1) θ := by
  unfold U D
  push_cast
  rw [← add_div, Real.sin_add_sin]
  rw [show ((n : ℝ) * θ + ((n : ℝ) + 1) * θ) / 2 = ((n : ℝ) + 1 / 2) * θ by ring,
    show ((n : ℝ) * θ - ((n : ℝ) + 1) * θ) / 2 = -(θ / 2) by ring,
    Real.cos_neg]
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using Real.sin_two_mul (θ / 2)
  field_simp [(sin_pos_of_angle hθ).ne', (sin_half_pos_of_angle hθ).ne']
  rw [hsin]
  ring

theorem D_add_D_prev (n : ℤ) {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    D n θ + D (n - 1) θ = w θ * U n θ := by
  rw [D_eq_U_add_U_succ n hθ, D_eq_U_add_U_succ (n - 1) hθ]
  rw [show n - 1 + 1 = n by omega]
  have h := U_recurrence n θ
  linarith

theorem abs_U_pi_sub (n : ℤ) (θ : ℝ) : |U n (Real.pi - θ)| = |U n θ| := by
  simp only [U, mul_sub, Real.sin_int_mul_pi_sub, Real.sin_pi_sub, abs_div, abs_neg,
    abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

theorem epsilon_denominator_ne_zero {T : Finset ℝ}
    (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi) {θ : ℝ} (hθ : θ ∈ T) :
    (∏ φ ∈ T.erase θ, (w θ - w φ)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro φ hφ
  apply sub_ne_zero.mpr
  intro h
  exact (Finset.mem_erase.mp hφ).1 ((w_injOn hT hθ (Finset.mem_erase.mp hφ).2 h).symm)

/-- The constant average is one, by the leading coefficient in Lagrange interpolation. -/
theorem average_one {T : Finset ℝ} (hne : T.Nonempty)
    (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi) : average T (fun _ => 1) = 1 := by
  have hd : (X ^ (T.card - 1) : ℝ[X]).degree < (T.card : WithBot ℕ) := by
    rw [degree_X_pow]
    exact_mod_cast Nat.sub_lt hne.card_pos Nat.one_pos
  have h := Lagrange.coeff_eq_sum (w_injOn hT) (P := X ^ (T.card - 1)) hd
  calc
    average T (fun _ => 1) = ∑ θ ∈ T, w θ ^ (T.card - 1) /
        (∏ φ ∈ T.erase θ, (w θ - w φ)) := by
      apply Finset.sum_congr rfl
      intro θ hθ
      simp [epsilon, hθ]
    _ = 1 := by simpa using h.symm

/-- The reciprocal-node average vanishes for at least two nodes. -/
theorem average_inv_w {T : Finset ℝ} (hcard : 2 ≤ T.card)
    (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi) : average T (fun θ => 1 / w θ) = 0 := by
  have hd : (X ^ (T.card - 2) : ℝ[X]).degree < (T.card : WithBot ℕ) := by
    rw [degree_X_pow]
    exact_mod_cast (show T.card - 2 < T.card by omega)
  have h := Lagrange.coeff_eq_sum (w_injOn hT) (P := X ^ (T.card - 2)) hd
  have hexp : T.card - 1 = T.card - 2 + 1 := by omega
  calc
    average T (fun θ => 1 / w θ) = ∑ θ ∈ T, w θ ^ (T.card - 2) /
        (∏ φ ∈ T.erase θ, (w θ - w φ)) := by
      apply Finset.sum_congr rfl
      intro θ hθ
      dsimp [average]
      rw [epsilon_of_mem hθ, hexp, pow_succ]
      field_simp [(w_pos (hT θ hθ)).ne', epsilon_denominator_ne_zero hT hθ]
    _ = 0 := by
      simpa only [eval_pow, eval_X, coeff_X_pow, if_neg (by omega : T.card - 1 ≠ T.card - 2)]
        using h.symm

/-- Exact update of the explicit weights when one node is inserted. -/
theorem epsilon_insert_mul {T : Finset ℝ} {x : ℝ} (hx : x ∉ T)
    (hxangle : 0 < x ∧ x < Real.pi) (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi)
    (θ : ℝ) : epsilon T θ = (1 - w x / w θ) * epsilon (insert x T) θ := by
  by_cases hθx : θ = x
  · subst θ
    simp [epsilon, hx, (w_pos hxangle).ne']
  by_cases hθ : θ ∈ T
  · have hnew : θ ∈ insert x T := Finset.mem_insert_of_mem hθ
    have hTall : ∀ φ ∈ insert x T, 0 < φ ∧ φ < Real.pi := by
      intro φ hφ
      rcases Finset.mem_insert.mp hφ with rfl | hφ
      · exact hxangle
      · exact hT φ hφ
    have hd : w θ - w x ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      exact hθx (w_injOn hTall hnew (Finset.mem_insert_self x T) h)
    have hp : w θ ^ T.card = w θ ^ (T.card - 1) * w θ := by
      conv_lhs => rw [show T.card = (T.card - 1) + 1 by have := Finset.card_pos.mpr ⟨θ,hθ⟩; omega]
      rw [pow_succ]
    rw [epsilon_of_mem hθ, epsilon_of_mem hnew, Finset.card_insert_of_notMem hx,
      Nat.add_sub_cancel, Finset.erase_insert_of_ne (Ne.symm hθx),
      Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h)), hp]
    field_simp [(w_pos (hT θ hθ)).ne', epsilon_denominator_ne_zero hT hθ, hd]
  · have hnew : θ ∉ insert x T := by simp [hθ, hθx]
    simp [epsilon, hθ, hnew]

/-- Deleting one node multiplies the weights by its explicit linear factor. -/
theorem epsilon_erase {T : Finset ℝ} (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi)
    {x : ℝ} (hx : x ∈ T) (θ : ℝ) :
    epsilon (T.erase x) θ = (1 - w x / w θ) * epsilon T θ := by
  simpa only [Finset.insert_erase hx] using
    epsilon_insert_mul (T := T.erase x) (by simp) (hT x hx)
      (fun φ hφ => hT φ (Finset.mem_of_mem_erase hφ)) θ

/-- Simultaneous deletion, including the zero extension off the remaining nodes. -/
theorem epsilon_sdiff (T A : Finset ℝ) (hAT : A ⊆ T)
    (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi) (θ : ℝ) :
    epsilon (T \ A) θ = (∏ φ ∈ A, (1 - w φ / w θ)) * epsilon T θ := by
  revert hAT
  induction A using Finset.induction_on with
  | empty => intro _; simp
  | @insert x A hx ih =>
    intro hAT
    have hxT : x ∈ T := hAT (Finset.mem_insert_self x A)
    have hAT' : A ⊆ T := fun φ hφ => hAT (Finset.mem_insert_of_mem hφ)
    rw [Finset.sdiff_insert, epsilon_erase (fun φ hφ => hT φ (Finset.mem_sdiff.mp hφ).1)
      (Finset.mem_sdiff.mpr ⟨hxT, hx⟩), ih hAT', Finset.prod_insert hx]
    ring

/-- The manuscript's pointwise adding-a-node identity. -/
theorem epsilon_add_node {T : Finset ℝ} {x : ℝ} (hx : x ∉ T)
    (hxangle : 0 < x ∧ x < Real.pi) (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi)
    (θ : ℝ) : epsilon (insert x T) θ - epsilon T θ =
      (w x / w θ) * epsilon (insert x T) θ := by
  rw [epsilon_insert_mul hx hxangle hT θ]
  ring

@[simp] theorem average_add (T : Finset ℝ) (H G : ℝ → ℝ) :
    average T (fun θ => H θ + G θ) = average T H + average T G := by
  simp [average, mul_add, Finset.sum_add_distrib]

@[simp] theorem average_sub (T : Finset ℝ) (H G : ℝ → ℝ) :
    average T (fun θ => H θ - G θ) = average T H - average T G := by
  simp [average, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem average_mul_left (T : Finset ℝ) (c : ℝ) (H : ℝ → ℝ) :
    average T (fun θ => c * H θ) = c * average T H := by
  simp [average, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro θ _
  ring

theorem average_congr (T : Finset ℝ) {H G : ℝ → ℝ} (h : ∀ θ ∈ T, H θ = G θ) :
    average T H = average T G := by
  unfold average
  exact Finset.sum_congr rfl (fun θ hθ => by rw [h θ hθ])

/-- Adding a node changes any average by the reciprocal-weight average. -/
theorem average_add_node {T : Finset ℝ} {x : ℝ} (hx : x ∉ T)
    (hxangle : 0 < x ∧ x < Real.pi) (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi)
    (H : ℝ → ℝ) : average (insert x T) H - average T H =
      w x * average (insert x T) (fun θ => H θ / w θ) := by
  have hext : average T H = ∑ θ ∈ insert x T, epsilon T θ * H θ := by
    rw [Finset.sum_insert hx]
    simp [average, epsilon_of_not_mem hx]
  rw [average, hext, ← Finset.sum_sub_distrib]
  unfold average
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro θ _
  rw [← sub_mul, epsilon_add_node hx hxangle hT θ]
  ring

/-- Formal generating series of an arbitrary second-order recurrence. -/
theorem series_mul_quadratic (a : ℕ → ℝ) (c : ℝ)
    (ha : ∀ n, a (n + 2) + a n = c * a (n + 1)) :
    PowerSeries.mk a * (1 - PowerSeries.C c * PowerSeries.X + PowerSeries.X ^ 2) =
      PowerSeries.C (a 0) + PowerSeries.C (a 1 - c * a 0) * PowerSeries.X := by
  rw [show PowerSeries.mk a * (1 - PowerSeries.C c * PowerSeries.X + PowerSeries.X ^ 2) =
      PowerSeries.mk a - (PowerSeries.mk a * PowerSeries.C c) * PowerSeries.X +
        (PowerSeries.mk a * PowerSeries.X) * PowerSeries.X by ring]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp; ring
    | succ n =>
      simp only [map_add, map_sub, PowerSeries.coeff_succ_mul_X,
        PowerSeries.coeff_C, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
        Nat.add_one_ne_zero, if_false, zero_add]
      have h := ha n
      simp only [sub_zero]
      change a (n + 2) - a (n + 1) * c + a n = 0
      nlinarith

/-- The exact Chebyshev generating series, in denominator-cleared form. -/
theorem U_series_mul_delta (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi) :
    PowerSeries.mk (fun n : ℕ => U (n : ℤ) θ) * (delta θ : PowerSeries ℝ) =
      PowerSeries.X := by
  have hrec (n : ℕ) : U ((n + 2 : ℕ) : ℤ) θ + U (n : ℤ) θ =
      (2 * Real.cos θ) * U ((n + 1 : ℕ) : ℤ) θ := by
    have h := U_recurrence ((n : ℤ) + 1) θ
    rw [show (n : ℤ) + 1 + 1 = ((n + 2 : ℕ) : ℤ) by omega,
      show (n : ℤ) + 1 - 1 = (n : ℤ) by omega] at h
    simpa [w] using h
  have h := series_mul_quadratic (fun n => U (n : ℤ) θ) (2 * Real.cos θ) hrec
  simpa [delta, U_zero, U_one hθ] using h

/-- The exact Dirichlet-kernel generating series. -/
theorem D_series_mul_delta (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi) :
    PowerSeries.mk (fun n : ℕ => D (n : ℤ) θ) * (delta θ : PowerSeries ℝ) =
      1 + PowerSeries.X := by
  have hrec (n : ℕ) : D ((n + 2 : ℕ) : ℤ) θ + D (n : ℤ) θ =
      (2 * Real.cos θ) * D ((n + 1 : ℕ) : ℤ) θ := by
    have h := D_recurrence ((n : ℤ) + 1) θ
    rw [show (n : ℤ) + 1 + 1 = ((n + 2 : ℕ) : ℤ) by omega,
      show (n : ℤ) + 1 - 1 = (n : ℤ) by omega] at h
    simpa [w] using h
  have h1 : D 1 θ = w θ - 1 := by
    have h := D_recurrence 0 θ
    simp only [zero_add, zero_sub, D_zero hθ, D_neg_one hθ, mul_one] at h
    linarith
  have h := series_mul_quadratic (fun n => D (n : ℤ) θ) (2 * Real.cos θ) hrec
  dsimp only at h
  simp only [Nat.cast_zero, Nat.cast_one] at h
  rw [D_zero hθ, h1] at h
  have hex : (w θ - 1) - 2 * Real.cos θ * 1 = 1 := by dsimp [w]; ring
  rw [hex] at h
  simpa [delta] using h

/-- The reflection convention for the sine partial sums. -/
theorem S_neg_one_sub (n : ℤ) (θ : ℝ) : S (-1 - n) θ = S n θ := by
  unfold S
  push_cast
  rw [show (-1 - (n : ℝ)) * θ / 2 = -(((n : ℝ) + 1) * θ / 2) by ring,
    show (-1 - (n : ℝ) + 1) * θ / 2 = -((n : ℝ) * θ / 2) by ring,
    Real.sin_neg, Real.sin_neg]
  ring

lemma sin_product_step (a b : ℝ) :
    Real.sin a * Real.sin (a + b) - Real.sin (a - b) * Real.sin a =
      Real.sin (2 * a) * Real.sin b := by
  rw [Real.sin_add, Real.sin_sub, Real.sin_two_mul]
  ring

/-- Increment of the sine partial sum, for every integer index. -/
theorem S_sub_S_prev (n : ℤ) {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    S n θ - S (n - 1) θ = U n θ := by
  unfold S U
  push_cast
  rw [show ((n : ℝ) + 1) * θ / 2 = (n : ℝ) * θ / 2 + θ / 2 by ring,
    show ((n : ℝ) - 1) * θ / 2 = (n : ℝ) * θ / 2 - θ / 2 by ring,
    show ((n : ℝ) - 1 + 1) * θ / 2 = (n : ℝ) * θ / 2 by ring,
    ← sub_div, sin_product_step,
    show 2 * ((n : ℝ) * θ / 2) = (n : ℝ) * θ by ring]
  field_simp [(sin_pos_of_angle hθ).ne', (sin_half_pos_of_angle hθ).ne']

lemma sin_sq_step (a b : ℝ) :
    Real.sin (a + b) ^ 2 - Real.sin a ^ 2 = Real.sin (2 * a + b) * Real.sin b := by
  rw [Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub]
  have h := Real.cos_sub_cos (2 * (a + b)) (2 * a)
  rw [show (2 * (a + b) + 2 * a) / 2 = 2 * a + b by ring,
    show (2 * (a + b) - 2 * a) / 2 = b by ring] at h
  linarith

/-- Increment of the Fejér sum, including negative indices. -/
theorem F_succ_sub_F (n : ℤ) {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    F (n + 1) θ - F n θ = D n θ := by
  unfold F D
  push_cast
  rw [show ((n : ℝ) + 1) * θ / 2 = (n : ℝ) * θ / 2 + θ / 2 by ring,
    ← sub_div, sin_sq_step,
    show 2 * ((n : ℝ) * θ / 2) + θ / 2 = ((n : ℝ) + 1 / 2) * θ by ring]
  field_simp [(sin_half_pos_of_angle hθ).ne']

/-- The Fejér sum is the sum of two successive sine partial sums. -/
theorem F_eq_S_add_S_prev (n : ℤ) {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    F n θ = S n θ + S (n - 1) θ := by
  unfold F S
  push_cast
  rw [show ((n : ℝ) + 1) * θ / 2 = (n : ℝ) * θ / 2 + θ / 2 by ring,
    show ((n : ℝ) - 1) * θ / 2 = (n : ℝ) * θ / 2 - θ / 2 by ring,
    show ((n : ℝ) - 1 + 1) * θ / 2 = (n : ℝ) * θ / 2 by ring, ← add_div]
  rw [show Real.sin ((n : ℝ) * θ / 2) * Real.sin ((n : ℝ) * θ / 2 + θ / 2) +
      Real.sin ((n : ℝ) * θ / 2 - θ / 2) * Real.sin ((n : ℝ) * θ / 2) =
      Real.sin ((n : ℝ) * θ / 2) *
        (Real.sin ((n : ℝ) * θ / 2 + θ / 2) + Real.sin ((n : ℝ) * θ / 2 - θ / 2)) by ring,
    sin_add_step]
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using Real.sin_two_mul (θ / 2)
  field_simp [(sin_pos_of_angle hθ).ne', (sin_half_pos_of_angle hθ).ne']
  rw [hsin]
  ring

@[simp] theorem S_one {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) : S 1 θ = 1 := by
  simpa only [Int.reduceSub, S_zero, sub_zero, U_one hθ] using S_sub_S_prev 1 hθ

@[simp] theorem S_neg_one (θ : ℝ) : S (-1) θ = 0 := by
  simpa using S_neg_one_sub 0 θ

@[simp] theorem F_one {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) : F 1 θ = 1 := by
  simpa only [zero_add, F_zero, sub_zero, D_zero hθ] using F_succ_sub_F 0 hθ

@[simp] theorem F_neg_one {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) : F (-1) θ = 1 := by
  simpa only [F_neg] using F_one hθ

theorem S_recurrence (n : ℤ) {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    S (n + 1) θ + S (n - 1) θ = (w θ - 2) * S n θ + 1 := by
  let R : ℤ → ℝ := fun k => (w θ - 2) * S k θ - S (k + 1) θ - S (k - 1) θ + 1
  have hd (k : ℤ) : R (k + 1) - R k = 0 := by
    have h0 := S_sub_S_prev k hθ
    have h1 := S_sub_S_prev (k + 1) hθ
    have h2 := S_sub_S_prev (k + 1 + 1) hθ
    have hu := U_recurrence (k + 1) θ
    rw [show k + 1 - 1 = k by omega] at h1 hu
    rw [show k + 1 + 1 - 1 = k + 1 by omega] at h2
    dsimp [R]
    rw [show k + 1 - 1 = k by omega]
    linear_combination (w θ - 2) * h1 - h2 - h0 - hu
  have hc (k : ℤ) : R k = R 0 := by
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih => have h := hd k; linarith
    | pred k ih =>
      have h := hd (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at h
      linarith
  have hb : R 0 = 0 := by simp [R, S_one hθ]
  have h := (hc n).trans hb
  dsimp [R] at h
  linarith

theorem F_recurrence (n : ℤ) {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    F (n + 1) θ + F (n - 1) θ = (w θ - 2) * F n θ + 2 := by
  let R : ℤ → ℝ := fun k => (w θ - 2) * F k θ - F (k + 1) θ - F (k - 1) θ + 2
  have hd (k : ℤ) : R (k + 1) - R k = 0 := by
    have h0 := F_succ_sub_F (k - 1) hθ
    have h1 := F_succ_sub_F k hθ
    have h2 := F_succ_sub_F (k + 1) hθ
    have hd := D_recurrence k θ
    rw [show k - 1 + 1 = k by omega] at h0
    dsimp [R]
    rw [show k + 1 - 1 = k by omega]
    linear_combination (w θ - 2) * h1 - h2 - h0 - hd
  have hc (k : ℤ) : R k = R 0 := by
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih => have h := hd k; linarith
    | pred k ih =>
      have h := hd (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at h
      linarith
  have hb : R 0 = 0 := by norm_num [R, F_one hθ, F_neg_one hθ]
  have h := (hc n).trans hb
  dsimp [R] at h
  linarith

theorem w_mul_S (n : ℤ) {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    w θ * S n θ = F (n + 1) θ + F n θ - 1 := by
  have h := S_recurrence n hθ
  rw [F_eq_S_add_S_prev (n + 1) hθ, F_eq_S_add_S_prev n hθ,
    show n + 1 - 1 = n by omega]
  nlinarith

theorem S_series_mul_one_sub (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi) :
    PowerSeries.mk (fun n : ℕ => S (n : ℤ) θ) * (1 - PowerSeries.X) =
      PowerSeries.mk (fun n : ℕ => U (n : ℤ) θ) := by
  rw [mul_sub, mul_one]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X]
    have h := S_sub_S_prev ((n : ℤ) + 1) hθ
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h

theorem F_series_mul_one_sub (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi) :
    PowerSeries.mk (fun n : ℕ => F (n : ℤ) θ) * (1 - PowerSeries.X) =
      PowerSeries.X * PowerSeries.mk (fun n : ℕ => D (n : ℤ) θ) := by
  rw [mul_sub, mul_one]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_succ_X_mul]
    simpa only [Nat.cast_add, Nat.cast_one] using F_succ_sub_F (n : ℤ) hθ

theorem S_series_mul_delta (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi) :
    PowerSeries.mk (fun n : ℕ => S (n : ℤ) θ) *
      ((1 - PowerSeries.X) * (delta θ : PowerSeries ℝ)) = PowerSeries.X := by
  rw [← mul_assoc, S_series_mul_one_sub θ hθ, U_series_mul_delta θ hθ]

theorem F_series_mul_delta (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi) :
    PowerSeries.mk (fun n : ℕ => F (n : ℤ) θ) *
      ((1 - PowerSeries.X) * (delta θ : PowerSeries ℝ)) =
        PowerSeries.X * (1 + PowerSeries.X) := by
  rw [← mul_assoc, F_series_mul_one_sub θ hθ, mul_assoc, D_series_mul_delta θ hθ]
/-- The sine closed form is the actual finite partial sum. -/
theorem S_nat_sum (n : ℕ) {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    S (n : ℤ) θ = ∑ k ∈ Finset.range (n + 1), U (k : ℤ) θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h := S_sub_S_prev ((n : ℤ) + 1) hθ
    rw [show (n : ℤ) + 1 - 1 = (n : ℤ) by omega] at h
    change S ((n : ℤ) + 1) θ = S (n : ℤ) θ + U ((n : ℤ) + 1) θ
    linarith

/-- The Fejér closed form is the actual finite Dirichlet partial sum. -/
theorem F_nat_sum (n : ℕ) {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    F (n : ℤ) θ = ∑ k ∈ Finset.range n, D (k : ℤ) θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h := F_succ_sub_F (n : ℤ) hθ
    change F ((n : ℤ) + 1) θ = F (n : ℤ) θ + D (n : ℤ) θ
    linarith

@[simp] theorem U_neg_one {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) : U (-1) θ = -1 := by
  rw [U_neg, U_one hθ]

theorem D_one {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) : D 1 θ = w θ - 1 := by
  have h := D_recurrence 0 θ
  simp only [zero_add, zero_sub, D_zero hθ, D_neg_one hθ, mul_one] at h
  linarith

theorem D_two {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    D 2 θ = w θ ^ 2 - 3 * w θ + 1 := by
  have h := D_recurrence 1 θ
  simp only [Int.reduceAdd, Int.reduceSub, D_zero hθ, D_one hθ] at h
  nlinarith

/-- The endpoint reciprocal Dirichlet average in `lem:averages`. -/
theorem average_D_neg_one_div_w {T : Finset ℝ} (hcard : 2 ≤ T.card)
    (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi) :
    average T (fun θ => D (-1) θ / w θ) = 0 := by
  calc
    average T (fun θ => D (-1) θ / w θ) =
        average T (fun θ => (-1) * (1 / w θ)) := by
      apply average_congr T
      intro θ hθ
      rw [D_neg_one (hT θ hθ)]
      ring
    _ = 0 := by rw [average_mul_left, average_inv_w hcard hT]; ring

/-- The endpoint reciprocal Fejér averages in `lem:averages`. -/
theorem average_F_one_div_w {T : Finset ℝ} (hcard : 2 ≤ T.card)
    (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi) :
    average T (fun θ => F 1 θ / w θ) = 0 := by
  calc
    average T (fun θ => F 1 θ / w θ) = average T (fun θ => 1 / w θ) := by
      apply average_congr T
      intro θ hθ
      rw [F_one (hT θ hθ)]
    _ = 0 := average_inv_w hcard hT

theorem average_F_neg_one_div_w {T : Finset ℝ} (hcard : 2 ≤ T.card)
    (hT : ∀ θ ∈ T, 0 < θ ∧ θ < Real.pi) :
    average T (fun θ => F (-1) θ / w θ) = 0 := by
  simpa only [F_neg] using average_F_one_div_w hcard hT

/-- The common three-term identity of `lem:trig(d)` for Chebyshev values. -/
theorem U_three_term (n : ℤ) (θ : ℝ) :
    (w θ - 1) * U n θ = U (n - 1) θ + U n θ + U (n + 1) θ := by
  have h := U_recurrence n θ
  nlinarith

theorem D_three_term (n : ℤ) (θ : ℝ) :
    (w θ - 1) * D n θ = D (n - 1) θ + D n θ + D (n + 1) θ := by
  have h := D_recurrence n θ
  nlinarith

theorem S_three_term (n : ℤ) {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    (w θ - 1) * S n θ = S (n - 1) θ + S n θ + S (n + 1) θ - 1 := by
  have h := S_recurrence n hθ
  nlinarith

theorem F_three_term (n : ℤ) {θ : ℝ} (hθ : 0 < θ ∧ θ < Real.pi) :
    (w θ - 1) * F n θ = F (n - 1) θ + F n θ + F (n + 1) θ - 2 := by
  have h := F_recurrence n hθ
  nlinarith

@[simp] theorem constantCoeff_delta (θ : ℝ) :
    PowerSeries.constantCoeff (delta θ : PowerSeries ℝ) = 1 := by simp [delta]

/-- The formal-series statements, with inverses justified by constant coefficient one. -/
theorem U_series (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi) :
    PowerSeries.mk (fun n : ℕ => U (n : ℤ) θ) =
      PowerSeries.X * (delta θ : PowerSeries ℝ)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [delta] :
    PowerSeries.constantCoeff (delta θ : PowerSeries ℝ) ≠ 0)).mpr (U_series_mul_delta θ hθ)

theorem D_series (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi) :
    PowerSeries.mk (fun n : ℕ => D (n : ℤ) θ) =
      (1 + PowerSeries.X) * (delta θ : PowerSeries ℝ)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [delta] :
    PowerSeries.constantCoeff (delta θ : PowerSeries ℝ) ≠ 0)).mpr (D_series_mul_delta θ hθ)

theorem S_series (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi) :
    PowerSeries.mk (fun n : ℕ => S (n : ℤ) θ) =
      PowerSeries.X * ((1 - PowerSeries.X) * (delta θ : PowerSeries ℝ))⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [delta] :
    PowerSeries.constantCoeff ((1 - PowerSeries.X) * (delta θ : PowerSeries ℝ)) ≠ 0)).mpr
      (S_series_mul_delta θ hθ)

theorem F_series (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi) :
    PowerSeries.mk (fun n : ℕ => F (n : ℤ) θ) =
      (PowerSeries.X * (1 + PowerSeries.X)) *
        ((1 - PowerSeries.X) * (delta θ : PowerSeries ℝ))⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [delta] :
    PowerSeries.constantCoeff ((1 - PowerSeries.X) * (delta θ : PowerSeries ℝ)) ≠ 0)).mpr
      (F_series_mul_delta θ hθ)

end HGM.Dwork
