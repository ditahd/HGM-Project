import HGM.Core.Reversible.Sequence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Eval.SMul

noncomputable section

namespace HGM.Sequence

open Finset

variable {R : Type*} [CommRing R]

/-- Coefficients of the product of the denominator and the positive part. -/
def convolution (Δ a : ℕ → R) (j : ℕ) : R :=
  ∑ i ∈ range (j + 1), Δ (j - i) * a i

lemma convolution_eq (Δ a : ℕ → R) (h0 : Δ 0 = 1) (j : ℕ) :
    convolution Δ a j = (∑ i ∈ range j, Δ (j - i) * a i) + a j := by
  simp [convolution, sum_range_succ, h0]

/-- Recursive inverse of the unit triangular convolution transform. -/
def solveConvolution (Δ v : ℕ → R) : ℕ → R
  | j => v j - ∑ i : Fin j, Δ (j - i) * solveConvolution Δ v i
termination_by j => j

lemma solveConvolution_spec (Δ v : ℕ → R) (h0 : Δ 0 = 1) (j : ℕ) :
    convolution Δ (solveConvolution Δ v) j = v j := by
  rw [convolution_eq Δ _ h0, solveConvolution]
  have hs : (∑ i : Fin j, Δ (j - i) * solveConvolution Δ v i) =
      ∑ i ∈ range j, Δ (j - i) * solveConvolution Δ v i :=
    Fin.sum_univ_eq_sum_range (fun i => Δ (j-i) * solveConvolution Δ v i) j
  rw [hs]
  abel

/-- The finite triangular transformation from initial terms to numerator coefficients. -/
def initialNumerator (d : ℕ) (Δ : ℕ → R) : (Fin d → R) →ₗ[R] (Fin d → R) where
  toFun a j := convolution Δ (fun i => if hi : i < d then a ⟨i, hi⟩ else 0) j
  map_add' a b := by
    ext j
    simp only [convolution, Pi.add_apply]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> simp [mul_add]
  map_smul' r a := by
    ext j
    simp only [convolution, Pi.smul_apply, smul_eq_mul]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> simp only [RingHom.id_apply] <;> ring

lemma convolution_congr (Δ a b : ℕ → R) (j : ℕ)
    (h : ∀ i ≤ j, a i = b i) : convolution Δ a j = convolution Δ b j := by
  apply sum_congr rfl
  intro i hi
  rw [h i (by have := mem_range.mp hi; omega)]

lemma initialNumerator_nat (d : ℕ) (Δ : ℕ → R) (a : ℕ → R) (j : Fin d) :
    initialNumerator d Δ (fun i => a i) j = convolution Δ a j := by
  apply convolution_congr
  intro i hi
  simp only [dif_pos (show i < d by omega)]

lemma initialNumerator_injective (d : ℕ) (Δ : ℕ → R) (h0 : Δ 0 = 1) :
    Function.Injective (initialNumerator d Δ) := by
  intro a b hab
  have heq : ∀ j, ∀ hj : j < d, a ⟨j, hj⟩ = b ⟨j, hj⟩ := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hh := congrFun hab ⟨j, hj⟩
      change convolution Δ _ j = convolution Δ _ j at hh
      rw [convolution_eq Δ _ h0, convolution_eq Δ _ h0] at hh
      have hs : (∑ i ∈ range j, Δ (j-i) * (if hi : i < d then a ⟨i, hi⟩ else 0)) =
          ∑ i ∈ range j, Δ (j-i) * (if hi : i < d then b ⟨i, hi⟩ else 0) := by
        apply sum_congr rfl
        intro i hi
        have hij := mem_range.mp hi
        simp only [dif_pos (show i < d by omega), ih i hij]
      rw [hs] at hh
      simpa only [dif_pos hj] using add_left_cancel hh
  ext j
  exact heq j j.is_lt

lemma initialNumerator_surjective (d : ℕ) (Δ : ℕ → R) (h0 : Δ 0 = 1) :
    Function.Surjective (initialNumerator d Δ) := by
  intro v
  let w : ℕ → R := fun i => if hi : i < d then v ⟨i, hi⟩ else 0
  refine ⟨fun i => solveConvolution Δ w i, ?_⟩
  ext j
  rw [initialNumerator_nat, solveConvolution_spec Δ w h0]
  simp [w]

/-- The manuscript's unit triangular change of initial coordinates. -/
def initialNumeratorEquiv (d : ℕ) (Δ : ℕ → R) (h0 : Δ 0 = 1) :
    (Fin d → R) ≃ₗ[R] (Fin d → R) :=
  LinearEquiv.ofBijective (initialNumerator d Δ)
    ⟨initialNumerator_injective d Δ h0, initialNumerator_surjective d Δ h0⟩

lemma convolution_reflect (Δ a : ℕ → R) (j : ℕ) :
    convolution Δ a j = ∑ i ∈ range (j+1), Δ i * a (j-i) := by
  rw [convolution, ← sum_range_reflect (fun i => Δ i * a (j-i)) (j+1)]
  apply sum_congr rfl
  intro i hi
  have hij : i ≤ j := by have := mem_range.mp hi; omega
  simp [Nat.sub_sub_self hij]

/-- Reversal of the numerator, directly from the bilateral recurrence. -/
lemma convolution_reversal (d : ℕ) (Δ : ℕ → R) (ν : R)
    (hν : ν * ν = 1)
    (hrec : ∀ i ≤ d, Δ (d-i) = ν * Δ i)
    (a : ℤ → R) (ha : ∀ n, ∑ i ∈ range (d+1), Δ i * a (n-i) = 0)
    (j : ℕ) (hj : j < d) :
    convolution Δ (fun k => -a (-1-k)) j =
      ν * convolution Δ (fun k => a k) (d-1-j) := by
  let n := d-1-j
  have hnj : n+j+1=d := by dsimp [n]; omega
  have hr := ha (n : ℤ)
  rw [show d+1=(n+1)+(j+1) by omega, sum_range_add] at hr
  have hfirst : (∑ i ∈ range (n+1), Δ i * a ((n:ℤ)-i)) =
      convolution Δ (fun k => a k) n := by
    rw [convolution_reflect]
    apply sum_congr rfl
    intro i hi
    have hin : i ≤ n := by have := mem_range.mp hi; omega
    rw [Nat.cast_sub hin]
  have htail : (∑ k ∈ range (j+1), Δ (n+1+k) * a ((n:ℤ)-(n+1+k))) =
      -(ν * convolution Δ (fun k => -a (-1-k)) j) := by
    rw [convolution, mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    have hkj : k ≤ j := by have := mem_range.mp hk; omega
    have hik : j-k ≤ d := by omega
    have hc : Δ (n+1+k) = ν * Δ (j-k) := by
      rw [show n+1+k=d-(j-k) by omega]
      exact hrec _ hik
    rw [hc]
    have hi : (n:ℤ)-(n+1+k) = -1-k := by omega
    rw [hi]
    ring
  rw [hfirst] at hr
  simp only [Nat.cast_add, Nat.cast_one] at hr
  rw [htail] at hr
  have heq : convolution Δ (fun k => a k) n =
      ν * convolution Δ (fun k => -a (-1-k)) j := by
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hr)
  rw [heq, ← mul_assoc, hν, one_mul]

/-- Initial coordinates without any normalization assumptions. -/
def initialValues (d : ℕ) (Δ : ℕ → R) : space d Δ →ₗ[R] (Fin d → R) where
  toFun a i := a i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The generating polynomial with the fixed denominator, without cancelling factors. -/
def numerator (d : ℕ) (Δ : ℕ → R) : space d Δ →ₗ[R] Polynomial.degreeLT R d :=
  (Polynomial.degreeLTEquiv R d).symm.toLinearMap.comp
    ((initialNumerator d Δ).comp (initialValues d Δ))

/-- The generating-polynomial isomorphism in `lem:seq`. -/
def numeratorEquiv (d : ℕ) (Δ : ℕ → R) (hpos : 0 < d) (h0 : Δ 0 = 1)
    (u : Rˣ) (hd : Δ d = u) : space d Δ ≃ₗ[R] Polynomial.degreeLT R d :=
  ((initialEquiv d Δ hpos h0 u hd).trans (initialNumeratorEquiv d Δ h0)).trans
    (Polynomial.degreeLTEquiv R d).symm

@[simp] theorem numeratorEquiv_apply (d : ℕ) (Δ : ℕ → R) (hpos : 0 < d)
    (h0 : Δ 0 = 1) (u : Rˣ) (hd : Δ d = u) (a : space d Δ) :
    numeratorEquiv d Δ hpos h0 u hd a = numerator d Δ a := by
  have hi : initialEquiv d Δ hpos h0 u hd a = initialValues d Δ a := by
    ext i
    simp [initialValues]
  apply (Polynomial.degreeLTEquiv R d).injective
  simp [numeratorEquiv, numerator, initialNumeratorEquiv, hi]

lemma numerator_coeff (d : ℕ) (Δ : ℕ → R) (a : space d Δ) (j : ℕ) (hj : j < d) :
    ((numerator d Δ a : Polynomial.degreeLT R d) : Polynomial R).coeff j =
      convolution Δ (fun k => a k) j := by
  have h := (Polynomial.degreeLTEquiv R d).apply_symm_apply
    (initialNumerator d Δ (initialValues d Δ a))
  have hh := congrFun h ⟨j, hj⟩
  change ((numerator d Δ a : Polynomial.degreeLT R d) : Polynomial R).coeff j = _ at hh
  change ((numerator d Δ a : Polynomial.degreeLT R d) : Polynomial R).coeff j =
    initialNumerator d Δ (fun i => a i) ⟨j, hj⟩ at hh
  exact hh.trans (initialNumerator_nat d Δ (fun k : ℕ => a (k : ℤ)) ⟨j, hj⟩)

lemma numerator_coeff_eq_zero (d : ℕ) (Δ : ℕ → R) (a : space d Δ)
    (j : ℕ) (hj : d ≤ j) :
    ((numerator d Δ a : Polynomial.degreeLT R d) : Polynomial R).coeff j = 0 := by
  exact (Polynomial.degree_lt_iff_coeff_zero _ _).mp
    (Polynomial.mem_degreeLT.mp (numerator d Δ a).property) j hj

lemma numerator_eval_zero (d : ℕ) (Δ : ℕ → R) (hpos : 0 < d) (h0 : Δ 0 = 1)
    (a : space d Δ) :
    ((numerator d Δ a : Polynomial.degreeLT R d) : Polynomial R).eval 0 = c a := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, numerator_coeff d Δ a 0 hpos]
  simp [convolution, h0, c]

/-- Signed reversal acts on generating polynomials by finite coefficient reversal. -/
lemma numerator_reversal (d : ℕ) (Δ : ℕ → R) (hpos : 0 < d) (ν : R)
    (hν : ν * ν = 1) (hrec : ∀ i ≤ d, Δ (d-i) = ν * Δ i)
    (a : space d Δ) :
    ((numerator d Δ (reversal d Δ ν hrec a) : Polynomial.degreeLT R d) : Polynomial R) =
      Polynomial.C ν * Polynomial.reflect (d-1)
        ((numerator d Δ a : Polynomial.degreeLT R d) : Polynomial R) := by
  ext j
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_reflect]
  by_cases hj : j < d
  · rw [Polynomial.revAt_le (by omega), numerator_coeff d Δ _ j hj,
      numerator_coeff d Δ a (d-1-j) (by omega)]
    change convolution Δ (fun k => -a (-1-k)) j = _
    exact convolution_reversal d Δ ν hν hrec a a.property j hj
  · have hjd : d ≤ j := by omega
    rw [Polynomial.revAt_eq_self_of_lt (by omega),
      numerator_coeff_eq_zero d Δ _ j hjd, numerator_coeff_eq_zero d Δ a j hjd, mul_zero]

lemma numerator_h (d : ℕ) (Δ : ℕ → R) (hpos : 0 < d) (h0 : Δ 0 = 1)
    (ν : R) (hν : ν * ν = 1) (hrec : ∀ i ≤ d, Δ (d-i) = ν * Δ i)
    (a : space d Δ) :
    h a = -ν * ((numerator d Δ a : Polynomial.degreeLT R d) : Polynomial R).coeff (d-1) := by
  have hh := congrArg (fun p : Polynomial R => p.coeff 0)
    (numerator_reversal d Δ hpos ν hν hrec a)
  dsimp only at hh
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_reflect,
    Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero,
    Polynomial.coeff_zero_eq_eval_zero, numerator_eval_zero d Δ hpos h0] at hh
  have hc : c (reversal d Δ ν hrec a) = -h a := by simp [c, h]
  rw [hc] at hh
  have hh' := congrArg Neg.neg hh
  simpa using hh'

/-- Evaluation of the fixed generating polynomial, as a linear observation. -/
def numeratorEval (d : ℕ) (Δ : ℕ → R) (t : R) : space d Δ →ₗ[R] R :=
  (Polynomial.leval t).comp ((Polynomial.degreeLT R d).subtype.comp (numerator d Δ))

@[simp] lemma numeratorEval_apply (d : ℕ) (Δ : ℕ → R) (t : R) (a : space d Δ) :
    numeratorEval d Δ t a =
      ((numerator d Δ a : Polynomial.degreeLT R d) : Polynomial R).eval t := rfl

section ScalarExtension

variable {S : Type*} [CommRing S]

/-- Numerator coordinates commute with extension of the coefficient ring. -/
lemma numerator_mapCoefficients (φ : R →+* S) (d : ℕ) (Δ : ℕ → R)
    (a : space d Δ) :
    ((numerator d (φ ∘ Δ) (mapCoefficients φ d Δ a) : Polynomial.degreeLT S d) : Polynomial S) =
      Polynomial.map φ ((numerator d Δ a : Polynomial.degreeLT R d) : Polynomial R) := by
  ext j
  rw [Polynomial.coeff_map]
  by_cases hj : j < d
  · rw [numerator_coeff d (φ ∘ Δ) _ j hj, numerator_coeff d Δ a j hj]
    simp [convolution, map_sum, map_mul]
  · rw [numerator_coeff_eq_zero d (φ ∘ Δ) _ j (by omega),
      numerator_coeff_eq_zero d Δ a j (by omega), map_zero]

/-- A numerator over the smaller coefficient ring lifts the entire bilateral
sequence, since both triangular coordinate transformations are invertible. -/
lemma exists_preimage_of_numerator (φ : R →+* S) (d : ℕ) (Δ : ℕ → R)
    (hpos : 0 < d) (h0 : Δ 0 = 1) (u : Rˣ) (hd : Δ d = u)
    (a : space d (φ ∘ Δ)) (P : Polynomial.degreeLT R d)
    (hP : ((numerator d (φ ∘ Δ) a : Polynomial.degreeLT S d) : Polynomial S) =
      Polynomial.map φ (P : Polynomial R)) :
    ∃ b : space d Δ, mapCoefficients φ d Δ b = a := by
  let b := (numeratorEquiv d Δ hpos h0 u hd).symm P
  have hb : numerator d Δ b = P := by
    rw [← numeratorEquiv_apply d Δ hpos h0 u hd]
    exact (numeratorEquiv d Δ hpos h0 u hd).apply_symm_apply P
  have h0' : (φ ∘ Δ) 0 = 1 := by simp [h0]
  have hd' : (φ ∘ Δ) d = ((Units.map φ.toMonoidHom u : Sˣ) : S) := by simp [hd]
  refine ⟨b, ?_⟩
  apply (numeratorEquiv d (φ ∘ Δ) hpos h0' (Units.map φ.toMonoidHom u) hd').injective
  rw [numeratorEquiv_apply, numeratorEquiv_apply]
  apply Subtype.ext
  rw [numerator_mapCoefficients, hb, hP]

end ScalarExtension

end HGM.Sequence
