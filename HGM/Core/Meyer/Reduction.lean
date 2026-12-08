import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Elementary reductions for Meyer's theorem

This file does not prove Meyer's theorem. It reduces the missing rational
arithmetic input to diagonal indefinite forms in exactly five variables.
The hypothesis of `isotropic_of_diagonal_five` is deliberately explicit.
-/

namespace HGM.Core.MeyerReduction

open LinearMap (BilinForm)
open Module
open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Evaluation of a symmetric-diagonal family needs only its off-diagonal
orthogonality; no number-theoretic isotropy theorem is involved. -/
theorem norm_sum_eq {ι : Type*} [Fintype ι] (Q : BilinForm ℚ V)
    (v : ι → V) (hv : Q.iIsOrtho v) (c : ι → ℚ) :
    Q (∑ i, c i • v i) (∑ i, c i • v i) =
      ∑ i, Q (v i) (v i) * c i ^ 2 := by
  classical
  simp only [BilinForm.sum_left, BilinForm.sum_right,
    BilinForm.smul_left, BilinForm.smul_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · ring
  · intro j hj hji
    rw [BilinForm.iIsOrtho_def.mp hv j i hji]
    ring
  · simp

/-- A proved special case: an orthogonal pair whose opposite norm ratio is
an explicit rational square already supplies isotropy. This does not cover
arbitrary indefinite forms. -/
theorem isotropic_of_opposite_square (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (v w : V) (c : ℚ) (hvv : Q v v ≠ 0) (hvw : Q v w = 0)
    (hzero : Q v v + c ^ 2 * Q w w = 0) :
    ∃ u : V, u ≠ 0 ∧ Q u u = 0 := by
  have hwv : Q w v = 0 := (hQ.eq w v).trans hvw
  refine ⟨v + c • w, ?_, ?_⟩
  · intro hu
    have h := congrArg (fun x => Q v x) hu
    apply hvv
    simpa [BilinForm.add_right, BilinForm.smul_right, hvw] using h
  · simp only [BilinForm.add_left, BilinForm.add_right,
      BilinForm.smul_left, BilinForm.smul_right, hvw, hwv]
    linear_combination hzero

/-- Diagonalization preserves each represented rational number. -/
theorem norm_eq_sum_basis {ι : Type*} [Fintype ι] (Q : BilinForm ℚ V)
    (b : Basis ι ℚ V) (hb : Q.iIsOrtho b) (x : V) :
    Q x x = ∑ i, Q (b i) (b i) * (b.repr x i) ^ 2 := by
  simpa only [b.sum_repr] using norm_sum_eq Q b hb (fun i => b.repr x i)

/-- A positive value forces a positive diagonal coefficient in every
orthogonal basis. -/
theorem exists_positive_diagonal {ι : Type*} [Fintype ι] (Q : BilinForm ℚ V)
    (b : Basis ι ℚ V) (hb : Q.iIsOrtho b) (hpos : ∃ x, 0 < Q x x) :
    ∃ i, 0 < Q (b i) (b i) := by
  obtain ⟨x, hx⟩ := hpos
  by_contra! h
  have hs : (∑ i, Q (b i) (b i) * (b.repr x i) ^ 2) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (h i) (sq_nonneg _)
  rw [← norm_eq_sum_basis Q b hb x] at hs
  exact (not_le_of_gt hx) hs

/-- A negative value likewise forces a negative diagonal coefficient. -/
theorem exists_negative_diagonal {ι : Type*} [Fintype ι] (Q : BilinForm ℚ V)
    (b : Basis ι ℚ V) (hb : Q.iIsOrtho b) (hneg : ∃ x, Q x x < 0) :
    ∃ i, Q (b i) (b i) < 0 := by
  obtain ⟨x, hx⟩ := hneg
  by_contra! h
  have hs : 0 ≤ (∑ i, Q (b i) (b i) * (b.repr x i) ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (h i) (sq_nonneg _)
  rw [← norm_eq_sum_basis Q b hb x] at hs
  exact (not_le_of_gt hx) hs

/-- Five orthogonal, non-null rational vectors with coefficients of both
signs can always be selected. The theorem proves only this linear-algebra
reduction, not the existence of a rational isotropic vector. -/
theorem exists_indefinite_five (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (hnd : Q.Nondegenerate) [FiniteDimensional ℚ V]
    (hdim : 5 ≤ Module.finrank ℚ V)
    (hpos : ∃ x : V, 0 < Q x x) (hneg : ∃ x : V, Q x x < 0) :
    ∃ v : Fin 5 → V, LinearIndependent ℚ v ∧ Q.iIsOrtho v ∧
      (∀ i, Q (v i) (v i) ≠ 0) ∧
      (∃ i, 0 < Q (v i) (v i)) ∧ (∃ i, Q (v i) (v i) < 0) := by
  classical
  letI : Invertible (2 : ℚ) := invertibleOfNonzero (by decide)
  obtain ⟨b, hb⟩ := BilinForm.exists_orthogonal_basis (BilinForm.isSymm_iff.mp hQ)
  obtain ⟨i, hi⟩ := exists_positive_diagonal Q b hb hpos
  obtain ⟨j, hj⟩ := exists_negative_diagonal Q b hb hneg
  have hcard : ({i, j} : Finset (Fin (Module.finrank ℚ V))).card ≤ 5 := by
    exact le_trans (Finset.card_le_two (a := i) (b := j)) (by decide)
  obtain ⟨s, hs, hscard⟩ := Finset.exists_superset_card_eq hcard (by simpa using hdim)
  let e : s ≃ Fin 5 := s.equivFinOfCardEq hscard
  let f : Fin 5 → Fin (Module.finrank ℚ V) := fun k => (e.symm k).val
  have hf : Function.Injective f := by
    intro k l hkl
    exact e.symm.injective (Subtype.ext hkl)
  have hvi : Q.iIsOrtho (fun k => b (f k)) :=
    BilinForm.iIsOrtho_def.mpr fun k l hkl => hb (fun h => hkl (hf h))
  refine ⟨fun k => b (f k), b.linearIndependent.comp f hf, hvi, ?_, ?_, ?_⟩
  · intro k
    exact hb.not_isOrtho_basis_self_of_separatingLeft hnd.1 (f k)
  · have his : i ∈ s := hs (by simp)
    refine ⟨e ⟨i, his⟩, ?_⟩
    simpa [f] using hi
  · have hjs : j ∈ s := hs (by simp)
    refine ⟨e ⟨j, hjs⟩, ?_⟩
    simpa [f] using hj

/-- Any rational zero of the diagonal restriction gives a nonzero rational
isotropic vector in the original space. -/
theorem isotropic_of_orthogonal_coordinates {ι : Type*} [Fintype ι]
    (Q : BilinForm ℚ V) (v : ι → V) (hli : LinearIndependent ℚ v)
    (hv : Q.iIsOrtho v) (z : ι → ℚ) (hz : z ≠ 0)
    (hzero : ∑ i, Q (v i) (v i) * z i ^ 2 = 0) :
    ∃ u : V, u ≠ 0 ∧ Q u u = 0 := by
  refine ⟨∑ i, z i • v i, ?_, (norm_sum_eq Q v hv z).trans hzero⟩
  intro hu
  apply hz
  funext i
  exact Fintype.linearIndependent_iff.mp hli z hu i

/-- Conditional reduction of the general rational statement to its genuine
arithmetic core: indefinite diagonal five-variable forms with nonzero
rational coefficients. The universal hypothesis remains unproved here. -/
theorem isotropic_of_diagonal_five
    (hfive : ∀ a : Fin 5 → ℚ, (∀ i, a i ≠ 0) →
      (∃ i, 0 < a i) → (∃ i, a i < 0) →
      ∃ z : Fin 5 → ℚ, z ≠ 0 ∧ ∑ i, a i * z i ^ 2 = 0)
    (Q : BilinForm ℚ V) (hQ : Q.IsSymm) (hnd : Q.Nondegenerate)
    [FiniteDimensional ℚ V] (hdim : 5 ≤ Module.finrank ℚ V)
    (hpos : ∃ x : V, 0 < Q x x) (hneg : ∃ x : V, Q x x < 0) :
    ∃ u : V, u ≠ 0 ∧ Q u u = 0 := by
  obtain ⟨v, hli, hv, hne, hp, hn⟩ := exists_indefinite_five Q hQ hnd hdim hpos hneg
  obtain ⟨z, hz, hzero⟩ := hfive (fun i => Q (v i) (v i)) hne hp hn
  exact isotropic_of_orthogonal_coordinates Q v hli hv z hz hzero


/-! ## Clearing rational coefficients to integer coefficients -/

/-- A finite rational family has a positive common denominator. -/
theorem finite_positive_common_denominator {ι : Type*} (s : Finset ι) (a : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ i ∈ s, ∃ z : ℤ, (m : ℚ) * a i = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨m, hm, hms⟩ := ih
    refine ⟨m * (a i).den, Nat.mul_pos hm (a i).pos, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with hji | hj
    · subst j
      refine ⟨(m : ℤ) * (a i).num, ?_⟩
      calc
        ((m * (a i).den : ℕ) : ℚ) * a i =
            (m : ℚ) * (a i * ((a i).den : ℚ)) := by push_cast; ring
        _ = (m : ℚ) * ((a i).num : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = ((m : ℤ) * (a i).num : ℤ) := by push_cast; rfl
    · obtain ⟨z, hz⟩ := hms j hj
      refine ⟨((a i).den : ℤ) * z, ?_⟩
      calc
        ((m * (a i).den : ℕ) : ℚ) * a j =
            ((a i).den : ℚ) * ((m : ℚ) * a j) := by push_cast; ring
        _ = ((a i).den : ℚ) * (z : ℚ) := by rw [hz]
        _ = (((a i).den : ℤ) * z : ℤ) := by push_cast; rfl

/-- It suffices to prove the arithmetic five-variable statement with integer
coefficients and an integer nonzero solution. No such statement is proved in
this module. -/
theorem diagonal_five_of_integer_five
    (hfive : ∀ a : Fin 5 → ℤ, (∀ i, a i ≠ 0) →
      (∃ i, 0 < a i) → (∃ i, a i < 0) →
      ∃ z : Fin 5 → ℤ, z ≠ 0 ∧ ∑ i, a i * z i ^ 2 = 0)
    (a : Fin 5 → ℚ) (hne : ∀ i, a i ≠ 0)
    (hpos : ∃ i, 0 < a i) (hneg : ∃ i, a i < 0) :
    ∃ z : Fin 5 → ℚ, z ≠ 0 ∧ ∑ i, a i * z i ^ 2 = 0 := by
  obtain ⟨m, hm, hden⟩ := finite_positive_common_denominator Finset.univ a
  choose A hA using fun i => hden i (Finset.mem_univ i)
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have hAne : ∀ i, A i ≠ 0 := by
    intro i hi
    have hmul : (m : ℚ) * a i = 0 := by simpa [hi] using hA i
    exact (mul_ne_zero hmQ.ne' (hne i)) hmul
  have hApos : ∃ i, 0 < A i := by
    obtain ⟨i, hi⟩ := hpos
    refine ⟨i, ?_⟩
    have h : (0 : ℚ) < (A i : ℚ) := by rw [← hA i]; exact mul_pos hmQ hi
    exact_mod_cast h
  have hAneg : ∃ i, A i < 0 := by
    obtain ⟨i, hi⟩ := hneg
    refine ⟨i, ?_⟩
    have h : (A i : ℚ) < 0 := by rw [← hA i]; exact mul_neg_of_pos_of_neg hmQ hi
    exact_mod_cast h
  obtain ⟨z, hz, hzero⟩ := hfive A hAne hApos hAneg
  refine ⟨fun i => (z i : ℚ), ?_, ?_⟩
  · intro h
    apply hz
    funext i
    change z i = 0
    have hi : (z i : ℚ) = 0 := by simpa using congrFun h i
    exact_mod_cast hi
  · have hzeroQ : (∑ i, (A i : ℚ) * (z i : ℚ) ^ 2) = 0 := by exact_mod_cast hzero
    have hmul : (m : ℚ) * (∑ i, a i * (z i : ℚ) ^ 2) = 0 := by
      rw [Finset.mul_sum]
      simpa only [← mul_assoc, hA] using hzeroQ
    exact (mul_eq_zero.mp hmul).resolve_left hmQ.ne'

/-- A complete proof of the explicitly stated integer diagonal input would
supply the general rational result needed by the manuscript. -/
theorem isotropic_of_integer_five
    (hfive : ∀ a : Fin 5 → ℤ, (∀ i, a i ≠ 0) →
      (∃ i, 0 < a i) → (∃ i, a i < 0) →
      ∃ z : Fin 5 → ℤ, z ≠ 0 ∧ ∑ i, a i * z i ^ 2 = 0)
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Q : LinearMap.BilinForm ℚ V) (hQ : Q.IsSymm) (hnd : Q.Nondegenerate)
    [FiniteDimensional ℚ V] (hdim : 5 ≤ Module.finrank ℚ V)
    (hpos : ∃ x : V, 0 < Q x x) (hneg : ∃ x : V, Q x x < 0) :
    ∃ u : V, u ≠ 0 ∧ Q u u = 0 :=
  isotropic_of_diagonal_five (diagonal_five_of_integer_five hfive) Q hQ hnd hdim hpos hneg

end HGM.Core.MeyerReduction
