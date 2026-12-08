import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Nonzero common represented values for diagonal forms

A nondegenerate isotropic diagonal form in characteristic different from two
represents every scalar.  Consequently a nonzero zero of a difference of two
nondegenerate diagonal forms supplies a nonzero value represented by both.
These statements are algebraic and assert no local-to-global principle.
-/

namespace HGM.Core.Meyer

open scoped BigOperators

variable {K : Type*} [Field K]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Evaluation of a finite diagonal quadratic form. -/
def diagonal (a x : ι → K) : K := ∑ i, a i * x i ^ 2

/-- A nonzero vector of norm zero. -/
def Isotropic (a : ι → K) : Prop := ∃ x, x ≠ 0 ∧ diagonal a x = 0

/-- An actual value of the diagonal form. -/
def Represents (a : ι → K) (t : K) : Prop := ∃ x, diagonal a x = t

theorem diagonal_zero (a : ι → K) : diagonal a 0 = 0 := by
  simp [diagonal]

theorem diagonal_add_smul (a x y : ι → K) (c : K) :
    diagonal a (x + c • y) = diagonal a x +
      2 * c * (∑ i, a i * x i * y i) + c ^ 2 * diagonal a y := by
  classical
  calc
    diagonal a (x + c • y) =
        ∑ i, (a i * x i ^ 2 + 2 * c * (a i * x i * y i) +
          c ^ 2 * (a i * y i ^ 2)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    _ = _ := by simp [diagonal, Finset.sum_add_distrib, Finset.mul_sum]

theorem diagonal_single [DecidableEq ι] (a : ι → K) (i : ι) :
    diagonal a (Pi.single i 1) = a i := by
  classical
  simp [diagonal, Pi.single_apply]

/-- An isotropic nondegenerate diagonal form represents every scalar. -/
theorem represents_of_isotropic [NeZero (2 : K)] (a : ι → K)
    (ha : ∀ i, a i ≠ 0) (hiso : Isotropic a) (t : K) : Represents a t := by
  classical
  obtain ⟨x, hx, hzero⟩ := hiso
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let c : K := (t - a i) / (2 * a i * x i)
  refine ⟨Pi.single i 1 + c • x, ?_⟩
  rw [diagonal_add_smul, diagonal_single, hzero, mul_zero, add_zero]
  have hcross : (∑ j, a j * (Pi.single i (1 : K) : ι → K) j * x j) = a i * x i := by
    simp [Pi.single_apply]
  rw [hcross]
  dsimp only [c]
  field_simp [ha i, hi, NeZero.ne (2 : K)]
  ring

/-- A coordinate with a nonzero coefficient supplies a nonzero represented
value, regardless of isotropy. -/
theorem exists_nonzero_represented [Nonempty ι] (a : ι → K)
    (ha : ∀ i, a i ≠ 0) : ∃ t, t ≠ 0 ∧ Represents a t := by
  classical
  let i : ι := Classical.choice inferInstance
  exact ⟨a i, ha i, Pi.single i 1, diagonal_single a i⟩

/-- Difference of diagonal forms, with disjoint coordinate types. -/
def difference (a : ι → K) (b : κ → K) : ι ⊕ κ → K :=
  Sum.elim a (fun j => -b j)

theorem diagonal_difference (a : ι → K) (b : κ → K) (x : ι ⊕ κ → K) :
    diagonal (difference a b) x =
      diagonal a (fun i => x (.inl i)) - diagonal b (fun j => x (.inr j)) := by
  simp [diagonal, difference, Fintype.sum_sum_type, sub_eq_add_neg,
    Finset.sum_neg_distrib]

/-- A nonzero common value gives a nonzero zero of the difference. -/
theorem isotropic_difference_of_common (a : ι → K) (b : κ → K) (t : K)
    (ht : t ≠ 0) (ha : Represents a t) (hb : Represents b t) :
    Isotropic (difference a b) := by
  classical
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  refine ⟨Sum.elim x y, ?_, ?_⟩
  · intro h
    have hleft : x = 0 := funext fun i => congrFun h (.inl i)
    apply ht
    rw [hleft, diagonal_zero] at hx
    exact hx.symm
  · rw [diagonal_difference]
    change diagonal a x - diagonal b y = 0
    rw [hx, hy, sub_self]

/-- Local isotropy of a difference can always be witnessed by a nonzero
common represented value; a zero common value is removed using universality
of whichever nonzero component is isotropic. -/
theorem exists_nonzero_common_of_isotropic_difference [NeZero (2 : K)]
    [Nonempty ι] [Nonempty κ] (a : ι → K) (b : κ → K)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (hiso : Isotropic (difference a b)) :
    ∃ t, t ≠ 0 ∧ Represents a t ∧ Represents b t := by
  classical
  obtain ⟨x, hx, hzero⟩ := hiso
  rw [diagonal_difference, sub_eq_zero] at hzero
  by_cases ht : diagonal a (fun i => x (.inl i)) = 0
  · have hright : diagonal b (fun j => x (.inr j)) = 0 := hzero.symm.trans ht
    by_cases hleft : (fun i => x (.inl i)) = 0
    · have hrightne : (fun j => x (.inr j)) ≠ 0 := by
        intro h
        apply hx
        funext i
        cases i with
        | inl i => exact congrFun hleft i
        | inr j => exact congrFun h j
      obtain ⟨t, htn, hta⟩ := exists_nonzero_represented a ha
      exact ⟨t, htn, hta, represents_of_isotropic b hb ⟨_, hrightne, hright⟩ t⟩
    · obtain ⟨t, htn, htb⟩ := exists_nonzero_represented b hb
      exact ⟨t, htn, represents_of_isotropic a ha ⟨_, hleft, ht⟩ t, htb⟩
  · exact ⟨_, ht, ⟨_, rfl⟩, ⟨_, hzero.symm⟩⟩

end HGM.Core.Meyer
