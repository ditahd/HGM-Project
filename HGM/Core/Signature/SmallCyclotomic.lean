import HGM.Core.Signature.CyclotomicCore
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.IntervalCases

/-! Exhaustive degree-two and squarefree degree-four integral unit-circle
defects, used in `ex:two-endpoints`. The bound on cyclotomic orders is proved
from prime-power totient divisibility before the finite divisor calculation. -/

noncomputable section

namespace HGM.SmallCyclotomic

open Polynomial HGM.CyclotomicCore HGM.UnitCircle

private lemma factorization_le_of_totient_pow_gt {n p k : ℕ} (hn : 0 < n)
    (hφ : n.totient ≤ 4) (hp : p.Prime) (hpow : 4 < (p ^ (k + 1)).totient) :
    n.factorization p ≤ k := by
  by_contra hnot
  have hd : p ^ (k + 1) ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)
  have hh := Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd hd)
  omega

/-- A proved global order bound: every positive integer with totient at most
four divides `120=2³·3·5`. This is not an assumed finite search cutoff. -/
theorem dvd_120_of_totient_le_four {n : ℕ} (hn : 0 < n) (hφ : n.totient ≤ 4) : n ∣ 120 := by
  have hb2 : n.factorization 2 ≤ 3 :=
    factorization_le_of_totient_pow_gt hn hφ Nat.prime_two (by decide)
  have hb3 : n.factorization 3 ≤ 1 :=
    factorization_le_of_totient_pow_gt hn hφ (by decide : Nat.Prime 3) (by decide)
  have hb5 : n.factorization 5 ≤ 1 :=
    factorization_le_of_totient_pow_gt hn hφ (by decide : Nat.Prime 5) (by decide)
  apply (Nat.factorization_le_iff_dvd hn.ne' (by decide : 120 ≠ 0)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hpn : p ∣ n
    · have hh := Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd hpn)
      rw [Nat.totient_prime hp] at hh
      have hple : p ≤ 5 := by omega
      have hpc : p = 2 ∨ p = 3 ∨ p = 5 := by
        interval_cases p
        all_goals first | decide | norm_num at hp
      rcases hpc with rfl | rfl | rfl
      · exact hb2.trans ((Nat.prime_two.pow_dvd_iff_le_factorization (by decide : 120 ≠ 0)).mp
          (by decide : 2 ^ 3 ∣ 120))
      · exact hb3.trans (((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization
          (by decide : 120 ≠ 0)).mp (by decide : 3 ^ 1 ∣ 120))
      · exact hb5.trans (((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization
          (by decide : 120 ≠ 0)).mp (by decide : 5 ^ 1 ∣ 120))
    · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    exact Nat.zero_le _

/-- The complete list of possible cyclotomic orders in degree at most four. -/
theorem orders_of_totient_le_four {m : ℕ} (hm : 3 ≤ m) (hφ : m.totient ≤ 4) :
    m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 8 ∨ m = 10 ∨ m = 12 := by
  have hd := dvd_120_of_totient_le_four (by omega : 0 < m) hφ
  have hmem : m ∈ (120 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hd, by decide⟩
  have hds : (120 : ℕ).divisors = {1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120} := by
    decide
  rw [hds] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    revert hm hφ
    decide

lemma orders_of_totient_eq_two {m : ℕ} (hm : 3 ≤ m) (hφ : m.totient = 2) :
    m = 3 ∨ m = 4 ∨ m = 6 := by
  rcases orders_of_totient_le_four hm (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    revert hφ
    decide

lemma orders_of_totient_eq_four {m : ℕ} (hm : 3 ≤ m) (hφ : m.totient = 4) :
    m = 5 ∨ m = 8 ∨ m = 10 ∨ m = 12 := by
  rcases orders_of_totient_le_four hm (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    revert hφ
    decide

lemma two_le_totient {m : ℕ} (hm : 3 ≤ m) : 2 ≤ m.totient := by
  have hpos := Nat.totient_pos.mpr (by omega : 0 < m)
  obtain ⟨k, hk⟩ := Nat.totient_even (by omega : 2 < m)
  omega

lemma cyclotomic_list_monic (ms : List ℕ) : ((ms.map fun m => cyclotomic m ℝ).prod).Monic := by
  induction ms with
  | nil => exact monic_one
  | cons m ms ih => exact (cyclotomic.monic m ℝ).mul ih

lemma cyclotomic_list_natDegree (ms : List ℕ) :
    ((ms.map fun m => cyclotomic m ℝ).prod).natDegree = (ms.map Nat.totient).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    change (cyclotomic m ℝ * (ms.map fun m => cyclotomic m ℝ).prod).natDegree =
      m.totient + (ms.map Nat.totient).sum
    rw [natDegree_mul (cyclotomic_ne_zero m ℝ) (cyclotomic_list_monic ms).ne_zero,
      natDegree_cyclotomic, ih]

lemma cyclotomic_not_isUnit {m : ℕ} (hm : 3 ≤ m) : ¬ IsUnit (cyclotomic m ℝ) := by
  intro hu
  have he := (cyclotomic.monic m ℝ).eq_one_of_isUnit hu
  have hh := congrArg Polynomial.natDegree he
  rw [natDegree_cyclotomic, natDegree_one] at hh
  have := two_le_totient hm
  omega

/-- Every degree-two integral unit-circle core polynomial is one of the three listed
quadratic cyclotomic polynomials. -/
theorem degree_two (p : HGM.CorePoly) (hI : IntegralPolynomial p.poly)
    (hU : UnitCircleRoots p.poly) (hd : p.poly.natDegree = 2) :
    p.poly = cyclotomic 3 ℝ ∨ p.poly = cyclotomic 4 ℝ ∨ p.poly = cyclotomic 6 ℝ := by
  obtain ⟨ms, hms, hp⟩ := (integral_iff_cyclotomicProduct p hU).mp hI
  have hsum : (ms.map Nat.totient).sum = 2 := by
    rw [← cyclotomic_list_natDegree, ← hp, hd]
  cases ms with
  | nil => simp at hsum
  | cons m ms =>
    have hm := hms m (by simp)
    cases ms with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp
      rcases orders_of_totient_eq_two hm hsum with rfl | rfl | rfl <;> simp [hp]
    | cons n ns =>
      have hn := hms n (by simp)
      have hφm := two_le_totient hm
      have hφn := two_le_totient hn
      simp only [List.map_cons, List.sum_cons] at hsum
      omega

/-- Every squarefree degree-four integral unit-circle core polynomial is one of the
four degree-four cyclotomics or the three products of distinct quadratics. -/
theorem degree_four (p : HGM.CorePoly) (hI : IntegralPolynomial p.poly)
    (hU : UnitCircleRoots p.poly) (hSq : Squarefree p.poly) (hd : p.poly.natDegree = 4) :
    p.poly = cyclotomic 5 ℝ ∨ p.poly = cyclotomic 8 ℝ ∨
      p.poly = cyclotomic 10 ℝ ∨ p.poly = cyclotomic 12 ℝ ∨
      p.poly = cyclotomic 3 ℝ * cyclotomic 4 ℝ ∨
      p.poly = cyclotomic 3 ℝ * cyclotomic 6 ℝ ∨
      p.poly = cyclotomic 4 ℝ * cyclotomic 6 ℝ := by
  obtain ⟨ms, hms, hp⟩ := (integral_iff_cyclotomicProduct p hU).mp hI
  have hsum : (ms.map Nat.totient).sum = 4 := by
    rw [← cyclotomic_list_natDegree, ← hp, hd]
  cases ms with
  | nil => simp at hsum
  | cons m ms =>
    have hm := hms m (by simp)
    have hφm := two_le_totient hm
    cases ms with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp
      rcases orders_of_totient_eq_four hm hsum with rfl | rfl | rfl | rfl <;> simp [hp]
    | cons n ns =>
      have hn := hms n (by simp)
      have hφn := two_le_totient hn
      cases ns with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp
        have hmn : m ≠ n := by
          intro heq
          apply cyclotomic_not_isUnit hm
          apply hSq (cyclotomic m ℝ)
          simpa only [hp, heq] using (dvd_refl (cyclotomic n ℝ * cyclotomic n ℝ))
        have hmt : m.totient = 2 := by omega
        have hnt : n.totient = 2 := by omega
        rcases orders_of_totient_eq_two hm hmt with rfl | rfl | rfl <;>
          rcases orders_of_totient_eq_two hn hnt with rfl | rfl | rfl
        all_goals try { exact False.elim (hmn rfl) }
        all_goals simp [hp, mul_comm]
      | cons k ks =>
        have hk := hms k (by simp)
        have hφk := two_le_totient hk
        simp only [List.map_cons, List.sum_cons] at hsum
        omega

end HGM.SmallCyclotomic
