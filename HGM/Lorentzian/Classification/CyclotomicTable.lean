import HGM.Lorentzian.Vertical.OrbitBridge

/-!
# Exact `List ℤ` Polynomial Kernel and Cyclotomic Table for Part II

Provides a fast kernel-decidable integer polynomial engine (`polyOfList`, `listMul`, `listSub`,
`listCompNeg`, `listEq`) and exact `Polynomial.cyclotomic m ℤ = polyOfList (cycList m)` identities
for all 32 cyclotomic orders occurring across the 387 canonical Lorentzian classes in odd degrees
`5 ≤ n ≤ 17`, enabling one-line `decide +kernel` proofs of `T.delta`, `-T.f(-X)`, separator
identities, and cusp-quotient polynomial identities.
-/

noncomputable section

open Polynomial
open HGM.Lorentzian.OrbitBridge

namespace HGM.Lorentzian.CyclotomicTable

/-! ### 1. Exact `List ℤ` polynomial kernel -/

/-- Interpret an ascending integer coefficient list `[a₀, a₁, ..., a_k]` in `ℤ[X]`. -/
def polyOfList : List ℤ → ℤ[X]
  | [] => 0
  | a :: as => C a + X * polyOfList as

def listAdd : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: listAdd as bs

def listNeg (as : List ℤ) : List ℤ := as.map (- ·)

def listSub (as bs : List ℤ) : List ℤ := listAdd as (listNeg bs)

def listScale (c : ℤ) (as : List ℤ) : List ℤ := as.map (c * ·)

def listMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => listAdd (listScale a bs) (0 :: listMul as bs)

def listPow (as : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => listMul as (listPow as k)

def listProd : List (List ℤ) → List ℤ
  | [] => [1]
  | p :: ps => listMul p (listProd ps)

def listCompNegAux : Bool → List ℤ → List ℤ
  | _, [] => []
  | false, a :: as => a :: listCompNegAux true as
  | true, a :: as => (-a) :: listCompNegAux false as

def listCompNeg (as : List ℤ) : List ℤ := listCompNegAux false as

def listIsZero (as : List ℤ) : Bool := as.all (· == 0)

def listEq (as bs : List ℤ) : Bool := listIsZero (listSub as bs)

def listEval : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a :: as, x => a + x * listEval as x

def xPowSubOne (m : ℕ) : List ℤ :=
  match m with
  | 0 => []
  | k + 1 => (-1 : ℤ) :: (List.replicate k (0 : ℤ) ++ [1])

def listCoeff : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, k + 1 => listCoeff as k

theorem polyOfList_listAdd (as bs : List ℤ) :
    polyOfList (listAdd as bs) = polyOfList as + polyOfList bs := by
  induction as generalizing bs with
  | nil => simp [listAdd, polyOfList]
  | cons a as ih =>
    cases bs with
    | nil => simp [listAdd, polyOfList]
    | cons b bs =>
      simp only [listAdd, polyOfList, ih, map_add]
      ring

theorem polyOfList_listNeg (as : List ℤ) :
    polyOfList (listNeg as) = -polyOfList as := by
  induction as with
  | nil => simp [listNeg, polyOfList]
  | cons a as ih =>
    simp only [listNeg, List.map_cons, polyOfList, map_neg]
    change -C a + X * polyOfList (listNeg as) = -(C a + X * polyOfList as)
    rw [ih]; ring

theorem polyOfList_listSub (as bs : List ℤ) :
    polyOfList (listSub as bs) = polyOfList as - polyOfList bs := by
  simp only [listSub, polyOfList_listAdd, polyOfList_listNeg, sub_eq_add_neg]

theorem polyOfList_listScale (c : ℤ) (as : List ℤ) :
    polyOfList (listScale c as) = C c * polyOfList as := by
  induction as with
  | nil => simp [listScale, polyOfList]
  | cons a as ih =>
    simp only [listScale, List.map_cons, polyOfList, map_mul]
    change C c * C a + X * polyOfList (listScale c as) = C c * (C a + X * polyOfList as)
    rw [ih]; ring

theorem polyOfList_listMul (as bs : List ℤ) :
    polyOfList (listMul as bs) = polyOfList as * polyOfList bs := by
  induction as with
  | nil => simp [listMul, polyOfList]
  | cons a as ih =>
    simp only [listMul, polyOfList_listAdd, polyOfList_listScale, polyOfList, ih, map_zero,
      zero_add]
    ring

theorem polyOfList_listPow (as : List ℤ) (k : ℕ) :
    polyOfList (listPow as k) = (polyOfList as) ^ k := by
  induction k with
  | zero => simp [listPow, polyOfList]
  | succ k ih =>
    simp only [listPow, polyOfList_listMul, ih, pow_succ']

theorem polyOfList_listProd (ps : List (List ℤ)) :
    polyOfList (listProd ps) = (ps.map polyOfList).prod := by
  induction ps with
  | nil => simp [listProd, polyOfList]
  | cons p ps ih =>
    simp only [listProd, List.map_cons, List.prod_cons, polyOfList_listMul, ih]

private theorem polyOfList_listCompNegAux (as : List ℤ) :
    polyOfList (listCompNegAux false as) = (polyOfList as).comp (-X) ∧
    polyOfList (listCompNegAux true as) = -((polyOfList as).comp (-X)) := by
  induction as with
  | nil => simp [listCompNegAux, polyOfList]
  | cons a as ih =>
    constructor
    · simp only [listCompNegAux, polyOfList, ih.2, Polynomial.add_comp, Polynomial.C_comp,
        Polynomial.mul_comp, Polynomial.X_comp]
      ring
    · simp only [listCompNegAux, polyOfList, ih.1, Polynomial.add_comp, Polynomial.C_comp,
        Polynomial.mul_comp, Polynomial.X_comp, map_neg]
      ring

theorem polyOfList_listCompNeg (as : List ℤ) :
    polyOfList (listCompNeg as) = (polyOfList as).comp (-X) :=
  (polyOfList_listCompNegAux as).1

theorem polyOfList_eq_zero_of_isZero {as : List ℤ} (h : listIsZero as = true) :
    polyOfList as = 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [listIsZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [polyOfList, h.1, map_zero, zero_add, ih h.2, mul_zero]

theorem polyOfList_eq_of_listEq {as bs : List ℤ} (h : listEq as bs = true) :
    polyOfList as = polyOfList bs := by
  have h0 : polyOfList as - polyOfList bs = 0 := by
    rw [← polyOfList_listSub]; exact polyOfList_eq_zero_of_isZero h
  exact sub_eq_zero.mp h0

theorem polyOfList_eval (as : List ℤ) (x : ℤ) :
    (polyOfList as).eval x = listEval as x := by
  induction as with
  | nil => simp [polyOfList, listEval]
  | cons a as ih =>
    simp only [polyOfList, listEval, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, ih]

theorem polyOfList_xPowSubOne {m : ℕ} (hm : 0 < m) :
    polyOfList (xPowSubOne m) = X ^ m - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [xPowSubOne, polyOfList, map_neg, map_one]
  have hrep : ∀ j : ℕ, polyOfList (List.replicate j (0 : ℤ) ++ [1]) = X ^ j := by
    intro j
    induction j with
    | zero => simp [polyOfList]
    | succ j ih =>
      simp only [List.replicate_succ, List.cons_append, polyOfList, map_zero, zero_add, ih,
        pow_succ']
  rw [hrep k, pow_succ']; ring

theorem polyOfList_ofFn {n : ℕ} (v : Fin (n + 1) → ℤ) :
    polyOfList (List.ofFn v) = polyOfVec v := by
  induction n with
  | zero =>
    simp [List.ofFn_succ, polyOfList, polyOfVec]
  | succ n ih =>
    rw [List.ofFn_succ, polyOfList, ih (fun i : Fin (n + 1) => v i.succ)]
    unfold polyOfVec
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i _; ring

/-! ### 2. Exact cyclotomic coefficient table for all 32 orders -/

/-- Exact ascending integer coefficients of `Φ_m(x)` for all 32 orders occurring in Part II. -/
def cycList : ℕ → List ℤ

  | 1 => [-1, 1]
  | 2 => [1, 1]
  | 3 => [1, 1, 1]
  | 4 => [1, 0, 1]
  | 5 => [1, 1, 1, 1, 1]
  | 6 => [1, -1, 1]
  | 7 => [1, 1, 1, 1, 1, 1, 1]
  | 8 => [1, 0, 0, 0, 1]
  | 9 => [1, 0, 0, 1, 0, 0, 1]
  | 10 => [1, -1, 1, -1, 1]
  | 11 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 12 => [1, 0, -1, 0, 1]
  | 13 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 14 => [1, -1, 1, -1, 1, -1, 1]
  | 15 => [1, -1, 0, 1, -1, 1, 0, -1, 1]
  | 16 => [1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 17 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 18 => [1, 0, 0, -1, 0, 0, 1]
  | 20 => [1, 0, -1, 0, 1, 0, -1, 0, 1]
  | 21 => [1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1]
  | 22 => [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
  | 24 => [1, 0, 0, 0, -1, 0, 0, 0, 1]
  | 26 => [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
  | 28 => [1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1]
  | 30 => [1, 1, 0, -1, -1, -1, 0, 1, 1]
  | 32 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 34 => [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
  | 36 => [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1]
  | 40 => [1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1]
  | 42 => [1, 1, 0, -1, -1, 0, 1, 0, -1, -1, 0, 1, 1]
  | 48 => [1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 60 => [1, 0, 1, 0, 0, 0, -1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1]
  | _ => []

private theorem cyclotomic_eq_of_divisors (m : ℕ) (hm : 0 < m) (divs : List ℕ)
    (hmem : ∀ d ∈ divs, Polynomial.cyclotomic d ℤ = polyOfList (cycList d))
    (hnot : m ∉ divs) (hnodup : divs.Nodup)
    (hset : Nat.divisors m = insert m divs.toFinset)
    (hmul : listEq (listMul (listProd (divs.map cycList)) (cycList m)) (xPowSubOne m) = true)
    (hne : listEval (listProd (divs.map cycList)) 2 ≠ 0) :
    Polynomial.cyclotomic m ℤ = polyOfList (cycList m) := by
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm ℤ
  rw [hset, Finset.prod_insert (by simp [hnot])] at hprod
  have hdivs_eq : (∏ d ∈ divs.toFinset, Polynomial.cyclotomic d ℤ) =
      polyOfList (listProd (divs.map cycList)) := by
    rw [polyOfList_listProd, List.map_map, ← List.prod_toFinset _ hnodup]
    apply Finset.prod_congr rfl
    intro d hd
    have hdm : d ∈ divs := List.mem_toFinset.mp hd
    exact hmem d hdm
  have hpoly_ne : polyOfList (listProd (divs.map cycList)) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 2) h0
    rw [polyOfList_eval, Polynomial.eval_zero] at this
    exact hne this
  have heq : polyOfList (listProd (divs.map cycList)) * polyOfList (cycList m) = X ^ m - 1 := by
    rw [← polyOfList_listMul, polyOfList_eq_of_listEq hmul, polyOfList_xPowSubOne hm]
  apply mul_left_cancel₀ hpoly_ne
  rw [heq, ← hdivs_eq, mul_comm, hprod]


theorem cyclotomic_1_int : Polynomial.cyclotomic 1 ℤ = polyOfList (cycList 1) := by
  simp [Polynomial.cyclotomic_one, cycList, polyOfList]; ring

theorem cyclotomic_2_int : Polynomial.cyclotomic 2 ℤ = polyOfList (cycList 2) := by
  apply cyclotomic_eq_of_divisors 2 (by decide) [1]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl
    · exact cyclotomic_1_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_3_int : Polynomial.cyclotomic 3 ℤ = polyOfList (cycList 3) := by
  apply cyclotomic_eq_of_divisors 3 (by decide) [1]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl
    · exact cyclotomic_1_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_4_int : Polynomial.cyclotomic 4 ℤ = polyOfList (cycList 4) := by
  apply cyclotomic_eq_of_divisors 4 (by decide) [1, 2]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_5_int : Polynomial.cyclotomic 5 ℤ = polyOfList (cycList 5) := by
  apply cyclotomic_eq_of_divisors 5 (by decide) [1]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl
    · exact cyclotomic_1_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_6_int : Polynomial.cyclotomic 6 ℤ = polyOfList (cycList 6) := by
  apply cyclotomic_eq_of_divisors 6 (by decide) [1, 2, 3]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_3_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_7_int : Polynomial.cyclotomic 7 ℤ = polyOfList (cycList 7) := by
  apply cyclotomic_eq_of_divisors 7 (by decide) [1]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl
    · exact cyclotomic_1_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_8_int : Polynomial.cyclotomic 8 ℤ = polyOfList (cycList 8) := by
  apply cyclotomic_eq_of_divisors 8 (by decide) [1, 2, 4]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_4_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_9_int : Polynomial.cyclotomic 9 ℤ = polyOfList (cycList 9) := by
  apply cyclotomic_eq_of_divisors 9 (by decide) [1, 3]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_3_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_10_int : Polynomial.cyclotomic 10 ℤ = polyOfList (cycList 10) := by
  apply cyclotomic_eq_of_divisors 10 (by decide) [1, 2, 5]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_5_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_11_int : Polynomial.cyclotomic 11 ℤ = polyOfList (cycList 11) := by
  apply cyclotomic_eq_of_divisors 11 (by decide) [1]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl
    · exact cyclotomic_1_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_12_int : Polynomial.cyclotomic 12 ℤ = polyOfList (cycList 12) := by
  apply cyclotomic_eq_of_divisors 12 (by decide) [1, 2, 3, 4, 6]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_3_int
    · exact cyclotomic_4_int
    · exact cyclotomic_6_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_13_int : Polynomial.cyclotomic 13 ℤ = polyOfList (cycList 13) := by
  apply cyclotomic_eq_of_divisors 13 (by decide) [1]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl
    · exact cyclotomic_1_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_14_int : Polynomial.cyclotomic 14 ℤ = polyOfList (cycList 14) := by
  apply cyclotomic_eq_of_divisors 14 (by decide) [1, 2, 7]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_7_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_15_int : Polynomial.cyclotomic 15 ℤ = polyOfList (cycList 15) := by
  apply cyclotomic_eq_of_divisors 15 (by decide) [1, 3, 5]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_3_int
    · exact cyclotomic_5_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_16_int : Polynomial.cyclotomic 16 ℤ = polyOfList (cycList 16) := by
  apply cyclotomic_eq_of_divisors 16 (by decide) [1, 2, 4, 8]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_4_int
    · exact cyclotomic_8_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_17_int : Polynomial.cyclotomic 17 ℤ = polyOfList (cycList 17) := by
  apply cyclotomic_eq_of_divisors 17 (by decide) [1]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl
    · exact cyclotomic_1_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_18_int : Polynomial.cyclotomic 18 ℤ = polyOfList (cycList 18) := by
  apply cyclotomic_eq_of_divisors 18 (by decide) [1, 2, 3, 6, 9]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_3_int
    · exact cyclotomic_6_int
    · exact cyclotomic_9_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_20_int : Polynomial.cyclotomic 20 ℤ = polyOfList (cycList 20) := by
  apply cyclotomic_eq_of_divisors 20 (by decide) [1, 2, 4, 5, 10]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_4_int
    · exact cyclotomic_5_int
    · exact cyclotomic_10_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_21_int : Polynomial.cyclotomic 21 ℤ = polyOfList (cycList 21) := by
  apply cyclotomic_eq_of_divisors 21 (by decide) [1, 3, 7]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_3_int
    · exact cyclotomic_7_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_22_int : Polynomial.cyclotomic 22 ℤ = polyOfList (cycList 22) := by
  apply cyclotomic_eq_of_divisors 22 (by decide) [1, 2, 11]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_11_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_24_int : Polynomial.cyclotomic 24 ℤ = polyOfList (cycList 24) := by
  apply cyclotomic_eq_of_divisors 24 (by decide) [1, 2, 3, 4, 6, 8, 12]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_3_int
    · exact cyclotomic_4_int
    · exact cyclotomic_6_int
    · exact cyclotomic_8_int
    · exact cyclotomic_12_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_26_int : Polynomial.cyclotomic 26 ℤ = polyOfList (cycList 26) := by
  apply cyclotomic_eq_of_divisors 26 (by decide) [1, 2, 13]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_13_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_28_int : Polynomial.cyclotomic 28 ℤ = polyOfList (cycList 28) := by
  apply cyclotomic_eq_of_divisors 28 (by decide) [1, 2, 4, 7, 14]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_4_int
    · exact cyclotomic_7_int
    · exact cyclotomic_14_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_30_int : Polynomial.cyclotomic 30 ℤ = polyOfList (cycList 30) := by
  apply cyclotomic_eq_of_divisors 30 (by decide) [1, 2, 3, 5, 6, 10, 15]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_3_int
    · exact cyclotomic_5_int
    · exact cyclotomic_6_int
    · exact cyclotomic_10_int
    · exact cyclotomic_15_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_32_int : Polynomial.cyclotomic 32 ℤ = polyOfList (cycList 32) := by
  apply cyclotomic_eq_of_divisors 32 (by decide) [1, 2, 4, 8, 16]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_4_int
    · exact cyclotomic_8_int
    · exact cyclotomic_16_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_34_int : Polynomial.cyclotomic 34 ℤ = polyOfList (cycList 34) := by
  apply cyclotomic_eq_of_divisors 34 (by decide) [1, 2, 17]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_17_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_36_int : Polynomial.cyclotomic 36 ℤ = polyOfList (cycList 36) := by
  apply cyclotomic_eq_of_divisors 36 (by decide) [1, 2, 3, 4, 6, 9, 12, 18]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_3_int
    · exact cyclotomic_4_int
    · exact cyclotomic_6_int
    · exact cyclotomic_9_int
    · exact cyclotomic_12_int
    · exact cyclotomic_18_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_40_int : Polynomial.cyclotomic 40 ℤ = polyOfList (cycList 40) := by
  apply cyclotomic_eq_of_divisors 40 (by decide) [1, 2, 4, 5, 8, 10, 20]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_4_int
    · exact cyclotomic_5_int
    · exact cyclotomic_8_int
    · exact cyclotomic_10_int
    · exact cyclotomic_20_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_42_int : Polynomial.cyclotomic 42 ℤ = polyOfList (cycList 42) := by
  apply cyclotomic_eq_of_divisors 42 (by decide) [1, 2, 3, 6, 7, 14, 21]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_3_int
    · exact cyclotomic_6_int
    · exact cyclotomic_7_int
    · exact cyclotomic_14_int
    · exact cyclotomic_21_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_48_int : Polynomial.cyclotomic 48 ℤ = polyOfList (cycList 48) := by
  apply cyclotomic_eq_of_divisors 48 (by decide) [1, 2, 3, 4, 6, 8, 12, 16, 24]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_3_int
    · exact cyclotomic_4_int
    · exact cyclotomic_6_int
    · exact cyclotomic_8_int
    · exact cyclotomic_12_int
    · exact cyclotomic_16_int
    · exact cyclotomic_24_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

theorem cyclotomic_60_int : Polynomial.cyclotomic 60 ℤ = polyOfList (cycList 60) := by
  apply cyclotomic_eq_of_divisors 60 (by decide) [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cyclotomic_1_int
    · exact cyclotomic_2_int
    · exact cyclotomic_3_int
    · exact cyclotomic_4_int
    · exact cyclotomic_5_int
    · exact cyclotomic_6_int
    · exact cyclotomic_10_int
    · exact cyclotomic_12_int
    · exact cyclotomic_15_int
    · exact cyclotomic_20_int
    · exact cyclotomic_30_int
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel

/-- Predicate selecting the 32 cyclotomic orders in the Part II lookup table. -/
def isTableOrder (m : ℕ) : Bool :=
  m ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
       20, 21, 22, 24, 26, 28, 30, 32, 34, 36, 40, 42, 48, 60]

theorem cyclotomic_table_int {m : ℕ} (hm : isTableOrder m = true) :
    Polynomial.cyclotomic m ℤ = polyOfList (cycList m) := by
  simp only [isTableOrder, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hm

  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cyclotomic_1_int
  · exact cyclotomic_2_int
  · exact cyclotomic_3_int
  · exact cyclotomic_4_int
  · exact cyclotomic_5_int
  · exact cyclotomic_6_int
  · exact cyclotomic_7_int
  · exact cyclotomic_8_int
  · exact cyclotomic_9_int
  · exact cyclotomic_10_int
  · exact cyclotomic_11_int
  · exact cyclotomic_12_int
  · exact cyclotomic_13_int
  · exact cyclotomic_14_int
  · exact cyclotomic_15_int
  · exact cyclotomic_16_int
  · exact cyclotomic_17_int
  · exact cyclotomic_18_int
  · exact cyclotomic_20_int
  · exact cyclotomic_21_int
  · exact cyclotomic_22_int
  · exact cyclotomic_24_int
  · exact cyclotomic_26_int
  · exact cyclotomic_28_int
  · exact cyclotomic_30_int
  · exact cyclotomic_32_int
  · exact cyclotomic_34_int
  · exact cyclotomic_36_int
  · exact cyclotomic_40_int
  · exact cyclotomic_42_int
  · exact cyclotomic_48_int
  · exact cyclotomic_60_int

theorem cycProdZ_eq_polyOfList (ms : List ℕ) (hms : ∀ m ∈ ms, isTableOrder m = true) :
    cycProdZ ms = polyOfList (listProd (ms.map cycList)) := by
  induction ms with
  | nil => simp [cycProdZ, listProd, polyOfList]
  | cons m ms ih =>
    simp only [cycProdZ, List.map_cons, List.prod_cons, listProd, polyOfList_listMul]
    rw [cyclotomic_table_int (hms m (by simp)),
      ← ih (fun k hk => hms k (List.mem_cons_of_mem _ hk))]
    rfl

/-- Exact `ℤ`-list formula for `T.delta = (1 - t)^κ₂ * q(-t)` of `mkCycTriple ms_p ms_q d`. -/
def mkDeltaList (ms_q : List ℕ) (d : ℕ) : List ℤ :=
  let k2 := d - (ms_q.map Nat.totient).sum
  listMul (listPow [1, -1] k2) (listCompNeg (listProd (ms_q.map cycList)))

/-- Exact `ℤ`-list formula for `-T.f(-t) = (1 + t)^κ₁ * p(-t)` of `mkCycTriple ms_p ms_q d`. -/
def mkNegFList (ms_p : List ℕ) (d : ℕ) : List ℤ :=
  let k1 := d - (ms_p.map Nat.totient).sum
  listMul (listPow [1, 1] k1) (listCompNeg (listProd (ms_p.map cycList)))

theorem mkCycTriple_delta_eq_polyOfList (ms_p ms_q : List ℕ) (d : ℕ)
    (hp3 : ∀ m ∈ ms_p, 3 ≤ m) (hq3 : ∀ m ∈ ms_q, 3 ≤ m)
    (hdisj : ∀ m ∈ ms_p, m ∉ ms_q)
    (hdp : (ms_p.map Nat.totient).sum < d)
    (hdq : (ms_q.map Nat.totient).sum < d)
    (hqt : ∀ m ∈ ms_q, isTableOrder m = true) :
    (polyOfList (mkDeltaList ms_q d)).map (Int.castRingHom ℝ) =
      (mkCycTriple ms_p ms_q d hp3 hq3 hdisj hdp hdq).delta := by
  have hk2 : (mkCycTriple ms_p ms_q d hp3 hq3 hdisj hdp hdq).kappa2 =
      d - (ms_q.map Nat.totient).sum := by
    simp [HGM.Triple.kappa2, mkCycTriple, cycProdDefect_natDegree]
  rw [HGM.Triple.delta, HGM.Triple.g, hk2, mkDeltaList, polyOfList_listMul, polyOfList_listPow,
    polyOfList_listCompNeg, ← cycProdZ_eq_polyOfList ms_q hqt, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
    cycProdZ_map_real]
  simp only [mkCycTriple, cycProdDefect_poly, polyOfList, Polynomial.map_zero, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_one, Polynomial.map_neg, map_one, map_neg,
    Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.pow_comp]
  congr 1; congr 1; ring

theorem mkCycTriple_negF_eq_polyOfList (ms_p ms_q : List ℕ) (d : ℕ)
    (hp3 : ∀ m ∈ ms_p, 3 ≤ m) (hq3 : ∀ m ∈ ms_q, 3 ≤ m)
    (hdisj : ∀ m ∈ ms_p, m ∉ ms_q)
    (hdp : (ms_p.map Nat.totient).sum < d)
    (hdq : (ms_q.map Nat.totient).sum < d)
    (hodd : Odd d)
    (hpt : ∀ m ∈ ms_p, isTableOrder m = true) :
    (polyOfList (mkNegFList ms_p d)).map (Int.castRingHom ℝ) =
      -((mkCycTriple ms_p ms_q d hp3 hq3 hdisj hdp hdq).f.comp (-X)) := by
  have hk1 : (mkCycTriple ms_p ms_q d hp3 hq3 hdisj hdp hdq).kappa1 =
      d - (ms_p.map Nat.totient).sum := by
    simp [HGM.Triple.kappa1, mkCycTriple, cycProdDefect_natDegree]
  have hk1_odd : Odd (d - (ms_p.map Nat.totient).sum) := by
    have hev : Even (ms_p.map Nat.totient).sum := by
      have : ∀ m ∈ ms_p, Even (Nat.totient m) := fun m hm => Nat.totient_even (by have := hp3 m hm; omega)
      clear hdp hdq hdisj hpt hk1 hodd
      induction ms_p with
      | nil => exact ⟨0, rfl⟩
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (this a (by simp)).add (ih (fun k hk => hp3 k (List.mem_cons_of_mem _ hk))
          (fun k hk => this k (List.mem_cons_of_mem _ hk)))
    obtain ⟨a, ha⟩ := hodd
    obtain ⟨b, hb⟩ := hev
    refine ⟨a - b, by omega⟩
  rw [HGM.Triple.f, hk1, mkNegFList, polyOfList_listMul, polyOfList_listPow,
    polyOfList_listCompNeg, ← cycProdZ_eq_polyOfList ms_p hpt, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
    cycProdZ_map_real]
  simp only [mkCycTriple, cycProdDefect_poly, polyOfList, Polynomial.map_zero, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_one, map_one,
    Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.pow_comp]
  have hpow : (-X - 1 : ℝ[X]) ^ (d - (ms_p.map Nat.totient).sum) =
      -((1 + X : ℝ[X]) ^ (d - (ms_p.map Nat.totient).sum)) := by
    rw [show (-X - 1 : ℝ[X]) = -(1 + X) by ring, Odd.neg_pow hk1_odd]
  rw [hpow]
  have h1 : (1 + X * (1 + X * 0) : ℝ[X]) = 1 + X := by ring
  rw [h1]; ring

end HGM.Lorentzian.CyclotomicTable
