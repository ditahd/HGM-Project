import HGM.Core.Meyer.HilbertLists
import Mathlib.Data.Nat.Squarefree

/-! # Signed squarefree coefficients as products of square-class generators -/

noncomputable section
open scoped BigOperators

namespace HGM.Core.MeyerHilbert

local instance : DecidableEq Generator := Classical.decEq _

def primeGenerator (p : ℕ) (hp : p.Prime) : Generator :=
  if h : p = 2 then .two else .oddPrime ⟨p, hp, h⟩

theorem primeGenerator_value (p : ℕ) (hp : p.Prime) :
    (primeGenerator p hp).value = (p : ℤ) := by
  by_cases h : p = 2 <;> simp [primeGenerator, h, Generator.value]

theorem primeGenerator_injective (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h : primeGenerator p hp = primeGenerator q hq) : p = q := by
  have := congrArg Generator.value h
  simpa only [primeGenerator_value, Int.natCast_inj] using this

def primeGeneratorSet (a : ℤ) : Finset Generator :=
  a.natAbs.primeFactors.attach.image fun p =>
    primeGenerator p.val (Nat.prime_of_mem_primeFactors p.property)

def integerGeneratorSet (a : ℤ) : Finset Generator :=
  if a < 0 then insert .minusOne (primeGeneratorSet a) else primeGeneratorSet a

def integerGeneratorList (a : ℤ) : List Generator := (integerGeneratorSet a).toList

theorem minusOne_not_mem_primeGeneratorSet (a : ℤ) :
    Generator.minusOne ∉ primeGeneratorSet a := by
  classical
  simp only [primeGeneratorSet, Finset.mem_image, Finset.mem_attach, true_and,
    not_exists]
  intro p hp
  have hv := congrArg Generator.value hp
  rw [primeGenerator_value] at hv
  norm_num [Generator.value] at hv
  omega

theorem two_mem_primeGeneratorSet (a : ℤ) :
    Generator.two ∈ primeGeneratorSet a ↔ 2 ∈ a.natAbs.primeFactors := by
  classical
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
    have hv := congrArg Generator.value hp
    have hp2 : p.val = 2 := by
      rw [primeGenerator_value] at hv
      change (p.val : ℤ) = 2 at hv
      exact_mod_cast hv
    exact hp2 ▸ p.property
  · intro h
    exact Finset.mem_image.mpr ⟨⟨2, h⟩, Finset.mem_attach _ _, by simp [primeGenerator]⟩

theorem oddPrime_mem_primeGeneratorSet (a : ℤ) (r : OddPrime) :
    Generator.oddPrime r ∈ primeGeneratorSet a ↔ r.val ∈ a.natAbs.primeFactors := by
  classical
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
    have hv := congrArg Generator.value hp
    have hpr : p.val = r.val := by
      rw [primeGenerator_value] at hv
      change (p.val : ℤ) = (r.val : ℤ) at hv
      exact_mod_cast hv
    exact hpr ▸ p.property
  · intro h
    refine Finset.mem_image.mpr ⟨⟨r.val, h⟩, Finset.mem_attach _ _, ?_⟩
    simp [primeGenerator, r.property.2]

theorem minusOne_mem_integerGeneratorSet (a : ℤ) :
    Generator.minusOne ∈ integerGeneratorSet a ↔ a < 0 := by
  classical
  by_cases ha : a < 0 <;>
    simp [integerGeneratorSet, ha, minusOne_not_mem_primeGeneratorSet]

theorem two_mem_integerGeneratorSet (a : ℤ) :
    Generator.two ∈ integerGeneratorSet a ↔ 2 ∈ a.natAbs.primeFactors := by
  classical
  by_cases ha : a < 0 <;>
    simp [integerGeneratorSet, ha, two_mem_primeGeneratorSet]

theorem oddPrime_mem_integerGeneratorSet (a : ℤ) (r : OddPrime) :
    Generator.oddPrime r ∈ integerGeneratorSet a ↔ r.val ∈ a.natAbs.primeFactors := by
  classical
  by_cases ha : a < 0 <;>
    simp [integerGeneratorSet, ha, oddPrime_mem_primeGeneratorSet]

theorem prod_primeGeneratorSet (a : ℤ) (ha : Squarefree a) :
    ∏ g ∈ primeGeneratorSet a, g.value = (a.natAbs : ℤ) := by
  classical
  rw [primeGeneratorSet, Finset.prod_image]
  · simp only [primeGenerator_value, Finset.prod_attach]
    have hn := Nat.prod_primeFactors_of_squarefree (Int.squarefree_natAbs.mpr ha)
    have hc := congrArg (fun n : ℕ => (n : ℤ)) hn
    simpa only [Nat.cast_prod, Int.natCast_natAbs] using hc
  · intro p hp q hq hpq
    exact Subtype.ext (primeGenerator_injective _ _ _ _ hpq)

theorem integerGeneratorList_value (a : ℤ) (ha : Squarefree a) :
    unitProduct Generator.value (integerGeneratorList a) = a := by
  classical
  rw [unitProduct, integerGeneratorList, Finset.prod_map_toList]
  by_cases han : a < 0
  · rw [integerGeneratorSet, if_pos han,
      Finset.prod_insert (minusOne_not_mem_primeGeneratorSet a), prod_primeGeneratorSet a ha]
    simp [Generator.value, abs_of_neg han]
  · rw [integerGeneratorSet, if_neg han, prod_primeGeneratorSet a ha]
    simp [abs_of_nonneg (le_of_not_gt han)]

theorem exponentSum_integer_neg (a : ℤ) :
    exponentSum Generator.negativeExponent (integerGeneratorList a) =
      if a < 0 then 1 else 0 := by
  classical
  have he (g : Generator) : g.negativeExponent = if g = .minusOne then 1 else 0 := by
    cases g <;> simp [Generator.negativeExponent]
  simp_rw [exponentSum, integerGeneratorList, Finset.sum_map_toList, he]
  simp [minusOne_mem_integerGeneratorSet]

theorem exponentSum_integer_two (a : ℤ) (ha : a ≠ 0) :
    exponentSum Generator.twoExponent (integerGeneratorList a) = parity 2 a := by
  classical
  have he (g : Generator) : g.twoExponent = if g = .two then 1 else 0 := by
    cases g <;> simp [Generator.twoExponent]
  simp_rw [exponentSum, integerGeneratorList, Finset.sum_map_toList, he]
  have hmem : 2 ∈ a.natAbs.primeFactors ↔ (2 : ℤ) ∣ a := by
    rw [Nat.mem_primeFactors_of_ne_zero (Int.natAbs_ne_zero.mpr ha)]
    simp [Nat.prime_two, ← Int.natCast_dvd]
  simp [two_mem_integerGeneratorSet, hmem, parity]

theorem exponentSum_integer_odd (a : ℤ) (ha : a ≠ 0) (r : OddPrime) :
    exponentSum (Generator.oddExponent r) (integerGeneratorList a) = parity r.val a := by
  classical
  have he (g : Generator) : g.oddExponent r = if g = .oddPrime r then 1 else 0 := by
    cases g <;> simp [Generator.oddExponent]
  simp_rw [exponentSum, integerGeneratorList, Finset.sum_map_toList, he]
  have hmem : r.val ∈ a.natAbs.primeFactors ↔ (r.val : ℤ) ∣ a := by
    rw [Nat.mem_primeFactors_of_ne_zero (Int.natAbs_ne_zero.mpr ha)]
    simp [r.property.1, ← Int.natCast_dvd]
  simp [oddPrime_mem_integerGeneratorSet, hmem, parity]

theorem Generator.two_factorization (g : Generator) :
    g.value = (2 : ℤ) ^ g.twoExponent * g.twoUnit := by
  cases g <;> simp [Generator.value, Generator.twoExponent, Generator.twoUnit]

theorem Generator.odd_factorization (r : OddPrime) (g : Generator) :
    g.value = (r.val : ℤ) ^ (g.oddExponent r) * g.oddUnit r := by
  cases g with
  | minusOne => simp [Generator.value, Generator.oddExponent, Generator.oddUnit]
  | two => simp [Generator.value, Generator.oddExponent, Generator.oddUnit]
  | oddPrime p =>
    by_cases hp : p = r <;> simp [Generator.value, Generator.oddExponent, Generator.oddUnit, hp]

theorem list_factorization (p : ℤ) (e : Generator → ℕ) (u : Generator → ℤ)
    (hg : ∀ g, g.value = p ^ e g * u g) (L : List Generator) :
    unitProduct Generator.value L = p ^ exponentSum e L * unitProduct u L := by
  induction L with
  | nil => simp [unitProduct, exponentSum]
  | cons g L ih =>
    simp only [unitProduct, exponentSum] at ih
    simp only [unitProduct, exponentSum, List.map_cons, List.prod_cons, List.sum_cons,
      pow_add]
    rw [hg g, ih]
    ring

theorem unitProduct_integer_two (a : ℤ) (ha : Squarefree a) :
    unitProduct Generator.twoUnit (integerGeneratorList a) = unitPart 2 a := by
  have ha0 := ha.ne_zero
  have hf := list_factorization 2 Generator.twoExponent Generator.twoUnit
    Generator.two_factorization (integerGeneratorList a)
  rw [integerGeneratorList_value a ha, exponentSum_integer_two a ha0] at hf
  have hd : (2 : ℤ) ^ parity 2 a ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdiv := congrArg (fun t : ℤ => t / (2 : ℤ) ^ parity 2 a) hf
  dsimp only at hdiv
  rw [Int.mul_ediv_cancel_left _ hd] at hdiv
  simpa only [unitPart] using hdiv.symm

theorem unitProduct_integer_odd (a : ℤ) (ha : Squarefree a) (r : OddPrime) :
    unitProduct (Generator.oddUnit r) (integerGeneratorList a) = unitPart r.val a := by
  have ha0 := ha.ne_zero
  have hf := list_factorization (r.val : ℤ) (Generator.oddExponent r) (Generator.oddUnit r)
    (Generator.odd_factorization r) (integerGeneratorList a)
  rw [integerGeneratorList_value a ha, exponentSum_integer_odd a ha0 r] at hf
  have hr : (r.val : ℤ) ≠ 0 := by exact_mod_cast r.property.1.ne_zero
  have hd : (r.val : ℤ) ^ parity r.val a ≠ 0 := pow_ne_zero _ hr
  have hdiv := congrArg (fun t : ℤ => t / (r.val : ℤ) ^ parity r.val a) hf
  dsimp only at hdiv
  rw [Int.mul_ediv_cancel_left _ hd] at hdiv
  simpa only [unitPart] using hdiv.symm

def integerOddSupport (a : ℤ) : Finset OddPrime :=
  (integerGeneratorSet a).biUnion Generator.primeSupport

theorem integerGeneratorList_support (a : ℤ) {S : Finset OddPrime}
    (hS : integerOddSupport a ⊆ S) :
    ∀ g ∈ integerGeneratorList a, g.primeSupport ⊆ S := by
  classical
  intro g hg r hr
  exact hS (Finset.mem_biUnion.mpr ⟨g, by simpa [integerGeneratorList] using hg, hr⟩)

/-- The finite product formula for the explicit real, two-adic and odd
prime Hilbert signs of two nonzero signed squarefree integers. -/
theorem integer_product_formula (a b : ℤ) (ha : Squarefree a) (hb : Squarefree b)
    (S : Finset OddPrime) (hSa : integerOddSupport a ⊆ S)
    (hSb : integerOddSupport b ⊆ S) :
    realSign a b * integerTwoAdicSign a b *
      ∏ r ∈ S, @integerOddSign r.val ⟨r.property.1⟩ a b = 1 := by
  have h := explicit_list_product_formula S (integerGeneratorList a) (integerGeneratorList b)
    (integerGeneratorList_support a hSa) (integerGeneratorList_support b hSb)
  simp_rw [exponentSum_integer_neg, exponentSum_integer_two a ha.ne_zero,
    exponentSum_integer_two b hb.ne_zero,
    exponentSum_integer_odd a ha.ne_zero, exponentSum_integer_odd b hb.ne_zero,
    unitProduct_integer_two a ha, unitProduct_integer_two b hb,
    unitProduct_integer_odd a ha, unitProduct_integer_odd b hb] at h
  convert h using 1
  simp only [integerTwoAdicSign, integerOddSign]
  congr 2
  by_cases han : a < 0 <;> by_cases hbn : b < 0 <;> simp [realSign, han, hbn]

end HGM.Core.MeyerHilbert
