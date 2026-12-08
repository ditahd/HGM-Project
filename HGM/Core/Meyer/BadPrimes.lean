import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# A finite set containing the nonunit primes of rational coefficients

Outside the primes dividing a coefficient numerator or denominator, every
nonzero rational diagonal coefficient is a p-adic unit.  The selected set
also contains two.  No quadratic local-to-global theorem is used here.
-/

namespace HGM.Core.MeyerPrimeSelection

local instance badPrimeFact (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

variable {ι : Type*} [Fintype ι]

/-- Two and the prime divisors of all coefficient numerators and denominators. -/
def badPrimes (a : ι → ℚ) : Finset Nat.Primes :=
  (insert 2 (Finset.univ.biUnion fun i =>
    (a i).num.natAbs.primeFactors ∪ (a i).den.primeFactors)).subtype Nat.Prime

theorem two_mem_badPrimes (a : ι → ℚ) :
    (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ badPrimes a := by
  exact (Finset.mem_subtype (p := Nat.Prime)
    (s := insert 2 (Finset.univ.biUnion fun i =>
      (a i).num.natAbs.primeFactors ∪ (a i).den.primeFactors))
    (a := ⟨2, Nat.prime_two⟩)).mpr (Finset.mem_insert_self 2 _)

theorem mem_badPrimes_of_dvd_num (a : ι → ℚ) (i : ι) (hai : a i ≠ 0)
    (p : Nat.Primes) (hp : (p : ℕ) ∣ (a i).num.natAbs) : p ∈ badPrimes a := by
  classical
  have hnum : (a i).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hai)
  apply Finset.mem_subtype.mpr
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  exact ⟨i, Finset.mem_univ _, Finset.mem_union_left _
    (Nat.mem_primeFactors.mpr ⟨p.property, hp, hnum⟩)⟩

theorem mem_badPrimes_of_dvd_den (a : ι → ℚ) (i : ι) (p : Nat.Primes)
    (hp : (p : ℕ) ∣ (a i).den) : p ∈ badPrimes a := by
  classical
  apply Finset.mem_subtype.mpr
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  exact ⟨i, Finset.mem_univ _, Finset.mem_union_right _
    (Nat.mem_primeFactors.mpr ⟨p.property, hp, (a i).den_ne_zero⟩)⟩

/-- All coefficients are actual p-adic units outside the selected finite set. -/
theorem norm_coefficient_eq_one_of_not_mem (a : ι → ℚ)
    (ha : ∀ i, a i ≠ 0) (p : Nat.Primes) (hp : p ∉ badPrimes a) (i : ι) :
    ‖(a i : ℚ_[(p : ℕ)])‖ = 1 := by
  have hnumcop : (p : ℕ).Coprime (a i).num.natAbs := by
    by_contra h
    exact hp (mem_badPrimes_of_dvd_num a i (ha i) p
      (p.property.dvd_iff_not_coprime.mpr h))
  have hdencop : (p : ℕ).Coprime (a i).den := by
    by_contra h
    exact hp (mem_badPrimes_of_dvd_den a i p
      (p.property.dvd_iff_not_coprime.mpr h))
  have hn : ‖((a i).num : ℚ_[(p : ℕ)])‖ = 1 := by
    simpa only [norm_natAbs] using Padic.norm_natCast_eq_one_iff.mpr hnumcop
  have hd : ‖((a i).den : ℚ_[(p : ℕ)])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr hdencop
  rw [Rat.cast_def, norm_div, hn, hd, div_self one_ne_zero]

end HGM.Core.MeyerPrimeSelection
