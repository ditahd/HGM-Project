import HGM.Core.Meyer.OddPrime
import HGM.Core.Meyer.Valuation
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Five-variable diagonal isotropy over odd p-adic fields

Square rescaling makes at least three of five nonzero coefficients integral
units. The checked unit-ternary Hensel theorem supplies a nonzero solution on
those three coordinates, and rescaling transports it to the original
form. No rational local-to-global statement is used or proved here.
-/

namespace HGM.Core.MeyerOddLocal

open scoped BigOperators
open HGM.Core.MeyerValuation

variable {p : ℕ} [Fact p.Prime]

/-- Three distinct unit coefficients in a finite integral diagonal form
suffice at an odd prime. All other solution coordinates are set to zero. -/
theorem integral_diagonal_isotropic_of_three_units
    {ι : Type*} [Fintype ι] (hodd : p ≠ 2) (b : ι → ℤ_[p])
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : IsUnit (b i)) (hj : IsUnit (b j)) (hk : IsUnit (b k)) :
    ∃ q : ι → ℤ_[p], q ≠ 0 ∧ ∑ l, b l * q l ^ 2 = 0 := by
  classical
  obtain ⟨x, y, z, _, hz, hxyz⟩ :=
    HGM.Core.MeyerOddPrime.unit_ternary_isotropic hodd (b i) (b j) (b k) hi hj hk
  let q : ι → ℤ_[p] := fun l => if l = i then x else if l = j then y else if l = k then z else 0
  refine ⟨q, ?_, ?_⟩
  · intro hq
    have hzero : z = 0 := by
      simpa [q, hik.symm, hjk.symm] using congrFun hq k
    exact hz.ne_zero hzero
  · calc
      (∑ l, b l * q l ^ 2) = ∑ l ∈ ({i, j, k} : Finset ι), b l * q l ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro l hl hnot
        have hli : l ≠ i := by intro h; apply hnot; simp [h]
        have hlj : l ≠ j := by intro h; apply hnot; simp [h]
        have hlk : l ≠ k := by intro h; apply hnot; simp [h]
        simp [q, hli, hlj, hlk]
      _ = b i * x ^ 2 + b j * y ^ 2 + b k * z ^ 2 := by
        simp [q, hij, hik, hjk, hij.symm, hik.symm, hjk.symm, add_assoc]
      _ = 0 := hxyz

/-- Every diagonal form in five variables with nonzero coefficients over an
odd p-adic field has a nonzero zero. This is an unconditional local theorem;
it does not assert a rational zero or a result at the prime two. -/
theorem diagonal_five_isotropic (hodd : p ≠ 2)
    (a : Fin 5 → ℚ_[p]) (ha : ∀ i, a i ≠ 0) :
    ∃ x : Fin 5 → ℚ_[p], x ≠ 0 ∧ ∑ i, a i * x i ^ 2 = 0 := by
  classical
  obtain ⟨s, hs, hmajor⟩ := exists_majority_parity (fun i => (a i).valuation)
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ :=
    Finset.two_lt_card_iff.mp (lt_of_lt_of_le (by decide : 2 < 3) hmajor)
  let b : Fin 5 → ℤ_[p] := fun l => integralCoefficient (a l) (ha l) s
  have hiunit : IsUnit (b i) := isUnit_integralCoefficient (a i) (ha i) s
    (Finset.mem_filter.mp hi).2
  have hjunit : IsUnit (b j) := isUnit_integralCoefficient (a j) (ha j) s
    (Finset.mem_filter.mp hj).2
  have hkunit : IsUnit (b k) := isUnit_integralCoefficient (a k) (ha k) s
    (Finset.mem_filter.mp hk).2
  obtain ⟨q, hq, hzero⟩ := integral_diagonal_isotropic_of_three_units
    hodd b i j k hij hik hjk hiunit hjunit hkunit
  have hzeroQ : (∑ l, normalizedCoefficient (a l) s * (q l : ℚ_[p]) ^ 2) = 0 := by
    simpa [b] using congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hzero
  let x : Fin 5 → ℚ_[p] := fun l =>
    (p : ℚ_[p]) ^ scaleExponent (a l) s * (q l : ℚ_[p])
  refine ⟨x, ?_, ?_⟩
  · intro hx
    apply hq
    funext l
    change q l = 0
    have hmul : (p : ℚ_[p]) ^ scaleExponent (a l) s * (q l : ℚ_[p]) = 0 := by
      simpa [x] using congrFun hx l
    apply PadicInt.coe_eq_zero.mp
    exact (mul_eq_zero.mp hmul).resolve_left (zpow_ne_zero _ uniformizer_ne_zero)
  · have hcommon : (p : ℚ_[p]) ^ (-s) ≠ 0 := zpow_ne_zero _ uniformizer_ne_zero
    apply (mul_eq_zero.mp (show (p : ℚ_[p]) ^ (-s) * (∑ l, a l * x l ^ 2) = 0 from ?_)).resolve_left hcommon
    calc
      (p : ℚ_[p]) ^ (-s) * (∑ l, a l * x l ^ 2) =
          ∑ l, normalizedCoefficient (a l) s * (q l : ℚ_[p]) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l hl
        dsimp only [x, normalizedCoefficient]
        ring
      _ = 0 := hzeroQ

end HGM.Core.MeyerOddLocal
