import HGM.Core.Meyer.OddSymbolPrimitive
import HGM.Core.Meyer.OddSymbolLift
import HGM.Core.Meyer.Descent

/-!
# The actual odd-prime ternary residue criterion

An integral diagonal form with two unit coefficients and a third of
valuation one is isotropic exactly when the negative product of the
two unit residues is a square. Necessity uses a primitive integral zero;
sufficiency uses an actual Hensel lift of a binary residue zero.
-/

namespace HGM.Core.MeyerOddSymbol

open HGM.Core.MeyerOddPrime HGM.Core.MeyerDescent
open scoped BigOperators

variable {p : ℕ} [hp : Fact p.Prime]

/-- A primitive zero cannot reduce to zero in both unit coordinates:
after dividing their factors of `p`, reduction forces the third to vanish. -/
theorem residue_square_of_primitive_zero
    (A B C : ℤ_[p]) (ha : IsUnit A) (hb : IsUnit B) (hc : IsUnit C)
    (x y z : ℤ_[p]) (hprim : IsUnit x ∨ IsUnit y ∨ IsUnit z)
    (heq : A * x ^ 2 + B * y ^ 2 + (p : ℤ_[p]) * C * z ^ 2 = 0) :
    IsSquare (-PadicInt.toZMod A * PadicInt.toZMod B) := by
  have hA : PadicInt.toZMod A ≠ 0 := (ha.map PadicInt.toZMod).ne_zero
  have hB : PadicInt.toZMod B ≠ 0 := (hb.map PadicInt.toZMod).ne_zero
  have hC : PadicInt.toZMod C ≠ 0 := (hc.map PadicInt.toZMod).ne_zero
  have hres : PadicInt.toZMod A * PadicInt.toZMod x ^ 2 +
      PadicInt.toZMod B * PadicInt.toZMod y ^ 2 = 0 := by
    have h := congrArg PadicInt.toZMod heq
    simpa only [map_add, map_mul, map_pow, map_natCast, map_zero,
      ZMod.natCast_self, zero_mul, add_zero] using h
  have hnot : ¬ (PadicInt.toZMod x = 0 ∧ PadicInt.toZMod y = 0) := by
    rintro ⟨hx, hy⟩
    obtain ⟨u, hu⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp
      ((residue_eq_zero_iff_norm_lt_one x).mp hx)
    obtain ⟨v, hv⟩ := (PadicInt.norm_lt_one_iff_dvd y).mp
      ((residue_eq_zero_iff_norm_lt_one y).mp hy)
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hcancel : (p : ℤ_[p]) *
        ((p : ℤ_[p]) * A * u ^ 2 + (p : ℤ_[p]) * B * v ^ 2 + C * z ^ 2) = 0 := by
      rw [hu, hv] at heq
      linear_combination heq
    have hdivide := (mul_eq_zero.mp hcancel).resolve_left hp0
    have hz : PadicInt.toZMod z = 0 := by
      have h := congrArg PadicInt.toZMod hdivide
      have hcz : PadicInt.toZMod C * PadicInt.toZMod z ^ 2 = 0 := by
        simpa only [map_add, map_mul, map_pow, map_natCast, map_zero,
          ZMod.natCast_self, zero_mul, zero_add] using h
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hcz).resolve_left hC)
    rcases hprim with hunit | hunit | hunit
    · exact (hunit.map PadicInt.toZMod).ne_zero hx
    · exact (hunit.map PadicInt.toZMod).ne_zero hy
    · exact (hunit.map PadicInt.toZMod).ne_zero hz
  have hy : PadicInt.toZMod y ≠ 0 := by
    intro hy
    have hax : PadicInt.toZMod A * PadicInt.toZMod x ^ 2 = 0 := by
      simpa only [hy, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using hres
    exact hnot ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hax).resolve_left hA), hy⟩
  refine ⟨PadicInt.toZMod A * PadicInt.toZMod x / PadicInt.toZMod y, ?_⟩
  field_simp [hy]
  linear_combination -hres

/-- Exact local solubility criterion for a diagonal form whose first
two coefficients are units and whose third has valuation one. -/
theorem unit_unit_uniformizer_isotropic_iff (hodd : p ≠ 2)
    (A B C : ℤ_[p]) (ha : IsUnit A) (hb : IsUnit B) (hc : IsUnit C) :
    TernaryIsotropic (A : ℚ_[p]) (B : ℚ_[p]) ((p : ℚ_[p]) * (C : ℚ_[p])) ↔
      IsSquare (-PadicInt.toZMod A * PadicInt.toZMod B) := by
  constructor
  · intro h
    obtain ⟨v, hv, hzero⟩ := (ternary_isotropic_iff_fin _ _ _).mp h
    let a : Fin 3 → ℤ_[p] := ![A, B, (p : ℤ_[p]) * C]
    have hzero' : ∑ i, (a i : ℚ_[p]) * v i ^ 2 = 0 := by
      simpa [a, Fin.sum_univ_succ, add_assoc] using hzero
    obtain ⟨q, ⟨j, hj⟩, hq⟩ := exists_primitive_integral_zero a v hv hzero'
    have hprim : IsUnit (q 0) ∨ IsUnit (q 1) ∨ IsUnit (q 2) := by
      fin_cases j
      · exact Or.inl hj
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr hj)
    apply residue_square_of_primitive_zero A B C ha hb hc (q 0) (q 1) (q 2) hprim
    simpa [a, Fin.sum_univ_succ, add_assoc] using hq
  · intro hs
    obtain ⟨x, y, hy, hzero⟩ := binary_isotropic_of_residue_square hodd A B ha hb hs
    refine ⟨(x : ℚ_[p]), (y : ℚ_[p]), 0, Or.inr (Or.inl ?_), ?_⟩
    · exact PadicInt.coe_ne_zero.mpr hy.ne_zero
    · have h := congrArg PadicInt.Coe.ringHom hzero
      simpa using h

/-- Every ternary diagonal form with three unit coefficients is isotropic
at an odd prime. -/
theorem three_unit_isotropic (hodd : p ≠ 2)
    (A B C : ℤ_[p]) (ha : IsUnit A) (hb : IsUnit B) (hc : IsUnit C) :
    TernaryIsotropic (A : ℚ_[p]) (B : ℚ_[p]) (C : ℚ_[p]) := by
  obtain ⟨x, y, z, _, hz, hzero⟩ := unit_ternary_isotropic hodd A B C ha hb hc
  refine ⟨(x : ℚ_[p]), (y : ℚ_[p]), (z : ℚ_[p]), Or.inr (Or.inr ?_), ?_⟩
  · exact PadicInt.coe_ne_zero.mpr hz.ne_zero
  · exact congrArg PadicInt.Coe.ringHom hzero

end HGM.Core.MeyerOddSymbol
