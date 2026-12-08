import HGM.Core.Meyer.OddSymbol
import HGM.Core.Meyer.HilbertLegendre
import HGM.Core.Meyer.Representation
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Basic

/-!
# The residue conditions in Legendre's ternary theorem

Local isotropy at each prime divisor of a squarefree coefficient gives a
square root of the negative product of the other two coefficients modulo
that prime.  The necessity argument works at two as well as at odd primes.
Chinese remaindering then gives roots modulo the full squarefree coefficients.
-/

namespace HGM.Core.MeyerLegendreLatticeResidues

open scoped BigOperators
open HGM.Core.MeyerOddPrime HGM.Core.MeyerOddSymbol
open HGM.Core.MeyerHilbert HGM.Core.MeyerDescent

/-- Square roots modulo all prime divisors combine modulo a squarefree
integer, including the modulus one. -/
theorem isSquare_zmod_of_squarefree (n : ℕ) (hn : Squarefree n) (t : ℤ)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → IsSquare (t : ZMod p)) :
    IsSquare (t : ZMod n) := by
  revert hn hprime
  induction n using induction_on_primes with
  | zero => intro hn; exact (hn.ne_zero rfl).elim
  | one =>
      intro _ _
      exact ⟨0, Subsingleton.elim _ _⟩
  | prime_mul p n hp ih =>
      intro hn hprime
      obtain ⟨hcp, _, hsn⟩ := Nat.squarefree_mul_iff.mp hn
      obtain ⟨x, hx⟩ := hprime p hp (dvd_mul_right p n)
      obtain ⟨y, hy⟩ := ih hsn (fun q hq hqn => hprime q hq (hqn.trans (dvd_mul_left n p)))
      let e := ZMod.chineseRemainder hcp
      refine ⟨e.symm (x, y), ?_⟩
      apply e.injective
      simp only [map_intCast, map_mul, e.apply_symm_apply]
      exact Prod.ext hx hy

variable {p : ℕ} [hp : Fact p.Prime]

/-- Necessity of the unit-unit-uniformizer residue condition uses no
oddness assumption. -/
theorem residue_square_of_unit_unit_uniformizer_isotropic
    (A B C : ℤ_[p]) (ha : IsUnit A) (hb : IsUnit B) (hc : IsUnit C)
    (h : TernaryIsotropic (A : ℚ_[p]) (B : ℚ_[p])
      ((p : ℚ_[p]) * (C : ℚ_[p]))) :
    IsSquare (-PadicInt.toZMod A * PadicInt.toZMod B) := by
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

/-- A prime dividing a squarefree integral ternary coefficient forces the
negative product of the other, prime-to-`p` coefficients to be a square. -/
theorem residue_square_of_integer_ternary_isotropic
    (A B C : ℤ) (hC : Squarefree C)
    (hpA : ¬ (p : ℤ) ∣ A) (hpB : ¬ (p : ℤ) ∣ B) (hpC : (p : ℤ) ∣ C)
    (h : TernaryIsotropic (A : ℚ_[p]) (B : ℚ_[p]) (C : ℚ_[p])) :
    IsSquare (-(A : ZMod p) * (B : ZMod p)) := by
  have hA : IsUnit (A : ℤ_[p]) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [map_intCast] using (ZMod.intCast_zmod_eq_zero_iff_dvd A p).not.mpr hpA
  have hB : IsUnit (B : ℤ_[p]) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [map_intCast] using (ZMod.intCast_zmod_eq_zero_iff_dvd B p).not.mpr hpB
  have hU : IsUnit (unitPart p C : ℤ_[p]) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [map_intCast] using unitPart_zmod_ne_zero p hp.out C hC
  have hfactor : (p : ℤ) * unitPart p C = C := by
    simpa only [parity, if_pos hpC, pow_one] using pow_parity_mul_unitPart p C
  have hfactor' : (p : ℚ_[p]) * (unitPart p C : ℚ_[p]) = (C : ℚ_[p]) := by
    exact_mod_cast hfactor
  have hlocal : TernaryIsotropic ((A : ℤ_[p]) : ℚ_[p]) ((B : ℤ_[p]) : ℚ_[p])
      ((p : ℚ_[p]) * ((unitPart p C : ℤ_[p]) : ℚ_[p])) := by
    simpa only [PadicInt.coe_intCast, hfactor'] using h
  simpa only [map_intCast] using
    residue_square_of_unit_unit_uniformizer_isotropic
      (A : ℤ_[p]) (B : ℤ_[p]) (unitPart p C : ℤ_[p]) hA hB hU hlocal

/-- The local residue conditions combine modulo the absolute value of a
squarefree integral coefficient. -/
theorem residue_square_of_everywhere_integer_ternary_isotropic
    (A B C : ℤ) (hC : Squarefree C)
    (hAC : A.natAbs.Coprime C.natAbs) (hBC : B.natAbs.Coprime C.natAbs)
    (hlocal : ∀ (q : ℕ) [Fact q.Prime],
      TernaryIsotropic (A : ℚ_[q]) (B : ℚ_[q]) (C : ℚ_[q])) :
    IsSquare (-(A : ZMod C.natAbs) * (B : ZMod C.natAbs)) := by
  have h := isSquare_zmod_of_squarefree C.natAbs
    (Int.squarefree_natAbs.mpr hC) (-(A * B)) ?_
  · simpa only [Int.cast_neg, Int.cast_mul, neg_mul] using h
  intro q hq hqC
  letI : Fact q.Prime := ⟨hq⟩
  have hnA : ¬ q ∣ A.natAbs := by
    intro hqA
    apply hq.not_dvd_one
    simpa only [hAC.gcd_eq_one] using Nat.dvd_gcd hqA hqC
  have hnB : ¬ q ∣ B.natAbs := by
    intro hqB
    apply hq.not_dvd_one
    simpa only [hBC.gcd_eq_one] using Nat.dvd_gcd hqB hqC
  simpa only [Int.cast_neg, Int.cast_mul, neg_mul] using
    residue_square_of_integer_ternary_isotropic A B C hC
      (Int.natCast_dvd.not.mpr hnA) (Int.natCast_dvd.not.mpr hnB)
      (Int.natCast_dvd.mpr hqC) (hlocal q)

/-- The three actual congruence roots needed by Legendre's lattice proof.
Finite-place isotropy suffices; the displayed signs already give real
indefiniteness. -/
theorem exists_legendre_residues (a b c : ℕ)
    (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c)
    (hsa : Squarefree a) (hsb : Squarefree b) (hsc : Squarefree c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hlocal : ∀ (q : ℕ) [Fact q.Prime], HGM.Core.Meyer.Isotropic
      (![(a : ℚ_[q]), (b : ℚ_[q]), -(c : ℚ_[q])] : Fin 3 → ℚ_[q])) :
    (∃ sa : ZMod a, sa ^ 2 = (b * c : ℕ)) ∧
    (∃ sb : ZMod b, sb ^ 2 = (a * c : ℕ)) ∧
    (∃ sc : ZMod c, sc ^ 2 = -(a * b : ℕ)) := by
  have hternary (q : ℕ) [Fact q.Prime] :
      TernaryIsotropic (a : ℚ_[q]) (b : ℚ_[q]) (-(c : ℚ_[q])) :=
    (ternary_isotropic_iff_fin _ _ _).mpr (hlocal q)
  have hfirst : IsSquare (b * c : ZMod a) := by
    have h := residue_square_of_everywhere_integer_ternary_isotropic
      (b : ℤ) (-(c : ℤ)) (a : ℤ) (Int.squarefree_natCast.mpr hsa)
      (by simpa using hab.symm) (by simpa using hac.symm) ?_
    · simpa using h
    intro q hq
    obtain ⟨x, y, z, hne, hz⟩ := hternary q
    have hs : TernaryIsotropic (b : ℚ_[q]) (-(c : ℚ_[q])) (a : ℚ_[q]) := by
      exact ⟨y, z, x, by tauto, by linear_combination hz⟩
    simpa only [Int.cast_natCast, Int.cast_neg] using hs
  have hsecond : IsSquare (a * c : ZMod b) := by
    have h := residue_square_of_everywhere_integer_ternary_isotropic
      (a : ℤ) (-(c : ℤ)) (b : ℤ) (Int.squarefree_natCast.mpr hsb)
      (by simpa using hab) (by simpa using hbc.symm) ?_
    · simpa using h
    intro q hq
    obtain ⟨x, y, z, hne, hz⟩ := hternary q
    have hs : TernaryIsotropic (a : ℚ_[q]) (-(c : ℚ_[q])) (b : ℚ_[q]) := by
      exact ⟨x, z, y, by tauto, by linear_combination hz⟩
    simpa only [Int.cast_natCast, Int.cast_neg] using hs
  have hthird : IsSquare (-(a * b : ZMod c)) := by
    have h := residue_square_of_everywhere_integer_ternary_isotropic
      (a : ℤ) (b : ℤ) (-(c : ℤ))
      (Int.squarefree_natAbs.mp (by simpa using hsc))
      (by simpa using hac) (by simpa using hbc) ?_
    · have hcabs : (-(c : ℤ)).natAbs = c := by simp
      rw [hcabs] at h
      simpa only [Int.cast_natCast, neg_mul] using h
    intro q hq
    simpa only [Int.cast_natCast, Int.cast_neg] using hternary q
  obtain ⟨sa, hsa⟩ := hfirst.exists_sq
  obtain ⟨sb, hsb⟩ := hsecond.exists_sq
  obtain ⟨sc, hsc⟩ := hthird.exists_sq
  exact ⟨⟨sa, by simpa only [Nat.cast_mul] using hsa.symm⟩,
    ⟨sb, by simpa only [Nat.cast_mul] using hsb.symm⟩,
    ⟨sc, by simpa only [Nat.cast_mul] using hsc.symm⟩⟩

end HGM.Core.MeyerLegendreLatticeResidues
