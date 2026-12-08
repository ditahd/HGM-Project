import HGM.Monoid.Triples.ThinFamilies
import HGM.Extras.MinusArcs.PositiveBaseFamilies

/-! # The two universal base families in literal companion coordinates

The consequences at Part I, lines 1220–1233.  The geometric family
contains the odd-degree Dwork group.  The dimension restriction is imposed
only on thinness: all the base and first-lift group structures and density
statements also apply to the geometric base at `N=3`.
-/

noncomputable section

namespace HGM.PositiveBaseFamilies

open Polynomial Finset HGM.PingPong

/-- An explicit integral witness for the geometric denominator core polynomial. -/
def geometricIntegerPolynomial (N : ℕ) : ℤ[X] := ∑ i ∈ range N, X ^ i

@[simp] theorem geometricIntegerPolynomial_map (N : ℕ) :
    (geometricIntegerPolynomial N).map (Int.castRingHom ℝ) = geometricPolynomial N := by
  simp [geometricIntegerPolynomial,geometricPolynomial,Polynomial.map_sum]

/-- An explicit integral witness for the even-degree denominator core polynomial. -/
def powerIntegerPolynomial (N : ℕ) : ℤ[X] := X ^ N + 1

@[simp] theorem powerIntegerPolynomial_map (N : ℕ) :
    (powerIntegerPolynomial N).map (Int.castRingHom ℝ) = X ^ N + 1 := by
  simp [powerIntegerPolynomial]

/-- The actual Dwork numerator at the geometric base. -/
@[simp] theorem geometricBase_f (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) :
    (geometricBase N hN hodd).f = (X - 1) ^ (N - 1) := by
  simp [Triple.f,Triple.kappa1,geometricBase]

@[simp] theorem powerBase_f (N : ℕ) (hN : 4 ≤ N) (heven : Even N) :
    (powerBase N hN heven).f = (X - 1) ^ N := by
  simp [Triple.f,Triple.kappa1,powerBase]

/-- The exact polynomial dictionary identifies the odd-`N` base with the
Dwork group, without a separate assumed presentation. -/
theorem geometricBase_Dwork_polynomials (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) :
    (geometricBase N hN hodd).f = (X - 1) ^ (N - 1) ∧
      (geometricBase N hN hodd).g = geometricPolynomial N ∧
        geometricPolynomial N * (X - 1) = (X : ℝ[X]) ^ N - 1 :=
  ⟨geometricBase_f N hN hodd,geometricBase_g N hN hodd,geometricPolynomial_mul N⟩

/-- The exact geometric-base family, retaining its specified least
antiperiod and all three stages of the group structures. -/
theorem geometricBase_family (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) :
    (geometricBase N hN hodd).BaseFamilyStructure N ∧
      (geometricBase N hN hodd).BaseLiftFamilyStructure N ∧
        ∀ k : ℕ, 4 ≤ N - 1 + k →
          CompanionCoordinates.Thin ((geometricBase N hN hodd).raise k)
            1 (geometricIntegerPolynomial N) (by simp [Triple.raise,geometricBase])
              (geometricIntegerPolynomial_map N) ∧
            (2 ≤ k → ((geometricBase N hN hodd).raise k).FamilyStructure) := by
  let T := geometricBase N hN hodd
  exact T.base_tower_full (geometricBase_isBase N hN hodd)
    (geometricBase_phased N hN hodd)
    1 (geometricIntegerPolynomial N) (by simp [T,geometricBase])
      (geometricIntegerPolynomial_map N)

theorem powerBase_family (N : ℕ) (hN : 4 ≤ N) (heven : Even N) :
    (powerBase N hN heven).BaseFamilyStructure N ∧
      (powerBase N hN heven).BaseLiftFamilyStructure N ∧
        ∀ k : ℕ, 4 ≤ N + k →
          CompanionCoordinates.Thin ((powerBase N hN heven).raise k)
            1 (powerIntegerPolynomial N) (by simp [Triple.raise,powerBase])
              (powerIntegerPolynomial_map N) ∧
            (2 ≤ k → ((powerBase N hN heven).raise k).FamilyStructure) := by
  let T := powerBase N hN heven
  exact T.base_tower_full (powerBase_isBase N hN heven)
    (powerBase_phased N hN heven)
    1 (powerIntegerPolynomial N) (by simp [T,powerBase])
      (powerIntegerPolynomial_map N)

/-- In literal companion coordinates the Dwork base is `ℤ * ℤ/Nℤ`,
and its complex closure is the full symplectic group. -/
theorem geometricBase_companion_structure (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) :
    Nonempty (Monoid.CoprodI
      (Factors (Multiplicative ℤ) (Multiplicative (ZMod N))) ≃*
        (geometricBase N hN hodd).companionRealGroup) ∧
      HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis (geometricBase N hN hodd))
        (CompanionCoordinates.complexGeneratedGroup (geometricBase N hN hodd)) =
          HGM.SymplecticGeneration.symplecticGroup
            (geometricBase N hN hodd).companionComplexOmega := by
  have h := (geometricBase_family N hN hodd).1
  exact ⟨h.companion_odd_group_iso hodd,h.companion_dense⟩

/-- The even-`N` base retains the central amalgam rather than replacing
its linear group by its projective quotient. -/
theorem powerBase_companion_structure (N : ℕ) (hN : 4 ≤ N) (heven : Even N) :
    Nonempty (EvenAmalgam N ≃* (powerBase N hN heven).companionRealGroup) ∧
      HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis (powerBase N hN heven))
        (CompanionCoordinates.complexGeneratedGroup (powerBase N hN heven)) =
          HGM.SymplecticGeneration.symplecticGroup
            (powerBase N hN heven).companionComplexOmega := by
  have h := (powerBase_family N hN heven).1
  exact ⟨h.companion_even_group_iso heven,h.companion_dense⟩

/-- The first geometric lift has the actual companion group
`ℤ/2ℤ * ℤ/(2N)ℤ` and the full orthogonal closure. -/
theorem geometric_firstLift_companion_structure (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N) :
    Nonempty (Monoid.CoprodI
      (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2*N)))) ≃*
        (geometricBase N hN hodd).lift.companionRealGroup) ∧
      HGM.Zariski.linearClosure
        (CompanionCoordinates.complexBasis (geometricBase N hN hodd).lift)
        (CompanionCoordinates.complexGeneratedGroup (geometricBase N hN hodd).lift) =
          HGM.OrthogonalGeneration.orthogonalGroup
            (geometricBase N hN hodd).lift.companionComplexOmega := by
  have h := (geometricBase_family N hN hodd).2.1
  exact ⟨h.companion_group_iso,h.companion_dense⟩

/-- The first power-base lift has the same finite-factor free product
and full orthogonal closure in the original companion coordinates. -/
theorem power_firstLift_companion_structure (N : ℕ) (hN : 4 ≤ N) (heven : Even N) :
    Nonempty (Monoid.CoprodI
      (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod (2*N)))) ≃*
        (powerBase N hN heven).lift.companionRealGroup) ∧
      HGM.Zariski.linearClosure
        (CompanionCoordinates.complexBasis (powerBase N hN heven).lift)
        (CompanionCoordinates.complexGeneratedGroup (powerBase N hN heven).lift) =
          HGM.OrthogonalGeneration.orthogonalGroup
            (powerBase N hN heven).lift.companionComplexOmega := by
  have h := (powerBase_family N hN heven).2.1
  exact ⟨h.companion_group_iso,h.companion_dense⟩

/-- This includes `N=3`: every member whose actual dimension is at
least four is thin. -/
theorem geometric_family_thin_from_four (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N)
    (k : ℕ) (hd : 4 ≤ N - 1 + k) :
    CompanionCoordinates.Thin ((geometricBase N hN hodd).raise k)
      1 (geometricIntegerPolynomial N) (by simp [Triple.raise,geometricBase])
        (geometricIntegerPolynomial_map N) :=
  ((geometricBase_family N hN hodd).2.2 k hd).1

/-- For the odd family, the source's `N≥4` condition includes the base
and every higher family member. -/
theorem geometric_family_thin (N : ℕ) (hN : 3 ≤ N) (hodd : Odd N)
    (h4 : 4 ≤ N) (k : ℕ) :
    CompanionCoordinates.Thin ((geometricBase N hN hodd).raise k)
      1 (geometricIntegerPolynomial N) (by simp [Triple.raise,geometricBase])
        (geometricIntegerPolynomial_map N) := by
  apply geometric_family_thin_from_four N hN hodd k
  obtain ⟨r,hr⟩ := hodd
  omega

/-- Every member of the even-`N` power family is thin, including its
base in dimension `N`. -/
theorem power_family_thin (N : ℕ) (hN : 4 ≤ N) (heven : Even N) (k : ℕ) :
    CompanionCoordinates.Thin ((powerBase N hN heven).raise k)
      1 (powerIntegerPolynomial N) (by simp [Triple.raise,powerBase])
        (powerIntegerPolynomial_map N) :=
  ((powerBase_family N hN heven).2.2 k (by omega)).1

end HGM.PositiveBaseFamilies
