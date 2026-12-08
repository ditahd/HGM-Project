import HGM.Monoid.Triples.CyclotomicThinFamilies

/-! # The degree-six consequence of Theorem A (Remark 1.1)

For `p = 1`, every integral unit-circle core polynomial `q` of degree at most four
gives a thin group in dimension six, free on its two companion
generators and dense in the symplectic group of its invariant form.
-/

noncomputable section
open Polynomial HGM.PingPong

namespace HGM.Triple

/-- The actual threshold bound `τ(1,q)≤6`, before imposing integrality. -/
theorem p_one_degree_le_four_thinThreshold (T : HGM.Triple)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly)
    (hP : T.p.poly = 1) (hdeg : T.q.poly.natDegree ≤ 4) :
    T.thinThreshold hp hq ≤ 6 := by
  have hbound : (T.thinThreshold hp hq : ℚ) ≤
      max 4 ((3 : ℚ)/2*(T.q.poly.natDegree : ℚ)) := by
    simpa only [hP,Polynomial.natDegree_one,Nat.cast_zero,zero_add]
      using T.thinThreshold_degree_bound hp hq
  have hdeg' : (T.q.poly.natDegree : ℚ) ≤ 4 := by exact_mod_cast hdeg
  have hmax : max (4 : ℚ) ((3 : ℚ)/2*(T.q.poly.natDegree : ℚ)) ≤ 6 :=
    max_le (by norm_num) (by linarith)
  have hτ : (T.thinThreshold hp hq : ℚ) ≤ 6 := hbound.trans hmax
  exact_mod_cast hτ

/-- The exact source consequence for every integral unit-circle `q` of
degree at most four, with no assumed positivity or group conclusion. -/
theorem degree_six_p_one_thin (T : HGM.Triple) (hP : T.p.poly = 1) (hd : T.d = 6)
    (Q : ℤ[X]) (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hq : UnitCircle.UnitCircleRoots T.q.poly) (hdeg : T.q.poly.natDegree ≤ 4) :
    CompanionCoordinates.Thin T 1 Q (by simpa using hP.symm) hQ ∧ T.EvenFamilyStructure := by
  have hp : UnitCircle.UnitCircleRoots T.p.poly := by rw [hP]; intro z hz; simp at hz
  have hτ : T.thinThreshold hp hq ≤ (T.d : ℤ) := by
    rw [hd]
    exact T.p_one_degree_le_four_thinThreshold hp hq hP hdeg
  have hpos := (T.positiveBinaryProduct_of_thinThreshold hp hq hτ).positiveAdmissible
  exact T.key_even hpos 1 Q (by simpa using hP.symm) hQ
    (by rw [hd]; decide) (by omega)

/-- Literal marked companion freeness and actual complex symplectic density
for the dimension-six family, alongside its literal companion thinness. -/
theorem degree_six_p_one_companion_thin_free_dense (T : HGM.Triple)
    (hP : T.p.poly = 1) (hd : T.d = 6)
    (Q : ℤ[X]) (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hq : UnitCircle.UnitCircleRoots T.q.poly) (hdeg : T.q.poly.natDegree ≤ 4) :
    let C := CompanionCoordinates.system T (n := T.d-1) (by have := T.dimension_pos; omega)
    CompanionCoordinates.Thin T 1 Q (by simpa using hP.symm) hQ ∧
      IsFreePair C.A C.B ∧ ¬ IsOfFinOrder C.A ∧ ¬ IsOfFinOrder C.B ∧
      HGM.Zariski.linearClosure (CompanionCoordinates.complexBasis T)
        (CompanionCoordinates.complexGeneratedGroup T) =
        HGM.SymplecticGeneration.symplecticGroup T.companionComplexOmega := by
  have h := T.degree_six_p_one_thin hP hd Q hQ hq hdeg
  exact ⟨h.1,h.2.companion_free,h.2.companion_infinite.1,
    h.2.companion_infinite.2,h.2.companion_dense⟩

/-- Every defect of degree at most four defines the actual triple `(1,q,6)`. -/
def degreeSixDefectTriple (q : HGM.CorePoly) (hdeg : q.poly.natDegree ≤ 4) : HGM.Triple where
  p := CorePoly.one
  q := q
  d := 6
  coprime := isCoprime_one_left
  p_degree_lt := by change (1 : ℝ[X]).natDegree < 6; norm_num
  q_degree_le := by omega

/-- The source paragraph quantified directly over every integral
unit-circle core polynomial `q`, with its actual dimension-six companion group. -/
theorem integral_unitCircle_degree_le_four_thin (q : HGM.CorePoly)
    (hdeg : q.poly.natDegree ≤ 4) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = q.poly) (hq : UnitCircle.UnitCircleRoots q.poly) :
    CompanionCoordinates.Thin (degreeSixDefectTriple q hdeg) 1 Q
      (by simp [degreeSixDefectTriple]) hQ ∧ (degreeSixDefectTriple q hdeg).EvenFamilyStructure :=
  (degreeSixDefectTriple q hdeg).degree_six_p_one_thin rfl rfl Q hQ hq hdeg

end HGM.Triple
