import HGM.Core.Reversible.DualRationalGroups
import HGM.Core.Reversible.DualThinnessTransfer
import HGM.Core.Model.CompanionThinness

/-! # Duality preserves thinness of the actual companion group

This is `rem:dual-thin`. The rational starred map gives the literal generator
identities `A* = -B` and `B* = -A`. The two scalar extensions have relative
index at most two, and rational changes of full lattice preserve infinite
index in the actual complex closure's integral points.
-/

noncomputable section
open Polynomial

namespace HGM.Triple

/-- The closure group is literally the pulled-back complex closure
intersected with the full lattice stabilizer. -/
theorem modelClosureIntegralGroup_eq_closure_lattice (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.modelClosureIntegralGroup P Q hP hQ =
      (Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup).comap
        (T.rationalComplexHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
          ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)) ⊓
      HGM.Core.Lattice.latticeStabilizer T.integralStates := by
  ext g
  exact (T.mem_modelClosureIntegralGroup_iff P Q hP hQ g).trans
    (and_congr Iff.rfl (HGM.Core.Lattice.mem_latticeStabilizer T.integralStates g).symm)

/-- `rem:dual-thin` on the actual rational sequence models, using their
actual complex closures and pointwise integer lattices. -/
theorem dual_modelThin_iff (T : Triple) (ha : T.Admissible) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.ModelThin P Q hP hQ ↔
      (T.dual ha).ModelThin (Q.comp (-X)) (P.comp (-X))
        (T.dual_p_map_int ha Q hQ) (T.dual_q_map_int ha P hP) := by
  let U := T.dual ha
  let Pq := P.map (Int.castRingHom ℚ)
  let Qq := Q.map (Int.castRingHom ℚ)
  let hPq := (intPolynomial_map_rat_real P).trans hP
  let hQq := (intPolynomial_map_rat_real Q).trans hQ
  let Pd := Qq.comp (-X)
  let Qd := Pq.comp (-X)
  let hPd := T.dual_p_map_rat ha Qq hQq
  let hQd := T.dual_q_map_rat ha Pq hPq
  let e := T.rationalStarredEquiv ha Pq Qq hPq hQq
  let E := linearAutConj e
  let F := linearAutConj (T.complexStarredEquiv ha)
  let ρ := T.rationalComplexHom Pq Qq hPq hQq
  let σ := U.rationalComplexHom Pd Qd hPd hQd
  let Γ := (T.rationalModelHom Pq Qq hPq hQq).range
  let Δ := (U.rationalModelHom Pd Qd hPd hQd).range
  let C := Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup
  let D := Zariski.linearClosure U.modelComplexBasis U.complexGeneratedGroup
  have hcommute : ∀ g, F (ρ g) = σ (E g) := T.rationalComplex_starred_conjugate ha Pq Qq hPq hQq
  have hmap := DualThinnessTransfer.map_comap_of_commute E F ρ σ hcommute C
  have hclosure : ((C.comap ρ).map E.toMonoidHom).Commensurable (D.comap σ) := by
    rw [hmap]
    exact HGM.Core.LatticeIndex.commensurable_comap
      (T.complexStarredEquiv_closure_commensurable ha) σ
  have hindex := DualThinnessTransfer.index_eq_zero_iff e Γ (C.comap ρ) Δ (D.comap σ)
    (T.rationalStarredEquiv_group_commensurable ha Pq Qq hPq hQq) hclosure
    T.integralStates U.integralStates
    (T.integralStates_fg Q hQ) (T.integralStates_span Q hQ)
    (U.integralStates_fg (P.comp (-X)) (T.dual_q_map_int ha P hP))
    (U.integralStates_span (P.comp (-X)) (T.dual_q_map_int ha P hP))
  rw [T.modelThin_iff_relativeIndex, U.modelThin_iff_relativeIndex,
    T.modelClosureIntegralGroup_eq_closure_lattice,
    U.modelClosureIntegralGroup_eq_closure_lattice]
  simpa only [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
    Γ, Δ, C, D, ρ, σ, Pq, Qq, Pd, Qd, U] using hindex

/-- The manuscript's exact thinness equivalence for the literal companion
groups in their complex closures with the standard integer coordinate lattices. -/
theorem dual_thin_iff (T : Triple) (ha : T.Admissible) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    CompanionCoordinates.Thin T P Q hP hQ ↔
      CompanionCoordinates.Thin (T.dual ha) (Q.comp (-X)) (P.comp (-X))
        (T.dual_p_map_int ha Q hQ) (T.dual_q_map_int ha P hP) := by
  rw [CompanionCoordinates.thin_iff_modelThin, CompanionCoordinates.thin_iff_modelThin]
  exact T.dual_modelThin_iff ha P Q hP hQ

end HGM.Triple
