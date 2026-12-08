import HGM.Core.Reversible.DualityTransport
import HGM.Core.Model.Lattice

/-! # The actual rational isomorphism for duality

The real recognition isomorphism restricts to the pointwise rational sequence
spaces. Rationality is proved on the canonical cyclic orbit, whose image is
the ordinary shift orbit of the dual distinguished sequence.
-/

noncomputable section
open Polynomial

namespace HGM.Triple

/-- Negating the variable gives the rational polynomial of the dual defect. -/
theorem dual_p_map_rat (T : Triple) (ha : T.Admissible) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (Q.comp (-X)).map (Rat.castHom ℝ) = (T.dual ha).p.poly := by
  simpa only [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
    CorePoly.vee_poly] using congrArg (fun p : ℝ[X] => p.comp (-X)) hQ

theorem dual_q_map_rat (T : Triple) (ha : T.Admissible) (P : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly) :
    (P.comp (-X)).map (Rat.castHom ℝ) = (T.dual ha).q.poly := by
  simpa only [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
    CorePoly.vee_poly] using congrArg (fun p : ℝ[X] => p.comp (-X)) hP

/-- The actual rational dual map carries the old `A` action to the new `X`. -/
theorem starredEquiv_original_A (T : Triple) (ha : T.Admissible) (a : T.ModelSpace) :
    T.starredEquiv ha (T.system.A a) = (T.dual ha).system.X (T.starredEquiv ha a) :=
  T.starredEquiv_X ha a

/-- The old `X` action becomes the new `A` action under the same isomorphism. -/
theorem starredEquiv_original_X (T : Triple) (ha : T.Admissible) (a : T.ModelSpace) :
    T.starredEquiv ha (T.system.X a) = (T.dual ha).system.A (T.starredEquiv ha a) := by
  let D := T.starredSystem ha
  have h : T.starredEquiv ha (D.A a) = (T.dual ha).system.A (T.starredEquiv ha a) := by
    have hU := (T.starredHom ha).map_U (D.X a)
    change T.starredEquiv ha (D.U (D.X a)) =
      (T.dual ha).system.U (T.starredEquiv ha (D.X a)) at hU
    rw [RankOneSystem.A_apply, map_neg, hU]
    exact congrArg (fun v => -(T.dual ha).system.U v) (T.starredEquiv_X ha a)
  rw [T.starredSystem_A ha] at h
  exact h

/-- These are the literal generator identities behind `rem:dual-thin`. -/
theorem starredEquiv_original_B (T : Triple) (ha : T.Admissible) (a : T.ModelSpace) :
    T.starredEquiv ha (T.system.B a) = -((T.dual ha).system.A (T.starredEquiv ha a)) := by
  rw [RankOneSystem.B_apply, map_neg, T.starredEquiv_original_X]

/-- The cyclic `A` orbit becomes the dual shift orbit, including negative powers. -/
theorem starredEquiv_A_zpow (T : Triple) (ha : T.Admissible) (n : ℤ) (a : T.ModelSpace) :
    T.starredEquiv ha ((T.system.A ^ n) a) =
      ((T.dual ha).system.X ^ n) (T.starredEquiv ha a) :=
  (T.starredHom ha).map_X_zpow n a

/-- The canonical dual map preserves the actual pointwise rational structures. -/
theorem starredEquiv_rational (T : Triple) (ha : T.Admissible) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a : T.ModelSpace)
    (haq : T.RationalSequence a) : (T.dual ha).RationalSequence (T.starredEquiv ha a) := by
  let U := T.dual ha
  have hPe := T.dual_p_map_rat ha Q hQ
  have hQe := T.dual_q_map_rat ha P hP
  have he : U.RationalSequence U.e := U.e_rational _ _ hPe hQe
  have horbit (n : ℤ) : U.RationalSequence ((U.system.X ^ n) U.e) := by
    intro k
    change ∃ r : ℚ, (r : ℝ) = (Sequence.shift U.d U.delta.coeff ^ n) U.e k
    simpa only [Sequence.shift_zpow_apply] using he (k + n)
  obtain ⟨p, rfl⟩ := T.rationalSequence_eq_rationalOrbit P Q hP hQ a haq
  clear haq
  induction p using Finsupp.induction_linear with
  | zero =>
    change (T.starredEquiv ha (T.system.rationalOrbit 0)) ∈ U.rationalStates
    simpa only [RankOneSystem.rationalOrbit_zero, map_zero] using U.rationalStates.zero_mem
  | add p q hp hq =>
    change T.starredEquiv ha (T.system.rationalOrbit (p+q)) ∈ U.rationalStates
    rw [RankOneSystem.rationalOrbit_add, map_add]
    exact U.rationalStates.add_mem hp hq
  | single n r =>
    have heq : T.starredEquiv ha T.system.e = U.e := T.starredEquiv_e ha
    rw [RankOneSystem.rationalOrbit_single, map_smul, T.starredEquiv_A_zpow, heq]
    change ((r : ℝ) • ((U.system.X ^ n) U.e)) ∈ U.rationalStates
    exact U.rationalStates.smul_mem r (horbit n)

/-- Restriction of the actual recognition map to the actual rational states. -/
def rationalStarredMap (T : Triple) (ha : T.Admissible) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    T.rationalStates →ₗ[ℚ] (T.dual ha).rationalStates where
  toFun a := ⟨T.starredEquiv ha a, T.starredEquiv_rational ha P Q hP hQ a a.property⟩
  map_add' a b := Subtype.ext ((T.starredEquiv ha).map_add a b)
  map_smul' r a := by
    apply Subtype.ext
    change T.starredEquiv ha ((r : ℝ) • (a : T.ModelSpace)) =
      (r : ℝ) • T.starredEquiv ha a
    exact (T.starredEquiv ha).map_smul (r : ℝ) a

@[simp] theorem rationalStarredMap_cast (T : Triple) (ha : T.Admissible) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a : T.rationalStates) :
    (T.rationalStarredMap ha P Q hP hQ a : (T.dual ha).ModelSpace) = T.starredEquiv ha a := rfl

/-- The rational restriction is an isomorphism, with bijectivity derived from
its verified real injection and the actual dimensions of both rational models. -/
def rationalStarredEquiv (T : Triple) (ha : T.Admissible) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    T.rationalStates ≃ₗ[ℚ] (T.dual ha).rationalStates :=
  LinearEquiv.ofBijective (T.rationalStarredMap ha P Q hP hQ) (by
    have hinj : Function.Injective (T.rationalStarredMap ha P Q hP hQ) := by
      intro a b hab
      apply Subtype.ext
      apply (T.starredEquiv ha).injective
      exact congrArg (fun x : (T.dual ha).rationalStates => (x : (T.dual ha).ModelSpace)) hab
    have hdim : Module.finrank ℚ T.rationalStates =
        Module.finrank ℚ (T.dual ha).rationalStates := by
      rw [T.rationalStates_finrank Q hQ,
        (T.dual ha).rationalStates_finrank _ (T.dual_q_map_rat ha P hP), dual_d]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩)

@[simp] theorem rationalStarredEquiv_cast (T : Triple) (ha : T.Admissible) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a : T.rationalStates) :
    (T.rationalStarredEquiv ha P Q hP hQ a : (T.dual ha).ModelSpace) = T.starredEquiv ha a := rfl

end HGM.Triple
