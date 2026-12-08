import HGM.Core.Reversible.DualRational
import HGM.Core.Model.Thinness
import HGM.Core.Zariski.Transport
import HGM.Core.Reversible.DualSignedGroups

/-! # Literal rational and complex dual generator conjugacies -/

noncomputable section
open Polynomial
open scoped TensorProduct

namespace HGM.Triple

theorem dual_p_map_int (T : Triple) (ha : T.Admissible) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    (Q.comp (-X)).map (Int.castRingHom ℝ) = (T.dual ha).p.poly := by
  simpa only [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
    CorePoly.vee_poly] using congrArg (fun p : ℝ[X] => p.comp (-X)) hQ

theorem dual_q_map_int (T : Triple) (ha : T.Admissible) (P : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly) :
    (P.comp (-X)).map (Int.castRingHom ℝ) = (T.dual ha).q.poly := by
  simpa only [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
    CorePoly.vee_poly] using congrArg (fun p : ℝ[X] => p.comp (-X)) hP

/-- The two actual rational restrictions, named for the group comparison. -/
def rationalModelA (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) : T.rationalStates ≃ₗ[ℚ] T.rationalStates :=
  T.rationalModelHom P Q hP hQ ⟨T.system.A, Subgroup.subset_closure (by simp)⟩

def rationalModelB (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) : T.rationalStates ≃ₗ[ℚ] T.rationalStates :=
  T.rationalModelHom P Q hP hQ ⟨T.system.B, Subgroup.subset_closure (by simp)⟩

@[simp] theorem rationalStarredEquiv_symm_cast (T : Triple) (ha : T.Admissible) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a : (T.dual ha).rationalStates) :
    ((T.rationalStarredEquiv ha P Q hP hQ).symm a : T.ModelSpace) =
      (T.starredEquiv ha).symm a := by
  apply (T.starredEquiv ha).injective
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg (fun x : (T.dual ha).rationalStates => (x : (T.dual ha).ModelSpace))
    ((T.rationalStarredEquiv ha P Q hP hQ).apply_symm_apply a)

theorem rationalStarredEquiv_map_A (T : Triple) (ha : T.Admissible) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a : T.rationalStates) :
    T.rationalStarredEquiv ha P Q hP hQ (T.rationalModelA P Q hP hQ a) =
      -((T.dual ha).rationalModelB (Q.comp (-X)) (P.comp (-X))
        (T.dual_p_map_rat ha Q hQ) (T.dual_q_map_rat ha P hP)
          (T.rationalStarredEquiv ha P Q hP hQ a)) := by
  apply Subtype.ext
  change T.starredEquiv ha (T.system.A a) = -(T.dual ha).system.B (T.starredEquiv ha a)
  rw [T.starredEquiv_original_A, RankOneSystem.B_apply, neg_neg]

theorem rationalStarredEquiv_map_B (T : Triple) (ha : T.Admissible) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (a : T.rationalStates) :
    T.rationalStarredEquiv ha P Q hP hQ (T.rationalModelB P Q hP hQ a) =
      -((T.dual ha).rationalModelA (Q.comp (-X)) (P.comp (-X))
        (T.dual_p_map_rat ha Q hQ) (T.dual_q_map_rat ha P hP)
          (T.rationalStarredEquiv ha P Q hP hQ a)) := by
  apply Subtype.ext
  exact T.starredEquiv_original_B ha a

theorem rationalStarredEquiv_conjugate_A (T : Triple) (ha : T.Admissible) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    linearAutConj (T.rationalStarredEquiv ha P Q hP hQ) (T.rationalModelA P Q hP hQ) =
      LinearEquiv.neg ℚ * (T.dual ha).rationalModelB (Q.comp (-X)) (P.comp (-X))
        (T.dual_p_map_rat ha Q hQ) (T.dual_q_map_rat ha P hP) := by
  apply LinearEquiv.ext
  intro a
  rw [linearAutConj_apply, T.rationalStarredEquiv_map_A, LinearEquiv.apply_symm_apply]
  rfl

theorem rationalStarredEquiv_conjugate_B (T : Triple) (ha : T.Admissible) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    linearAutConj (T.rationalStarredEquiv ha P Q hP hQ) (T.rationalModelB P Q hP hQ) =
      LinearEquiv.neg ℚ * (T.dual ha).rationalModelA (Q.comp (-X)) (P.comp (-X))
        (T.dual_p_map_rat ha Q hQ) (T.dual_q_map_rat ha P hP) := by
  apply LinearEquiv.ext
  intro a
  rw [linearAutConj_apply, T.rationalStarredEquiv_map_B, LinearEquiv.apply_symm_apply]
  rfl

/-- The complex dual map is the actual scalar extension of the recognized
real map, on the actual complex model spaces. -/
def complexStarredEquiv (T : Triple) (ha : T.Admissible) :
    T.ComplexModelSpace ≃ₗ[ℂ] (T.dual ha).ComplexModelSpace :=
  (T.starredEquiv ha).baseChange ℝ ℂ T.ModelSpace (T.dual ha).ModelSpace

@[simp] theorem complexStarredEquiv_tmul (T : Triple) (ha : T.Admissible)
    (z : ℂ) (a : T.ModelSpace) :
    T.complexStarredEquiv ha (z ⊗ₜ[ℝ] a) = z ⊗ₜ[ℝ] T.starredEquiv ha a := rfl

theorem complexStarredEquiv_map_A (T : Triple) (ha : T.Admissible)
    (a : T.ComplexModelSpace) :
    T.complexStarredEquiv ha (T.complexA a) =
      -((T.dual ha).complexB (T.complexStarredEquiv ha a)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z a =>
    change z ⊗ₜ[ℝ] T.starredEquiv ha (T.system.A a) =
      -(z ⊗ₜ[ℝ] (T.dual ha).system.B (T.starredEquiv ha a))
    rw [T.starredEquiv_original_A, RankOneSystem.B_apply, TensorProduct.tmul_neg, neg_neg]
  | add a b ha hb => simp only [map_add, neg_add, ha, hb]

theorem complexStarredEquiv_map_B (T : Triple) (ha : T.Admissible)
    (a : T.ComplexModelSpace) :
    T.complexStarredEquiv ha (T.complexB a) =
      -((T.dual ha).complexA (T.complexStarredEquiv ha a)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z a =>
    change z ⊗ₜ[ℝ] T.starredEquiv ha (T.system.B a) =
      -(z ⊗ₜ[ℝ] (T.dual ha).system.A (T.starredEquiv ha a))
    rw [T.starredEquiv_original_B, TensorProduct.tmul_neg]
  | add a b ha hb => simp only [map_add, neg_add, ha, hb]

theorem complexStarredEquiv_conjugate_A (T : Triple) (ha : T.Admissible) :
    linearAutConj (T.complexStarredEquiv ha) T.complexA =
      LinearEquiv.neg ℂ * (T.dual ha).complexB := by
  apply LinearEquiv.ext
  intro a
  rw [linearAutConj_apply, T.complexStarredEquiv_map_A, LinearEquiv.apply_symm_apply]
  rfl

theorem complexStarredEquiv_conjugate_B (T : Triple) (ha : T.Admissible) :
    linearAutConj (T.complexStarredEquiv ha) T.complexB =
      LinearEquiv.neg ℂ * (T.dual ha).complexA := by
  apply LinearEquiv.ext
  intro a
  rw [linearAutConj_apply, T.complexStarredEquiv_map_B, LinearEquiv.apply_symm_apply]
  rfl

/-- Conjugating the original rational group gives exactly the negative
dual pair, not its image in a projective group. -/
theorem rationalStarredEquiv_group (T : Triple) (ha : T.Admissible) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    ((T.rationalModelHom P Q hP hQ).range).map
      (linearAutConj (T.rationalStarredEquiv ha P Q hP hQ)).toMonoidHom =
    Subgroup.closure
      {LinearEquiv.neg ℚ * (T.dual ha).rationalModelA (Q.comp (-X)) (P.comp (-X))
        (T.dual_p_map_rat ha Q hQ) (T.dual_q_map_rat ha P hP),
       LinearEquiv.neg ℚ * (T.dual ha).rationalModelB (Q.comp (-X)) (P.comp (-X))
        (T.dual_p_map_rat ha Q hQ) (T.dual_q_map_rat ha P hP)} := by
  rw [T.rationalModelHom_range_eq_closure, MonoidHom.map_closure,
    Set.image_pair]
  change Subgroup.closure {linearAutConj (T.rationalStarredEquiv ha P Q hP hQ)
      (T.rationalModelA P Q hP hQ), linearAutConj (T.rationalStarredEquiv ha P Q hP hQ)
      (T.rationalModelB P Q hP hQ)} = _
  rw [T.rationalStarredEquiv_conjugate_A, T.rationalStarredEquiv_conjugate_B, Set.pair_comm]

theorem complexStarredEquiv_group (T : Triple) (ha : T.Admissible) :
    T.complexGeneratedGroup.map (linearAutConj (T.complexStarredEquiv ha)).toMonoidHom =
      Subgroup.closure {LinearEquiv.neg ℂ * (T.dual ha).complexA,
        LinearEquiv.neg ℂ * (T.dual ha).complexB} := by
  rw [complexGeneratedGroup, MonoidHom.map_closure, Set.image_pair]
  change Subgroup.closure {linearAutConj (T.complexStarredEquiv ha) T.complexA,
    linearAutConj (T.complexStarredEquiv ha) T.complexB} = _
  rw [T.complexStarredEquiv_conjugate_A, T.complexStarredEquiv_conjugate_B, Set.pair_comm]

/-- Real scalar extension commutes with this same rational conjugacy. -/
theorem realExtension_starred_conjugate (T : Triple) (ha : T.Admissible) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (g : T.rationalStates ≃ₗ[ℚ] T.rationalStates) :
    (T.dual ha).realExtension (Q.comp (-X)) (P.comp (-X))
      (T.dual_p_map_rat ha Q hQ) (T.dual_q_map_rat ha P hP)
      (linearAutConj (T.rationalStarredEquiv ha P Q hP hQ) g) =
    linearAutConj (T.starredEquiv ha) (T.realExtension P Q hP hQ g) := by
  apply LinearEquiv.toLinearMap_injective
  apply (T.dual ha).realMap_ext_rational (Q.comp (-X)) (P.comp (-X))
    (T.dual_p_map_rat ha Q hQ) (T.dual_q_map_rat ha P hP)
  intro a
  rw [LinearEquiv.coe_toLinearMap, (T.dual ha).realExtension_apply_rational]
  change T.starredEquiv ha
      (g ((T.rationalStarredEquiv ha P Q hP hQ).symm a) : T.ModelSpace) =
    T.starredEquiv ha (T.realExtension P Q hP hQ g ((T.starredEquiv ha).symm a))
  rw [← T.rationalStarredEquiv_symm_cast ha P Q hP hQ a, T.realExtension_apply_rational]

/-- The commuting square of rational and complex automorphisms uses the
actual scalar extensions on both sides. -/
theorem rationalComplex_starred_conjugate (T : Triple) (ha : T.Admissible) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (g : T.rationalStates ≃ₗ[ℚ] T.rationalStates) :
    linearAutConj (T.complexStarredEquiv ha) (T.rationalComplexHom P Q hP hQ g) =
    (T.dual ha).rationalComplexHom (Q.comp (-X)) (P.comp (-X))
      (T.dual_p_map_rat ha Q hQ) (T.dual_q_map_rat ha P hP)
      (linearAutConj (T.rationalStarredEquiv ha P Q hP hQ) g) := by
  change linearAutConj (T.complexStarredEquiv ha)
      (T.complexEquiv (T.realExtension P Q hP hQ g)) =
    (T.dual ha).complexEquiv ((T.dual ha).realExtension (Q.comp (-X)) (P.comp (-X))
      (T.dual_p_map_rat ha Q hQ) (T.dual_q_map_rat ha P hP)
      (linearAutConj (T.rationalStarredEquiv ha P Q hP hQ) g))
  rw [T.realExtension_starred_conjugate]
  apply LinearEquiv.ext
  intro a
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul z a => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The rational generated groups are commensurable after the actual
rational starred change of basis. -/
theorem rationalStarredEquiv_group_commensurable (T : Triple) (ha : T.Admissible) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (((T.rationalModelHom P Q hP hQ).range).map
      (linearAutConj (T.rationalStarredEquiv ha P Q hP hQ)).toMonoidHom).Commensurable
      ((T.dual ha).rationalModelHom (Q.comp (-X)) (P.comp (-X))
        (T.dual_p_map_rat ha Q hQ) (T.dual_q_map_rat ha P hP)).range := by
  rw [T.rationalStarredEquiv_group, (T.dual ha).rationalModelHom_range_eq_closure]
  exact (DualSignedGroups.commensurable _ _ (LinearEquiv.neg ℚ)
    (by apply LinearEquiv.ext; intro a; exact neg_neg a)
    (by intro g; apply LinearEquiv.ext; intro a; exact (map_neg g a).symm)).symm

/-- Their actual complex polynomial closures are commensurable after the
same conjugacy. This uses closure of the two scalar cosets. -/
theorem complexStarredEquiv_closure_commensurable (T : Triple) (ha : T.Admissible) :
    ((Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup).map
      (linearAutConj (T.complexStarredEquiv ha)).toMonoidHom).Commensurable
      (Zariski.linearClosure (T.dual ha).modelComplexBasis (T.dual ha).complexGeneratedGroup) := by
  rw [Zariski.linearClosure_conjugate_basis T.modelComplexBasis (T.dual ha).modelComplexBasis,
    T.complexStarredEquiv_group]
  exact Zariski.linearClosure_commensurable_of_sup_zpowers_eq
    (T.dual ha).modelComplexBasis _ _ (LinearEquiv.neg ℂ)
    Zariski.negAut_mul_self Zariski.negAut_central
    (DualSignedGroups.common_extension _ _ (LinearEquiv.neg ℂ)
      (by apply LinearEquiv.ext; intro a; exact neg_neg a))

end HGM.Triple
