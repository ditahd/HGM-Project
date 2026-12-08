import HGM.Core.Model.Thinness

/-! # Integer-linear automorphisms of the actual sequence lattice

Every integer-linear automorphism of the pointwise integer sequence lattice
extends uniquely to its full rational recurrence space. Thus the rational
lattice stabilizer used for thinness is exactly the usual integer general
linear group, with the complex-closure condition pulled back along genuine
scalar extension.
-/

noncomputable section
open scoped BigOperators
open Polynomial

namespace HGM.Triple

/-- The initial-coordinate unit vectors are actual integer sequences. -/
def integralBasisVector (T : HGM.Triple) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (i : Fin T.d) : T.integralStates := by
  let E := T.rationalInitialEquiv (Q.map (Int.castRingHom ℚ))
    ((intPolynomial_map_rat_real Q).trans hQ)
  refine ⟨E.symm (Pi.basisFun ℚ (Fin T.d) i), ?_⟩
  rw [T.integralStates_eq_comap Q hQ]
  change E (E.symm (Pi.basisFun ℚ (Fin T.d) i)) ∈ HGM.integerCoordinateLattice _
  rw [E.apply_symm_apply, HGM.integerCoordinateLattice_eq_span]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- Integer initial values give an actual integer expansion in the initial
unit sequences. -/
theorem integralBasisVector_expansion (T : HGM.Triple) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (a : T.integralStates) :
    ∃ z : Fin T.d → ℤ, a = ∑ i, z i • T.integralBasisVector Q hQ i := by
  classical
  let E := T.rationalInitialEquiv (Q.map (Int.castRingHom ℚ))
    ((intPolynomial_map_rat_real Q).trans hQ)
  have ha := Eq.mp (congrArg
    (fun L : Submodule ℤ T.rationalStates => (a : T.rationalStates) ∈ L)
    (T.integralStates_eq_comap Q hQ)) a.property
  change ∀ i, ∃ z : ℤ, (z : ℚ) = E (a : T.rationalStates) i at ha
  choose z hz using ha
  have hbi (i : Fin T.d) : E (T.integralBasisVector Q hQ i : T.rationalStates) =
      Pi.basisFun ℚ (Fin T.d) i := by
    change E (E.symm (Pi.basisFun ℚ (Fin T.d) i)) = _
    exact E.apply_symm_apply _
  refine ⟨z, ?_⟩
  apply Subtype.ext
  apply E.injective
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_zsmul, hbi]
  ext i
  simp [Pi.basisFun_apply, Pi.single_apply, ← Int.cast_smul_eq_zsmul ℚ, hz]

/-- Rational extension of an integer-linear lattice map in the actual initial
basis. -/
def integerExtensionMap (T : HGM.Triple) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (f : T.integralStates →ₗ[ℤ] T.integralStates) :
    T.rationalStates →ₗ[ℚ] T.rationalStates :=
  ((Pi.basisFun ℚ (Fin T.d)).map
    (T.rationalInitialEquiv (Q.map (Int.castRingHom ℚ))
      ((intPolynomial_map_rat_real Q).trans hQ)).symm).constr ℚ
    (fun i => (f (T.integralBasisVector Q hQ i) : T.rationalStates))

@[simp] theorem integerExtensionMap_apply_integral (T : HGM.Triple) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (f : T.integralStates →ₗ[ℤ] T.integralStates) (a : T.integralStates) :
    T.integerExtensionMap Q hQ f a = (f a : T.rationalStates) := by
  classical
  obtain ⟨z, hz⟩ := T.integralBasisVector_expansion Q hQ a
  rw [hz]
  simp only [map_sum, map_zsmul, Submodule.coe_sum, Submodule.coe_smul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change T.integerExtensionMap Q hQ f
    (((Pi.basisFun ℚ (Fin T.d)).map
      (T.rationalInitialEquiv (Q.map (Int.castRingHom ℚ))
        ((intPolynomial_map_rat_real Q).trans hQ)).symm) i) = _
  exact Module.Basis.constr_basis _ _ _ _

/-- Unique rational extension of an integer-linear lattice automorphism. -/
def integerExtension (T : HGM.Triple) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (f : T.integralStates ≃ₗ[ℤ] T.integralStates) :
    T.rationalStates ≃ₗ[ℚ] T.rationalStates :=
  LinearEquiv.ofLinear (T.integerExtensionMap Q hQ f.toLinearMap)
    (T.integerExtensionMap Q hQ f.symm.toLinearMap)
    (LinearMap.ext_on (T.integralStates_span Q hQ) (by
      intro a ha
      change T.integerExtensionMap Q hQ f.toLinearMap
        (T.integerExtensionMap Q hQ f.symm.toLinearMap a) = a
      rw [T.integerExtensionMap_apply_integral Q hQ f.symm.toLinearMap ⟨a, ha⟩,
        T.integerExtensionMap_apply_integral Q hQ f.toLinearMap]
      exact congrArg (fun x : T.integralStates => (x : T.rationalStates)) (f.apply_symm_apply ⟨a, ha⟩)))
    (LinearMap.ext_on (T.integralStates_span Q hQ) (by
      intro a ha
      change T.integerExtensionMap Q hQ f.symm.toLinearMap
        (T.integerExtensionMap Q hQ f.toLinearMap a) = a
      rw [T.integerExtensionMap_apply_integral Q hQ f.toLinearMap ⟨a, ha⟩,
        T.integerExtensionMap_apply_integral Q hQ f.symm.toLinearMap]
      exact congrArg (fun x : T.integralStates => (x : T.rationalStates)) (f.symm_apply_apply ⟨a, ha⟩)))

@[simp] theorem integerExtension_apply_integral (T : HGM.Triple) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (f : T.integralStates ≃ₗ[ℤ] T.integralStates) (a : T.integralStates) :
    T.integerExtension Q hQ f a = (f a : T.rationalStates) :=
  T.integerExtensionMap_apply_integral Q hQ f.toLinearMap a

/-- The extension preserves exactly the integer lattice. -/
theorem integerExtension_lattice (T : HGM.Triple) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (f : T.integralStates ≃ₗ[ℤ] T.integralStates) (a : T.rationalStates) :
    T.integerExtension Q hQ f a ∈ T.integralStates ↔ a ∈ T.integralStates := by
  constructor
  · intro ha
    have hback := (f.symm ⟨T.integerExtension Q hQ f a, ha⟩).property
    have he := T.integerExtension_apply_integral Q hQ f.symm
      ⟨T.integerExtension Q hQ f a, ha⟩
    change T.integerExtensionMap Q hQ f.symm.toLinearMap
      (T.integerExtension Q hQ f a) = _ at he
    change (T.integerExtension Q hQ f).symm (T.integerExtension Q hQ f a) = _ at he
    rw [LinearEquiv.symm_apply_apply] at he
    exact he.symm ▸ hback
  · intro ha
    rw [T.integerExtension_apply_integral Q hQ f ⟨a, ha⟩]
    exact (f ⟨a, ha⟩).property

/-- Extension from the actual integer lattice is a group homomorphism. -/
def integerExtensionHom (T : HGM.Triple) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    (T.integralStates ≃ₗ[ℤ] T.integralStates) →*
      (T.rationalStates ≃ₗ[ℚ] T.rationalStates) where
  toFun := T.integerExtension Q hQ
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext_on (T.integralStates_span Q hQ)
    intro a ha
    exact T.integerExtension_apply_integral Q hQ 1 ⟨a, ha⟩
  map_mul' f g := by
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext_on (T.integralStates_span Q hQ)
    intro a ha
    change T.integerExtension Q hQ (f*g) a =
      T.integerExtension Q hQ f (T.integerExtension Q hQ g a)
    rw [T.integerExtension_apply_integral Q hQ (f*g) ⟨a, ha⟩,
      T.integerExtension_apply_integral Q hQ g ⟨a, ha⟩,
      T.integerExtension_apply_integral Q hQ f]
    rfl

/-- Extending a restricted closure-lattice automorphism recovers that exact
rational automorphism, because the integer lattice has full rational span. -/
theorem integerExtension_restriction (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (g : T.modelClosureIntegralGroup P Q hP hQ) :
    T.integerExtension Q hQ (T.modelClosureLatticeHom P Q hP hQ g) = g.val := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on (T.integralStates_span Q hQ)
  intro a ha
  exact T.integerExtension_apply_integral Q hQ _ ⟨a, ha⟩

/-- The actual complex closure inside the usual general linear group of the
integer sequence lattice. -/
def modelIntegerClosureGroup (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    Subgroup (T.integralStates ≃ₗ[ℤ] T.integralStates) :=
  (HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup).comap
    ((T.rationalComplexHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)).comp
      (T.integerExtensionHom Q hQ))

/-- Exact identification of the rational closure-lattice stabilizer with the
complex closure inside `GL(Λ)` over ℤ. -/
def modelIntegerClosureEquiv (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.modelClosureIntegralGroup P Q hP hQ ≃* T.modelIntegerClosureGroup P Q hP hQ where
  toFun g := ⟨T.modelClosureLatticeHom P Q hP hQ g, by
    change T.rationalComplexHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)
      (T.integerExtension Q hQ (T.modelClosureLatticeHom P Q hP hQ g)) ∈
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup
    rw [T.integerExtension_restriction]
    exact g.property.1⟩
  invFun f := ⟨T.integerExtension Q hQ f.val,
    (T.mem_modelClosureIntegralGroup_iff P Q hP hQ _).mpr
      ⟨f.property, T.integerExtension_lattice Q hQ f.val⟩⟩
  left_inv g := Subtype.ext (T.integerExtension_restriction P Q hP hQ g)
  right_inv f := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro a
    apply Subtype.ext
    exact T.integerExtension_apply_integral Q hQ f.val a
  map_mul' f g := Subtype.ext ((T.modelClosureLatticeHom P Q hP hQ).map_mul f g)

/-- The actual action of the canonical group on integer sequences, with
codomain the complex closure inside the integer general linear group. -/
def integerClosureModelHom (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.modelGeneratedGroup →* T.modelIntegerClosureGroup P Q hP hQ :=
  (T.modelIntegerClosureEquiv P Q hP hQ).toMonoidHom.comp
    (T.closureIntegralModelHom P Q hP hQ)

@[simp] theorem integerClosureModelHom_apply (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (g : T.modelGeneratedGroup) (a : T.integralStates) :
    ((((T.integerClosureModelHom P Q hP hQ g).val a : T.integralStates) :
      T.rationalStates) : T.ModelSpace) = g.val a := rfl

/-- The thinness index is exactly the index of the actual integer-sequence
action inside the complex closure's subgroup of `GL(Λ)` over ℤ. -/
theorem modelThin_iff_integerGL_index (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.ModelThin P Q hP hQ ↔ (T.integerClosureModelHom P Q hP hQ).range.index = 0 := by
  unfold ModelThin integerClosureModelHom
  rw [← MonoidHom.map_range]
  rw [Subgroup.index_map_of_bijective
    (f := (T.modelIntegerClosureEquiv P Q hP hQ).toMonoidHom)
    (T.modelIntegerClosureEquiv P Q hP hQ).bijective]

end HGM.Triple
