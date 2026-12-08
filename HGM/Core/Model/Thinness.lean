import HGM.Core.Model.Lattice
import HGM.Core.Model.Density
import HGM.Core.Model.CompanionBasis
import HGM.Core.LinearAlgebra.OrthogonalGeneration

/-! # Thinness of the actual recurrence representation

The ambient integral group consists of rational sequence automorphisms whose
complex scalar extensions lie in the actual complex Zariski closure and which
preserve the pointwise integer sequence lattice. Restricting these maps to the
lattice gives faithful integer-linear automorphisms.
-/

noncomputable section
open scoped BigOperators TensorProduct
open LinearMap (BilinForm)
open Polynomial

namespace HGM.Triple

/-- The real extension of a rational sequence map, in the actual initial-value
coordinates. -/
def realExtensionMap (T : HGM.Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (f : T.rationalStates →ₗ[ℚ] T.rationalStates) : T.ModelSpace →ₗ[ℝ] T.ModelSpace where
  toFun x := ∑ i : Fin T.d, T.modelCoordinates x i •
    (f ((T.rationalInitialEquiv Q hQ).symm (Pi.basisFun ℚ (Fin T.d) i)) : T.ModelSpace)
  map_add' x y := by simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

@[simp] theorem realExtensionMap_apply_rational (T : HGM.Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (f : T.rationalStates →ₗ[ℚ] T.rationalStates) (a : T.rationalStates) :
    T.realExtensionMap Q hQ f a = (f a : T.ModelSpace) := by
  classical
  let E := T.rationalInitialEquiv Q hQ
  have ha : a = ∑ i : Fin T.d, E a i • E.symm (Pi.basisFun ℚ (Fin T.d) i) := by
    apply E.injective
    simp only [map_sum, map_smul, E.apply_symm_apply]
    exact (Pi.basisFun ℚ (Fin T.d)).sum_repr (E a) |>.symm
  calc
    T.realExtensionMap Q hQ f a =
        ((f (∑ i : Fin T.d, E a i • E.symm (Pi.basisFun ℚ (Fin T.d) i))) : T.ModelSpace) := by
      simp only [realExtensionMap, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact (T.modelCoordinates_apply a i).trans (T.rationalInitial_cast a i).symm
    _ = (f a : T.ModelSpace) := by rw [← ha]

/-- Equality on the canonical rational structure determines a real linear map. -/
theorem realMap_ext_rational (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    {f g : T.ModelSpace →ₗ[ℝ] T.ModelSpace}
    (h : ∀ a : T.rationalStates, f a = g a) : f = g :=
  LinearMap.ext_on_range (T.rationalStates_span_real P Q hP hQ) h

/-- Every rational sequence automorphism has its genuine real scalar extension. -/
def realExtension (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (f : T.rationalStates ≃ₗ[ℚ] T.rationalStates) : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace :=
  LinearEquiv.ofLinear (T.realExtensionMap Q hQ f.toLinearMap)
    (T.realExtensionMap Q hQ f.symm.toLinearMap)
    (T.realMap_ext_rational P Q hP hQ (by intro a; simp))
    (T.realMap_ext_rational P Q hP hQ (by intro a; simp))

@[simp] theorem realExtension_apply_rational (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly)
    (f : T.rationalStates ≃ₗ[ℚ] T.rationalStates) (a : T.rationalStates) :
    T.realExtension P Q hP hQ f a = (f a : T.ModelSpace) :=
  T.realExtensionMap_apply_rational Q hQ f.toLinearMap a

/-- Real scalar extension is multiplicative. -/
def realExtensionHom (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (T.rationalStates ≃ₗ[ℚ] T.rationalStates) →* (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace) where
  toFun := T.realExtension P Q hP hQ
  map_one' := LinearEquiv.toLinearMap_injective
    (T.realMap_ext_rational P Q hP hQ (by intro a; simp))
  map_mul' f g := LinearEquiv.toLinearMap_injective
    (T.realMap_ext_rational P Q hP hQ (by intro a; simp))

/-- Complex scalar extension of real model automorphisms. -/
def complexExtensionHom (T : HGM.Triple) :
    (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace) →* (T.ComplexModelSpace ≃ₗ[ℂ] T.ComplexModelSpace) where
  toFun := T.complexEquiv
  map_one' := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul z x => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  map_mul' f g := by
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul z x => rfl
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The complex extension of a rational sequence automorphism. -/
def rationalComplexHom (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (T.rationalStates ≃ₗ[ℚ] T.rationalStates) →*
      (T.ComplexModelSpace ≃ₗ[ℂ] T.ComplexModelSpace) :=
  T.complexExtensionHom.comp (T.realExtensionHom P Q hP hQ)

/-- The rational restriction is generated by precisely the restrictions of
the two actual canonical generators. -/
theorem rationalModelHom_range_eq_closure (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    (T.rationalModelHom P Q hP hQ).range =
      Subgroup.closure
        {T.rationalModelHom P Q hP hQ ⟨T.system.A, Subgroup.subset_closure (by simp)⟩,
         T.rationalModelHom P Q hP hQ ⟨T.system.B, Subgroup.subset_closure (by simp)⟩} := by
  let ρ := T.rationalModelHom P Q hP hQ
  have htop : Subgroup.closure (T.modelGeneratedGroup.subtype ⁻¹'
      ({T.system.A, T.system.B} : Set (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace))) = ⊤ :=
    Subgroup.closure_preimage_eq_top _
  rw [MonoidHom.range_eq_map, ← htop, MonoidHom.map_closure]
  congr 1
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    rcases Set.mem_insert_iff.mp hg with hA | hB
    · have hgA : g = ⟨T.system.A, Subgroup.subset_closure (by simp)⟩ := Subtype.ext hA
      rw [hgA]
      exact Set.mem_insert _ _
    · have hgB : g = ⟨T.system.B, Subgroup.subset_closure (by simp)⟩ :=
        Subtype.ext (Set.mem_singleton_iff.mp hB)
      rw [hgB]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · intro hf
    rcases Set.mem_insert_iff.mp hf with rfl | hf
    · exact ⟨⟨T.system.A, Subgroup.subset_closure (by simp)⟩, by simp, rfl⟩
    · rw [Set.mem_singleton_iff.mp hf]
      exact ⟨⟨T.system.B, Subgroup.subset_closure (by simp)⟩, by simp, rfl⟩

/-- Extending the actual rational model representation recovers the original
real automorphism. -/
theorem realExtension_model (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) (g : T.modelGeneratedGroup) :
    T.realExtension P Q hP hQ (T.rationalModelHom P Q hP hQ g) = g.val := by
  apply LinearEquiv.toLinearMap_injective
  apply T.realMap_ext_rational P Q hP hQ
  intro a
  exact T.realExtension_apply_rational P Q hP hQ _ a

/-- The complexification of every actual generated real automorphism belongs
to the actual complex generated group. -/
theorem complexExtension_model_mem (T : HGM.Triple) (g : T.modelGeneratedGroup) :
    T.complexEquiv g.val ∈ T.complexGeneratedGroup := by
  have hle : T.modelGeneratedGroup ≤ T.complexGeneratedGroup.comap T.complexExtensionHom := by
    apply (Subgroup.closure_le _).mpr
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | hf
    · exact T.complexA_mem
    · rw [Set.mem_singleton_iff.mp hf]
      exact T.complexB_mem
  exact hle g.property

/-- Integral form isometries inside the actual complex Zariski closure.
The form condition is redundant, as proved below from polynomial equations.
Thus this is `Γ̄(ℤ)` for the pointwise integer sequence lattice. -/
def modelClosureIntegralGroup (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    Subgroup (T.rationalStates ≃ₗ[ℚ] T.rationalStates) :=
  (HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup).comap
    (T.rationalComplexHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)) ⊓
    HGM.integralFormGroup (T.integralOmegaForm P Q hP hQ) T.integralStates

theorem modelClosureIntegralGroup_lattice (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (g : T.modelClosureIntegralGroup P Q hP hQ) :
    ∀ a, g.val a ∈ T.integralStates ↔ a ∈ T.integralStates :=
  g.property.2.2

/-- Restriction to integer sequences gives actual integer-linear lattice
automorphisms, not merely maps satisfying a formal lattice predicate. -/
def modelClosureLatticeHom (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.modelClosureIntegralGroup P Q hP hQ →* (T.integralStates ≃ₗ[ℤ] T.integralStates) where
  toFun g :=
    { toFun := fun a => ⟨g.val a, (T.modelClosureIntegralGroup_lattice P Q hP hQ g a).mpr a.property⟩
      invFun := fun a => ⟨g.val.symm a,
        (T.modelClosureIntegralGroup_lattice P Q hP hQ g (g.val.symm a)).mp (by simpa only [LinearEquiv.apply_symm_apply] using a.property)⟩
      left_inv := fun a => Subtype.ext (g.val.symm_apply_apply a)
      right_inv := fun a => Subtype.ext (g.val.apply_symm_apply a)
      map_add' := fun a b => Subtype.ext (g.val.map_add a b)
      map_smul' := fun n a => Subtype.ext ((g.val.restrictScalars ℤ).map_smul n a) }
  map_one' := by ext a; rfl
  map_mul' := by intro f g; ext a; rfl

theorem modelClosureLatticeHom_injective (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    Function.Injective (T.modelClosureLatticeHom P Q hP hQ) := by
  intro f g hfg
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on (T.integralStates_span Q hQ)
  intro a ha
  exact congrArg (fun h : T.integralStates ≃ₗ[ℤ] T.integralStates =>
    ((h ⟨a, ha⟩ : T.integralStates) : T.rationalStates)) hfg

/-- The canonical group is a subgroup of the integral points of its actual
complex Zariski closure. -/
def closureIntegralModelHom (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.modelGeneratedGroup →* T.modelClosureIntegralGroup P Q hP hQ :=
  (T.rationalModelHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
    ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)).codRestrict _ (by
      intro g
      refine ⟨?_, (T.integralModelHom P Q hP hQ g).property⟩
      change T.complexEquiv (T.realExtension (P.map (Int.castRingHom ℚ))
        (Q.map (Int.castRingHom ℚ)) ((intPolynomial_map_rat_real P).trans hP)
        ((intPolynomial_map_rat_real Q).trans hQ)
        (T.rationalModelHom _ _ _ _ g)) ∈
        HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup
      rw [T.realExtension_model]
      exact HGM.Zariski.le_linearClosure _ _ (T.complexExtension_model_mem g))

/-- Thinness in the literal complex closure with respect to the actual integer
sequence lattice. -/
def ModelThin (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) : Prop :=
  (T.closureIntegralModelHom P Q hP hQ).range.index = 0

/-- Infinite index in the closure lattice stabilizer, expressed in the
ambient rational automorphism group. -/
theorem modelThin_iff_relativeIndex (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.ModelThin P Q hP hQ ↔
      (T.rationalModelHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
        ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)).range.relIndex
          (T.modelClosureIntegralGroup P Q hP hQ) = 0 := by
  let R := (T.rationalModelHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
    ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)).range
  have hc : (T.closureIntegralModelHom P Q hP hQ).range =
      R.comap (T.modelClosureIntegralGroup P Q hP hQ).subtype := by
    ext g
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
  unfold ModelThin
  rw [hc, Subgroup.index_comap, Subgroup.range_subtype]

/-- Rational form preservation is equivalent to form preservation by the
actual complex scalar extension. -/
theorem rationalComplex_preserves_omega_iff (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (g : T.rationalStates ≃ₗ[ℚ] T.rationalStates) :
    (∀ x y, T.complexOmega (T.rationalComplexHom
        (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
        ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ) g x)
      (T.rationalComplexHom
        (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
        ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ) g y) =
      T.complexOmega x y) ↔
    ∀ a b, T.integralOmegaForm P Q hP hQ (g a) (g b) = T.integralOmegaForm P Q hP hQ a b := by
  let Pq := P.map (Int.castRingHom ℚ)
  let Qq := Q.map (Int.castRingHom ℚ)
  let hPq := (intPolynomial_map_rat_real P).trans hP
  let hQq := (intPolynomial_map_rat_real Q).trans hQ
  let G := T.realExtension Pq Qq hPq hQq g
  constructor
  · intro hg a b
    have hc := hg ((1 : ℂ) ⊗ₜ[ℝ] (a : T.ModelSpace))
      ((1 : ℂ) ⊗ₜ[ℝ] (b : T.ModelSpace))
    change T.complexOmega (T.complexEquiv G ((1 : ℂ) ⊗ₜ[ℝ] (a : T.ModelSpace)))
      (T.complexEquiv G ((1 : ℂ) ⊗ₜ[ℝ] (b : T.ModelSpace))) = _ at hc
    rw [complexEquiv_tmul, complexEquiv_tmul, complexOmega_tmul, complexOmega_tmul] at hc
    have hr : T.omegaForm (G a) (G b) = T.omegaForm a b := by
      apply Complex.ofReal_injective
      simpa using hc
    apply Rat.cast_injective (α := ℝ)
    rw [T.integralOmegaForm_cast, T.integralOmegaForm_cast]
    simpa only [G, realExtension_apply_rational] using hr
  · intro hg
    have hre : T.omegaForm.compl₁₂ G.toLinearMap G.toLinearMap = T.omegaForm := by
      apply LinearMap.ext_on_range (T.rationalStates_span_real Pq Qq hPq hQq)
      intro a
      apply LinearMap.ext_on_range (T.rationalStates_span_real Pq Qq hPq hQq)
      intro b
      change T.omegaForm (G a) (G b) = T.omegaForm a b
      simp only [G, realExtension_apply_rational]
      rw [← T.integralOmegaForm_cast P Q hP hQ (g a) (g b),
        ← T.integralOmegaForm_cast P Q hP hQ a b, hg a b]
    exact T.complexOmega_isometry G (fun x y =>
      congrArg (fun B : BilinForm ℝ T.ModelSpace => B x y) hre)

/-- The form condition in the integral closure group follows from the
complex closure equations. This identifies the definition with the literal
closure intersected with the full integer lattice stabilizer. -/
theorem mem_modelClosureIntegralGroup_iff (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (g : T.rationalStates ≃ₗ[ℚ] T.rationalStates) :
    g ∈ T.modelClosureIntegralGroup P Q hP hQ ↔
      T.rationalComplexHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
        ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ) g ∈
        HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup ∧
      ∀ a, g a ∈ T.integralStates ↔ a ∈ T.integralStates := by
  constructor
  · intro hg
    exact ⟨hg.1, hg.2.2⟩
  · rintro ⟨hc, hl⟩
    refine ⟨hc, ?_, hl⟩
    apply (T.rationalComplex_preserves_omega_iff P Q hP hQ g).mp
    exact HGM.Zariski.linearClosure_preserves_bilinear T.modelComplexBasis
      T.complexGeneratedGroup T.complexOmega T.complexGeneratedGroup_preserves_omega hc

/-- Under the source's density equality the integral points of the complex
closure are exactly the integral isometries of the actual rational form. -/
theorem modelClosureIntegralGroup_eq_integralFormGroup (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hdensity : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.SymplecticGeneration.symplecticGroup T.complexOmega) :
    T.modelClosureIntegralGroup P Q hP hQ =
      HGM.integralFormGroup (T.integralOmegaForm P Q hP hQ) T.integralStates := by
  ext g
  change (_ ∈ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup ∧
    g ∈ HGM.integralFormGroup (T.integralOmegaForm P Q hP hQ) T.integralStates) ↔ _
  rw [hdensity]
  constructor
  · exact And.right
  · intro hg
    exact ⟨(T.rationalComplex_preserves_omega_iff P Q hP hQ g).mpr hg.1, hg⟩

/-- Thinness in the actual closure is precisely infinite index in the
canonical integral form group when the density equality holds. -/
theorem modelThin_iff_integral_index_eq_zero (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hdensity : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.SymplecticGeneration.symplecticGroup T.complexOmega) :
    T.ModelThin P Q hP hQ ↔ (T.integralModelHom P Q hP hQ).range.index = 0 := by
  let R := (T.rationalModelHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
    ((intPolynomial_map_rat_real P).trans hP) ((intPolynomial_map_rat_real Q).trans hQ)).range
  have hc : (T.closureIntegralModelHom P Q hP hQ).range =
      R.comap (T.modelClosureIntegralGroup P Q hP hQ).subtype := by
    ext g
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
  have hi : (T.integralModelHom P Q hP hQ).range =
      R.comap (HGM.integralFormGroup (T.integralOmegaForm P Q hP hQ) T.integralStates).subtype := by
    ext g
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
  unfold ModelThin
  rw [hc, hi, Subgroup.index_comap, Subgroup.index_comap,
    T.modelClosureIntegralGroup_eq_integralFormGroup P Q hP hQ hdensity]

/-- Proposition `prop:index`(a), including thinness for the canonical model's
actual complex Zariski closure and integer lattice. -/
theorem modelThin_of_even_no_zTwo (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : Even T.d) (hdim : 4 ≤ T.d)
    (hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup, ¬ Function.Injective f)
    (hdensity : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.SymplecticGeneration.symplecticGroup T.complexOmega) :
    T.ModelThin P Q hP hQ :=
  (T.modelThin_iff_integral_index_eq_zero P Q hP hQ hdensity).mpr
    (T.model_symplectic_integral_index_eq_zero P Q hP hQ hd hdim hno)

/-- Proposition `prop:index`(b), with a nonsemisimple element of the actual
canonical group. The density premise is the manuscript's complex orthogonal
density equality, and is not replaced by the desired thinness conclusion. -/
theorem modelThin_of_odd_nonsemisimple_no_zTwo (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : Odd T.d) (hdim : 5 ≤ T.d)
    (g : T.modelGeneratedGroup) (hns : ¬ Module.End.IsSemisimple g.val.toLinearMap)
    (hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup, ¬ Function.Injective f)
    (hdensity : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexOmega) :
    T.ModelThin P Q hP hQ := by
  apply (T.modelThin_iff_integral_index_eq_zero P Q hP hQ ?_).mpr
  · exact T.model_orthogonal_integral_index_eq_zero_of_nonsemisimple P Q hP hQ hd
      (by omega) g hns hno
  · exact hdensity.trans (by rfl)

/-- The exact `A` or `B` alternative in `prop:index`(b). -/
theorem modelThin_of_odd_generator_nonsemisimple_no_zTwo
    (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : Odd T.d) (hdim : 5 ≤ T.d)
    (hns : ¬ Module.End.IsSemisimple T.system.A.toLinearMap ∨
      ¬ Module.End.IsSemisimple T.system.B.toLinearMap)
    (hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup, ¬ Function.Injective f)
    (hdensity : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexOmega) :
    T.ModelThin P Q hP hQ := by
  rcases hns with hA | hB
  · exact T.modelThin_of_odd_nonsemisimple_no_zTwo P Q hP hQ hd hdim
      ⟨T.system.A, Subgroup.subset_closure (by simp)⟩ hA hno hdensity
  · exact T.modelThin_of_odd_nonsemisimple_no_zTwo P Q hP hQ hd hdim
      ⟨T.system.B, Subgroup.subset_closure (by simp)⟩ hB hno hdensity

end HGM.Triple
