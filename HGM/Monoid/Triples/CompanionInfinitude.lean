import HGM.Monoid.Triples.ThinFamilies
import HGM.Core.Reversible.SignedModelThinness
import HGM.Core.Zariski.Finite

/-! # Infinitude in the literal companion thinness predicate

A finite matrix group has the same finite polynomial Zariski closure.
Faithfulness of scalar extension then makes its closure's integral points
finite too. Consequently infinite relative index already implies infinitude
of the original companion group, without positivity or a dimension cutoff.
-/

noncomputable section
open scoped TensorProduct
open Polynomial

namespace HGM

/-- Real part retracts the inclusion of a real vector into its complexification. -/
theorem one_complex_tmul_injective (V : Type*) [AddCommGroup V] [Module ℝ V] :
    Function.Injective (fun v : V => (1 : ℂ) ⊗ₜ[ℝ] v) := by
  let r : (ℂ ⊗[ℝ] V) →ₗ[ℝ] V :=
    (TensorProduct.lid ℝ V).toLinearMap.comp
      (TensorProduct.map Complex.reLm (LinearMap.id : V →ₗ[ℝ] V))
  intro x y h
  have hr := congrArg r h
  simpa [r] using hr

namespace Triple

/-- Complexification loses no real automorphism. -/
theorem complexExtensionHom_injective (T : HGM.Triple) :
    Function.Injective T.complexExtensionHom := by
  intro f g h
  apply LinearEquiv.ext
  intro v
  apply one_complex_tmul_injective T.ModelSpace
  exact congrArg (fun e : T.ComplexModelSpace ≃ₗ[ℂ] T.ComplexModelSpace =>
    e ((1 : ℂ) ⊗ₜ[ℝ] v)) h

/-- The genuine scalar extension loses no rational automorphism. -/
theorem realExtensionHom_injective (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    Function.Injective (T.realExtensionHom P Q hP hQ) := by
  intro f g h
  apply LinearEquiv.ext
  intro v
  apply Subtype.ext
  have hv := congrArg (fun e : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace =>
    e (v : T.ModelSpace)) h
  simpa only [realExtensionHom, MonoidHom.coe_mk, OneHom.coe_mk,
    realExtension_apply_rational] using hv

/-- Faithfulness is valid on the whole rational linear group, not only generators. -/
theorem rationalComplexHom_injective (T : HGM.Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    Function.Injective (T.rationalComplexHom P Q hP hQ) :=
  T.complexExtensionHom_injective.comp (T.realExtensionHom_injective P Q hP hQ)

end Triple

namespace CompanionCoordinates

/-- The actual companion scalar-extension map is faithful on every automorphism. -/
theorem complexHom_injective (T : Triple) (P Q : ℚ[X])
    (hP : P.map (Rat.castHom ℝ) = T.p.poly)
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    Function.Injective (complexHom T P Q hP hQ) :=
  (linearAutConj (complexSigma T).symm).injective.comp
    ((T.rationalComplexHom_injective P Q hP hQ).comp
      (linearAutConj (rationalCoordinates T Q hQ)).symm.injective)

/-- A finite original companion group has finite actual complex companion group. -/
theorem complexGeneratedGroup_finite_of_real_finite (T : Triple)
    [Finite T.companionRealGroup] : Finite (complexGeneratedGroup T) := by
  letI : Finite T.modelGeneratedGroup :=
    Finite.of_injective T.companionRealGroupEquiv T.companionRealGroupEquiv.injective
  have hm : (T.modelGeneratedGroup : Set (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)).Finite :=
    Set.toFinite _
  have hc : (T.complexGeneratedGroup :
      Set (T.ComplexModelSpace ≃ₗ[ℂ] T.ComplexModelSpace)).Finite := by
    rw [← T.modelGeneratedGroup_complex_map]
    exact hm.image T.complexExtensionHom
  apply Set.finite_coe_iff.mpr
  rw [complexGeneratedGroup_eq_map]
  exact hc.image (linearAutConj (complexSigma T).symm)

/-- Infinite index in the actual closure forces the original group to be infinite.
There are no positivity, integrality-of-factors, signature or dimension premises. -/
theorem infinite_realGroup_of_thin (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hthin : Thin T P Q hP hQ) : Infinite T.companionRealGroup := by
  classical
  by_contra hn
  letI : Finite T.companionRealGroup := Finite.of_not_infinite hn
  letI : Finite (complexGeneratedGroup T) := complexGeneratedGroup_finite_of_real_finite T
  have hc : (complexGeneratedGroup T :
      Set (ComplexCoordinates T ≃ₗ[ℂ] ComplexCoordinates T)).Finite := Set.toFinite _
  have hclosure := Zariski.linearClosure_eq_of_finite (complexBasis T)
    (complexGeneratedGroup T) hc
  let Pq := P.map (Int.castRingHom ℚ)
  let Qq := Q.map (Int.castRingHom ℚ)
  let hPq := (Triple.intPolynomial_map_rat_real P).trans hP
  let hQq := (Triple.intPolynomial_map_rat_real Q).trans hQ
  let K := closureIntegralGroup T P Q hP hQ
  let f : K → complexGeneratedGroup T := fun g =>
    ⟨complexHom T Pq Qq hPq hQq g.val, by
      have hg := g.property.1
      change complexHom T Pq Qq hPq hQq g.val ∈
        Zariski.linearClosure (complexBasis T) (complexGeneratedGroup T) at hg
      rwa [hclosure] at hg⟩
  have hf : Function.Injective f := by
    intro g h heq
    apply Subtype.ext
    exact complexHom_injective T Pq Qq hPq hQq (congrArg Subtype.val heq)
  letI : Finite K := Finite.of_injective f hf
  exact (Subgroup.index_ne_zero_of_finite
    (H := (rationalGeneratedGroup T Pq Qq hPq hQq).subgroupOf K)) hthin

/-- The compact index predicate is equivalent to the paper's explicit conjunction. -/
theorem thin_iff_infinite_and_index (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    Thin T P Q hP hQ ↔ Infinite T.companionRealGroup ∧
      (rationalGeneratedGroup T (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
        ((Triple.intPolynomial_map_rat_real P).trans hP)
        ((Triple.intPolynomial_map_rat_real Q).trans hQ)).relIndex
          (closureIntegralGroup T P Q hP hQ) = 0 :=
  ⟨fun h => ⟨infinite_realGroup_of_thin T P Q hP hQ h, h⟩, fun h => h.2⟩

end CompanionCoordinates
end HGM
