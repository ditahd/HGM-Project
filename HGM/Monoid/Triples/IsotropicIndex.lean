import HGM.Core.Model.CompanionThinness
import HGM.Core.Model.NonLorentzianThinness

/-!
# Infinite index from an arbitrary rational isotropic vector

The main statement of the revised `prop:index` accepts rational isotropy
directly.  Even dimension and a nonsemisimple odd generator are only
sufficient ways to produce that vector; neither restricts the main theorem.
The conclusions concern the actual canonical integral isometry group and
the actual companion group with its standard integer coordinate lattice.
-/

noncomputable section

namespace HGM.Monoid.IsotropicIndex

open Polynomial

/-- Rational isotropy of the invariant form on the full canonical rational
sequence space.  In odd dimension changing from `Ω` to `Q=-Ω` does not
change this predicate. -/
def RationalIsotropic (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) : Prop :=
  ∃ u : T.rationalStates, u ≠ 0 ∧ T.integralOmegaForm P Q hP hQ u u = 0

theorem rationalIsotropic_iff_orthogonal (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    RationalIsotropic T P Q hP hQ ↔
      ∃ u : T.rationalStates, u ≠ 0 ∧ T.integralOrthogonalForm P Q hP hQ u u = 0 := by
  change (∃ u : T.rationalStates, u ≠ 0 ∧ T.integralOmegaForm P Q hP hQ u u = 0) ↔
    (∃ u : T.rationalStates, u ≠ 0 ∧ -T.integralOmegaForm P Q hP hQ u u = 0)
  simp only [neg_eq_zero]

/-- The rational form predicate is the literal vanishing of the real
canonical invariant form on a rational vector. -/
theorem rationalIsotropic_iff_real (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    RationalIsotropic T P Q hP hQ ↔
      ∃ u : T.rationalStates, u ≠ 0 ∧ T.omegaForm u u = 0 := by
  constructor
  · rintro ⟨u, hu, hiso⟩
    refine ⟨u, hu, ?_⟩
    rw [← T.integralOmegaForm_cast P Q hP hQ u u, hiso, Rat.cast_zero]
  · rintro ⟨u, hu, hiso⟩
    refine ⟨u, hu, ?_⟩
    apply Rat.cast_injective (α := ℝ)
    rw [T.integralOmegaForm_cast, Rat.cast_zero]
    exact hiso

/-- The source's orthogonal sign normalization leaves the complex isometry
group unchanged.  The uniformly written group in the density premise is
therefore the stated `Sp(Ω)` or `Orth(Q)`. -/
theorem source_isometry_group_eq (T : HGM.Triple) :
    HGM.SymplecticGeneration.symplecticGroup T.complexOmega =
      HGM.OrthogonalGeneration.orthogonalGroup (-T.complexOmega) := by
  ext g
  change (∀ x y, T.complexOmega (g x) (g y) = T.complexOmega x y) ↔
    (∀ x y, -T.complexOmega (g x) (g y) = -T.complexOmega x y)
  simp only [neg_inj]

/-- The full integral isometry-group index obstruction, with an arbitrary
given nonzero rational isotropic vector and no parity or semisimplicity
restriction in its hypotheses. -/
theorem integral_index_eq_zero_of_isotropic (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hdim : 4 ≤ T.d)
    (u : T.rationalStates) (hu : u ≠ 0)
    (hiso : T.integralOmegaForm P Q hP hQ u u = 0)
    (hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup,
      ¬ Function.Injective f) :
    (T.integralModelHom P Q hP hQ).range.index = 0 := by
  rcases Nat.even_or_odd T.d with he | ho
  · exact T.model_symplectic_integral_index_eq_zero P Q hP hQ he hdim hno
  · exact T.model_orthogonal_integral_index_eq_zero_of_isotropic P Q hP hQ ho hdim
      u hu hiso hno

/-- The revised `prop:index` in full: rational isotropy, dimension at least
four, no embedded `ℤ²`, and density imply actual isometry-group infinite
index, canonical model thinness, and actual companion thinness. -/
theorem index_from_rational_isotropic (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hdim : 4 ≤ T.d)
    (hiso : RationalIsotropic T P Q hP hQ)
    (hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup,
      ¬ Function.Injective f)
    (hdensity : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.SymplecticGeneration.symplecticGroup T.complexOmega) :
    (T.integralModelHom P Q hP hQ).range.index = 0 ∧
      T.ModelThin P Q hP hQ ∧ HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  obtain ⟨u, hu, hiso⟩ := hiso
  have hi := integral_index_eq_zero_of_isotropic T P Q hP hQ hdim u hu hiso hno
  have hm := (T.modelThin_iff_integral_index_eq_zero P Q hP hQ hdensity).mpr hi
  exact ⟨hi, hm, (HGM.CompanionCoordinates.thin_iff_modelThin T P Q hP hQ).mpr hm⟩

/-- The same full proposition takes the manuscript's orthogonal form
isotropic vector literally; the sign bridge adds no parity restriction. -/
theorem index_from_orthogonal_isotropic (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hdim : 4 ≤ T.d)
    (u : T.rationalStates) (hu : u ≠ 0)
    (hiso : T.integralOrthogonalForm P Q hP hQ u u = 0)
    (hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup,
      ¬ Function.Injective f)
    (hdensity : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup (-T.complexOmega)) :
    (T.integralModelHom P Q hP hQ).range.index = 0 ∧
      T.ModelThin P Q hP hQ ∧ HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  apply index_from_rational_isotropic T P Q hP hQ hdim
    ((rationalIsotropic_iff_orthogonal T P Q hP hQ).mpr ⟨u, hu, hiso⟩) hno
  exact hdensity.trans (source_isometry_group_eq T).symm

/-- Part (a): every nonzero rational vector is isotropic for the alternating
form; the canonical rational seed supplies one. -/
theorem rationalIsotropic_of_even (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (he : Even T.d) :
    RationalIsotropic T P Q hP hQ := by
  let u := T.rationalSeed P Q hP hQ
  refine ⟨u, ?_, ?_⟩
  · intro hu
    have hz := congrArg (fun a : T.rationalStates => (a : T.ModelSpace)) hu
    exact T.system.e_ne_zero hz
  · exact T.rationalOmegaForm_alternating _ _ _ _ he u

/-- Part (b)'s arithmetic content: any nonsemisimple actual odd model
isometry produces a nonzero rational isotropic vector. -/
theorem rationalIsotropic_of_odd_nonsemisimple (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (ho : Odd T.d)
    (g : T.modelGeneratedGroup) (hns : ¬ Module.End.IsSemisimple g.val.toLinearMap) :
    RationalIsotropic T P Q hP hQ := by
  let Pq := P.map (Int.castRingHom ℚ)
  let Qq := Q.map (Int.castRingHom ℚ)
  have hPq : Pq.map (Rat.castHom ℝ) = T.p.poly :=
    (HGM.Triple.intPolynomial_map_rat_real P).trans hP
  have hQq : Qq.map (Rat.castHom ℝ) = T.q.poly :=
    (HGM.Triple.intPolynomial_map_rat_real Q).trans hQ
  let f := T.rationalModelHom Pq Qq hPq hQq g
  have hnf : ¬ Module.End.IsSemisimple f.toLinearMap := by
    intro hf
    exact hns (T.rationalModelHom_semisimple_real Pq Qq hPq hQq g hf)
  have hisom : ∀ a b, T.integralOmegaForm P Q hP hQ (f a) (f b) =
      T.integralOmegaForm P Q hP hQ a b :=
    (T.integralModelHom P Q hP hQ g).property.1
  exact HGM.Core.Jordan.nonsemisimple_isometry_isotropic
    (T.integralOmegaForm P Q hP hQ) (T.rationalOmegaForm_symmetric Pq Qq hPq hQq ho)
    f hisom hnf

/-- The exact `A` or `B` sufficient condition in part (b). -/
theorem rationalIsotropic_of_odd_generator_nonsemisimple (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (ho : Odd T.d)
    (hns : ¬ Module.End.IsSemisimple T.system.A.toLinearMap ∨
      ¬ Module.End.IsSemisimple T.system.B.toLinearMap) :
    RationalIsotropic T P Q hP hQ := by
  rcases hns with hA | hB
  · exact rationalIsotropic_of_odd_nonsemisimple T P Q hP hQ ho
      ⟨T.system.A, Subgroup.subset_closure (by simp)⟩ hA
  · exact rationalIsotropic_of_odd_nonsemisimple T P Q hP hQ ho
      ⟨T.system.B, Subgroup.subset_closure (by simp)⟩ hB

/-- Part (a) feeds the same unrestricted isotropic-vector theorem. -/
theorem index_of_even (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (he : Even T.d) (hdim : 4 ≤ T.d)
    (hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup,
      ¬ Function.Injective f)
    (hdensity : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.SymplecticGeneration.symplecticGroup T.complexOmega) :
    (T.integralModelHom P Q hP hQ).range.index = 0 ∧
      T.ModelThin P Q hP hQ ∧ HGM.CompanionCoordinates.Thin T P Q hP hQ :=
  index_from_rational_isotropic T P Q hP hQ hdim
    (rationalIsotropic_of_even T P Q hP hQ he) hno hdensity

/-- Part (b), under the source's `d≥4`; oddness itself gives `d≥5`.
Nonsemisimplicity is used solely to construct the isotropic vector. -/
theorem index_of_odd_generator_nonsemisimple (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (ho : Odd T.d) (hdim : 4 ≤ T.d)
    (hns : ¬ Module.End.IsSemisimple T.system.A.toLinearMap ∨
      ¬ Module.End.IsSemisimple T.system.B.toLinearMap)
    (hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup,
      ¬ Function.Injective f)
    (hdensity : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexOmega) :
    (T.integralModelHom P Q hP hQ).range.index = 0 ∧
      T.ModelThin P Q hP hQ ∧ HGM.CompanionCoordinates.Thin T P Q hP hQ :=
  index_from_rational_isotropic T P Q hP hQ hdim
    (rationalIsotropic_of_odd_generator_nonsemisimple T P Q hP hQ ho hns) hno
    (hdensity.trans (by rfl))

/-- The conclusion also uses the literal closure's full integer sequence
lattice, not merely the ambient form group. -/
theorem closure_lattice_index_eq_zero_of_isotropic (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hdim : 4 ≤ T.d)
    (hiso : RationalIsotropic T P Q hP hQ)
    (hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup,
      ¬ Function.Injective f)
    (hdensity : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.SymplecticGeneration.symplecticGroup T.complexOmega) :
    (T.rationalModelHom (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((HGM.Triple.intPolynomial_map_rat_real P).trans hP)
      ((HGM.Triple.intPolynomial_map_rat_real Q).trans hQ)).range.relIndex
        (T.modelClosureIntegralGroup P Q hP hQ) = 0 :=
  (T.modelThin_iff_relativeIndex P Q hP hQ).mp
    (index_from_rational_isotropic T P Q hP hQ hdim hiso hno hdensity).2.1

/-- The companion and model conditions already compare the actual standard
coordinate lattice and pointwise integer sequence lattice. -/
theorem companion_lattice_bridge (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    HGM.CompanionCoordinates.Thin T P Q hP hQ ↔ T.ModelThin P Q hP hQ :=
  HGM.CompanionCoordinates.thin_iff_modelThin T P Q hP hQ

end HGM.Monoid.IsotropicIndex
