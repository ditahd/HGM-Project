import HGM.Monoid.Triples.Basic
import HGM.Monoid.Systems.FunctionsSeries
import HGM.Monoid.Systems.OperationsObservation
import HGM.Monoid.Systems.MorphismsObservation
import HGM.Core.Model.Arithmetic
import HGM.Monoid.Products.ModelCoupled
import HGM.Monoid.Products.TripleProductsSeparated

/-! # Canonical triple systems, recognition and reduced products

The rational function here is the new generic determinant/resolvent function.
Recognition is an actual map from the reachable subsystem, with its full
kernel, and the product comparison is an isomorphism of primitive Levelt
data, rather than only a vector-space dimension comparison.
-/

noncomputable section
open Polynomial

namespace HGM.Triple

theorem system_levelt_function (T : HGM.Triple) :
    HGM.Reversible.function T.system = T.W := by
  simp only [HGM.Reversible.function, HGM.Reversible.determinantPolynomial,
    T.model_A_charpoly, T.model_B_charpoly, T.f_reverse, T.g_reverse,
    Polynomial.mul_comp, Polynomial.C_comp, HGM.Triple.W]

end HGM.Triple

namespace HGM.Monoid.Triples.Triple

theorem system_function (T : Triple) : HGM.Reversible.function T.system = T.toTriple.W :=
  T.toTriple.system_levelt_function

/-- Proposition `prop:triple-system`, the dimension, type, function and
Standing clauses on the literal recurrence realization. -/
theorem triple_system (T : Triple) :
    Module.finrank ℝ T.ModelSpace = T.d ∧
    T.system.ν = (-1 : ℝ) ^ T.d ∧
    HGM.Reversible.function T.system = T.toTriple.W ∧
    HGM.Reversible.Reduced T.system ∧ HGM.Reversible.Standing T.system :=
  ⟨T.toTriple.model_finrank, rfl, T.system_function, T.system_reduced, T.system_standing⟩

/-- The integral clause includes each named operator and the inverse shift. -/
theorem triple_system_integral (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    T.toTriple.IntegralSequence T.system.e ∧
    ∀ a : T.ModelSpace, T.toTriple.IntegralSequence a →
      T.toTriple.IntegralSequence (T.system.A a) ∧
      T.toTriple.IntegralSequence (T.system.B a) ∧
      T.toTriple.IntegralSequence (T.system.X a) ∧
      T.toTriple.IntegralSequence (T.system.X.symm a) ∧
      T.toTriple.IntegralSequence (T.system.E a) ∧
      T.toTriple.IntegralSequence (T.system.U a) := by
  have he := T.toTriple.e_integral P Q hP hQ
  refine ⟨he, fun a ha => ?_⟩
  let K := (Int.castRingHom ℝ).range
  have he' : T.toTriple.ValuesIn K T.system.e := he
  have ha' : T.toTriple.ValuesIn K a := ha
  exact ⟨(T.toTriple.A_mem_valueStabilizer K he' a).mpr ha',
    (T.toTriple.B_mem_valueStabilizer K a).mpr ha',
    (T.toTriple.X_mem_valueStabilizer K a).mpr ha',
    (T.toTriple.valuesIn_X_inverse K a).mpr ha',
    T.toTriple.valuesIn_E K ha', T.toTriple.valuesIn_U K he' ha'⟩

/-- Proposition `prop:pair`(a), including the actual determinant polynomials
and the system's derived trace difference. -/
theorem pair_polynomials (T : Triple) :
    HGM.Reversible.determinantPolynomial T.system.A.toLinearMap =
      C T.toTriple.nu * T.toTriple.f.comp (-X) ∧
    HGM.Reversible.determinantPolynomial T.system.B.toLinearMap = T.toTriple.g.comp (-X) ∧
    T.system.A.toLinearMap.charpoly = T.toTriple.f ∧
    T.system.B.toLinearMap.charpoly = T.toTriple.g ∧
    T.system.delta = LinearMap.trace ℝ T.ModelSpace T.system.A.toLinearMap -
      LinearMap.trace ℝ T.ModelSpace T.system.B.toLinearMap := by
  refine ⟨?_, ?_, T.toTriple.model_A_charpoly, T.toTriple.model_B_charpoly,
    T.toTriple.model_delta_eq_trace⟩
  · simp only [HGM.Reversible.determinantPolynomial, T.toTriple.model_A_charpoly,
      T.toTriple.f_reverse, Polynomial.mul_comp, Polynomial.C_comp]
  · simp only [HGM.Reversible.determinantPolynomial, T.toTriple.model_B_charpoly,
      T.toTriple.g_reverse]

theorem pair_cyclic (T : Triple) :
    HGM.Companion.Cyclic T.system.X.toLinearMap T.system.e ∧
    HGM.Companion.Cyclic T.system.A.toLinearMap T.system.e :=
  ⟨T.toTriple.model_cyclic_X, T.toTriple.model_cyclic_A_B.1⟩

theorem pair_complex_irreducible (T : Triple)
    (W : Submodule ℂ T.toTriple.ComplexModelSpace)
    (hX : ∀ v ∈ W, (T.system.X.toLinearMap.baseChange ℂ) v ∈ W)
    (hU : ∀ v ∈ W, (T.system.U.toLinearMap.baseChange ℂ) v ∈ W) : W = ⊥ ∨ W = ⊤ :=
  T.toTriple.model_irreducible_complex_X_U W hX hU

theorem companion_basis (T : Triple) :
    ∃ b : Module.Basis (Fin (T.d - 1 + 1)) ℝ T.ModelSpace,
      LinearMap.toMatrix b b T.system.A.toLinearMap =
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin (T.d - 1 + 1)))
          (Pi.basisFun ℝ (Fin (T.d - 1 + 1)))
          (HGM.CompanionCoordinates.companion
            (HGM.CompanionCoordinates.coefficients T.toTriple.f (T.d - 1))) ∧
      LinearMap.toMatrix b b T.system.B.toLinearMap =
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin (T.d - 1 + 1)))
          (Pi.basisFun ℝ (Fin (T.d - 1 + 1)))
          (HGM.CompanionCoordinates.companion
            (HGM.CompanionCoordinates.coefficients T.toTriple.g (T.d - 1))) :=
  HGM.CompanionCoordinates.simultaneous_companion_basis T.toTriple

/-- The simultaneous companion basis is defined over the rational sequence
space whenever the denominator core polynomial is rational. -/
theorem rational_companion_basis (T : Triple) (Q : ℚ[X])
    (hQ : Q.map (Rat.castHom ℝ) = T.q.poly) :
    ∃ b : Module.Basis (Fin (T.d - 1 + 1)) ℝ T.ModelSpace,
      (∀ i, T.toTriple.RationalSequence (b i)) ∧
      LinearMap.toMatrix b b T.system.A.toLinearMap =
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin (T.d - 1 + 1)))
          (Pi.basisFun ℝ (Fin (T.d - 1 + 1)))
          (HGM.CompanionCoordinates.companion
            (HGM.CompanionCoordinates.coefficients T.toTriple.f (T.d - 1))) ∧
      LinearMap.toMatrix b b T.system.B.toLinearMap =
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin (T.d - 1 + 1)))
          (Pi.basisFun ℝ (Fin (T.d - 1 + 1)))
          (HGM.CompanionCoordinates.companion
            (HGM.CompanionCoordinates.coefficients T.toTriple.g (T.d - 1))) :=
  HGM.CompanionCoordinates.rational_simultaneous_companion_basis T.toTriple Q hQ

theorem companion_thin_iff_modelThin (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    HGM.CompanionCoordinates.Thin T.toTriple P Q hP hQ ↔
      T.toTriple.ModelThin P Q hP hQ :=
  HGM.CompanionCoordinates.thin_iff_modelThin T.toTriple P Q hP hQ

section Recognition

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem response_eq (T : Triple) (S : HGM.Reversible.System V)
    (hW : HGM.Reversible.function S = T.toTriple.W) : S.response = T.system.response :=
  (HGM.Reversible.function_eq_iff_response_eq S T.system).mp (hW.trans T.system_function.symm)

/-- Lemma `lem:recognition`: the actual observation restriction. -/
def recognitionHom (T : Triple) (S : HGM.Reversible.System V)
    (hν : S.ν = T.system.ν) (hW : HGM.Reversible.function S = T.toTriple.W) :
    HGM.Reversible.Hom (HGM.Reversible.reachableSystem S) T.system where
  toLinearMap := HGM.Realization.map S T.system T.toTriple.system_reachable
    T.toTriple.system_observable hν (response_eq T S hW)
  map_X := HGM.Realization.map_X _ _ _ _ _ _
  map_E := HGM.Realization.map_E _ _ _ _ _ _
  map_e := HGM.Realization.map_e _ _ _ _ _ _
  map_c := HGM.Realization.map_c _ _ _ _ _ _

theorem recognitionHom_surjective (T : Triple) (S : HGM.Reversible.System V)
    (hν : S.ν = T.system.ν) (hW : HGM.Reversible.function S = T.toTriple.W) :
    Function.Surjective (T.recognitionHom S hν hW) :=
  HGM.Realization.map_surjective S T.system T.toTriple.system_reachable
    T.toTriple.system_observable hν (response_eq T S hW)

theorem recognitionHom_kernel (T : Triple) (S : HGM.Reversible.System V)
    (hν : S.ν = T.system.ν) (hW : HGM.Reversible.function S = T.toTriple.W) :
    (T.recognitionHom S hν hW).toLinearMap.ker =
      S.invisible.comap S.reachable.subtype :=
  HGM.Realization.map_ker S T.system T.toTriple.system_reachable
    T.toTriple.system_observable hν (response_eq T S hW)

theorem recognitionHom_observation (T : Triple) (S : HGM.Reversible.System V)
    (hν : S.ν = T.system.ν) (hW : HGM.Reversible.function S = T.toTriple.W)
    (v : S.reachable) :
    (T.recognitionHom S hν hW v : ℤ → ℝ) = S.observation v := by
  rw [← T.toTriple.system_observation]
  exact HGM.Realization.map_observation S T.system T.toTriple.system_reachable
    T.toTriple.system_observable hν (response_eq T S hW) v

/-- Recognition identifies the full reduction, including systems with
unreachable or invisible vectors. -/
def recognitionReductionIso (T : Triple) (S : HGM.Reversible.System V)
    (hW : HGM.Reversible.function S = T.toTriple.W) :
    HGM.Reversible.Iso S.reduced T.system :=
  (HGM.Reversible.reducedObservationIso
    ((HGM.Reversible.function_eq_iff_observation_eq S T.system).mp
      (hW.trans T.system_function.symm))).trans
    (HGM.Reversible.observationReductionIso T.system T.system_reduced).symm

end Recognition

/-- Proposition `prop:triple-products`, as an isomorphism of the exact
reduced product and canonical triple systems, with cancellation allowed. -/
def productSystemIso (T U : Triple) :
    HGM.Reversible.Iso (HGM.Reversible.reducedProduct T.system U.system) (T.product U).system :=
  HGM.Reversible.Iso.ofObservation
    (HGM.Reversible.reducedProduct_reduced T.system U.system) (T.product U).system_reduced
    ((HGM.Coupled.coupled T.system U.system).reduced_response.trans
      (HGM.Realization.bilateral_response _ _
        (by simp only [HGM.Coupled.coupled_ν]; exact (T.toTriple.product_nu U.toTriple).symm)
        (T.toTriple.paired_system_response U.toTriple)))

/-- Lemma `lem:injective-observation` uses only the stated one-sided
noncancellation condition. -/
theorem coupled_invisible_eq_bot (T U : Triple)
    (hqp : IsCoprime U.p.poly T.q.poly) :
    (HGM.Reversible.coupled T.system U.system).invisible = ⊥ :=
  LinearMap.ker_eq_bot.mpr (T.toTriple.paired_observation_injective_of_coprime U.toTriple hqp)

/-- The disjoint-table clause of `thm:products`; cancellation in the other
order is permitted by the hypotheses. -/
theorem product_odd_even_separated (T U : Triple) (hT : T.Positive) (hU : U.Positive)
    (ho : Odd T.d) (he : Even U.d) (hqp : IsCoprime U.p.poly T.q.poly) :
    Odd (T.product U).d ∧
      ∃ P : (T.product U).toTriple.OddPairedSystem, P.Separated :=
  T.toTriple.product_odd_even_separated U.toTriple
    (T.positive_iff_positiveAdmissible.mp hT) (U.positive_iff_positiveAdmissible.mp hU)
    ho he hqp

end HGM.Monoid.Triples.Triple
