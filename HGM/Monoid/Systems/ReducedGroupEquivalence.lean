import HGM.Monoid.Systems.ReducedGroup
import HGM.Monoid.Systems.ReducedGroupClasses
import HGM.Monoid.Systems.OperationsFunctions
import HGM.Monoid.Systems.FunctionsUnit
import HGM.Monoid.Systems.RationalRealization

/-!+# The group of reduced Levelt isomorphism classes

The quotient is by actual primitive-data isomorphisms. Its multiplication was
already defined by the coupled system followed by reachable observation.
The full reciprocal rational-function realization theorem supplies inverses.
-/

noncomputable section
namespace HGM.Reversible
namespace ReducedClass

/-- The scalar function descends through the actual isomorphism relation. -/
def functionHom : ReducedClass →* RationalFunction where
  toFun := Quotient.lift (fun S : ReducedModel => systemRationalFunction S.system) (by
    intro S T h
    obtain ⟨f⟩ := h
    apply RationalFunction.ext
    exact f.function_eq)
  map_one' := by
    apply RationalFunction.ext
    change function unitSystem.reduced = 1
    rw [function_reduced, function_unitSystem]
  map_mul' S T := by
    induction S using Quotient.inductionOn with | _ S =>
      induction T using Quotient.inductionOn with | _ T =>
        apply RationalFunction.ext
        exact function_reducedProduct S.system T.system

@[simp] theorem functionHom_ofModel (S : ReducedModel) :
    functionHom (ofModel S) = systemRationalFunction S.system := rfl

@[simp] theorem functionHom_ofSystem {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : System V) :
    functionHom (ofSystem S) = systemRationalFunction S := by
  apply RationalFunction.ext
  exact function_reduced S

theorem functionHom_injective : Function.Injective functionHom := by
  intro S T h
  induction S using Quotient.inductionOn with | _ S =>
    induction T using Quotient.inductionOn with | _ T =>
      apply Quotient.sound
      apply (function_eq_iff_iso S.reduced T.reduced).mp
      exact congrArg RationalFunction.val h

theorem functionHom_surjective : Function.Surjective functionHom := by
  intro W
  refine ⟨ofSystem W.model, ?_⟩
  rw [functionHom_ofSystem]
  apply RationalFunction.ext
  exact W.function_model

/-- This equivalence includes every normalized reciprocal real rational
function, including systems that fail the standing spectral assumptions. -/
def functionEquiv : ReducedClass ≃* RationalFunction :=
  MulEquiv.ofBijective functionHom ⟨functionHom_injective, functionHom_surjective⟩

instance : CommGroup ReducedClass where
  __ := (inferInstance : CommMonoid ReducedClass)
  inv S := functionEquiv.symm ((functionEquiv S)⁻¹)
  inv_mul_cancel S := by
    apply functionEquiv.injective
    rw [map_mul, map_one]
    change functionEquiv (functionEquiv.symm ((functionEquiv S)⁻¹)) * functionEquiv S = 1
    rw [functionEquiv.apply_symm_apply, inv_mul_cancel]

/-- Multiplication in the group is the actual reduced-product construction. -/
theorem reducedProduct_class {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (S : System V) (T : System W) :
    ofSystem (reducedProduct S T) = ofSystem S * ofSystem T :=
  ofSystem_mul S T

@[simp] theorem functionEquiv_ofSystem {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : System V) :
    functionEquiv (ofSystem S) = systemRationalFunction S :=
  functionHom_ofSystem S

/-- The inverse correspondence is the class of the actual bilateral-sequence
realization constructed from the given rational function. -/
theorem functionEquiv_symm (W : RationalFunction) :
    functionEquiv.symm W = ofSystem W.model := by
  apply functionEquiv.injective
  rw [functionEquiv.apply_symm_apply, functionEquiv_ofSystem]
  apply RationalFunction.ext
  exact W.function_model.symm

theorem inverse_model (W : RationalFunction) :
    (ofSystem W.model)⁻¹ = ofSystem (W⁻¹).model := by
  apply functionEquiv.injective
  rw [map_inv, functionEquiv_ofSystem, functionEquiv_ofSystem]
  apply RationalFunction.ext
  change (function W.model)⁻¹ = function (W⁻¹).model
  rw [RationalFunction.function_model, RationalFunction.function_model,
    RationalFunction.val_inv]

end ReducedClass
end HGM.Reversible
