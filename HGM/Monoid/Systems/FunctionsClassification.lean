import HGM.Monoid.Systems.FunctionsSeries
import HGM.Monoid.Systems.MorphismsObservation
import HGM.Monoid.Systems.Operations

/-! # Uniqueness of arbitrary reduced rational realizations -/

noncomputable section
namespace HGM.Reversible

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {S : System V} {T : System W}

/-- Equality of the actual rational functions is precisely isomorphism of
reduced reversible linear systems. The standing assumption is unnecessary. -/
theorem function_eq_iff_iso (hS : Reduced S) (hT : Reduced T) :
    function S = function T ↔ Nonempty (Iso S T) := by
  rw [function_eq_iff_observation_eq, nonempty_iso_iff_observation_eq hS hT]

/-- The unique isomorphism associated with equality of scalar functions. -/
def Iso.ofFunction (hS : Reduced S) (hT : Reduced T)
    (h : function S = function T) : Iso S T :=
  Iso.ofObservation hS hT ((function_eq_iff_observation_eq S T).mp h)

/-- A morphism preserves the actual rational transfer function. -/
theorem Hom.function_eq (f : Hom S T) : function S = function T :=
  (function_eq_iff_observation_eq S T).mpr f.map_distinguished_observation

/-- An isomorphism preserves the actual rational transfer function. -/
theorem Iso.function_eq (f : Iso S T) : function S = function T := f.toHom.function_eq

/-- Reduction preserves the full scalar function, including cancellations. -/
@[simp] theorem function_reduced (S : System V) : function S.reduced = function S :=
  (function_eq_iff_observation_eq S.reduced S).mpr S.reduced_response

/-- Isomorphic systems have the same uncancelled response denominator. -/
theorem Iso.responseDenominator_eq (f : Iso S T) :
    responseDenominator S = responseDenominator T := by
  have hc : f.toLinearEquiv.conj S.B.toLinearMap = T.B.toLinearMap := by
    ext v
    change f (S.B (f.toLinearEquiv.symm v)) = T.B v
    rw [f.map_B]
    simp
  have hp : S.B.toLinearMap.charpoly = T.B.toLinearMap.charpoly := by
    rw [← f.toLinearEquiv.charpoly_conj S.B.toLinearMap, hc]
  simp only [responseDenominator, determinantPolynomial, hp]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Once the source is reduced the realizing primitive-data morphism is unique. -/
theorem unique_realization_iso (hS : Reduced S) (f g : Iso S T) : f = g := by
  have h : f.toHom = g.toHom := Hom.unique f.toHom g.toHom hS
  have he : f.toLinearEquiv = g.toLinearEquiv := by
    ext v
    exact congrArg (fun k : Hom S T => k v) h
  cases f
  cases g
  cases he
  rfl

end HGM.Reversible
