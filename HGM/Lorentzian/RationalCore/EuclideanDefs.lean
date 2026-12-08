import HGM.Lorentzian.RationalCore.Defs
import HGM.Lorentzian.RationalCore.DetMoment

/-! Euclidean coordinates for the positive-definite rational companion core. -/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial McKeeSmyth

variable {P Q : ℤ[X]} (D : InterlacingData P Q)

/-- Scalar extension to the Euclidean space of the same dimension, with the
rotation equal to the negative first companion and the root equal to `emb a`. -/
structure Euclidean (b : Bool) (a : E D) (G : LinearMap.BilinForm ℚ (E D)) where
  emb : E D →ₗ[ℚ] EuclideanSpace ℝ (Fin D.m)
  injective : Function.Injective emb
  spanning : Submodule.span ℝ (Set.range emb) = ⊤
  pairing : ∀ x y, inner ℝ (emb x) (emb y) = (G x y : ℝ)
  R : EuclideanSpace ℝ (Fin D.m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D.m)
  hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v
  ha : inner ℝ (emb a) (emb a) = 2
  map₀ : ∀ x, emb (S D b x) = -R (emb x)
  map₁ : ∀ x, emb (S D (!b) x) = reflectedCore R (emb a) (emb x)
  char₀ : (-R.toLinearMap).charpoly = (poly D b).map (Int.castRingHom ℝ)
  char₁ : (reflectedCore R (emb a)).charpoly = (poly D (!b)).map (Int.castRingHom ℝ)

end HGM.Lorentzian.RationalCore
