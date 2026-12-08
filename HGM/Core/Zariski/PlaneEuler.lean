import HGM.Core.Zariski.PlaneClosure
import HGM.Core.Zariski.Euler
import HGM.Core.Zariski.Differential
import HGM.Core.Zariski.DifferentialLaurent
import HGM.Core.Zariski.EulerIntegration

/-!
# The invariant Euler velocity of the explicit split-plane torus

The Laurent-coordinate pullback intertwines the invariant matrix field
of the actual torus generator with the Euler operator.  Both forward
and inverse matrix entries are included.
-/

noncomputable section

namespace HGM.Core.ZariskiPlane

open Module HGM.Zariski HGM.Core.ZariskiEuler
open HGM.Core.ZariskiDifferential

variable {K V n : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype n] [DecidableEq n]

/-- The actual ideal-preserving matrix Lie algebra, expressed as
endomorphisms in a specified finite basis. -/
def linearVanishingLie (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V)) :
    LieSubalgebra K (Module.End K V) :=
  (vanishingLieAlgebra (Γ.map (matrixOfEquiv b) : Set _)).comap
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.toLieHom

@[simp] theorem mem_linearVanishingLie (b : Basis n K V)
    (Γ : Subgroup (V ≃ₗ[K] V)) (T : Module.End K V) :
    T ∈ linearVanishingLie b Γ ↔
      LinearMap.toMatrix b b T ∈ vanishingLieAlgebra (Γ.map (matrixOfEquiv b) : Set _) :=
  Iff.rfl

/-- Laurent polynomial equality is detected at all units of an infinite field. -/
theorem laurent_ext_of_unit_evaluations [Infinite K]
    (P Q : LaurentPolynomial K)
    (h : ∀ t : Kˣ, LaurentPolynomial.eval₂ (RingHom.id K) t P =
      LaurentPolynomial.eval₂ (RingHom.id K) t Q) : P = Q := by
  apply sub_eq_zero.mp
  apply laurent_eq_zero_of_all_unit_roots
  intro t
  rw [map_sub, h, sub_self]

namespace SplitPlane

/-- Evaluated Euler velocities in forward and inverse coordinates. -/
def eulerScaleValue (S : SplitPlane K V) (b : Basis n K V) (t : Kˣ) :
    Bool × n × n → K
  | (false, i, j) =>
      (t : K) * (S.leftCoord (b j) * b.repr S.left i) -
        ((t⁻¹ : Kˣ) : K) * (S.rightCoord (b j) * b.repr S.right i)
  | (true, i, j) =>
      -((t⁻¹ : Kˣ) : K) * (S.leftCoord (b j) * b.repr S.left i) +
        (t : K) * (S.rightCoord (b j) * b.repr S.right i)

omit [Fintype n] [DecidableEq n] in
theorem eval_euler_scalePolys (S : SplitPlane K V) (b : Basis n K V)
    (t : Kˣ) (i : Bool × n × n) :
    LaurentPolynomial.eval₂ (RingHom.id K) t (euler (S.scalePolys b i)) =
      S.eulerScaleValue b t i := by
  rcases i with ⟨flag, i, j⟩
  cases flag <;>
    simp [scalePolys, eulerScaleValue, euler_mul,
      LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C]
  all_goals ring

theorem eval_rightField_generator (S : SplitPlane K V) (b : Basis n K V)
    (t : Kˣ) (i : Bool × n × n) :
    MvPolynomial.eval (linearCoord b (S.scale t))
      (rightField (LinearMap.toMatrix b b S.generator) i) = S.eulerScaleValue b t i := by
  change MvPolynomial.eval (matrixCoord (matrixOfEquiv b (S.scale t))) _ = _
  rw [eval_rightField]
  rcases i with ⟨flag, i, j⟩
  cases flag
  · change (LinearMap.toMatrix b b (S.scale t).toLinearMap *
        LinearMap.toMatrix b b S.generator) i j = _
    rw [← LinearMap.toMatrix_mul, LinearMap.toMatrix_apply]
    change b.repr (S.scale t (S.generator (b j))) i = _
    rw [scale_generator_apply]
    simp [eulerScaleValue, map_sub, map_smul, smul_eq_mul]
    ring
  · change -(LinearMap.toMatrix b b S.generator *
        LinearMap.toMatrix b b (S.scale t).symm.toLinearMap) i j = _
    rw [← LinearMap.toMatrix_mul, LinearMap.toMatrix_apply]
    change -(b.repr (S.generator ((S.scale t).symm (b j))) i) = _
    rw [scale_symm, generator_scale_apply]
    simp [eulerScaleValue, map_sub, map_smul, smul_eq_mul]
    ring

/-- The exact coordinate-level identity needed to integrate the actual
ideal-preserving derivation along every split-plane torus. -/
theorem scalePolys_rightField [CharZero K] (S : SplitPlane K V) (b : Basis n K V)
    (i : Bool × n × n) :
    laurentCurvePolynomial (S.scalePolys b)
      (rightField (LinearMap.toMatrix b b S.generator) i) = euler (S.scalePolys b i) := by
  apply laurent_ext_of_unit_evaluations
  intro t
  rw [eval_laurentCurvePolynomial]
  simp only [← S.linearCoord_scale b t]
  rw [eval_rightField_generator, eval_euler_scalePolys]

/-- At parameter one the Euler coordinate velocity is exactly the
forward/inverse matrix direction of the genuine linear generator. -/
theorem eval_one_euler_scalePolys (S : SplitPlane K V) (b : Basis n K V)
    (i : Bool × n × n) :
    LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) (euler (S.scalePolys b i)) =
      matrixDirection (LinearMap.toMatrix b b S.generator) i := by
  rw [eval_euler_scalePolys, ← eval_rightField_generator, scale_one]
  change MvPolynomial.eval (matrixCoord (matrixOfEquiv b 1)) _ = _
  rw [map_one, eval_rightField, rightDirection_one]

/-- An actual split torus in closure supplies its generator in the
actual ideal-preserving endomorphism Lie algebra. -/
theorem generator_mem_linearVanishingLie [Infinite K] (S : SplitPlane K V)
    (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V))
    (hS : ∀ t : Kˣ, S.scale t ∈ linearClosure b Γ) :
    S.generator ∈ linearVanishingLie b Γ := by
  apply laurentFamily_mem_vanishingLieAlgebra
    (Γ.map (matrixOfEquiv b))
    (fun t => matrixOfEquiv b (S.scale t)) (S.scalePolys b)
    (fun t i => S.linearCoord_scale b t i)
    (by change matrixOfEquiv b (S.scale 1) = 1; rw [scale_one, map_one])
    (fun t => hS t)
    (LinearMap.toMatrix b b S.generator)
  funext i
  exact S.eval_one_euler_scalePolys b i

/-- Algebraic integration puts an actual split torus in closure from
membership of its generator in the genuine vanishing Lie algebra. -/
theorem scale_mem_linearClosure_of_generator [CharZero K] (S : SplitPlane K V)
    (b : Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V))
    (hS : S.generator ∈ linearVanishingLie b Γ) (t : Kˣ) :
    S.scale t ∈ linearClosure b Γ := by
  apply laurentFamily_mem_matrixClosure_of_vanishingLieAlgebra
    (Γ.map (matrixOfEquiv b)) (LinearMap.toMatrix b b S.generator) hS
    (fun t => matrixOfEquiv b (S.scale t)) (S.scalePolys b)
    (fun t i => S.linearCoord_scale b t i)
    (by change matrixOfEquiv b (S.scale 1) = 1; rw [scale_one, map_one])
    (S.scalePolys_rightField b) t

end SplitPlane

end HGM.Core.ZariskiPlane
