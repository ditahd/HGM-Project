import HGM.Core.Zariski.ReflectionPlane
import HGM.Core.Zariski.Linear
import HGM.Core.Zariski.Torus

/-!
# Cyclic density of an actual split-plane torus

The forward and inverse matrix entries are Laurent polynomials in the
reciprocal-scaling parameter.  Thus one infinite-order element supplies
every element of this torus in the polynomial-vanishing group closure.
-/

noncomputable section

namespace HGM.Core.ZariskiPlane

open Module HGM.Zariski
open LinearMap (BilinForm)

variable {K V n : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype n] [DecidableEq n]

namespace SplitPlane

/-- The Laurent coordinate formulas include the inverse matrix entries. -/
def scalePolys (S : SplitPlane K V) (b : Basis n K V) :
    Bool × n × n → LaurentPolynomial K
  | (flag, i, j) =>
      LaurentPolynomial.C (b.repr (b j) i) +
        (LaurentPolynomial.T (if flag then -1 else 1) - 1) *
          LaurentPolynomial.C (S.leftCoord (b j) * b.repr S.left i) +
        (LaurentPolynomial.T (if flag then 1 else -1) - 1) *
          LaurentPolynomial.C (S.rightCoord (b j) * b.repr S.right i)

theorem linearCoord_scale (S : SplitPlane K V) (b : Basis n K V)
    (t : Kˣ) (i : Bool × n × n) :
    linearCoord b (S.scale t) i =
      LaurentPolynomial.eval₂ (RingHom.id K) t (S.scalePolys b i) := by
  rcases i with ⟨flag, i, j⟩
  cases flag <;>
    simp [scalePolys, scale_symm, scale_apply, map_add, map_smul,
      smul_eq_mul, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C]
  all_goals ring

/-- An infinite-order split-plane scaling already in the closure supplies
the whole split-plane torus. -/
theorem scale_mem_linearClosure (S : SplitPlane K V) (b : Basis n K V)
    (Γ : Subgroup (V ≃ₗ[K] V)) (a : Kˣ) (ha : ¬ IsOfFinOrder a)
    (hgen : S.scale a ∈ linearClosure b Γ) (t : Kˣ) :
    S.scale t ∈ linearClosure b Γ := by
  apply (mem_linearClosure_iff b Γ _).mpr
  apply laurentFamily_mem_closure_of_powers (linearCoord b) (Γ : Set _)
    S.scale (S.scalePolys b) (S.linearCoord_scale b) a ha
  intro k
  apply (mem_linearClosure_iff b Γ _).mp
  rw [S.scale_pow]
  exact (linearClosure b Γ).pow_mem hgen k

/-- In particular, one subgroup element with an infinite-order parameter
generates a Zariski-dense cyclic subgroup in this explicit torus. -/
theorem scale_mem_linearClosure_of_mem (S : SplitPlane K V) (b : Basis n K V)
    (Γ : Subgroup (V ≃ₗ[K] V)) (a : Kˣ) (ha : ¬ IsOfFinOrder a)
    (hgen : S.scale a ∈ Γ) (t : Kˣ) :
    S.scale t ∈ linearClosure b Γ :=
  S.scale_mem_linearClosure b Γ a ha (le_linearClosure b Γ hgen) t

end SplitPlane

/-- The entire consecutive two-plane torus is in the actual group
closure, from the two norm-two subgroup reflections and the infinite
spectral parameter of their product. -/
theorem reflectionPlane_scale_mem_linearClosure (b : Basis n K V)
    (Γ : Subgroup (V ≃ₗ[K] V))
    (B : BilinForm K V) (hB : B.IsSymm)
    (u v : V) (hu : B u u = 2) (hv : B v v = 2) (r : Kˣ)
    (huv : B u v = (r : K) + ((r⁻¹ : Kˣ) : K))
    (hr : ¬ IsOfFinOrder (r ^ 2))
    (hU : normTwoReflection B u hu ∈ Γ)
    (hV : normTwoReflection B v hv ∈ Γ) (t : Kˣ) :
    (reflectionPlane B hB u v hu hv r huv
      (parameter_ne_inverse_of_square_infinite r hr)).scale t ∈ linearClosure b Γ := by
  apply SplitPlane.scale_mem_linearClosure_of_mem _ b Γ (r ^ 2) hr
  rw [← reflection_pair_eq_scale B hB u v hu hv r huv]
  exact Γ.mul_mem hU hV

end HGM.Core.ZariskiPlane
