import HGM.Core.Zariski.Linear

/-! # Finite sets are closed in faithful polynomial coordinates -/

noncomputable section

namespace HGM.Zariski

open scoped BigOperators

/-- A finite set is its own polynomial-vanishing closure whenever the
coordinate map separates points. -/
theorem closure_eq_of_finite {K α σ : Type*} [Field K]
    (coord : α → σ → K) (hinj : Function.Injective coord)
    (s : Set α) (hs : s.Finite) : closure coord s = s := by
  classical
  apply Set.Subset.antisymm ?_ (subset_closure coord s)
  intro x hx
  by_contra hxs
  have hsep : ∀ y : s, ∃ i : σ, coord x i ≠ coord y i := by
    intro y
    by_contra hn
    push_neg at hn
    have hxy : x = y := hinj (funext hn)
    exact hxs (hxy.symm ▸ y.property)
  letI : Fintype s := hs.fintype
  let i : s → σ := fun y => Classical.choose (hsep y)
  let P : MvPolynomial σ K :=
    ∏ y : s, (MvPolynomial.X (i y) - MvPolynomial.C (coord y (i y)))
  have hvanish : ∀ y ∈ s, MvPolynomial.eval (coord y) P = 0 := by
    intro y hy
    let z : s := ⟨y, hy⟩
    dsimp only [P]
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ z)
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self, z]
  have hnonzero : MvPolynomial.eval (coord x) P ≠ 0 := by
    dsimp only [P]
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro y _
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, ne_eq, sub_eq_zero]
    exact Classical.choose_spec (hsep y)
  exact hnonzero (hx P hvanish)

/-- Finite linear groups equal their actual polynomial-vanishing closure. -/
theorem linearClosure_eq_of_finite {K V n : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype n] [DecidableEq n]
    (b : Module.Basis n K V) (Γ : Subgroup (V ≃ₗ[K] V))
    (hΓ : (Γ : Set (V ≃ₗ[K] V)).Finite) : linearClosure b Γ = Γ := by
  have hinj : Function.Injective (linearCoord b) := by
    intro g h hcoord
    apply matrixOfEquiv_injective b
    apply Units.ext
    ext i j
    exact congrFun hcoord (false, i, j)
  ext g
  rw [mem_linearClosure_iff, closure_eq_of_finite (linearCoord b) hinj _ hΓ]
  rfl

end HGM.Zariski
