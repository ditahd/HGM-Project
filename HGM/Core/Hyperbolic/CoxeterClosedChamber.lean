import HGM.Core.Hyperbolic.CoxeterTits

/-!
# Uniqueness of a reflection-group orbit in the closed fundamental chamber

For the actual root reflections supplied by `CoxeterTits`, two points in the
closed chamber that lie in the same generated-group orbit are equal.  No
timelike, finite-dimensional, nondegeneracy, or root-independence hypothesis is
needed.  Boundary points may have nontrivial stabilizers: the conclusion is
equality of the points, not that the group element is the identity.
-/

noncomputable section

namespace HGM.Core.CoxeterTits

open Finsupp CoxeterSystem

namespace GramData

variable {B : Type*}

/-- A nonnegative dual functional takes a nonpositive value on a negative root. -/
theorem dualEval_nonpos_of_nonneg_of_negRoot {ξ : B → ℝ}
    (hξ : ∀ k, 0 ≤ ξ k) {x : B →₀ ℝ} (hx : NegRoot x) :
    dualEval ξ x ≤ 0 := by
  rw [dualEval, Finsupp.linearCombination_apply, Finsupp.sum]
  simpa only [smul_eq_mul] using
    (Finset.sum_nonpos (fun k (_ : k ∈ x.support) =>
      mul_nonpos_of_nonpos_of_nonneg (hx.2 k) (hξ k)) :
      (∑ k ∈ x.support, x k * ξ k) ≤ 0)

end GramData

section Pullback

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {B : Type*} [DecidableEq B]

/-- The closed fundamental chamber meets each orbit of the actual generated
root-reflection group in at most one point.  This version permits `π/4` walls. -/
theorem closed_chamber_orbit_unique_of_roots_ext
    (Q : LinearMap.BilinForm ℝ V) (hQ : Q.IsSymm)
    (α : B → V)
    (hdiag : ∀ i, Q (α i) (α i) = -2)
    (hoff : ∀ i j, i ≠ j → Q (α i) (α j) = 0 ∨ Q (α i) (α j) = 1 ∨
      Q (α i) (α j) = Real.sqrt 2 ∨ 2 ≤ Q (α i) (α j)) :
    let r : B → (V ≃ₗ[ℝ] V) := fun i => rootReflEquiv Q (α i) (hdiag i)
    ∀ g ∈ Subgroup.closure (Set.range r), ∀ x : V,
      (∀ i, 0 ≤ Q x (α i)) → (∀ i, 0 ≤ Q (g x) (α i)) → g x = x := by
  intro r
  let G : GramData B := ⟨fun i j => Q (α i) (α j), fun _ _ => hQ.eq _ _, hdiag, hoff⟩
  let cs := G.coxeterMatrix.toCoxeterSystem
  let ρ := geomRepPullback Q hQ α hdiag hoff
  let evalF : (B →₀ ℝ) →ₗ[ℝ] V := Finsupp.linearCombination ℝ α
  have heval_single : ∀ i, evalF (Finsupp.single i 1) = α i := by
    intro i
    simp [evalF, Finsupp.linearCombination_single]
  have hequiv := geomRepPullback_equiv Q hQ α hdiag hoff
  have hisom := geomRepPullback_isometry Q hQ α hdiag hoff
  have hrange : Subgroup.closure (Set.range r) ≤ ρ.range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨cs.simple i, geomRepPullback_simple Q hQ α hdiag hoff i⟩
  have hmain : ∀ n : ℕ, ∀ w : G.coxeterMatrix.Group,
      cs.length w = n → ∀ x : V,
      (∀ i, 0 ≤ Q x (α i)) → (∀ i, 0 ≤ Q (ρ w x) (α i)) → ρ w x = x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen x hx hwx
      by_cases hw1 : w = 1
      · rw [hw1, map_one]
        rfl
      · obtain ⟨i, hdi⟩ := cs.exists_leftDescent_of_ne_one hw1
        have hright : cs.IsRightDescent w⁻¹ i := cs.isRightDescent_inv_iff.mpr hdi
        have hneg : GramData.NegRoot (G.geomRep w⁻¹ (Finsupp.single i 1)) :=
          G.geomRep_negRoot_of_isRightDescent w⁻¹ i hright
        have hpair_eq : Q (ρ w x) (α i) =
            GramData.dualEval (fun k => Q x (α k))
              (G.geomRep w⁻¹ (Finsupp.single i 1)) := by
          calc
            Q (ρ w x) (α i) =
                Q (ρ w⁻¹ (ρ w x)) (ρ w⁻¹ (α i)) := (hisom w⁻¹ _ _).symm
            _ = Q x (ρ w⁻¹ (α i)) := by
              rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
              rfl
            _ = Q x (evalF (G.geomRep w⁻¹ (Finsupp.single i 1))) := by
              rw [← heval_single i, hequiv]
            _ = GramData.dualEval (fun k => Q x (α k))
                (G.geomRep w⁻¹ (Finsupp.single i 1)) := by
              set v := G.geomRep w⁻¹ (Finsupp.single i 1)
              induction v using Finsupp.induction_linear with
              | zero => simp [GramData.dualEval]
              | add a b ha hb => simp [map_add, ha, hb, GramData.dualEval]
              | single k c =>
                simp [evalF, Finsupp.linearCombination_single,
                  GramData.dualEval_single, smul_eq_mul]
        have hnonpos : Q (ρ w x) (α i) ≤ 0 := by
          rw [hpair_eq]
          exact GramData.dualEval_nonpos_of_nonneg_of_negRoot hx hneg
        have hzero : Q (ρ w x) (α i) = 0 := le_antisymm hnonpos (hwx i)
        have hfix : ρ (cs.simple i) (ρ w x) = ρ w x := by
          rw [show ρ (cs.simple i) = rootReflEquiv Q (α i) (hdiag i) from
            geomRepPullback_simple Q hQ α hdiag hoff i]
          rw [rootReflEquiv_apply, hzero, zero_smul, add_zero]
        have hshort : cs.length (cs.simple i * w) < n := by
          have hlt : cs.length (cs.simple i * w) < cs.length w := hdi
          simpa only [hlen] using hlt
        have hvalue : ρ (cs.simple i * w) x = ρ w x := by
          rw [map_mul, LinearEquiv.mul_apply, hfix]
        have hclosed : ∀ k, 0 ≤ Q (ρ (cs.simple i * w) x) (α k) := by
          intro k
          rw [hvalue]
          exact hwx k
        have hresult := ih (cs.length (cs.simple i * w)) hshort
          (cs.simple i * w) rfl x hx hclosed
        exact hvalue.symm.trans hresult
  intro g hg x hx hgx
  obtain ⟨w, rfl⟩ := hrange hg
  exact hmain (cs.length w) w rfl x hx hgx

/-- Closed-chamber orbit uniqueness for `(-2)` roots with off-diagonal
pairings in `{0, 1} ∪ [2, ∞)`, matching `chamber_disjoint_of_roots`. -/
theorem closed_chamber_orbit_unique_of_roots
    (Q : LinearMap.BilinForm ℝ V) (hQ : Q.IsSymm)
    (α : B → V)
    (hdiag : ∀ i, Q (α i) (α i) = -2)
    (hoff : ∀ i j, i ≠ j → Q (α i) (α j) = 0 ∨ Q (α i) (α j) = 1 ∨
      2 ≤ Q (α i) (α j)) :
    let r : B → (V ≃ₗ[ℝ] V) := fun i => rootReflEquiv Q (α i) (hdiag i)
    ∀ g ∈ Subgroup.closure (Set.range r), ∀ x : V,
      (∀ i, 0 ≤ Q x (α i)) → (∀ i, 0 ≤ Q (g x) (α i)) → g x = x :=
  closed_chamber_orbit_unique_of_roots_ext Q hQ α hdiag (fun i j hij => by
    rcases hoff i j hij with h0 | h1 | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr h2)))

end Pullback

end HGM.Core.CoxeterTits
