import HGM.Core.Meyer.GlobalInduction
import HGM.Core.Meyer.Descent

/-!
# Scalar-coordinate adapters for the two ternary arithmetic inputs

The arithmetic proofs may use three explicit coefficients and coordinates.
These adapters transport their actual isotropy conclusions to the finite
coordinate types used by the four- and five-variable assembly.
-/

namespace HGM.Core.Meyer

open HGM.Core.MeyerDescent

theorem isotropic_fin_three_iff {K : Type*} [Field K] (a : Fin 3 → K) :
    Isotropic a ↔ TernaryIsotropic (a 0) (a 1) (a 2) := by
  have ha : (![a 0, a 1, a 2] : Fin 3 → K) = a := by
    funext i
    fin_cases i <;> rfl
  rw [ternary_isotropic_iff_fin, ha]
  rfl

/-- Actual scalar-coordinate ternary local-to-global implies the exact
finite-coordinate interface consumed by the induction. -/
theorem rationalLocalGlobal_three_of_scalar
    (hternary : ∀ a b c : ℚ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      TernaryIsotropic (a : ℝ) (b : ℝ) (c : ℝ) →
      (∀ (p : ℕ) [Fact p.Prime],
        TernaryIsotropic (a : ℚ_[p]) (b : ℚ_[p]) (c : ℚ_[p])) →
      TernaryIsotropic a b c) : RationalLocalGlobal 3 := by
  intro ι _ a hc ha hlocal
  let e : Fin 3 ≃ ι := (Fintype.equivFinOfCardEq hc).symm
  apply (isotropic_reindex_iff e a).mp
  apply (isotropic_fin_three_iff _).mpr
  apply hternary _ _ _ (ha _) (ha _) (ha _)
  · apply (isotropic_fin_three_iff (fun i : Fin 3 => (a (e i) : ℝ))).mp
    exact (isotropic_reindex_iff e _).mpr hlocal.1
  · intro p hp
    apply (isotropic_fin_three_iff (fun i : Fin 3 => (a (e i) : ℚ_[p]))).mp
    exact (isotropic_reindex_iff e _).mpr (hlocal.2 p)

/-- Actual scalar-coordinate ternary completion at one prime implies the
exact finite-coordinate reciprocity interface consumed by the induction. -/
theorem ternaryPrimeCompletion_of_scalar
    (hcompletion : ∀ a b c : ℚ, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      ∀ q : ℕ, q.Prime → q ≠ 2 →
      TernaryIsotropic (a : ℝ) (b : ℝ) (c : ℝ) →
      (∀ (p : ℕ) [Fact p.Prime], p ≠ q →
        TernaryIsotropic (a : ℚ_[p]) (b : ℚ_[p]) (c : ℚ_[p])) →
      ∀ (p : ℕ) [Fact p.Prime],
        TernaryIsotropic (a : ℚ_[p]) (b : ℚ_[p]) (c : ℚ_[p])) :
    TernaryPrimeCompletion := by
  intro ι _ a hc ha q hq hodd hreal hlocal
  refine ⟨hreal, ?_⟩
  let e : Fin 3 ≃ ι := (Fintype.equivFinOfCardEq hc).symm
  have hr : TernaryIsotropic (a (e 0) : ℝ) (a (e 1) : ℝ) (a (e 2) : ℝ) :=
    (isotropic_fin_three_iff _).mp ((isotropic_reindex_iff e _).mpr hreal)
  have hl : ∀ (p : ℕ) [Fact p.Prime], p ≠ q →
      TernaryIsotropic (a (e 0) : ℚ_[p]) (a (e 1) : ℚ_[p])
        (a (e 2) : ℚ_[p]) := by
    intro p hp hpq
    exact (isotropic_fin_three_iff _).mp ((isotropic_reindex_iff e _).mpr (hlocal p hpq))
  intro p hp
  apply (isotropic_reindex_iff e _).mp
  apply (isotropic_fin_three_iff _).mpr
  exact hcompletion _ _ _ (ha _) (ha _) (ha _) q hq hodd hr hl p

end HGM.Core.Meyer
