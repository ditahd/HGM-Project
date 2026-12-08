import HGM.Core.Reversible.RankOne
import HGM.Core.Reversible.ConeSystems
import HGM.Core.Companion.Basic
import Mathlib.Tactic.Linarith

/-!
# Immediate consequences of the cone signs

The elementary even trace bound and forward-coefficient implications of
`lem:trace` and `rem:pos-taylor`, stated for the actual rank-one data.
Specialization to a spectral triple uses the canonical model in `HGM.Model`.
-/

namespace HGM
namespace RankOneSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem evenPaired_delta_ge_one (S : RankOneSystem V)
    (P : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h S.φ) : 1 ≤ S.delta := by
  have h := P.c_Y _ (P.X_C _ P.seed)
  change 0 ≤ S.c (S.X S.e) at h
  dsimp [delta]
  linarith

theorem evenPhased_delta_ge_one [TopologicalSpace V] (S : RankOneSystem V)
    {n : ℕ} (P : ConeSystems.EvenFiniteOrder S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h S.φ n) (hn : 2 ≤ n) : 1 ≤ S.delta := by
  have hphase : S.X S.e ∈ ConeSystems.evenPhase S.X.toLinearMap
      S.E.toLinearMap (P.C : Set V) 1 := by
    left
    exact ⟨S.e, P.seed, by simp⟩
  have h := P.c_Y 1 (by omega) (by omega) _ hphase
  dsimp [delta]
  linarith

theorem evenPaired_forward_nonneg (S : RankOneSystem V)
    (P : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e S.c S.h S.φ) (n : ℕ) :
    0 ≤ S.c ((S.X.toLinearMap ^ n) S.e) := by
  cases n with
  | zero => simp [S.c_e]
  | succ n =>
    have hy : ∀ k : ℕ, (S.X.toLinearMap ^ (k + 1)) S.e ∈ P.Y := by
      intro k
      induction k with
      | zero => simpa using P.X_C _ P.seed
      | succ k ih => simpa [pow_succ'] using P.X_Y _ ih
    exact P.c_Y _ (hy n)

theorem antiperiod_response_negative (S : RankOneSystem V) {n : ℕ}
    (hanti : S.X.toLinearMap ^ n = -LinearMap.id) :
    S.c ((S.X.toLinearMap ^ n) S.e) = -1 := by
  rw [hanti]
  simp [S.c_e]

/-- A cyclic distinguished vector fixed by `A` forces dimension one. -/
theorem finrank_eq_one_of_cyclic_fixed [FiniteDimensional ℝ V]
    (S : RankOneSystem V) (hcyc : HGM.Companion.Cyclic S.A.toLinearMap S.e)
    (hfix : S.A S.e = S.e) : Module.finrank ℝ V = 1 := by
  have hp : ∀ n : ℕ, (S.A.toLinearMap ^ n) S.e = S.e := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simpa [pow_succ', ih] using hfix
  have hspan : Submodule.span ℝ (Set.range fun n : ℕ =>
      (S.A.toLinearMap ^ n) S.e) = Submodule.span ℝ {S.e} := by
    simp only [hp, Set.range_const]
  have htop : (⊤ : Submodule ℝ V) = Submodule.span ℝ {S.e} := by
    rw [← hspan]
    exact hcyc.symm
  have hdim := congrArg (fun W : Submodule ℝ V => Module.finrank ℝ W) htop
  simpa only [finrank_top, finrank_span_singleton S.e_ne_zero] using hdim

end RankOneSystem
end HGM
