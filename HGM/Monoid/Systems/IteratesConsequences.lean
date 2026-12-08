import HGM.Monoid.Systems.IteratesOrbit

/-! # Supporting consequences of the finite-phase definition -/

namespace HGM.Reversible

open HGM.ConeSystems

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The two phase components come from the two initial arrows and
subsequent shift iterations, as stated after the definition. -/
theorem evenPhase_succ (X E : V →ₗ[ℝ] V) (C : Set V) (k : ℕ) :
    evenPhase X E C (k+1) =
      (fun v => (X ^ k) v) '' ((X '' C) ∪ ((fun v => X (E v)) '' C)) := by
  simp only [evenPhase, pow_succ, Module.End.mul_apply, Set.image_union, Set.image_image]

/-- In orthogonal type, negative reversal invariance identifies the two
initial arrows `X` and `-XE` on the distinguished cone. -/
theorem negative_reversal_shift_image (S : System V) (C : Set V)
    (hE : (fun v => -(S.E v)) '' C = C) :
    (fun v => -(S.X (S.E v))) '' C = S.X '' C := by
  calc
    (fun v => -(S.X (S.E v))) '' C = S.X '' ((fun v => -(S.E v)) '' C) := by
      rw [Set.image_image]
      congr 1
      funext v
      exact (map_neg S.X (S.E v)).symm
    _ = S.X '' C := by rw [hE]

/-- A smaller antiperiod would put `-e` in a phase required to have
nonnegative observation. This explains why the finite list cannot be
indexed by a larger antiperiod. -/
theorem phase_signs_force_least_antiperiod (S : System V) (C : Set V) {n : ℕ}
    (he : S.e ∈ C)
    (hs : ∀ k, 0 < k → k < n → ∀ v ∈ evenPhase S.X.toLinearMap S.E.toLinearMap C k,
      0 ≤ S.c v)
    (k : ℕ) (hk : 0 < k) (ha : S.X.toLinearMap ^ k = -LinearMap.id) : n ≤ k := by
  by_contra hn
  have hh := hs k hk (by omega) _ (Or.inl ⟨S.e, he, rfl⟩)
  rw [ha] at hh
  norm_num only [LinearMap.neg_apply, LinearMap.id_apply, map_neg, S.c_e] at hh

/-- The antiperiod obstructs paired symplectic tables directly, before
using their equivalence with ordinary positivity. -/
theorem no_evenPaired_of_antiperiod (S : System V) {n : ℕ} (hn : 0 < n)
    (ha : S.X.toLinearMap ^ n = -LinearMap.id) :
    IsEmpty (EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ) := by
  refine ⟨fun P => ?_⟩
  have hr : EvenGenerated S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e true
      ((S.X.toLinearMap ^ n) S.e) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    clear hn ha
    induction j with
    | zero => simpa using EvenGenerated.X_C (EvenGenerated.seed (X := S.X.toLinearMap)
        (U := S.U.toLinearMap) (E := S.E.toLinearMap) (e := S.e))
    | succ j ih =>
      simpa only [pow_succ', Module.End.mul_apply] using EvenGenerated.X_Y ih
  have hh := P.c_Y _ (even_generated_minimal P hr)
  rw [ha] at hh
  norm_num only [LinearMap.neg_apply, LinearMap.id_apply, map_neg, S.c_e] at hh

end HGM.Reversible
