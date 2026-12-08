import HGM.Core.Reversible.ConeSystems

/-! # Positivity from finite phases

The finite-period orbit argument used in `thm:products` (b) and in the
phased case of `cor:odd-certificates`.  The return condition is only
required at nonzero phases.  Consecutive reflections cancel, and the
reflection fixes the seed, which is why a phase-zero return condition
is unnecessary.
-/

namespace HGM.FinitePhaseOrbit

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Distinguished states produced by the nonzero phase returns. -/
inductive ReturnState (X : V ≃ₗ[ℝ] V) (U : V →ₗ[ℝ] V) (e : V) (m : ℕ) : V → Prop
  | seed : ReturnState X U e m e
  | ret {v} (k : ℕ) : 0 < k → k < m → ReturnState X U e m v →
      ReturnState X U e m (-(U ((X ^ k) v)))

/-- A shift of a distinguished state in the finite phase range. -/
def NormalForm (X : V ≃ₗ[ℝ] V) (U : V →ₗ[ℝ] V) (e : V) (m : ℕ) (p : V) : Prop :=
  ∃ k, k < m ∧ ∃ v, ReturnState X U e m v ∧ p = (X ^ k) v

theorem returnState_mem {X : V ≃ₗ[ℝ] V} {U : V →ₗ[ℝ] V} {e : V} {m : ℕ}
    {D : Set V} (he : e ∈ D)
    (hreturn : ∀ k, 0 < k → k < m → ∀ v ∈ D, -(U ((X ^ k) v)) ∈ D)
    {v : V} (hv : ReturnState X U e m v) : v ∈ D := by
  induction hv with
  | seed => exact he
  | ret k hk0 hkm hv ih => exact hreturn k hk0 hkm _ ih

theorem seed_normal {X : V ≃ₗ[ℝ] V} {U : V →ₗ[ℝ] V} {e : V} {m : ℕ}
    (hm : 0 < m) : NormalForm X U e m e := by
  exact ⟨0, hm, e, .seed, by simp⟩

theorem normal_forward {X : V ≃ₗ[ℝ] V} {U : V →ₗ[ℝ] V} {e p : V} {m : ℕ}
    (hperiod : X ^ m = 1) (hp : NormalForm X U e m p) :
    NormalForm X U e m (X p) := by
  rcases hp with ⟨k, hkm, v, hv, rfl⟩
  by_cases hk : k + 1 < m
  · exact ⟨k + 1, hk, v, hv, by rw [pow_succ', LinearEquiv.mul_apply]⟩
  · have hkm' : k + 1 = m := by omega
    refine ⟨0, by omega, v, hv, ?_⟩
    rw [← LinearEquiv.mul_apply, ← pow_succ', hkm', hperiod]
    simp

theorem normal_pow {X : V ≃ₗ[ℝ] V} {U : V →ₗ[ℝ] V} {e p : V} {m : ℕ}
    (hperiod : X ^ m = 1) (hp : NormalForm X U e m p) (k : ℕ) :
    NormalForm X U e m ((X ^ k) p) := by
  induction k with
  | zero => simpa using hp
  | succ k ih => simpa [pow_succ', LinearEquiv.mul_apply] using normal_forward hperiod ih

theorem normal_backward {X : V ≃ₗ[ℝ] V} {U : V →ₗ[ℝ] V} {e p : V} {m : ℕ}
    (hm : 0 < m) (hperiod : X ^ m = 1) (hp : NormalForm X U e m p) :
    NormalForm X U e m (X.symm p) := by
  have hpow : X ^ (m - 1) = X⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m), hperiod]
  simpa [hpow] using normal_pow hperiod hp (m - 1)

theorem returnState_reflect_normal {X : V ≃ₗ[ℝ] V} {U : V →ₗ[ℝ] V}
    {e v : V} {m : ℕ} (hm : 0 < m) (hUU : Function.Involutive U)
    (hUe : U e = -e) (hv : ReturnState X U e m v) :
    NormalForm X U e m (-(U v)) := by
  cases hv with
  | seed => simpa [hUe] using (seed_normal (X := X) (U := U) (e := e) hm)
  | ret k hk0 hkm hv =>
    exact ⟨k, hkm, _, hv, by simpa only [map_neg, neg_neg] using hUU ((X ^ k) _)⟩

theorem normal_reflect {X : V ≃ₗ[ℝ] V} {U : V →ₗ[ℝ] V} {e p : V} {m : ℕ}
    (hm : 0 < m) (hUU : Function.Involutive U) (hUe : U e = -e)
    (hp : NormalForm X U e m p) : NormalForm X U e m (-(U p)) := by
  rcases hp with ⟨k, hkm, v, hv, rfl⟩
  by_cases hk : k = 0
  · subst k
    simpa using returnState_reflect_normal hm hUU hUe hv
  · exact ⟨0, hm, _, .ret k (by omega) hkm hv, by simp⟩

/-- Every word in the signed generators has a finite-phase normal form. -/
theorem signedOrbit_normal {X : V ≃ₗ[ℝ] V} {U : V →ₗ[ℝ] V} {e v : V} {m : ℕ}
    (hm : 0 < m) (hperiod : X ^ m = 1) (hUU : Function.Involutive U)
    (hUe : U e = -e) (hv : ConeSystems.SignedOrbit X U e v) :
    NormalForm X U e m v := by
  induction hv with
  | seed => exact seed_normal hm
  | forward hv ih => exact normal_forward hperiod ih
  | backward hv ih => exact normal_backward hm hperiod ih
  | reflect hv ih => exact normal_reflect hm hUU hUe ih

/-- Finite-phase signs and the nonzero phase returns prove positivity
on the entire signed orbit, including inverse shift words. -/
theorem signedOrbit_nonnegative {X : V ≃ₗ[ℝ] V} {U : V →ₗ[ℝ] V}
    {e v : V} {m : ℕ} {D : Set V} {c : V → ℝ}
    (hm : 0 < m) (hperiod : X ^ m = 1) (hUU : Function.Involutive U)
    (hUe : U e = -e) (he : e ∈ D)
    (hsign : ∀ k, k < m → ∀ w ∈ D, 0 ≤ c ((X ^ k) w))
    (hreturn : ∀ k, 0 < k → k < m → ∀ w ∈ D, -(U ((X ^ k) w)) ∈ D)
    (hv : ConeSystems.SignedOrbit X U e v) : 0 ≤ c v := by
  rcases signedOrbit_normal hm hperiod hUU hUe hv with ⟨k, hkm, w, hw, rfl⟩
  exact hsign k hkm w (returnState_mem he hreturn hw)

/-- The finite-order cone certificate implies signed-orbit positivity, the finite
case of `cor:odd-certificates`.  The involution and seed identities are
the elementary odd rank-one identities. -/
theorem oddPhased_nonnegative [TopologicalSpace V]
    {X : V ≃ₗ[ℝ] V} {U E : V →ₗ[ℝ] V} {e v : V}
    {c h : V →ₗ[ℝ] ℝ} {d m : ℕ}
    (S : ConeSystems.OddFiniteOrder X.toLinearMap U E e c h d m)
    (hUU : Function.Involutive U) (hUe : U e = -e)
    (hv : ConeSystems.SignedOrbit X U e v) : 0 ≤ c v := by
  have hpow : ∀ k : ℕ, (X ^ k).toLinearMap = X.toLinearMap ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ]
      change (X ^ k).toLinearMap * X.toLinearMap = _
      rw [ih]
  have hperiod : X ^ m = 1 := by
    apply LinearEquiv.toLinearMap_injective
    rw [hpow, S.period]
    rfl
  have hphase : ∀ k, ∀ w ∈ S.C,
      (X ^ k) w ∈ ConeSystems.oddPhase X.toLinearMap S.C k := by
    intro k w hw
    refine ⟨w, hw, ?_⟩
    rw [← hpow]
    rfl
  apply signedOrbit_nonnegative (D := (S.C : Set V)) S.period_pos hperiod hUU hUe
    S.seed (hv := hv)
  · intro k hkm w hw
    by_cases hk : k = 0
    · subst k
      simpa using S.c_C w hw
    · exact S.c_Y k (by omega) hkm _ (hphase k w hw)
  · intro k hk0 hkm w hw
    exact S.negU_Y k hk0 hkm _ (hphase k w hw)

end HGM.FinitePhaseOrbit
