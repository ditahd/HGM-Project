import HGM.Monoid.Systems.Forms
import HGM.Monoid.Systems.Spectral

/-!
# Nondegeneracy from reducedness and the shift exclusion

The radical is shift invariant and the correction functional vanishes on it.
Invertibility of `I + X` then makes the observation functional vanish there,
so observability forces the radical to be zero.
-/

noncomputable section

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem normalizedForm_nondegenerate_of_shift_add_bijective (S : System V)
    (h : Reduced S) (hX : Function.Bijective (fun v : V => v + S.X v)) :
    (normalizedForm S h).Nondegenerate := by
  let N := LinearMap.ker (normalizedForm S h)
  have hNz : ∀ u ∈ N, ∀ n : ℤ, (S.X ^ n) u ∈ N := by
    intro u hu n
    apply LinearMap.mem_ker.mpr
    ext v
    have hp := bilinear_preserved_zpow (normalizedForm S h) S.X
      (normalizedForm_X S h) n u ((S.X ^ (-n)) v)
    have hinv : (S.X ^ n) ((S.X ^ (-n)) v) = v := by
      rw [← LinearEquiv.mul_apply, ← zpow_add]
      simp
    rw [hinv, LinearMap.mem_ker.mp hu] at hp
    exact hp
  have hNX : ∀ u ∈ N, S.X u ∈ N := by
    intro u hu
    simpa only [zpow_one] using hNz u hu 1
  have hφ : ∀ u ∈ N, S.φ u = 0 := by
    intro u hu
    have hz : normalizedForm S h u S.e = 0 :=
      congrArg (fun f : Module.Dual ℝ V => f S.e) (LinearMap.mem_ker.mp hu)
    rw [← normalizedForm_e_left S h u, normalizedForm_skew, hz, mul_zero]
  have hc : ∀ u ∈ N, S.c u = 0 := by
    intro u hu
    obtain ⟨v, hv⟩ := hX.2 u
    change v + S.X v = u at hv
    have hvN : v ∈ N := by
      apply TransferMinimality.mem_of_image_mem
        ((LinearMap.id : V →ₗ[ℝ] V) + S.X.toLinearMap) hX.1 N
      · intro w hw
        exact N.add_mem hw (hNX w hw)
      · change v + S.X v ∈ N
        rwa [hv]
    have hf := hφ (S.X v) (hNX v hvN)
    rw [RankOneSystem.φ_apply, RankOneSystem.h_X] at hf
    rw [← hv, map_add]
    linarith
  have hker : N = ⊥ := by
    apply (Submodule.eq_bot_iff N).mpr
    intro u hu
    have hi : u ∈ S.invisible := by
      change u ∈ HGM.Observation.invisible S.X S.c
      rw [HGM.Observation.mem_invisible]
      intro n
      exact hc _ (hNz u hu n)
    rwa [h.observable] at hi
  constructor
  · intro u hu
    have hn : u ∈ N := LinearMap.mem_ker.mpr (LinearMap.ext hu)
    rwa [hker] at hn
  · intro v hv
    have hn : v ∈ N := by
      apply LinearMap.mem_ker.mpr
      ext u
      rw [normalizedForm_skew, hv u, mul_zero]
      rfl
    rwa [hker] at hn

/-- The normalized form is nondegenerate under the regularity hypotheses. -/
theorem Standing.normalizedForm_nondegenerate {S : System V} (h : Standing S) :
    (normalizedForm S h.reduced).Nondegenerate :=
  normalizedForm_nondegenerate_of_shift_add_bijective S h.reduced h.shift_add_bijective

/-- The odd-type sign normalization preserves nondegeneracy. -/
theorem Standing.orthogonalForm_nondegenerate {S : System V} (h : Standing S) :
    (orthogonalForm S h.reduced).Nondegenerate := by
  obtain ⟨hleft, hright⟩ := h.normalizedForm_nondegenerate
  constructor
  · intro u hu
    apply hleft u
    intro v
    have hz := hu v
    simpa only [orthogonalForm_apply, neg_eq_zero] using hz
  · intro v hv
    apply hright v
    intro u
    have hz := hv u
    simpa only [orthogonalForm_apply, neg_eq_zero] using hz

end HGM.Reversible
