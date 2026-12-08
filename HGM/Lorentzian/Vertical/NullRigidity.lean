import HGM.Lorentzian.IntrinsicADE.ModelCoxeterStar

/-! # Determining an ambient action from the pole orbit and two null vectors -/

noncomputable section

namespace HGM.Lorentzian

/-- Fixing the pole orbit and the two marked vectors forces an ambient linear
automorphism to be the identity. The marked vectors are null when the seed
has squared norm two. Together with the pole they recover the Euclidean seed
and both scalar coordinates. Successive orbit differences then recover every
rotation of the seed. -/
theorem eq_one_of_fixes_orbit_and_null {N : ℕ}
    (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v)
    (a : EuclideanSpace ℝ (Fin N))
    (hcyc : Submodule.span ℝ (Set.range (fun k : ℕ => (R ^ k) a)) = ⊤)
    (g : HatR N ≃ₗ[ℝ] HatR N)
    (horb : ∀ k : ℕ, g ((XHatR R hR (a + R a) ^ k) (eHatR N)) =
      (XHatR R hR (a + R a) ^ k) (eHatR N))
    (hp : g (2, 0, 0) = (2, 0, 0))
    (hp' : g (1, (1 / 2 : ℝ) • a, 1 / 2) = (1, (1 / 2 : ℝ) • a, 1 / 2)) :
    g = 1 := by
  let K := LinearMap.ker (g.toLinearMap - LinearMap.id)
  have hK (x : HatR N) : x ∈ K ↔ g x = x := sub_eq_zero
  have he : eHatR N ∈ K := (hK _).mpr (by simpa using horb 0)
  have hst (s t : ℝ) : (s, 0, t) ∈ K := by
    have h : (s, 0, t) = (s / 2 - t) • (2, 0, 0) + t • eHatR N := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [eHatR]; ring
    rw [h]
    exact K.add_mem (K.smul_mem _ ((hK _).mpr hp)) (K.smul_mem _ he)
  let mid : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] HatR N :=
    LinearMap.prod 0 (LinearMap.prod LinearMap.id 0)
  let U := K.comap mid
  have hm {s t : ℝ} {u : EuclideanSpace ℝ (Fin N)} (h : (s, u, t) ∈ K) :
      u ∈ U := by
    change (0, u, 0) ∈ K
    simpa using K.sub_mem h (hst s t)
  have ha : a ∈ U := by
    simpa [smul_smul] using U.smul_mem (2 : ℝ) (hm ((hK _).mpr hp'))
  let β := a + R a
  have hβ (k : ℕ) : betaPowR R β k ∈ U := by
    have h := (hK _).mpr (horb k)
    rw [XHatR_pow_eHatR] at h
    exact hm h
  have hk (k : ℕ) : (R ^ k) a ∈ U := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      have h := U.sub_mem (hβ (k + 1)) (hβ k)
      rw [show betaPowR R β (k + 1) = betaPowR R β k + (R ^ k) β from
        Finset.sum_range_succ _ _, add_sub_cancel_left] at h
      simpa [β, map_add, pow_succ, LinearEquiv.mul_apply] using U.sub_mem h ih
  have hu : ⊤ ≤ U := by
    rw [← hcyc, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hk k
  apply LinearEquiv.ext
  rintro ⟨s, u, t⟩
  apply (hK _).mp
  have h : (0, u, 0) ∈ K := hu (Submodule.mem_top (x := u))
  simpa using K.add_mem (hst s t) h

end HGM.Lorentzian
