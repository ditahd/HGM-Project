import HGM.Lorentzian.IntrinsicADE.ModelCoxeterStar

/-!
# Rigidity of an integral null decomposition

An integral pairing with one of the two null summands of the pole forces a
pole stabilizer to preserve the unordered pair. A second fixed vector with
unequal pairings determines the order.
-/

noncomputable section

namespace HGM.Lorentzian

variable {N : ℕ}

private theorem pole_perp_negative {x : HatR N} (hx : Q2R N (eHatR N) x = 0)
    (hn : x ≠ 0) : Q2R N x x < 0 := by
  have hs : x.1 = -2 * x.2.2 := by
    simp only [Q2R_apply, eHatR, inner_zero_left] at hx
    linarith
  by_contra! hxx
  rw [Q2R_apply, hs] at hxx
  have hu := real_inner_self_nonneg (x := x.2.1)
  have ht : x.2.2 = 0 := by nlinarith only [hu, hxx]
  rw [ht] at hxx
  have hz : inner ℝ x.2.1 x.2.1 = 0 := by linarith only [hu, hxx]
  exact hn (Prod.ext (by simp [hs, ht]) (Prod.ext (inner_self_eq_zero.mp hz) ht))

/-- An isometry fixing the pole and a vector separating its two null summands
fixes each summand if the pairing of the first with its image is integral. -/
theorem fix_null_of_integral_pairing {p y : HatR N}
    (hp : Q2R N p p = 0) (hep : Q2R N (eHatR N) p = 1)
    (hy : Q2R N y p ≠ Q2R N y (eHatR N - p))
    (g : HatR N ≃ₗ[ℝ] HatR N) (hg : ∀ u v, Q2R N (g u) (g v) = Q2R N u v)
    (hge : g (eHatR N) = eHatR N) (hgy : g y = y)
    (hint : ∃ z : ℤ, Q2R N p (g p) = (z : ℝ)) : g p = p := by
  have hgp : Q2R N (g p) (g p) = 0 := (hg p p).trans hp
  have hegp : Q2R N (eHatR N) (g p) = 1 := by rw [← hge, hg, hep]
  have hother : g p ≠ eHatR N - p := by
    intro h
    exact hy (by rw [← h, ← hg y p, hgy])
  by_contra hne
  have hpos (u : HatR N) (hu : Q2R N u u = 0) (heu : Q2R N (eHatR N) u = 1)
      (hne' : g p ≠ u) : 0 < Q2R N u (g p) := by
    have hortho : Q2R N (eHatR N) (g p - u) = 0 := by rw [map_sub, hegp, heu, sub_self]
    have hneg := pole_perp_negative hortho (sub_ne_zero.mpr hne')
    simp only [map_sub, LinearMap.sub_apply, hgp, hu, (Q2R_isSymm N).eq (g p) u] at hneg
    linarith
  have hq : Q2R N (eHatR N - p) (eHatR N - p) = 0 := by
    simp only [map_sub, LinearMap.sub_apply, (Q2R_isSymm N).eq p (eHatR N),
      Q2R_eHatR_eHatR, hep, hp]
    norm_num
  have heq : Q2R N (eHatR N) (eHatR N - p) = 1 := by
    rw [map_sub, Q2R_eHatR_eHatR, hep]
    norm_num
  obtain ⟨z, hz⟩ := hint
  have hlo := hpos p hp hep hne
  have hhi := hpos (eHatR N - p) hq heq hother
  rw [hz] at hlo
  rw [map_sub, LinearMap.sub_apply, hegp, hz, sub_pos] at hhi
  have h0 : 0 < z := by exact_mod_cast hlo
  have h1 : z < 1 := by exact_mod_cast hhi
  omega

end HGM.Lorentzian
