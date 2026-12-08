import HGM.Lorentzian.Vertical.NullDisplacement
import HGM.Lorentzian.Classification.ProjectiveSigns

/-!
# Integrality along an orbit of null vectors

The signed generators stabilize a coset of the even Lorentz lattice.
Two null vectors in this coset have integral pairing, by expanding the
squared length of their difference.
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore.Model

open Polynomial McKeeSmyth ADE ProjectiveSigns

variable {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D} (M : Model D b a)

theorem hatLattice_even {x : HatR D.m} (hx : x ∈ hatLattice M.realLattice) :
    ∃ n : ℤ, Q2R D.m x x = 2 * (n : ℝ) := by
  obtain ⟨⟨s, hs⟩, ⟨u, hu, he⟩, ⟨t, ht⟩⟩ := hx
  change M.space.emb u = x.2.1 at he
  obtain ⟨k, hk⟩ := M.orbit.even u hu
  refine ⟨s * t - k, ?_⟩
  rw [Q2R_apply, hs, ht, ← he, M.space.pairing, hk]
  push_cast
  ring

/-- The elements of the signed extension preserving the lattice coset of a vector. -/
private def cosetGroup (p : HatR D.m) : Subgroup (HatR D.m ≃ₗ[ℝ] HatR D.m) where
  carrier := {g | g ∈ M.signedDelta ∧ g p - p ∈ hatLattice M.realLattice}
  one_mem' := ⟨M.signedDelta.one_mem, by simp⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨M.signedDelta.mul_mem hg hh, ?_⟩
    have he : (g * h) p - p = g (h p - p) + (g p - p) := by
      rw [LinearEquiv.mul_apply, map_sub, sub_add_sub_cancel]
    rw [he]
    exact (hatLattice M.realLattice).add_mem ((M.signedDelta_preserves_lattice hg _).mpr hh') hg'
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    refine ⟨M.signedDelta.inv_mem hg, (M.signedDelta_preserves_lattice hg _).mp ?_⟩
    change g (g.symm p - p) ∈ hatLattice M.realLattice
    rw [map_sub, g.apply_symm_apply, ← neg_sub]
    exact (hatLattice M.realLattice).neg_mem hg'

/-- Every signed word in the shift and the pole involution moves the marked
null vector to another null vector with integral pairing. -/
theorem nullWord_integral {g : HatR D.m ≃ₗ[ℝ] HatR D.m}
    (hg : g ∈ Subgroup.closure {M.ambientX, JHatR D.m} ⊔ signs (HatR D.m)) :
    ∃ n : ℤ, Q2R D.m M.nullP (g M.nullP) = (n : ℝ) := by
  have h : Subgroup.closure {M.ambientX, JHatR D.m} ⊔ signs (HatR D.m) ≤
      M.cosetGroup M.nullP := by
    apply sup_le
    · apply (Subgroup.closure_le _).mpr
      rintro _ (rfl | rfl)
      · exact ⟨Subgroup.mem_sup_left M.X_mem_deltaPrime, M.nullP_X_mem⟩
      · exact ⟨Subgroup.mem_sup_left M.J_mem_deltaPrime, M.nullP_J_mem⟩
    · exact Subgroup.zpowers_le.mpr
        ⟨Subgroup.mem_sup_right (Subgroup.mem_zpowers _), M.nullP_neg_mem⟩
  obtain ⟨hg', hd⟩ := h hg
  obtain ⟨n, hn⟩ := M.hatLattice_even hd
  simp only [map_sub, LinearMap.sub_apply, M.signedDelta_preserves_Q hg',
    (Q2R_isSymm D.m).eq (g M.nullP) M.nullP, M.nullP_norm] at hn
  refine ⟨-n, ?_⟩
  rw [Int.cast_neg]
  linarith

end HGM.Lorentzian.RationalCore.Model
