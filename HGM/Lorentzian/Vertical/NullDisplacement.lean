import HGM.Lorentzian.IntrinsicADE.ADEContainment

/-!
# A null vector modulo the ambient integral lattice

The null vector `(1, a/2, 1/2)` pairs to one with the pole. Its coset
modulo the integral Lorentz lattice is fixed by X, J and the scalar sign.
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore.Model

open Polynomial McKeeSmyth ADE

variable {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D} (M : Model D b a)

/-- The ambient shift of the core. -/
abbrev ambientX : HatR D.m ≃ₗ[ℝ] HatR D.m :=
  XHatR M.space.R M.space.hR (M.space.emb a + M.space.R (M.space.emb a))

/-- A null vector whose double belongs to the Lorentz lattice. -/
def nullP : HatR D.m := (1, (1 / 2 : ℝ) • M.space.emb a, 1 / 2)

theorem nullP_norm : Q2R D.m M.nullP M.nullP = 0 := by
  simp only [Q2R_apply, nullP, real_inner_smul_left, real_inner_smul_right, M.space.ha]
  norm_num

theorem e_nullP : Q2R D.m (eHatR D.m) M.nullP = 1 := by
  norm_num [Q2R_apply, eHatR, nullP]

theorem nullP_J_mem : JHatR D.m M.nullP - M.nullP ∈ hatLattice M.realLattice := by
  have h : JHatR D.m M.nullP - M.nullP = (0, -M.space.emb a, 0) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change 2 * (1 / 2 : ℝ) - 1 = 0
      norm_num
    · change -((1 / 2 : ℝ) • M.space.emb a) - (1 / 2 : ℝ) • M.space.emb a = -M.space.emb a
      module
    · change 1 / 2 - (1 / 2 : ℝ) = 0
      ring
  rw [h]
  exact ⟨⟨0, by simp⟩, M.realLattice.neg_mem ⟨a, base_mem D b a, rfl⟩, ⟨0, by simp⟩⟩

theorem nullP_X_mem : M.ambientX M.nullP - M.nullP ∈ hatLattice M.realLattice := by
  let u := M.space.emb a
  let R := M.space.R
  let β := u + R u
  have hu : u ∈ M.realLattice := ⟨a, base_mem D b a, rfl⟩
  have hr : R u ∈ M.realLattice := (M.rotation_mem_realLattice u).mpr hu
  obtain ⟨k, hk⟩ := M.realLattice_integral β (M.realLattice.add_mem hu hr) (R u) hr
  have hβ : inner ℝ β β = 2 * inner ℝ β (R u) := by
    simp only [β, inner_add_left, inner_add_right, real_inner_comm u (R u),
      show inner ℝ (R u) (R u) = inner ℝ u u from M.space.hR u u]
    ring
  have h : M.ambientX M.nullP - M.nullP = (2 * (k : ℝ), R u, 0) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change 1 + 2 * inner ℝ β (R ((1 / 2 : ℝ) • u)) + inner ℝ β β * (1 / 2) - 1 = 2 * k
      rw [map_smul, real_inner_smul_right, hβ, hk]
      ring
    · change R ((1 / 2 : ℝ) • u) + (1 / 2 : ℝ) • (u + R u) - (1 / 2 : ℝ) • u = R u
      rw [map_smul]
      module
    · exact sub_self _
  rw [h]
  exact ⟨⟨k, rfl⟩, hr, ⟨0, by simp⟩⟩

theorem nullP_neg_mem : -M.nullP - M.nullP ∈ hatLattice M.realLattice := by
  have h : -M.nullP - M.nullP = (-2, -M.space.emb a, -1) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · norm_num [nullP]
    · change -((1 / 2 : ℝ) • M.space.emb a) - (1 / 2 : ℝ) • M.space.emb a = -M.space.emb a
      module
    · norm_num [nullP]
  rw [h]
  exact ⟨⟨-1, by norm_num⟩, M.realLattice.neg_mem ⟨a, base_mem D b a, rfl⟩, ⟨-1, by simp⟩⟩

end HGM.Lorentzian.RationalCore.Model
