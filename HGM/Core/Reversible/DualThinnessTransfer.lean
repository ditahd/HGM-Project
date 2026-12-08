import HGM.Core.Reversible.DualSignedGroups
import HGM.Core.Zariski.Transport
import HGM.Core.Lattices.Basic

/-! # Index transport used in dual thinness

This assembles the two arithmetic changes occurring in the manuscript:
commensurable actual linear groups and a rational change of full lattice.
-/

noncomputable section

namespace HGM.DualThinnessTransfer

open HGM.Core.Lattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]

/-- The full rational span is preserved by an actual rational isomorphism. -/
theorem mapped_lattice_span (e : V ≃ₗ[ℚ] W) (Λ : Submodule ℤ V)
    (hΛ : Submodule.span ℚ (Λ : Set V) = ⊤) :
    Submodule.span ℚ ((Λ.map (e.restrictScalars ℤ).toLinearMap : Submodule ℤ W) : Set W) = ⊤ := by
  change Submodule.span ℚ (e.toLinearMap '' (Λ : Set V)) = ⊤
  rw [← Submodule.map_span e.toLinearMap, hΛ, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.surjective

/-- Conjugation carries the actual lattice stabilizer to the stabilizer of
the actual image lattice. -/
theorem latticeStabilizer_map (e : V ≃ₗ[ℚ] W) (Λ : Submodule ℤ V) :
    (latticeStabilizer Λ).map (linearAutConj e).toMonoidHom =
      latticeStabilizer (Λ.map (e.restrictScalars ℤ).toLinearMap) := by
  have hmem (x : V) : e x ∈ Λ.map (e.restrictScalars ℤ).toLinearMap ↔ x ∈ Λ := by
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact e.injective hxy ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have heq : (latticeStabilizer (Λ.map (e.restrictScalars ℤ).toLinearMap)).comap
      (linearAutConj e).toMonoidHom = latticeStabilizer Λ := by
    ext g
    rw [Subgroup.mem_comap, mem_latticeStabilizer, mem_latticeStabilizer]
    constructor
    · intro hg x
      have h := hg (e x)
      simpa only [MulEquiv.coe_toMonoidHom, linearAutConj_apply,
        LinearEquiv.symm_apply_apply, hmem] using h
    · intro hg x
      obtain ⟨y, rfl⟩ := e.surjective x
      simpa only [MulEquiv.coe_toMonoidHom, linearAutConj_apply,
        LinearEquiv.symm_apply_apply, hmem] using hg y
  rw [← heq, Subgroup.map_comap_eq_self_of_surjective (linearAutConj e).surjective]

/-- Arithmetic infinite index is invariant under a rational conjugacy when
both the generated groups and the closure groups are commensurable. -/
theorem index_eq_zero_iff (e : V ≃ₗ[ℚ] W)
    (Γ S : Subgroup (V ≃ₗ[ℚ] V)) (Δ D : Subgroup (W ≃ₗ[ℚ] W))
    (hΓ : (Γ.map (linearAutConj e).toMonoidHom).Commensurable Δ)
    (hS : (S.map (linearAutConj e).toMonoidHom).Commensurable D)
    (Λ : Submodule ℤ V) (M : Submodule ℤ W)
    (hΛfg : Λ.FG) (hΛspan : Submodule.span ℚ (Λ : Set V) = ⊤)
    (hMfg : M.FG) (hMspan : Submodule.span ℚ (M : Set W) = ⊤) :
    Γ.relIndex (S ⊓ latticeStabilizer Λ) = 0 ↔
      Δ.relIndex (D ⊓ latticeStabilizer M) = 0 := by
  let E := linearAutConj e
  let L := Λ.map (e.restrictScalars ℤ).toLinearMap
  have hLfg : L.FG := hΛfg.map _
  have hLspan : Submodule.span ℚ (L : Set W) = ⊤ := mapped_lattice_span e Λ hΛspan
  have hlattice := latticeStabilizer_commensurable L M hLfg hLspan hMfg hMspan
  have hambient : ((S.map E.toMonoidHom) ⊓ latticeStabilizer L).Commensurable
      (D ⊓ latticeStabilizer M) := by
    have h₁ := HGM.Core.LatticeIndex.commensurable_inf_right hS (latticeStabilizer L)
    have h₂ := HGM.Core.LatticeIndex.commensurable_inf_right hlattice D
    exact h₁.trans (by simpa only [inf_comm] using h₂)
  have hindex : (Γ.map E.toMonoidHom).relIndex
      ((S.map E.toMonoidHom) ⊓ latticeStabilizer L) =
      Γ.relIndex (S ⊓ latticeStabilizer Λ) := by
    rw [← latticeStabilizer_map e Λ, ← Subgroup.map_inf _ _ _ E.injective,
      Subgroup.relIndex_map_map_of_injective _ _ E.injective]
  rw [← hindex]
  exact (HGM.Core.LatticeIndex.relIndex_eq_zero_iff_of_commensurable hambient).trans
    (DualSignedGroups.relIndex_eq_zero_iff_of_commensurable_left hΓ)

section Representations

variable {G H GC HC : Type*} [Group G] [Group H] [Group GC] [Group HC]

/-- Extension of scalars commutes with a change of the underlying rational
space; hence the preimage of the actual closure transports by conjugation. -/
theorem map_comap_of_commute (e : G ≃* H) (f : GC ≃* HC)
    (ρ : G →* GC) (σ : H →* HC) (h : ∀ g, f (ρ g) = σ (e g))
    (S : Subgroup GC) :
    (S.comap ρ).map e.toMonoidHom = (S.map f.toMonoidHom).comap σ := by
  ext g
  rw [Subgroup.mem_map_equiv, Subgroup.mem_comap, Subgroup.mem_comap,
    Subgroup.mem_map_equiv]
  have heq : f (ρ (e.symm g)) = σ g := by simpa only [e.apply_symm_apply] using h (e.symm g)
  rw [← heq, f.symm_apply_apply]

end Representations
end HGM.DualThinnessTransfer
