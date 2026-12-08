import HGM.Lorentzian.IntrinsicADE.ADEGroups
import HGM.Lorentzian.IntrinsicADE.ADEDiscrete

/-!
# Discreteness for every companion core of §8.1

The roots defining the reflections lie in the integral Lorentz lattice
`2ℤ × Λ × ℤ`. Thus even the signed extension preserves that full lattice.
The discreteness statement uses arbitrary ambient matrix coordinates.
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore.Model

open Polynomial McKeeSmyth ADE HGM.Core.CoxeterTits

variable {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D} (M : Model D b a)

theorem realLattice_full :
    Submodule.span ℝ (M.realLattice : Set (EuclideanSpace ℝ (Fin D.m))) = ⊤ := by
  apply top_unique
  rw [← M.realRoots_spanning]
  exact Submodule.span_mono (fun _ hx => hx.1)

theorem realLattice_integral :
    ∀ x ∈ M.realLattice, ∀ y ∈ M.realLattice, ∃ k : ℤ, inner ℝ x y = k := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  obtain ⟨k, hk⟩ := M.orbit.integral _ hu _ hv
  refine ⟨k, ?_⟩
  change inner ℝ (M.space.emb u) (M.space.emb v) = (k : ℝ)
  rw [M.space.pairing, hk, Rat.cast_intCast]

theorem signedDelta_preserves_lattice {g : HatR D.m ≃ₗ[ℝ] HatR D.m}
    (hg : g ∈ M.signedDelta) (x : HatR D.m) :
    g x ∈ hatLattice M.realLattice ↔ x ∈ hatLattice M.realLattice := by
  let L := hatLattice M.realLattice
  let H := stabilizer (L : Set (HatR D.m))
  have href (r : HatR D.m) (hr : Q2R D.m r r = -2) (hrL : r ∈ L) :
      rootReflEquiv (Q2R D.m) r hr ∈ H := by
    apply rootRefl_mem_stabilizer
    intro y hy
    obtain ⟨k, hk⟩ := hatLattice_integral M.realLattice M.realLattice_integral y hy r hrL
    rw [rootReflEquiv_apply, hk, Int.cast_smul_eq_zsmul]
    exact L.add_mem hy (L.smul_mem k hrL)
  have hlift (A : EuclideanSpace ℝ (Fin D.m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D.m))
      (hA : ∀ u, A u ∈ M.realLattice ↔ u ∈ M.realLattice) : lift A ∈ H := by
    intro y
    exact and_congr Iff.rfl (and_congr (hA y.2.1) Iff.rfl)
  have h : M.signedDelta ≤ H := by
    refine sup_le (M.deltaPrime_le _ ?_ ?_ ?_ ?_) (Subgroup.zpowers_le.mpr ?_)
    · intro u hu k
      exact href _ (affine_norm u hu.2 k) ⟨⟨k, rfl⟩, hu.1, ⟨0, by simp⟩⟩
    · exact href _ (sphere_norm D.m) ⟨⟨-1, by norm_num⟩, M.realLattice.zero_mem, ⟨1, by simp⟩⟩
    · exact hlift _ M.rotation_mem_realLattice
    · exact hlift _ (fun _ => M.realLattice.neg_mem_iff)
    · intro y
      exact L.neg_mem_iff
  exact h hg x

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Discreteness of every subgroup of the signed extension in every real basis. -/
theorem discrete_of_le_signedDelta {Γ : Subgroup (HatR D.m ≃ₗ[ℝ] HatR D.m)}
    (hΓ : Γ ≤ M.signedDelta) (B : Module.Basis ι ℝ (HatR D.m)) :
    DiscreteTopology (Γ.map (HGM.Zariski.matrixOfEquiv B)) :=
  hatLattice_group_discrete M.realLattice M.realLattice_full M.realLattice_integral Γ
    (fun _ hg x hx => (M.signedDelta_preserves_lattice (hΓ hg) x).mpr hx) B

theorem delta_discrete (B : Module.Basis ι ℝ (HatR D.m)) :
    DiscreteTopology (M.delta.map (HGM.Zariski.matrixOfEquiv B)) :=
  M.discrete_of_le_signedDelta ((show M.delta ≤ M.deltaPrime from le_sup_left).trans le_sup_left) B

theorem deltaPrime_discrete (B : Module.Basis ι ℝ (HatR D.m)) :
    DiscreteTopology (M.deltaPrime.map (HGM.Zariski.matrixOfEquiv B)) :=
  M.discrete_of_le_signedDelta le_sup_left B

theorem signedDelta_discrete (B : Module.Basis ι ℝ (HatR D.m)) :
    DiscreteTopology (M.signedDelta.map (HGM.Zariski.matrixOfEquiv B)) :=
  M.discrete_of_le_signedDelta le_rfl B

end HGM.Lorentzian.RationalCore.Model
