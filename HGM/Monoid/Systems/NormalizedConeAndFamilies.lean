import HGM.Core.Model.Lorentz
import HGM.Monoid.Main

/-! # Normalized Cones and Polyhedral Certificates for Part I

Covers:
1. Lemma 5.3 (`lem:convex`): the `-E`-invariance clause (`normalized_cone_reverser_clause`).
2. Finite polyhedral certificate bridge (`finite_certificate_from_paper`) on the canonical
   sequence model directly from generator conditions (F1)–(F4).

*(Note: orbit-direct entrypoints for Corollary 6.8 and Theorem 6.9 live in `HGM/Monoid/Main.lean`.)*
-/

noncomputable section

open Polynomial HGM.ConeSystems HGM.FiniteCertificates

namespace HGM.ModelLorentz

/-- Lemma 5.3 (`lem:convex`) full statement including the optional `-E` reverser clause:
if in addition `-E` preserves or swaps `K`, then the normalized cone `K'` satisfies `(-E) K' = K'`. -/
theorem normalized_cone_reverser_clause (T : HGM.Triple) (ho : Odd T.d) (hT : T.UnitCircle)
    (K : ProperCone ℝ T.ModelSpace) (hsal : Salient (K : Set T.ModelSpace))
    (hsolid : (interior (K : Set T.ModelSpace)).Nonempty)
    (hA : UpToSign T.system.A K) (hX : UpToSign T.system.X K)
    (hE : UpToSign (LinearEquiv.neg ℝ * T.system.E) K) :
    ∃ K' : ProperCone ℝ T.ModelSpace,
      (K' = K ∨ K' = opposite K) ∧
      T.NormalizedCone K' ∧
      (-T.system.E.toLinearMap) '' (K' : Set T.ModelSpace) = (K' : Set T.ModelSpace) := by
  obtain ⟨K', horient, hnorm⟩ := T.convex_normalization ho hT K hsal hsolid hA hX
  let negE : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace := LinearEquiv.neg ℝ * T.system.E
  have hnegE_apply : ∀ v : T.ModelSpace, negE v = -T.system.E v := fun _ => rfl
  have hE' : UpToSign negE K' := by
    rcases horient with rfl | rfl
    · exact hE
    · rcases hE with h | h
      · left
        exact opposite_image negE K h
      · right
        ext v
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hw' : -w ∈ (K : Set T.ModelSpace) := hw
          have him : negE (-w) ∈ -(K : Set T.ModelSpace) := by
            rw [← h]
            exact ⟨-w, hw', rfl⟩
          have hmem : -(negE w) ∈ -(K : Set T.ModelSpace) := by
            simpa [map_neg] using him
          have hmemK : negE w ∈ (K : Set T.ModelSpace) := by
            simpa [Set.mem_neg] using hmem
          change -(negE w) ∈ (opposite K : Set T.ModelSpace)
          exact by simpa [Set.mem_neg] using hmemK
        · intro hv
          have hvK : v ∈ (K : Set T.ModelSpace) := by
            have h1 : -v ∈ (opposite K : Set T.ModelSpace) := hv
            simpa [opposite, Set.mem_neg] using h1
          have him : negE v ∈ -(K : Set T.ModelSpace) := by
            rw [← h]
            exact ⟨v, hvK, rfl⟩
          refine ⟨negE v, him, ?_⟩
          change -(T.system.E (-(T.system.E v))) = v
          rw [map_neg, neg_neg, T.system.E_involutive v]
  have him_eq : (-T.system.E.toLinearMap) '' (K' : Set T.ModelSpace) =
      negE '' (K' : Set T.ModelSpace) := by
    ext v
    simp [hnegE_apply]
  refine ⟨K', horient, hnorm, ?_⟩
  rw [him_eq]
  rcases hE' with h | h
  · exact h
  · exfalso
    have he_mem : T.e ∈ (K' : Set T.ModelSpace) := interior_subset hnorm.seed_interior
    have hEe : negE T.e = T.e := by
      rw [hnegE_apply]
      change -(T.system.E T.system.e) = T.e
      rw [T.system.E_e, T.system_sign_odd ho, neg_one_smul, neg_neg]
      rfl
    have hneg_mem : -T.e ∈ (K' : Set T.ModelSpace) := by
      have him : T.e ∈ negE '' (K' : Set T.ModelSpace) := ⟨T.e, he_mem, hEe⟩
      rw [h] at him
      exact him
    have hsalK' : Salient (K' : Set T.ModelSpace) := by
      rcases horient with rfl | rfl
      · exact hsal
      · intro x hx hnx
        exact hsal x (by simpa [opposite, Set.mem_neg] using hnx)
          (by simpa [opposite, Set.mem_neg] using hx)
    exact T.system.e_ne_zero (hsalK' T.e he_mem hneg_mem)

end HGM.ModelLorentz

namespace HGM.Monoid.Triples.Triple

/-- Finite polyhedral certificate bridge on the canonical sequence model directly from the
generator and phase conditions (F1)–(F4). -/
theorem finite_certificate_from_paper (T : Triple) (ha : T.Admissible) (he : Even T.d)
    {M M₁ : Finset T.toTriple.ModelSpace} {η : ℕ}
    (hη : 0 < η)
    (hseed : T.toTriple.e ∈ finiteCone M)
    (hc : ∀ x ∈ M, 0 ≤ T.system.c x)
    (hphi : ∀ x ∈ M, 0 ≤ T.system.φ x)
    (hcY : ∀ i : Fin η, ∀ x ∈ M₁, 0 ≤ T.system.c ((T.system.X.toLinearMap ^ (i.val + 1)) x))
    (hhY : ∀ i : Fin η, ∀ x ∈ M₁, 0 ≤ T.system.h ((T.system.X.toLinearMap ^ (i.val + 1)) x))
    (hUC : (finiteCone M).map T.system.U.toLinearMap ≤ finiteCone M)
    (hCK : finiteCone M ≤ finiteCone M₁)
    (hECK : (finiteCone M).map T.system.E.toLinearMap ≤ finiteCone M₁)
    (hper : (finiteCone M₁).map (T.system.X.toLinearMap ^ η) ≤ finiteCone M₁)
    (hnegUY : ∀ i : Fin η, (phase T.system.X.toLinearMap (finiteCone M₁) η i).map
      (-T.system.U.toLinearMap) ≤ finiteCone M)
    (hUEY : ∀ i : Fin η, (phase T.system.X.toLinearMap (finiteCone M₁) η i).map
      (T.system.U.toLinearMap.comp T.system.E.toLinearMap) ≤ finiteCone M) :
    T.Positive ∧ Nonempty T.toTriple.EvenPairedSystem := by
  let F : T.toTriple.FiniteCertificate M M₁ η :=
    { period_pos := hη
      seed := hseed
      c_generators := hc
      phi_generators := hphi
      c_phase_generators := hcY
      h_phase_generators := hhY
      U_C := hUC
      C_K := hCK
      E_C_K := hECK
      periodic_K := hper
      negU_phase := hnegUY
      UE_phase := hUEY }
  exact ⟨T.positive_iff_positiveAdmissible.mpr (T.toTriple.positiveAdmissible_of_finiteCertificate ha he F),
    ⟨T.toTriple.finiteCertificateSystem F⟩⟩

end HGM.Monoid.Triples.Triple
