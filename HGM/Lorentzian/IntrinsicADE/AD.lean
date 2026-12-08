import HGM.Lorentzian.RationalCore.OrbitLattice
import HGM.Lorentzian.IntrinsicADE.DilatedLattice
import HGM.Lorentzian.IntrinsicADE.SeedLattice
import HGM.Lorentzian.OriginInterlace.Degree

/-!
# The intrinsic lattice in Theorem 8.6(b)

A seed isometry may use either order of the seed pair. Switching the
companions preserves the actual orbit lattice and the normalized form.
Dilation separates the Gram into blocks indexed by residues. The resulting
isometry is onto the full orthogonal sum over the integers.
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial Classification McKeeSmyth HGM.Core.RootLatticeADE

variable {P Q : ℤ[X]} (D : InterlacingData P Q) (b : Bool) (a : E D)
    (G : LinearMap.BilinForm ℚ (E D))

/-- An integral isometry from the actual two-sided orbit lattice to ℓ
orthogonal copies of L with the standard dot product. -/
def IsOrthogonalSum (ℓ : ℕ) {d : ℕ} (L : Submodule ℤ (Fin d → ℤ)) : Prop :=
  ∃ F : lattice D b a ≃ₗ[ℤ] (Fin ℓ → L),
    ∀ x y : lattice D b a, G x.val y.val =
      ((∑ r, stdDot (F x r).val (F y r).val : ℤ) : ℚ)

/-- The A/D conclusion includes the small-rank identification D₃ = A₃. -/
def OriginLatticeType (s : GenericSeed ⊕ SporadicSeed) (ℓ : ℕ) : Prop :=
  match s with
  | .inl (.A m _) => IsOrthogonalSum D b a G ℓ (AM_lat m)
  | .inl (.D m _) => IsOrthogonalSum D b a G ℓ (DM_lat m) ∧
      (m = 3 → IsOrthogonalSum D b a G ℓ (AM_lat 3))
  | .inr .A => IsOrthogonalSum D b a G ℓ (DM_lat 4)
  | .inr _ => False

variable {G} (ha : a ≠ 0) (he : ∃ x, x - S D (!b) ((S D b).symm x) = a)
    (hG : Normalized (S D b) (S D (!b)) a G)

include ha he hG in
/-- Integral orbit coordinates may use either companion as denominator,
independently of the order used to define the lattice. -/
private theorem orbit_coordinates (c : Bool) :
    ∃ F : lattice D b a ≃ₗ[ℤ] (Fin D.m → ℤ), ∀ x y : lattice D b a,
      G x.val y.val = (BZ (momentGram (poly D (!c)) (poly D c) D.m) (F x) (F y) : ℚ) := by
  have hc : c = b ∨ c = !b := by cases b <;> cases c <;> simp
  rcases hc with rfl | rfl
  · let f := orbitEquiv D c a ha he
    refine ⟨f.symm, fun x y => ?_⟩
    simpa only [f, LinearEquiv.apply_symm_apply] using
      orbitEquiv_pairing D c a ha he hG (f.symm x) (f.symm y)
  · rw [← lattice_switch D b a ha he hG]
    have he' := exceptional_switch D b a he
    let f := orbitEquiv D (!b) a ha he'
    refine ⟨f.symm, fun x y => ?_⟩
    simpa only [f, LinearEquiv.apply_symm_apply] using
      orbitEquiv_pairing D (!b) a ha he' (normalized_switch D b hG) (f.symm x) (f.symm y)

include ha he hG in
/-- Integral coordinates in residue classes modulo the dilation. The seed
may use either ordering of the pair, independent of the companion order. -/
theorem dilated_orbit_coordinates {m ℓ : ℕ} (pair : ℤ[X] × ℤ[X])
    (hP : P = pair.1.comp (X ^ ℓ)) (hQ : Q = pair.2.comp (X ^ ℓ))
    (hm : D.m = m * ℓ) (hℓ : 0 < ℓ) {p q : ℤ[X]} (hpq : (p, q) = pair ∨ (q, p) = pair) :
    ∃ F : lattice D b a ≃ₗ[ℤ] (Fin ℓ → Fin m → ℤ),
      ∀ x y : lattice D b a, G x.val y.val =
        ((∑ r, BZ (momentGram p q m) (F x r) (F y r) : ℤ) : ℚ) := by
  have hor : ∃ c : Bool, poly D (!c) = p.comp (X ^ ℓ) ∧ poly D c = q.comp (X ^ ℓ) := by
    rcases hpq with rfl | rfl
    · exact ⟨false, hP, hQ⟩
    · exact ⟨true, hQ, hP⟩
  obtain ⟨c, hc₁, hc₂⟩ := hor
  have hcoord := orbit_coordinates D b a ha he hG c
  rw [hc₁, hc₂] at hcoord
  let Coordinates (n : ℕ) :=
    ∃ F : lattice D b a ≃ₗ[ℤ] (Fin n → ℤ), ∀ x y : lattice D b a,
      G x.val y.val = (BZ (momentGram (p.comp (X ^ ℓ)) (q.comp (X ^ ℓ)) n) (F x) (F y) : ℚ)
  change Coordinates D.m at hcoord
  have hblocks : Coordinates (m * ℓ) := hm ▸ hcoord
  obtain ⟨g, hg⟩ := hblocks
  obtain ⟨e, heq⟩ := dilated_orbit_isometry p q m ℓ hℓ
  refine ⟨g.trans e, fun x y => ?_⟩
  simp only [LinearEquiv.trans_apply, hg, heq]

include ha he hG in
theorem orthogonalSum_of_seed {m ℓ d : ℕ} {L : Submodule ℤ (Fin d → ℤ)}
    (pair : ℤ[X] × ℤ[X]) (hP : P = pair.1.comp (X ^ ℓ))
    (hQ : Q = pair.2.comp (X ^ ℓ)) (hm : D.m = m * ℓ) (hℓ : 0 < ℓ)
    (h : HasSeedIsometry pair m L) : IsOrthogonalSum D b a G ℓ L := by
  obtain ⟨p, q, hpq, f, hf⟩ := h
  obtain ⟨g, hg⟩ := dilated_orbit_coordinates D b a ha he hG pair hP hQ hm hℓ hpq
  refine ⟨g.trans (LinearEquiv.piCongrRight (fun _ : Fin ℓ => f)), fun x y => ?_⟩
  rw [hg]
  simp only [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, hf]

/-- Theorem 8.6(b), lattice clause. No lower bound on the surgery degree
is needed. The exceptional root is arbitrary and the order is independent
of the pre-dilation sign. -/
theorem origin_orbit_lattice (o : FiniteCoreOrigin)
    (hs : match o.seed with | .inl g => g.Admissible | .inr _ => True)
    (hℓ : 0 < o.dilation) (had : o.isPureAD = true)
    (D : InterlacingData o.dilatedPair.1 o.dilatedPair.2) (b : Bool) (a : E D)
    (ha : a ≠ 0) (he : ∃ x, x - S D (!b) ((S D b).symm x) = a)
    {G : LinearMap.BilinForm ℚ (E D)} (hG : Normalized (S D b) (S D (!b)) a G) :
    OriginLatticeType D b a G o.seed o.dilation := by
  have hm : D.m = o.coreRank := D.hPd.symm.trans (o.dilatedPair_natDegree hs).1
  have hsum {m d : ℕ} {L : Submodule ℤ (Fin d → ℤ)} (hr : o.coreRank = m * o.dilation)
      (h : HasSeedIsometry (seedPolyPair o.seed o.negSign) m L) :
      IsOrthogonalSum D b a G o.dilation L :=
    orthogonalSum_of_seed D b a ha he hG _ rfl rfl (hm.trans hr) hℓ h
  rcases o with ⟨s, neg, ℓ, surg⟩
  cases s with
  | inl g =>
    cases g with
    | A m j => exact hsum rfl (genericA_seed_isometry hs neg)
    | D m j =>
      refine ⟨hsum rfl (genericD_seed_isometry hs neg), ?_⟩
      intro h3
      subst m
      exact hsum rfl (genericD3_seed_isometry hs neg)
  | inr s =>
    have hA : s = .A := by cases s <;> simp_all only [FiniteCoreOrigin.isPureAD, Bool.false_eq_true]
    subst s
    exact hsum rfl (sporadicA_seed_isometry neg)

end HGM.Lorentzian.RationalCore
