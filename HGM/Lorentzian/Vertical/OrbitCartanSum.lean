import HGM.Lorentzian.IntrinsicADE.AD

/-!
# Integral Cartan coordinates for dilated orbit lattices

We use simple-root coordinates on each component. The equivalence is defined
on the full two-sided lattice and carries its roots onto all the norm-two
vectors of the orthogonal sum.
-/

noncomputable section

namespace HGM.Lorentzian

open Polynomial HGM.Core.RootLatticeADE

/-- Cartan matrix of the A chain. -/
def aCartan (m : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j =>
  if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

/-- Cartan matrix of D, with vertices `m - 2` and `m - 1` at the fork. -/
def dCartan (m : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j =>
  if i = j then 2
  else if (i.val + 1 = j.val ∧ j.val ≤ m - 2) ∨
          (j.val + 1 = i.val ∧ i.val ≤ m - 2) ∨
          (i.val = m - 3 ∧ j.val = m - 1) ∨
          (i.val = m - 1 ∧ j.val = m - 3) then -1 else 0

/-- Simple-root coordinates for a seed, allowing either companion as denominator. -/
def SeedCartan (pair : ℤ[X] × ℤ[X]) (m : ℕ) (K : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∃ p q, ((p, q) = pair ∨ (q, p) = pair) ∧
    ∃ f : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ),
      ∀ x y, BZ K (f x) (f y) = BZ (momentGram p q m) x y

private theorem seedCartan_of_basis {pair : ℤ[X] × ℤ[X]} {m d : ℕ}
    {L : Submodule ℤ (Fin d → ℤ)} {K : Matrix (Fin m) (Fin m) ℤ}
    (h : HasSeedIsometry pair m L) (e : (Fin m → ℤ) ≃ₗ[ℤ] L)
    (he : ∀ i j, stdDot (e (Pi.single i 1)).val (e (Pi.single j 1)).val = K i j) :
    SeedCartan pair m K := by
  have hdot (u v : Fin m → ℤ) : stdDot (e u).val (e v).val = BZ K u v := by
    have hexp (x : Fin m → ℤ) : x = ∑ i, x i • Pi.single i (1 : ℤ) := by
      ext k
      simp [Pi.single_apply]
    rw [hexp u, hexp v, map_sum, map_sum, Submodule.coe_sum, Submodule.coe_sum,
      stdDot_sum_left, BZ_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [stdDot_sum_right, BZ_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul,
      stdDot_smul_left, stdDot_smul_right, BZ_smul_left, BZ_smul_right, he, BZ_single_single]
  obtain ⟨p, q, hor, f, hf⟩ := h
  refine ⟨p, q, hor, f.trans e.symm, fun x y => ?_⟩
  rw [← hdot]
  simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using hf x y

theorem HasSeedIsometry.aCartan {pair : ℤ[X] × ℤ[X]} {m : ℕ}
    (h : HasSeedIsometry pair m (AM_lat m)) : SeedCartan pair m (aCartan m) :=
  seedCartan_of_basis h (AM_root_basis m) (fun i j => by
    rw [AM_root_basis_single, AM_root_basis_single]
    exact AM_root_dot m i j)

theorem HasSeedIsometry.dCartan {pair : ℤ[X] × ℤ[X]} {m : ℕ} (hm : 4 ≤ m)
    (h : HasSeedIsometry pair m (DM_lat m)) : SeedCartan pair m (dCartan m) :=
  seedCartan_of_basis h (DM_root_basis m hm) (fun i j => by
    rw [DM_root_basis_single, DM_root_basis_single]
    exact DM_root_dot m hm i j)

namespace RationalCore

variable {P Q : ℤ[X]} (D : McKeeSmyth.InterlacingData P Q) (b : Bool) (a : E D)
    (G : LinearMap.BilinForm ℚ (E D))

/-- The indicated integral isometry identifies both the forms and the complete
root sets. A product indexed by `Fin ℓ` is a finite direct sum. -/
def CartanSum (m ℓ : ℕ) (K : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∃ F : lattice D b a ≃ₗ[ℤ] (Fin ℓ → Fin m → ℤ),
    (∀ x y : lattice D b a, G x.val y.val = ((∑ r, BZ K (F x r) (F y r) : ℤ) : ℚ)) ∧
    F '' {x : lattice D b a | x.val ∈ roots D b a G} =
      {u | ∑ r, BZ K (u r) (u r) = 2}

variable {G}

/-- Splitting the orbit indices into residue classes gives the same seed
Cartan form on every component. -/
theorem cartanSum_of_seed (ha : a ≠ 0) (he : ∃ x, x - S D (!b) ((S D b).symm x) = a)
    (hG : Normalized (S D b) (S D (!b)) a G)
    {pair : ℤ[X] × ℤ[X]} {m ℓ : ℕ} {K : Matrix (Fin m) (Fin m) ℤ}
    (hP : P = pair.1.comp (X ^ ℓ)) (hQ : Q = pair.2.comp (X ^ ℓ))
    (hm : D.m = m * ℓ) (hℓ : 0 < ℓ) (h : SeedCartan pair m K) :
    CartanSum D b a G m ℓ K := by
  obtain ⟨p, q, hpq, f, hf⟩ := h
  obtain ⟨g, hg⟩ := dilated_orbit_coordinates D b a ha he hG pair hP hQ hm hℓ hpq
  let F := g.trans (LinearEquiv.piCongrRight (fun _ : Fin ℓ => f))
  have hF (x y : lattice D b a) : G x.val y.val = ((∑ r, BZ K (F x r) (F y r) : ℤ) : ℚ) := by
    rw [hg]
    simp only [F, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, hf]
  refine ⟨F, hF, ?_⟩
  have hr (x : lattice D b a) : x.val ∈ roots D b a G ↔ ∑ r, BZ K (F x r) (F x r) = 2 := by
    change x.val ∈ lattice D b a ∧ G x.val x.val = 2 ↔ _
    rw [hF, and_iff_right x.property]
    norm_cast
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hr x).mp hx
  · intro hu
    obtain ⟨x, rfl⟩ := F.surjective u
    exact ⟨x, (hr x).mpr hu, rfl⟩

end RationalCore
end HGM.Lorentzian
