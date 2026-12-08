import HGM.Lorentzian.IntrinsicADE.CompanionCore
import HGM.Lorentzian.IntrinsicADE.ModelCoxeterStar

/-!
# Intrinsic affine Weyl group and hemisphere reflection (§8.1)

Use all integral levels of all norm-two roots of the actual Euclidean orbit
lattice. This definition does not require choices of simple roots or of an
alcove, and also works for reducible lattices.
-/

noncomputable section

namespace HGM.Lorentzian

namespace ADE

open HGM.Core.CoxeterTits

variable {N : ℕ}

local notation "U" => EuclideanSpace ℝ (Fin N)

/-- Extend a Euclidean transformation, fixing both null coordinates. -/
def lift : (U ≃ₗ[ℝ] U) →* (HatR N ≃ₗ[ℝ] HatR N) where
  toFun A := (LinearEquiv.refl ℝ ℝ).prodCongr (A.prodCongr (LinearEquiv.refl ℝ ℝ))
  map_one' := by apply LinearEquiv.ext; intro x; rfl
  map_mul' _ _ := by apply LinearEquiv.ext; intro x; rfl

@[simp] theorem lift_apply (A : U ≃ₗ[ℝ] U) (x : HatR N) :
    lift A x = (x.1, A x.2.1, x.2.2) := rfl

theorem lift_isom (A : U ≃ₗ[ℝ] U) (hA : ∀ u v, inner ℝ (A u) (A v) = inner ℝ u v)
    (x y : HatR N) : Q2R N (lift A x) (lift A y) = Q2R N x y := by
  simp only [Q2R_apply, lift_apply, hA]

theorem sphere_norm (N : ℕ) : Q2R N (-2, 0, 1) (-2, 0, 1) = -2 := by
  norm_num [Q2R_apply]

/-- Reflection in the hemisphere of squared radius two. -/
def sphere (N : ℕ) : HatR N ≃ₗ[ℝ] HatR N :=
  rootReflEquiv (Q2R N) (-2, 0, 1) (sphere_norm N)

@[simp] theorem sphere_apply (x : HatR N) :
    sphere N x = (2 * x.2.2, x.2.1, x.1 / 2) := by
  rw [sphere, rootReflEquiv_apply, Q2R_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

theorem affine_norm (u : U) (hu : inner ℝ u u = 2) (k : ℤ) :
    Q2R N (2 * (k : ℝ), u, 0) (2 * (k : ℝ), u, 0) = -2 := by
  rw [Q2R_apply, hu]
  ring

/-- Vertical reflection in the wall with equation ⟨u,y⟩ = k. -/
def affineRefl (u : U) (hu : inner ℝ u u = 2) (k : ℤ) : HatR N ≃ₗ[ℝ] HatR N :=
  rootReflEquiv (Q2R N) (2 * (k : ℝ), u, 0) (affine_norm u hu k)

theorem affineRefl_apply (u : U) (hu : inner ℝ u u = 2) (k : ℤ) (x : HatR N) :
    affineRefl u hu k x =
      (x.1 + 2 * k * (k * x.2.2 - inner ℝ u x.2.1),
        x.2.1 + (k * x.2.2 - inner ℝ u x.2.1) • u, x.2.2) := by
  have h : Q2R N x (2 * (k : ℝ), u, 0) = k * x.2.2 - inner ℝ u x.2.1 := by
    rw [Q2R_apply, real_inner_comm u x.2.1]
    ring
  rw [affineRefl, rootReflEquiv_apply, h]
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp [mul_comm]

theorem transHatR_eq_affineRefl_mul (u : U) (hu : inner ℝ u u = 2) :
    transHatR u = affineRefl u hu 1 * affineRefl u hu 0 := by
  apply LinearEquiv.ext
  intro x
  rw [LinearEquiv.mul_apply, affineRefl_apply, affineRefl_apply]
  change (x.1 + 2 * inner ℝ u x.2.1 + inner ℝ u u * x.2.2,
    x.2.1 + x.2.2 • u, x.2.2) = _
  simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, mul_zero, add_zero,
    inner_add_right, real_inner_smul_right, hu]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · ring
  · module

end ADE

namespace RationalCore.Model

open Polynomial McKeeSmyth ADE

variable {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D} (M : Model D b a)

/-- Transport the two-sided orbit lattice under the actual scalar extension. -/
def realLattice : Submodule ℤ (EuclideanSpace ℝ (Fin D.m)) :=
  (lattice D b a).map (M.space.emb.restrictScalars ℤ)

def realRoots : Set (EuclideanSpace ℝ (Fin D.m)) :=
  {u | u ∈ M.realLattice ∧ inner ℝ u u = 2}

theorem realRoots_eq_image : M.realRoots = M.space.emb '' roots D b a M.form := by
  ext u
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, h⟩
    change inner ℝ (M.space.emb v) (M.space.emb v) = 2 at h
    rw [M.space.pairing] at h
    exact ⟨v, ⟨hv, by exact_mod_cast h⟩, rfl⟩
  · rintro ⟨v, ⟨hv, h⟩, rfl⟩
    exact ⟨⟨v, hv, rfl⟩, by rw [M.space.pairing, h]; norm_num⟩

theorem realRoots_finite : M.realRoots.Finite := by
  rw [M.realRoots_eq_image]
  exact M.orbit.finite.image _

theorem realRoots_spanning : Submodule.span ℝ M.realRoots = ⊤ := by
  let W := Submodule.span ℝ M.realRoots
  have h : (W.restrictScalars ℚ).comap M.space.emb = ⊤ := by
    apply top_unique
    rw [← M.orbit.spanning]
    refine Submodule.span_le.mpr fun x hx => ?_
    exact Submodule.subset_span (M.realRoots_eq_image.symm ▸ Set.mem_image_of_mem _ hx)
  apply top_unique
  rw [← M.space.spanning]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  change x ∈ (W.restrictScalars ℚ).comap M.space.emb
  rw [h]
  exact Submodule.mem_top

theorem rotation_mem_realLattice (x : EuclideanSpace ℝ (Fin D.m)) :
    M.space.R x ∈ M.realLattice ↔ x ∈ M.realLattice := by
  have hp (k : ℤ) (v : EuclideanSpace ℝ (Fin D.m)) (hv : v ∈ M.realLattice) :
      (M.space.R ^ k) v ∈ M.realLattice := by
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨_, lattice_zpow_mem D b a k hw, M.space.map_rotation_zpow k w⟩
  constructor
  · intro hx
    have h := hp (-1) _ hx
    rw [zpow_neg_one] at h
    change M.space.R.symm (M.space.R x) ∈ _ at h
    rwa [LinearEquiv.symm_apply_apply] at h
  · intro hx
    simpa only [zpow_one] using hp 1 _ hx

theorem rotation_mem_realRoots (x : EuclideanSpace ℝ (Fin D.m)) :
    M.space.R x ∈ M.realRoots ↔ x ∈ M.realRoots := by
  simp only [realRoots, Set.mem_setOf_eq, M.rotation_mem_realLattice, M.space.hR]

/-- The affine Weyl group generated by reflections at every integer level. -/
def affineWeyl : Subgroup (HatR D.m ≃ₗ[ℝ] HatR D.m) :=
  Subgroup.closure {g | ∃ u, ∃ hu : u ∈ M.realRoots, ∃ k : ℤ, affineRefl u hu.2 k = g}

/-- The intrinsic reflection group Δ. -/
def delta : Subgroup (HatR D.m ≃ₗ[ℝ] HatR D.m) :=
  M.affineWeyl ⊔ Subgroup.zpowers (sphere D.m)

/-- The two Euclidean normalizers R and Z = -I on the middle coordinate. -/
def rotations : Subgroup (HatR D.m ≃ₗ[ℝ] HatR D.m) :=
  Subgroup.zpowers (lift M.space.R) ⊔ Subgroup.zpowers (lift (LinearEquiv.neg ℝ))

/-- The ambient extension Δ′. -/
def deltaPrime : Subgroup (HatR D.m ≃ₗ[ℝ] HatR D.m) := M.delta ⊔ M.rotations

/-- Adjoin the scalar sign on the entire Lorentz space. -/
def signedDelta : Subgroup (HatR D.m ≃ₗ[ℝ] HatR D.m) :=
  M.deltaPrime ⊔ Subgroup.zpowers (LinearEquiv.neg ℝ)

theorem affineRefl_mem (u : EuclideanSpace ℝ (Fin D.m)) (hu : u ∈ M.realRoots) (k : ℤ) :
    affineRefl u hu.2 k ∈ M.affineWeyl :=
  Subgroup.subset_closure ⟨u, hu, k, rfl⟩

theorem root_translation_mem (u : EuclideanSpace ℝ (Fin D.m)) (hu : u ∈ M.realRoots) :
    transHatR u ∈ M.affineWeyl := by
  rw [transHatR_eq_affineRefl_mul u hu.2]
  exact M.affineWeyl.mul_mem (M.affineRefl_mem u hu 1) (M.affineRefl_mem u hu 0)

theorem X_mem_deltaPrime :
    XHatR M.space.R M.space.hR (M.space.emb a + M.space.R (M.space.emb a)) ∈ M.deltaPrime := by
  have ha : M.space.emb a ∈ M.realRoots :=
    ⟨⟨a, base_mem D b a, rfl⟩, M.space.ha⟩
  have ht : transHatR (M.space.emb a + M.space.R (M.space.emb a)) ∈ M.affineWeyl := by
    rw [transHatR_add]
    exact M.affineWeyl.mul_mem (M.root_translation_mem _ ha)
      (M.root_translation_mem _ ((M.rotation_mem_realRoots _).mpr ha))
  have heq (β : EuclideanSpace ℝ (Fin D.m)) :
      XHatR M.space.R M.space.hR β = transHatR β * lift M.space.R := by
    apply LinearEquiv.ext
    intro x
    rfl
  rw [heq]
  exact M.deltaPrime.mul_mem (Subgroup.mem_sup_left (Subgroup.mem_sup_left ht))
    (Subgroup.mem_sup_right (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)))

theorem J_mem_deltaPrime : JHatR D.m ∈ M.deltaPrime := by
  have heq : JHatR D.m = lift (LinearEquiv.neg ℝ) * sphere D.m := by
    apply LinearEquiv.ext
    intro x
    rw [LinearEquiv.mul_apply, lift_apply, sphere_apply]
    rfl
  rw [heq]
  exact M.deltaPrime.mul_mem
    (Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))
    (Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))

/-- A containment test on exactly the generators of the intrinsic extension. -/
theorem deltaPrime_le (H : Subgroup (HatR D.m ≃ₗ[ℝ] HatR D.m))
    (haff : ∀ u (hu : u ∈ M.realRoots) k, affineRefl u hu.2 k ∈ H)
    (hs : sphere D.m ∈ H) (hr : lift M.space.R ∈ H) (hz : lift (LinearEquiv.neg ℝ) ∈ H) :
    M.deltaPrime ≤ H := by
  refine sup_le (sup_le ?_ (Subgroup.zpowers_le.mpr hs))
    (sup_le (Subgroup.zpowers_le.mpr hr) (Subgroup.zpowers_le.mpr hz))
  rw [affineWeyl, Subgroup.closure_le]
  rintro _ ⟨u, hu, k, rfl⟩
  exact haff u hu k

open HGM.Core.CoxeterTits

theorem signedDelta_preserves_Q {g : HatR D.m ≃ₗ[ℝ] HatR D.m}
    (hg : g ∈ M.signedDelta) (x y : HatR D.m) :
    Q2R D.m (g x) (g y) = Q2R D.m x y := by
  have h : M.signedDelta ≤ HGM.OrthogonalGeneration.orthogonalGroup (Q2R D.m) := by
    refine sup_le (M.deltaPrime_le _ ?_ ?_ ?_ ?_) (Subgroup.zpowers_le.mpr ?_)
    · intro u hu k
      exact rootRefl_isometry (Q2R_isSymm D.m) (affine_norm u hu.2 k)
    · exact rootRefl_isometry (Q2R_isSymm D.m) (sphere_norm D.m)
    · exact lift_isom M.space.R M.space.hR
    · exact lift_isom (LinearEquiv.neg ℝ) (by intro u v; simp)
    · intro v w
      change Q2R D.m (-v) (-w) = Q2R D.m v w
      simp
  exact h hg x y

end RationalCore.Model

namespace ADE

variable {N : ℕ}

/-- Setwise stabilizer for a subset of the ambient Lorentz space. -/
def stabilizer (S : Set (HatR N)) : Subgroup (HatR N ≃ₗ[ℝ] HatR N) where
  carrier := {g | ∀ x, g x ∈ S ↔ x ∈ S}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun hf hg x => (hf _).trans (hg x)
  inv_mem' := by
    intro g hg x
    change g.symm x ∈ S ↔ x ∈ S
    simpa only [LinearEquiv.apply_symm_apply] using (hg (g.symm x)).symm

open HGM.Core.CoxeterTits

theorem rootRefl_mem_stabilizer (S : Set (HatR N)) (r : HatR N) (hr : Q2R N r r = -2)
    (hs : ∀ x ∈ S, rootReflEquiv (Q2R N) r hr x ∈ S) :
    rootReflEquiv (Q2R N) r hr ∈ stabilizer S := by
  intro x
  refine ⟨fun hx => ?_, hs x⟩
  have h := hs _ hx
  change rootRefl (Q2R N) r (rootRefl (Q2R N) r x) ∈ S at h
  rwa [rootRefl_involutive hr] at h

private def future (N : ℕ) : Set (HatR N) :=
  {x | ‖(hatLorentzEquiv N x).2‖ < (hatLorentzEquiv N x).1}

private theorem lift_preserves_future
    (A : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hA : ∀ u v, inner ℝ (A u) (A v) = inner ℝ u v) :
    lift A ∈ stabilizer (future N) := by
  intro x
  have ht : (hatLorentzEquiv N (lift A x)).1 = (hatLorentzEquiv N x).1 := rfl
  have hq := hatLorentzEquiv_isom (lift A x) (lift A x)
  rw [lift_isom A hA, ← hatLorentzEquiv_isom] at hq
  simp only [HGM.Lorentz.pairing, real_inner_self_eq_norm_sq, ht] at hq
  have he : ‖(hatLorentzEquiv N (lift A x)).2‖ = ‖(hatLorentzEquiv N x).2‖ := by
    nlinarith only [hq, norm_nonneg (hatLorentzEquiv N (lift A x)).2,
      norm_nonneg (hatLorentzEquiv N x).2]
  simp only [future, Set.mem_setOf_eq, ht, he]

end ADE

namespace RationalCore.Model

open Polynomial McKeeSmyth ADE HGM.Core.CoxeterTits

variable {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D} (M : Model D b a)

/-- Δ′ acts on the future sheet. Adjoining the ambient sign is unnecessary here. -/
theorem deltaPrime_preserves_futureTimelike {g : HatR D.m ≃ₗ[ℝ] HatR D.m}
    (hg : g ∈ M.deltaPrime) (x : HatR D.m) :
    ‖(hatLorentzEquiv D.m (g x)).2‖ < (hatLorentzEquiv D.m (g x)).1 ↔
      ‖(hatLorentzEquiv D.m x).2‖ < (hatLorentzEquiv D.m x).1 := by
  have href (r : HatR D.m) (hr : Q2R D.m r r = -2) :
      rootReflEquiv (Q2R D.m) r hr ∈ stabilizer (future D.m) :=
    rootRefl_mem_stabilizer _ r hr (fun _ hx => rootReflEquiv_preserves_futureTimelike r hr hx)
  have h := M.deltaPrime_le (stabilizer (future D.m)) (fun _ _ _ => href _ _)
    (href _ _) (lift_preserves_future _ M.space.hR)
    (lift_preserves_future (LinearEquiv.neg ℝ) (by intro u v; simp))
  exact h hg x

end RationalCore.Model
end HGM.Lorentzian
