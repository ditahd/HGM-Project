import HGM.Lorentzian.RationalCore.Orbit
import HGM.Lorentzian.RationalCore.RationalMoment
import HGM.Lorentzian.IntrinsicADE.DilatedLatticeDefs

/-!
# The integral orbit lattice in Proposition 8.1

The signed initial orbit is a basis. The unsigned basis identifies the pairing
with the integral moment Gram, which also shows the lattice is unchanged on
interchanging the companions.
-/

noncomputable section

namespace HGM.Lorentzian

open Polynomial McKeeSmyth Core.RootLatticeADE

theorem momentGram_transpose (P Q : ℤ[X]) (m : ℕ) :
    (momentGram P Q m).transpose = momentGram P Q m := by
  ext i j
  simp only [Matrix.transpose_apply, momentGram, ← neg_sub (i.val : ℤ) j.val, Int.natAbs_neg]

theorem momentGram_diag (P Q : ℤ[X]) (m : ℕ) (i : Fin m) : momentGram P Q m i i = 2 := by
  simp [momentGram, InterlacingData.momentSeq]

namespace RationalCore

variable {P Q : ℤ[X]} (D : InterlacingData P Q) (b : Bool) (a : E D)

private theorem initial_basis (T : E D ≃ₗ[ℚ] E D) (hcyc : Companion.Cyclic T.toLinearMap a) :
    LinearIndependent ℤ (fun i : Fin D.m => (T ^ i.val) a) ∧
      Submodule.span ℚ (Set.range fun i : Fin D.m => (T ^ i.val) a) = ⊤ := by
  have hd : Module.finrank ℚ (E D) = D.m := by
    rw [Module.finrank_pi, Fintype.card_fin, Nat.sub_add_cancel D.hm]
  let B := (Companion.cyclicBasis T.toLinearMap a hcyc).reindex (finCongr hd)
  have hB : (B : Fin D.m → E D) = fun i => (T ^ i.val) a := by
    funext i
    simp [B, Companion.cyclicBasis_apply, LinearEquiv.pow_apply, Module.End.pow_apply]
  rw [← hB]
  exact ⟨B.linearIndependent.restrict_scalars' ℤ, B.span_eq⟩

variable (ha : a ≠ 0) (he : ∃ x, x - S D (!b) ((S D b).symm x) = a)

include ha he in
theorem signed_initial_basis :
    LinearIndependent ℤ (fun i : Fin D.m => (R D b ^ i.val) a) ∧
      Submodule.span ℚ (Set.range fun i : Fin D.m => (R D b ^ i.val) a) = ⊤ :=
  initial_basis D a (R D b) (core_cyclic D b a ha he).2

/-- The signed initial orbit as an integral basis of the actual lattice. -/
def orbitBasis : Module.Basis (Fin D.m) ℤ (lattice D b a) :=
  (Module.Basis.span (signed_initial_basis D b a ha he).1).map
    (LinearEquiv.ofEq _ _ (lattice_eq_initial_R D b a).symm)

@[simp] theorem orbitBasis_apply (i : Fin D.m) :
    (orbitBasis D b a ha he i : E D) = (R D b ^ i.val) a := by
  simp [orbitBasis]

include ha he in
theorem lattice_full : Submodule.span ℚ (lattice D b a : Set (E D)) = ⊤ := by
  apply top_unique
  rw [← (signed_initial_basis D b a ha he).2, lattice_eq_initial_R]
  exact Submodule.span_mono Submodule.subset_span

private def unsignedBasis : Module.Basis (Fin D.m) ℤ (lattice D b a) :=
  (Module.Basis.span (initial_basis D a (S D b) (core_cyclic D b a ha he).1).1).map
    (LinearEquiv.ofEq _ _ (lattice_eq_initial_S D b a).symm)

private theorem unsignedBasis_apply (i : Fin D.m) :
    (unsignedBasis D b a ha he i : E D) = (S D b ^ i.val) a := by
  simp [unsignedBasis]

/-- Coordinates in the unsigned orbit basis used for the Toeplitz moments. -/
def orbitEquiv : (Fin D.m → ℤ) ≃ₗ[ℤ] lattice D b a :=
  (unsignedBasis D b a ha he).equivFun.symm

theorem orbitEquiv_apply (u : Fin D.m → ℤ) :
    (orbitEquiv D b a ha he u : E D) = ∑ i, (u i : ℚ) • (S D b ^ i.val) a := by
  rw [orbitEquiv, Module.Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul, unsignedBasis_apply, Int.cast_smul_eq_zsmul]

@[simp] theorem orbitEquiv_single (i : Fin D.m) :
    (orbitEquiv D b a ha he (Pi.single i 1) : E D) = (S D b ^ i.val) a := by
  rw [orbitEquiv_apply]
  simp [Pi.single_apply, ite_smul]

variable {G : LinearMap.BilinForm ℚ (E D)} (hG : Normalized (S D b) (S D (!b)) a G)

include hG in
theorem orbitEquiv_pairing (u v : Fin D.m → ℤ) :
    G (orbitEquiv D b a ha he u) (orbitEquiv D b a ha he v) =
      (BZ (momentGram (poly D (!b)) (poly D b) D.m) u v : ℚ) := by
  rw [orbitEquiv_apply, orbitEquiv_apply, map_sum G, LinearMap.sum_apply]
  simp only [BZ, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.BilinForm.smul_left, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, orbit_pairing D b hG he, mul_comm]
  rfl

include ha he hG in
theorem lattice_integral {x y : E D} (hx : x ∈ lattice D b a) (hy : y ∈ lattice D b a) :
    ∃ n : ℤ, G x y = n := by
  let f := orbitEquiv D b a ha he
  let u := f.symm ⟨x, hx⟩
  let v := f.symm ⟨y, hy⟩
  refine ⟨BZ (momentGram (poly D (!b)) (poly D b) D.m) u v, ?_⟩
  simpa only [u, v, f, LinearEquiv.apply_symm_apply] using orbitEquiv_pairing D b a ha he hG u v

include ha he hG in
theorem lattice_even {x : E D} (hx : x ∈ lattice D b a) : ∃ n : ℤ, G x x = 2 * n := by
  let u := (orbitEquiv D b a ha he).symm ⟨x, hx⟩
  obtain ⟨n, hn⟩ := BZ_even_of_diag_two (momentGram_transpose (poly D (!b)) (poly D b) D.m)
    (momentGram_diag _ _ _) u
  refine ⟨n, ?_⟩
  have h := orbitEquiv_pairing D b a ha he hG u u
  rw [hn, Int.cast_add, ← two_mul] at h
  simpa only [u, LinearEquiv.apply_symm_apply] using h

include ha he hG in
private theorem lattice_switch_le : lattice D (!b) a ≤ lattice D b a := by
  rw [lattice_eq_initial_S D (!b)]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  suffices ∀ k : ℕ, (S D (!b) ^ k) a ∈ lattice D b a from this i.val
  intro k
  induction k with
  | zero => exact base_mem D b a
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply]
    let x := (S D (!b) ^ k) a
    have hx := (S_mem_iff D b a x).mpr ih
    have hr := core_reflection D b a ha he hG (S D b x)
    rw [LinearEquiv.symm_apply_apply] at hr
    obtain ⟨z, hz⟩ := lattice_integral D b a ha he hG (base_mem D b a) hx
    change S D (!b) x ∈ _
    rw [hr, hz, Int.cast_smul_eq_zsmul]
    exact (lattice D b a).sub_mem hx ((lattice D b a).smul_mem z (base_mem D b a))

include ha he hG in
theorem lattice_switch : lattice D (!b) a = lattice D b a := by
  refine le_antisymm (lattice_switch_le D b a ha he hG) ?_
  simpa only [Bool.not_not] using
    lattice_switch_le D (!b) a ha (exceptional_switch D b a he) (normalized_switch D b hG)

/-- Finiteness follows in the ordering whose Gram has the positive residue expansion. -/
private theorem roots_finite_false (ha : a ≠ 0)
    (he : ∃ x, x - S D true ((S D false).symm x) = a)
    (hG : Normalized (S D false) (S D true) a G) :
    (roots D false a G).Finite := by
  let f := orbitEquiv D false a ha he
  refine ((Core.RootLatticeADE.roots_finite D.gramMatrix D.gramMatrix_posDef).image
    (fun u => (f u : E D))).subset ?_
  rintro x ⟨hx, hx₂⟩
  obtain ⟨u, hu⟩ := f.surjective ⟨x, hx⟩
  have hu' : (f u : E D) = x := congrArg Subtype.val hu
  refine ⟨u, ?_, hu'⟩
  have h : G (f u) (f u) = (BZ D.gramMatrix u u : ℚ) :=
    orbitEquiv_pairing D false a ha he hG u u
  rw [hu', hx₂] at h
  change BZ D.gramMatrix u u = 2
  exact_mod_cast h.symm

include ha he hG in
theorem roots_finite : (roots D b a G).Finite := by
  cases b
  · exact roots_finite_false D a ha he hG
  · have h := roots_finite_false D a ha (exceptional_switch D true a he)
      (normalized_switch D true hG)
    unfold roots at h ⊢
    rw [← lattice_switch D true a ha he hG]
    exact h

include ha he hG in
theorem roots_full : Submodule.span ℚ (roots D b a G) = ⊤ := by
  apply top_unique
  rw [← (signed_initial_basis D b a ha he).2]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨orbit_mem D b a i.val, orbit_norm D b a hG i.val⟩

theorem roots_reduced {x : E D} (hx : x ∈ roots D b a G) (r : ℚ)
    (hr : r • x ∈ roots D b a G) : r = 1 ∨ r = -1 := by
  have h := hr.2
  rw [LinearMap.BilinForm.smul_left, map_smul, smul_eq_mul, hx.2] at h
  have hz : (r - 1) * (r + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hz with h₁ | h₂
  · exact Or.inl (sub_eq_zero.mp h₁)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h₂)

include ha he hG in
theorem roots_reflect {x y : E D} (hx : x ∈ roots D b a G) (hy : y ∈ roots D b a G) :
    y - G x y • x ∈ roots D b a G := by
  obtain ⟨z, hz⟩ := lattice_integral D b a ha he hG hx.1 hy.1
  constructor
  · rw [hz, Int.cast_smul_eq_zsmul]
    exact (lattice D b a).sub_mem hy.1 ((lattice D b a).smul_mem z hx.1)
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hG.symm.eq y x, hx.2, hy.2]
    ring

include ha he hG in
theorem roots_pair_values {x y : E D} (hx : x ∈ roots D b a G) (hy : y ∈ roots D b a G)
    (hne : x ≠ y) (hneg : x ≠ -y) :
    G x y = -1 ∨ G x y = 0 ∨ G x y = 1 := by
  obtain ⟨z, hz⟩ := lattice_integral D b a ha he hG hx.1 hy.1
  have hs := hG.pos (x - y) (sub_ne_zero.mpr hne)
  have ht := hG.pos (x + y) (fun h => hneg (eq_neg_of_add_eq_zero_left h))
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hG.symm.eq y x,
    hx.2, hy.2, hz] at hs ht
  have hlo : -2 < z := by exact_mod_cast (show (-2 : ℚ) < z by linarith)
  have hhi : z < 2 := by exact_mod_cast (show (z : ℚ) < 2 by linarith)
  rw [hz]
  exact_mod_cast (show z = -1 ∨ z = 0 ∨ z = 1 by omega)

/-- The lattice and its complete norm-two root set in the prescribed rational coordinates. -/
structure LatticeProperties (G : LinearMap.BilinForm ℚ (E D)) : Prop where
  basis : ∃ B : Module.Basis (Fin D.m) ℤ (lattice D b a),
    ∀ i, (B i : E D) = (R D b ^ i.val) a
  full : Submodule.span ℚ (lattice D b a : Set (E D)) = ⊤
  positive : ∀ x ∈ lattice D b a, x ≠ 0 → 0 < G x x
  integral : ∀ x ∈ lattice D b a, ∀ y ∈ lattice D b a, ∃ z : ℤ, G x y = z
  even : ∀ x ∈ lattice D b a, ∃ z : ℤ, G x x = 2 * z
  orbit : ∀ k : ℤ, (R D b ^ k) a ∈ roots D b a G
  generated : Submodule.span ℤ (roots D b a G) = lattice D b a
  finite : (roots D b a G).Finite
  spanning : Submodule.span ℚ (roots D b a G) = ⊤
  reduced : ∀ x ∈ roots D b a G, ∀ r : ℚ, r • x ∈ roots D b a G → r = 1 ∨ r = -1
  reflect : ∀ x ∈ roots D b a G, ∀ y ∈ roots D b a G, y - G x y • x ∈ roots D b a G
  pair_values : ∀ x ∈ roots D b a G, ∀ y ∈ roots D b a G, x ≠ y → x ≠ -y →
    G x y = -1 ∨ G x y = 0 ∨ G x y = 1
  isometry : ∀ x y, G (R D b x) (R D b y) = G x y
  rotation : R D b '' roots D b a G = roots D b a G
  negation : Neg.neg '' roots D b a G = roots D b a G
  switch : lattice D (!b) a = lattice D b a

include ha he hG in
/-- Proposition 8.1, lattice and root-system assertions for either companion ordering. -/
theorem core_orbit_lattice : LatticeProperties D b a G where
  basis := ⟨orbitBasis D b a ha he, orbitBasis_apply D b a ha he⟩
  full := lattice_full D b a ha he
  positive := fun x _ => hG.pos x
  integral := fun _ hx _ hy => lattice_integral D b a ha he hG hx hy
  even := fun _ hx => lattice_even D b a ha he hG hx
  orbit := fun k => ⟨orbit_mem D b a k, orbit_norm D b a hG k⟩
  generated := roots_span D b a hG
  finite := roots_finite D b a ha he hG
  spanning := roots_full D b a ha he hG
  reduced := fun _ hx r hr => roots_reduced D b a hx r hr
  reflect := fun _ hx _ hy => roots_reflect D b a ha he hG hx hy
  pair_values := fun _ hx _ hy => roots_pair_values D b a ha he hG hx hy
  isometry := R_isometry D b a hG
  rotation := R_normalizes D b a hG
  negation := neg_normalizes D b a
  switch := lattice_switch D b a ha he hG

end RationalCore
end HGM.Lorentzian
