import HGM.Lorentzian.IntrinsicADE.Vertical

/-!
# The center of the shifted hemisphere in Theorem 8.2(b)

For the two surgeries with a simple endpoint at −1, the other core polynomial
vanishes there. Interlacing thus rules out fixed vectors of the rotation.
The inverse of `I - R` preserves the orbit span and the rational core.
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial Classification ClassificationBridge McKeeSmyth VerticalRealization

/-- Choose the hemisphere surgery for the indicated first companion. -/
def hemisphereRow (b : Bool) : EndpointSurgery := if b then .Sminus else .S0

private theorem root_neg_one_complex {F : ℤ[X]}
    (h : (F.map (Int.castRingHom ℝ)).IsRoot (-1)) :
    (F.map (Int.castRingHom ℂ)).eval (-1) = 0 := by
  have hr : (F.map (Int.castRingHom ℝ)).eval (-1) = (↑(F.eval (-1)) : ℝ) := by
    simpa using eval_map_apply (p := F) (Int.castRingHom ℝ) (-1 : ℤ)
  rw [IsRoot, hr] at h
  have hz : F.eval (-1) = 0 := by exact_mod_cast h
  simpa [hz] using eval_map_apply (p := F) (Int.castRingHom ℂ) (-1 : ℤ)

variable {P Q : ℤ[X]} {D : InterlacingData P Q} {b : Bool} {a : E D}
    {G : LinearMap.BilinForm ℚ (E D)} {T : HGM.Triple}

theorem Euclidean.hemisphere_no_fixed (C : Euclidean D b a G)
    (hs : SurgeryRel P Q (hemisphereRow b) T)
    (v : EuclideanSpace ℝ (Fin D.m)) (hv : C.R v = v) : v = 0 := by
  by_contra hv0
  have hf : (-C.R.toLinearMap).charpoly.IsRoot (-1) :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by simp [hv]), hv0⟩)
  rw [C.char₀] at hf
  apply D.no_common_root_C (-1)
  cases b
  · refine ⟨root_neg_one_complex ?_, root_neg_one_complex hf⟩
    have he := congrArg (eval (-1 : ℝ)) hs.1
    norm_num [IsRoot] at he ⊢
    exact he
  · refine ⟨root_neg_one_complex hf, root_neg_one_complex ?_⟩
    have he := congrArg (eval (-1 : ℝ)) hs.1
    norm_num [IsRoot] at he ⊢
    exact he

/-- A −1 eigenvector forces the image of `I + R`, hence the displacement span,
to have positive codimension. -/
private theorem rotationSpan_lt {N : ℕ} (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (a : EuclideanSpace ℝ (Fin N)) (h : (-R.toLinearMap).charpoly.IsRoot 1) :
    Module.finrank ℝ (rotationSpan R (a + R a)) < N := by
  let L := LinearMap.id + R.toLinearMap
  have hle : rotationSpan R (a + R a) ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨(R ^ i) a, ?_⟩
    change (R ^ i) a + R ((R ^ i) a) = (R ^ i) (a + R a)
    rw [map_add, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, (Commute.refl R).zpow_left i]
  have hlt : LinearMap.range L < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro ht
    have hi := LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp ht)
    obtain ⟨v, hv⟩ :=
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr h).exists_hasEigenvector
    have he : R v = -v := by simpa using congrArg Neg.neg hv.apply_eq_smul
    exact hv.2 (hi (by simp [L, he]))
  simpa only [finrank_top, finrank_euclideanSpace_fin] using
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_lt hle hlt)

theorem Euclidean.hemisphere_dim_le (C : Euclidean D b a G)
    (hs : SurgeryRel P Q (hemisphereRow b) T) :
    Module.finrank ℝ C.vertical.S + 1 ≤ T.d := by
  cases b
  · have hz : (-C.R.toLinearMap).charpoly.IsRoot 1 := by
      rw [C.char₀]
      change (Q.map (Int.castRingHom ℝ)).eval 1 = 0
      simpa using D.Q_eval_one
    have hl : Module.finrank ℝ C.vertical.S < D.m := rotationSpan_lt C.R (C.emb a) hz
    have hd := congrArg natDegree hs.2
    rw [← C_1, natDegree_mul (monic_X_sub_C (1 : ℝ)).ne_zero T.g_ne_zero,
      natDegree_mul (monic_X_add_C (1 : ℝ)).ne_zero (D.hQm.map _).ne_zero,
      natDegree_X_sub_C, natDegree_X_add_C, T.g_natDegree, D.hQm.natDegree_map, D.hQd] at hd
    omega
  · have hl := C.vertical.S.finrank_le
    rw [finrank_euclideanSpace_fin] at hl
    have hd := congrArg natDegree hs.2
    rw [← C_1, natDegree_mul (monic_X_add_C (1 : ℝ)).ne_zero (D.hPm.map _).ne_zero,
      natDegree_X_add_C, T.g_natDegree, D.hPm.natDegree_map, D.hPd] at hd
    omega

/-- On the entire Euclidean core, `I - R` is invertible. -/
def Euclidean.displacementEquiv (C : Euclidean D b a G)
    (hs : SurgeryRel P Q (hemisphereRow b) T) :
    EuclideanSpace ℝ (Fin D.m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D.m) := by
  let L := LinearMap.id - C.R.toLinearMap
  have hi : Function.Injective L := by
    intro u v he
    apply sub_eq_zero.mp
    have hz : L (u - v) = 0 := by rw [map_sub, he, sub_self]
    exact C.hemisphere_no_fixed hs _ (sub_eq_zero.mp hz).symm
  exact LinearEquiv.ofBijective L ⟨hi, LinearMap.surjective_of_injective hi⟩

@[simp] theorem Euclidean.displacementEquiv_apply (C : Euclidean D b a G)
    (hs : SurgeryRel P Q (hemisphereRow b) T) (v : EuclideanSpace ℝ (Fin D.m)) :
    C.displacementEquiv hs v = v - C.R v := rfl

theorem Euclidean.hemisphere_center_eq (C : Euclidean D b a G)
    (hs : SurgeryRel P Q (hemisphereRow b) T) {z : EuclideanSpace ℝ (Fin D.m)}
    (hz : z - C.R z = C.vertical.β) : z = (C.displacementEquiv hs).symm C.vertical.β :=
  (C.displacementEquiv hs).injective (by rw [LinearEquiv.apply_symm_apply]; exact hz)

/-- The equation for the center has a unique solution on the whole Euclidean
space. This solution belongs both to the displacement span and to the rational
image of the companion core. -/
theorem Euclidean.exists_hemisphere_center (C : Euclidean D b a G)
    (hs : SurgeryRel P Q (hemisphereRow b) T) :
    ∃ z ∈ C.vertical.S, z - C.R z = C.vertical.β ∧ z ∈ Set.range C.emb ∧
      ∀ w, w - C.R w = C.vertical.β → w = z := by
  let L := LinearMap.id - C.R.toLinearMap
  have hi : Function.Injective L := (C.displacementEquiv hs).injective
  let M : C.vertical.S →ₗ[ℝ] C.vertical.S :=
    L.restrict fun x hx => C.vertical.S.sub_mem hx (C.vertical.hRS x hx)
  have hm : Function.Injective M := fun x y h => Subtype.ext (hi (congrArg Subtype.val h))
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hm ⟨_, C.vertical.hβ⟩
  have he : L z.val = C.vertical.β := congrArg Subtype.val hz
  refine ⟨z.val, z.property, he, ?_, fun _ hw => hi (hw.trans he.symm)⟩
  let K := LinearMap.id + (S D b).toLinearMap
  have hK (u : E D) : C.emb (K u) = L (C.emb u) := by
    change C.emb (u + S D b u) = C.emb u - C.R (C.emb u)
    rw [map_add, C.map₀, sub_eq_add_neg]
  have hk : Function.Injective K := by
    intro u v h
    apply C.injective
    apply hi
    rw [← hK, ← hK, h]
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hk (a - S D b a)
  refine ⟨u, hi ?_⟩
  rw [← hK, hu, map_sub, C.map₀, sub_neg_eq_add, he]
  rfl

end HGM.Lorentzian.RationalCore
