import HGM.Lorentzian.Vertical.SectionMetric

/-!
# Intrinsic model of the linear sections in Theorem 8.2

Rescaling the null coordinates puts the distinguished point on the time
axis of the standard Lorentz form. A section through this point is then a
product of that axis and a Euclidean subspace. Orthonormal coordinates on
the latter give a distance-preserving equivalence with a full upper half-space.
-/

noncomputable section

namespace HGM.Lorentzian.HalfSpace

variable {N : ℕ}

private theorem sqrt_two_ne : Real.sqrt 2 ≠ 0 := by positivity

private def rescale (N : ℕ) : HatR N ≃ₗ[ℝ] HatR N where
  toFun v := (v.1 / Real.sqrt 2, v.2.1, v.2.2 * Real.sqrt 2)
  invFun v := (v.1 * Real.sqrt 2, v.2.1, v.2.2 / Real.sqrt 2)
  left_inv v := by simp
  right_inv v := by simp
  map_add' x y := by simp [add_div, add_mul]
  map_smul' a v := by simp [mul_div_assoc, mul_assoc]

private def frame (N : ℕ) := (rescale N).trans (hatLorentzEquiv N)

private theorem frame_pair (x y : HatR N) :
    HGM.Lorentz.pairing (frame N x) (frame N y) = Q2R N x y := by
  unfold frame
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hatLorentzEquiv_isom]
  simp only [rescale, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Q2R_apply]
  field_simp

private theorem frame_e (N : ℕ) : frame N (eHatR N) = (Real.sqrt 2, 0) := by
  have h : 2 / Real.sqrt 2 = Real.sqrt 2 :=
    (div_eq_iff sqrt_two_ne).mpr (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
  apply Prod.ext
  · change (2 / Real.sqrt 2 + 1 * Real.sqrt 2) / 2 = Real.sqrt 2
    rw [h]
    ring
  · ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [frame, hatLorentzEquiv, rescale, eHatR, h]
    · intro j
      simp [frame, hatLorentzEquiv, rescale, eHatR]

private theorem frame_future (x : HatR N) (hx : Q2R N x x = 1) :
    0 < (frame N x).1 ↔ 0 < x.2.2 := by
  change 0 < (x.1 / Real.sqrt 2 + x.2.2 * Real.sqrt 2) / 2 ↔ 0 < x.2.2
  rw [Q2R_apply, real_inner_self_eq_norm_sq] at hx
  have hp : 0 < x.1 * x.2.2 := by nlinarith only [hx, sq_nonneg ‖x.2.1‖]
  have hs : 0 < Real.sqrt 2 := by positivity
  rcases mul_pos_iff.mp hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact iff_of_true (by positivity) h₂
  · exact iff_of_false (by linarith [div_neg_of_neg_of_pos h₁ hs, mul_neg_of_neg_of_pos h₂ hs])
      (not_lt.mpr h₂.le)

/-- Every linear section through the distinguished point admits future-oriented
Lorentz coordinates. No separate signature assumption is needed. -/
theorem section_coordinates (V : Submodule ℝ (HatR N)) (he : eHatR N ∈ V)
    {m : ℕ} (hd : Module.finrank ℝ V = m + 2) :
    ∃ F : V ≃ₗ[ℝ] HatR m,
      (∀ x y, Q2R m (F x) (F y) = Q2R N x.val y.val) ∧
      (∀ x, Q2R N x.val x.val = 1 → (0 < (F x).2.2 ↔ 0 < x.val.2.2)) := by
  let f := (frame N).toLinearMap.comp V.subtype
  let g := (LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (N + 1)))).comp f
  let W := g.range
  let L : V →ₗ[ℝ] ℝ × W := ((LinearMap.fst ℝ ℝ _).comp f).prod g.rangeRestrict
  have hi : Function.Injective L := by
    intro x y h
    apply Subtype.ext
    apply (frame N).injective
    exact Prod.ext (congrArg (fun t : ℝ × W => t.1) h) (congrArg (fun t : ℝ × W => t.2.val) h)
  have hs : Function.Surjective L := by
    rintro ⟨a, w⟩
    obtain ⟨v, hv⟩ := w.property
    let t := (a - (f v).1) / Real.sqrt 2
    let e : V := ⟨eHatR N, he⟩
    have hfe : f e = (Real.sqrt 2, 0) := frame_e N
    refine ⟨v + t • e, Prod.ext ?_ (Subtype.ext ?_)⟩
    · change (f (v + t • e)).1 = a
      rw [map_add, map_smul, hfe]
      change (f v).1 + t * Real.sqrt 2 = a
      rw [show t * Real.sqrt 2 = a - (f v).1 from div_mul_cancel₀ _ sqrt_two_ne]
      ring
    · change (f (v + t • e)).2 = w.val
      rw [map_add, map_smul, hfe, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
      exact hv
  let A := LinearEquiv.ofBijective L ⟨hi, hs⟩
  have hW : Module.finrank ℝ W = m + 1 := by
    have h := A.finrank_eq
    rw [hd, Module.finrank_prod, Module.finrank_self] at h
    omega
  let B := ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr
  let F := (A.trans ((LinearEquiv.refl ℝ ℝ).prodCongr B.toLinearEquiv)).trans (frame m).symm
  have hF (x : V) : frame m (F x) = ((f x).1, B (L x).2) :=
    (frame m).apply_symm_apply _
  have hp (x y : V) : Q2R m (F x) (F y) = Q2R N x.val y.val := by
    rw [← frame_pair, hF, hF, ← frame_pair]
    change (f x).1 * (f y).1 - inner ℝ (B (L x).2) (B (L y).2) =
      (f x).1 * (f y).1 - inner ℝ (L x).2 (L y).2
    rw [B.inner_map_map]
  refine ⟨F, hp, fun x hx => ?_⟩
  rw [← frame_future (F x) ((hp _ _).trans hx), hF]
  exact frame_future x.val hx

/-- A section of dimension `m + 2` in the linear model, containing `e`,
is isometric to full hyperbolic space of dimension `m + 1`. -/
theorem section_isometry (V : Submodule ℝ (HatR N)) (he : eHatR N ∈ V)
    {m : ℕ} (hd : Module.finrank ℝ V = m + 2) :
    Nonempty (SectionPoint V ≃ᵢ SectionPoint (⊤ : Submodule ℝ (HatR m))) := by
  obtain ⟨F, hp, ht⟩ := section_coordinates V he hd
  let v : SectionPoint V → V := fun x => ⟨(chart N x.point).val, x.mem_slice⟩
  let u : SectionPoint V → Sheet m := fun x =>
    ⟨F (v x), (hp _ _).trans (chart N x.point).property.1,
      (ht _ (chart N x.point).property.1).mpr (chart N x.point).property.2⟩
  let f : SectionPoint V → SectionPoint (⊤ : Submodule ℝ (HatR m)) := fun x =>
    ⟨(chart m).symm (u x), by simp [slice]⟩
  have hf (x : SectionPoint V) : (chart m (f x).point).val = F (v x) :=
    congrArg Subtype.val ((chart m).apply_symm_apply (u x))
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [section_dist, upperDistance, distance, hf, hp]
    rfl
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨w, hw⟩ := F.surjective (chart m y.point).val
    have hw₁ : Q2R N w.val w.val = 1 := by
      rw [← hp, hw]
      exact (chart m y.point).property.1
    have hw₂ : 0 < w.val.2.2 := (ht w hw₁).mp (by rw [hw]; exact (chart m y.point).property.2)
    let z : Sheet N := ⟨w.val, hw₁, hw₂⟩
    let x : SectionPoint V := ⟨(chart N).symm z, by
      change (chart N ((chart N).symm z)).val ∈ V
      rw [Equiv.apply_symm_apply]
      exact w.property⟩
    have hx : v x = w :=
      Subtype.ext (congrArg (fun t : Sheet N => t.val) ((chart N).apply_symm_apply z))
    refine ⟨x, SectionPoint.ext ((chart m).injective (Subtype.ext ?_))⟩
    rw [hf, hx, hw]
  exact ⟨⟨Equiv.ofBijective f ⟨hi.injective, hs⟩, hi⟩⟩

end HGM.Lorentzian.HalfSpace
