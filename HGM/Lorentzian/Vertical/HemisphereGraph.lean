import HGM.Lorentzian.Vertical.AmbientOrbit
import HGM.Lorentzian.UniversalADE.Basic
import HGM.Lorentzian.Vertical.OrbitLattice

/-!
# The graph over a centered Euclidean motion

If the screw motion has center `z`, it fixes the normal `(2, -z, -1)`.
The basepoint orbit therefore lies in the graph over `S × ℝ` perpendicular
to this normal. Projection gives its dimension, and the section of `S`
perpendicular to a nonzero center in `S` has codimension one.
-/

noncomputable section

namespace HGM.Lorentzian.VerticalRealization.Data

variable {N : ℕ} (D : Data N) {z : EuclideanSpace ℝ (Fin N)}

/-- The linear graph defining the shifted hemisphere of Theorem 8.2(b). -/
def hemisphere (z : EuclideanSpace ℝ (Fin N)) : Submodule ℝ (HatR N) where
  carrier := {v | v.2.1 ∈ D.S ∧ v.1 = 2 * v.2.2 + 2 * inner ℝ z v.2.1}
  zero_mem' := ⟨D.S.zero_mem, by simp⟩
  add_mem' := fun ⟨hx, hs⟩ ⟨hy, ht⟩ => ⟨D.S.add_mem hx hy, by
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right, hs, ht]
    ring⟩
  smul_mem' := fun c _ ⟨hx, hs⟩ => ⟨D.S.smul_mem c hx, by
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul, hs]
    ring⟩

/-- The middle and last coordinates parametrize the entire graph. -/
def hemisphereProjection (z : EuclideanSpace ℝ (Fin N)) :
    D.hemisphere z ≃ₗ[ℝ] D.S × ℝ where
  toFun v := (⟨v.val.2.1, v.property.1⟩, v.val.2.2)
  invFun p := ⟨(2 * p.2 + 2 * inner ℝ z p.1.val, p.1.val, p.2), p.1.property, rfl⟩
  left_inv v := Subtype.ext (Prod.ext v.property.2.symm rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_hemisphere (z : EuclideanSpace ℝ (Fin N)) :
    Module.finrank ℝ (D.hemisphere z) = Module.finrank ℝ D.S + 1 := by
  rw [(D.hemisphereProjection z).finrank_eq, Module.finrank_prod, Module.finrank_self]

theorem finrank_section (hz : z ∈ D.S) (hz0 : z ≠ 0) :
    Module.finrank ℝ ↥(D.S ⊓ (ℝ ∙ z)ᗮ) + 1 = Module.finrank ℝ D.S := by
  have hle : ℝ ∙ z ≤ D.S := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)
  have h := Submodule.finrank_add_inf_finrank_orthogonal hle
  rwa [finrank_span_singleton hz0, inf_comm, add_comm] at h

theorem betaPowR_center (hz : z - D.R z = D.β) (k : ℕ) :
    betaPowR D.R D.β k = z - (D.R ^ k) z := by
  induction k with
  | zero => simp [betaPowR]
  | succ k ih =>
    rw [betaPowR_succ, ih, map_sub, ← hz, pow_succ', LinearEquiv.mul_apply]
    abel

/-- The hemisphere normal is fixed by the screw motion and negated by inversion. -/
theorem hemisphere_normal (hz : z - D.R z = D.β) :
    let w : HatR N := (2, -z, -1)
    Q2R N (eHatR N) w = 0 ∧ XHatR D.R D.hR D.β w = w ∧ JHatR N w = -w := by
  refine ⟨by norm_num [Q2R_apply, eHatR], ?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change 2 + 2 * inner ℝ D.β (D.R (-z)) + inner ℝ D.β D.β * (-1) = 2
      rw [← hz, map_neg]
      simp only [inner_neg_right, inner_sub_left, inner_sub_right, D.hR,
        real_inner_comm (D.R z) z]
      ring
    · change D.R (-z) + (-1 : ℝ) • D.β = -z
      rw [map_neg, neg_one_smul, ← hz]
      abel
  · norm_num [JHatR]

/-- The vertical restriction controls the middle coordinate. Invariance of
the pairing with the fixed normal gives the graph equation. -/
theorem orbitSpan_le_hemisphere (hz : z - D.R z = D.β) :
    D.orbitSpan ≤ D.hemisphere z := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  let X := XHatR D.R D.hR D.β
  let v := (X ^ k) (eHatR N)
  change v.2.1 ∈ D.S ∧ v.1 = 2 * v.2.2 + 2 * inner ℝ z v.2.1
  constructor
  · change (XHatR D.R D.hR D.β ^ k) D.e.val ∈ D.V
    rw [← D.X_zpow_val]
    exact ((D.X ^ k) D.e).property
  · let w : HatR N := (2, -z, -1)
    obtain ⟨he, hX, _⟩ := D.hemisphere_normal hz
    have h := VerticalOrbitLattice.isometry_zpow (Q2R N) X (XHatR_isom _ _ _) k (eHatR N) w
    rw [VerticalOrbitLattice.fixed_zpow X w hX k] at h
    have hv : Q2R N w v = 0 := ((Q2R_isSymm N).eq w v).trans (h.trans he)
    simp only [Q2R_apply, w, inner_neg_left] at hv
    linarith

open UniversalADE

/-- Translation by the center conjugates the lifted rotation to the screw motion. -/
theorem hemisphere_conjugate (hz : z - D.R z = D.β) :
    XHatR D.R D.hR D.β = transHatR z * liftEuc D.R * (transHatR z)⁻¹ := by
  rw [XHatR_eq_transHatR_mul_liftEuc, ← hz, sub_eq_add_neg, transHatR_add,
    ← map_neg D.R z, ← liftEuc_conj_transHatR D.hR (-z), transHatR_neg]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

/-- Every period of the rotation is a period of the ambient and restricted motions. -/
theorem hemisphere_period (hz : z - D.R z = D.β) {k : ℕ} (hk : D.R ^ k = 1) :
    XHatR D.R D.hR D.β ^ k = 1 ∧ D.orbitX ^ k = 1 := by
  have hp (i : ℕ) : liftEuc D.R ^ i = liftEuc (D.R ^ i) := by
    induction i with
    | zero => rw [pow_zero, pow_zero, liftEuc_one]
    | succ i ih => rw [pow_succ, pow_succ, liftEuc_mul, ih]
  have hX : XHatR D.R D.hR D.β ^ k = 1 := by
    rw [D.hemisphere_conjugate hz, conj_pow, hp, hk, liftEuc_one, mul_one, mul_inv_cancel]
  refine ⟨hX, LinearEquiv.ext fun v => Subtype.ext ?_⟩
  change ((D.orbitX ^ k) v).val = v.val
  simp only [D.orbitX_pow_val, hX, LinearEquiv.coe_one, id_eq]

theorem hemisphere_finite (hz : z - D.R z = D.β) (hR : IsOfFinOrder D.R) :
    IsOfFinOrder (XHatR D.R D.hR D.β) ∧ IsOfFinOrder D.orbitX := by
  obtain ⟨k, hk, h⟩ := hR.exists_pow_eq_one
  obtain ⟨ha, hv⟩ := D.hemisphere_period hz h
  exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, ha⟩,
    isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hv⟩⟩

end HGM.Lorentzian.VerticalRealization.Data
