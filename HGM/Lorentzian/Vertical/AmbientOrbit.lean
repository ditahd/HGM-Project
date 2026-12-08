import HGM.Lorentzian.Vertical.Realization

/-!
# The marked orbit in the ambient Lorentz space

The real and rational spans are taken in the ambient space. Both generators
preserve the real span even before comparing moments with a companion model.
-/

noncomputable section

namespace HGM.Lorentzian.VerticalRealization.Data

variable {N : ℕ} (D : Data N)

/-- The space V of Theorem 8.2, for either shape of the section. -/
def orbitSpan : Submodule ℝ (HatR N) :=
  Submodule.span ℝ (Set.range fun k : ℤ => (XHatR D.R D.hR D.β ^ k) (eHatR N))

/-- The same orbit with rational coefficients. -/
def orbitSpanQ : Submodule ℚ (HatR N) :=
  Submodule.span ℚ (Set.range fun k : ℤ => (XHatR D.R D.hR D.β ^ k) (eHatR N))

def orbitE : D.orbitSpan := ⟨eHatR N, Submodule.subset_span ⟨0, rfl⟩⟩

theorem orbitSpan_X (k : ℤ) {v : HatR N} (hv : v ∈ D.orbitSpan) :
    (XHatR D.R D.hR D.β ^ k) v ∈ D.orbitSpan := by
  have h : D.orbitSpan ≤ D.orbitSpan.comap (XHatR D.R D.hR D.β ^ k).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨k + i, by simp only [zpow_add, LinearEquiv.mul_apply, LinearEquiv.coe_toLinearMap]⟩
  exact h hv

theorem orbitSpan_J {v : HatR N} (hv : v ∈ D.orbitSpan) : JHatR N v ∈ D.orbitSpan := by
  rw [JHatR_eq_refl]
  exact D.orbitSpan.sub_mem (D.orbitSpan.smul_mem _ D.orbitE.property) hv

def orbitB : LinearMap.BilinForm ℝ D.orbitSpan :=
  (Q2R N).comp D.orbitSpan.subtype D.orbitSpan.subtype

def orbitX : D.orbitSpan ≃ₗ[ℝ] D.orbitSpan where
  toFun v := ⟨XHatR D.R D.hR D.β v.val, by simpa using D.orbitSpan_X 1 v.property⟩
  invFun v := ⟨(XHatR D.R D.hR D.β).symm v.val, by
    simpa only [zpow_neg_one, LinearEquiv.coe_inv] using D.orbitSpan_X (-1) v.property⟩
  left_inv v := Subtype.ext ((XHatR D.R D.hR D.β).symm_apply_apply v.val)
  right_inv v := Subtype.ext ((XHatR D.R D.hR D.β).apply_symm_apply v.val)
  map_add' u v := Subtype.ext (map_add _ u.val v.val)
  map_smul' t v := Subtype.ext (map_smul _ t v.val)

def orbitJ : D.orbitSpan ≃ₗ[ℝ] D.orbitSpan where
  toFun v := ⟨JHatR N v.val, D.orbitSpan_J v.property⟩
  invFun v := ⟨(JHatR N).symm v.val, D.orbitSpan_J v.property⟩
  left_inv v := Subtype.ext ((JHatR N).symm_apply_apply v.val)
  right_inv v := Subtype.ext ((JHatR N).apply_symm_apply v.val)
  map_add' u v := Subtype.ext (map_add _ u.val v.val)
  map_smul' t v := Subtype.ext (map_smul _ t v.val)

theorem orbitX_pow_val (k : ℕ) (v : D.orbitSpan) :
    ((D.orbitX ^ k) v).val = (XHatR D.R D.hR D.β ^ k) v.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply]
    exact congrArg (XHatR D.R D.hR D.β) ih

theorem orbitX_zpow_val (k : ℤ) (v : D.orbitSpan) :
    ((D.orbitX ^ k) v).val = (XHatR D.R D.hR D.β ^ k) v.val := by
  rcases Int.eq_nat_or_neg k with ⟨i, rfl | rfl⟩
  · exact D.orbitX_pow_val i v
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  apply ((XHatR D.R D.hR D.β) ^ i).injective
  rw [← D.orbitX_pow_val]
  simp only [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]

end HGM.Lorentzian.VerticalRealization.Data
