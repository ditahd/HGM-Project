import HGM.Monoid.Systems.Shear
import HGM.Core.Reversible.ConeSystems

/-! Exact product cones in the sheared coordinates of section 05. -/
namespace HGM.ReversibleProductCones

open HGM.ReversibleShear

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- The linear endpoint parametrization used for the auxiliary cone. -/
def yMap (S : RankOneSystem V) (T : RankOneSystem W) :
    (V × W) →ₗ[ℝ] (V × W) :=
  (LinearMap.fst ℝ V W).prod
    (LinearMap.snd ℝ V W + (S.μ.comp (LinearMap.fst ℝ V W)).smulRight T.e)

@[simp] theorem yMap_apply (S : RankOneSystem V) (T : RankOneSystem W)
    (z : V) (y : W) : yMap S T (z,y) = yPoint S T z y := rfl

/-- The endpoint slice, with no interval of extra parameters. -/
def yCone (S : RankOneSystem V) (T : RankOneSystem W)
    (Y₁ : PointedCone ℝ V) (Y₂ : PointedCone ℝ W) : PointedCone ℝ (V × W) :=
  PointedCone.map (yMap S T) (Y₁.prod Y₂)

@[simp] theorem mem_yCone (S : RankOneSystem V) (T : RankOneSystem W)
    (Y₁ : PointedCone ℝ V) (Y₂ : PointedCone ℝ W) (v : V × W) :
    v ∈ yCone S T Y₁ Y₂ ↔ ∃ z ∈ Y₁, ∃ y ∈ Y₂, yPoint S T z y = v := by
  constructor
  · rintro ⟨⟨z,y⟩,h,rfl⟩
    exact ⟨z,h.1,y,h.2,rfl⟩
  · rintro ⟨z,hz,y,hy,rfl⟩
    exact ⟨(z,y),⟨hz,hy⟩,rfl⟩

/-- The even-output halfspace intersection in `eq:product-cones`. -/
def evenCone (S : RankOneSystem V) (T : RankOneSystem W)
    (C₁ : PointedCone ℝ V) (C₂ : PointedCone ℝ W) : PointedCone ℝ (V × W) where
  carrier := {v | v.1 ∈ C₁ ∧ v.2 ∈ C₂ ∧ 0 ≤ (system S T).φ v}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨C₁.add_mem hx.1 hy.1, C₂.add_mem hx.2.1 hy.2.1,
      by simpa only [map_add] using add_nonneg hx.2.2 hy.2.2⟩
  smul_mem' := by
    rintro ⟨r,hr⟩ x hx
    exact ⟨C₁.smul_mem hr hx.1, C₂.smul_mem hr hx.2.1,
      by
        change 0 ≤ (system S T).φ (r • x)
        simpa only [map_smul, smul_eq_mul] using mul_nonneg hr hx.2.2⟩

@[simp] theorem mem_evenCone (S : RankOneSystem V) (T : RankOneSystem W)
    (C₁ : PointedCone ℝ V) (C₂ : PointedCone ℝ W) (v : V × W) :
    v ∈ evenCone S T C₁ C₂ ↔ v.1 ∈ C₁ ∧ v.2 ∈ C₂ ∧ 0 ≤ (system S T).φ v := Iff.rfl

/-- The odd-output intersection with the negative-reversal image. -/
def oddCone (S : RankOneSystem V) (T : RankOneSystem W)
    (C₁ : PointedCone ℝ V) (C₂ : PointedCone ℝ W) : PointedCone ℝ (V × W) where
  carrier := {v | v.1 ∈ C₁ ∧ v.2 ∈ C₂ ∧
    (-(system S T).E v).1 ∈ C₁ ∧ (-(system S T).E v).2 ∈ C₂}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨C₁.add_mem hx.1 hy.1, C₂.add_mem hx.2.1 hy.2.1,
      by simpa only [map_add, neg_add, Prod.fst_add] using C₁.add_mem hx.2.2.1 hy.2.2.1,
      by simpa only [map_add, neg_add, Prod.snd_add] using C₂.add_mem hx.2.2.2 hy.2.2.2⟩
  smul_mem' := by
    rintro ⟨r,hr⟩ x hx
    exact ⟨C₁.smul_mem hr hx.1, C₂.smul_mem hr hx.2.1,
      by
        change (-(system S T).E (r • x)).1 ∈ C₁
        rw [map_smul]
        change -(r • ((system S T).E x).1) ∈ C₁
        have hm := C₁.smul_mem hr hx.2.2.1
        change r • (-((system S T).E x).1) ∈ C₁ at hm
        simpa only [smul_neg] using hm,
      by
        change (-(system S T).E (r • x)).2 ∈ C₂
        rw [map_smul]
        change -(r • ((system S T).E x).2) ∈ C₂
        have hm := C₂.smul_mem hr hx.2.2.2
        change r • (-((system S T).E x).2) ∈ C₂ at hm
        simpa only [smul_neg] using hm⟩

@[simp] theorem mem_oddCone (S : RankOneSystem V) (T : RankOneSystem W)
    (C₁ : PointedCone ℝ V) (C₂ : PointedCone ℝ W) (v : V × W) :
    v ∈ oddCone S T C₁ C₂ ↔ v.1 ∈ C₁ ∧ v.2 ∈ C₂ ∧
      (-(system S T).E v).1 ∈ C₁ ∧ (-(system S T).E v).2 ∈ C₂ := Iff.rfl

/-- Exact set formulation from the paper, using involutivity of reversal. -/
theorem oddCone_eq_inter_image (S : RankOneSystem V) (T : RankOneSystem W)
    (C₁ : PointedCone ℝ V) (C₂ : PointedCone ℝ W) :
    (oddCone S T C₁ C₂ : Set (V × W)) =
      (C₁.prod C₂ : Set (V × W)) ∩
        (fun v => -(system S T).E v) '' (C₁.prod C₂ : Set (V × W)) := by
  ext v
  constructor
  · intro hv
    refine ⟨⟨hv.1,hv.2.1⟩, -(system S T).E v, ⟨hv.2.2.1,hv.2.2.2⟩, ?_⟩
    simp [(system S T).E_involutive]
  · rintro ⟨hv, w, hw, rfl⟩
    have he : -(system S T).E (-(system S T).E w) = w := by
      simp only [map_neg, (system S T).E_involutive, neg_neg]
    exact ⟨hv.1,hv.2,by rw [he]; exact hw.1,by rw [he]; exact hw.2⟩

/-- Signed reversal exchanges the two product-membership conditions. -/
theorem oddCone_negE (S : RankOneSystem V) (T : RankOneSystem W)
    (C₁ : PointedCone ℝ V) (C₂ : PointedCone ℝ W) {v : V × W}
    (hv : v ∈ oddCone S T C₁ C₂) : -(system S T).E v ∈ oddCone S T C₁ C₂ := by
  have he : -(system S T).E (-(system S T).E v) = v := by
    simp only [map_neg, (system S T).E_involutive, neg_neg]
  exact ⟨hv.2.2.1,hv.2.2.2,by rw [he]; exact hv.1,by rw [he]; exact hv.2.1⟩

end HGM.ReversibleProductCones
