import HGM.Lorentzian.Vertical.Orthogonal
import HGM.Lorentzian.Vertical.OrbitLattice
import HGM.Lorentzian.CuspData.CuspReflection

/-!
# The vertical cusp and the reflection quotient (Lemma 10.1(b))

For a full integral lattice containing the basepoint and sphere root,
the isometries fixing the cusp act through a finite group on the middle
coordinates of its orthogonal complement. We count their possible actions
by bounded integral pairings. The kernel consists of commuting shears.
-/

noncomputable section

namespace HGM.Lorentzian.CuspReflection

variable {G K : Type*} [Group G] [Group K] {H H' : Subgroup G}

private theorem relIndex_map_ne_zero (f : G →* K) (h : H.relIndex H' ≠ 0) :
    (H.map f).relIndex (H'.map f) ≠ 0 := by
  rw [← Subgroup.relIndex_comap]
  exact fun he => h (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map f H) he)

theorem IsVirtuallyAbelian.map (h : IsVirtuallyAbelian H) (f : G →* K) :
    IsVirtuallyAbelian (H.map f) := by
  obtain ⟨A, hA, hi, hc⟩ := h
  refine ⟨A.map f, Subgroup.map_mono hA, relIndex_map_ne_zero f hi, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rw [← map_mul, ← map_mul, hc a ha b hb]

theorem IsVirtuallyAbelian.of_le (h : IsVirtuallyAbelian H') (hle : H ≤ H') :
    IsVirtuallyAbelian H := by
  obtain ⟨A, _, hi, hc⟩ := h
  refine ⟨A ⊓ H, inf_le_right, ?_, fun a ha b hb => hc a ha.1 b hb.1⟩
  change (A ⊓ H).relIndex H ≠ 0
  rw [Subgroup.inf_relIndex_right]
  exact fun he => hi (Subgroup.relIndex_eq_zero_of_le_right hle he)

theorem IsVirtuallyAbelian.relIndex_eq_zero (h : IsVirtuallyAbelian H)
    (hle : H ≤ H') (h' : ¬ IsVirtuallyAbelian H') : H.relIndex H' = 0 := by
  by_contra hi
  obtain ⟨A, hA, ha, hc⟩ := h
  exact h' ⟨A, hA.trans hle, Subgroup.relIndex_ne_zero_trans ha hi, hc⟩

theorem index_eq_zero_of_virtuallyAbelian_map (f : G →* K) (h : IsVirtuallyAbelian (H.map f))
    (hf : ¬ IsVirtuallyAbelian f.range) : H.index = 0 := by
  by_contra hi
  have hi' : H.relIndex ⊤ ≠ 0 := by simpa using hi
  have hh := relIndex_map_ne_zero f hi'
  rw [MonoidHom.range_eq_map] at hf
  exact hh (h.relIndex_eq_zero (Subgroup.map_mono le_top) hf)

end HGM.Lorentzian.CuspReflection

namespace HGM.Lorentzian.VerticalRealization.Data

open HGM.Lorentzian.CuspReflection

variable {N : ℕ} (D : Data N)

private def mid : D.V →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun x := x.val.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem B_slice {x y : D.V} (hx : D.B D.c x = 0) (hy : D.B D.c y = 0) :
    D.B x y = -inner ℝ (D.mid x) (D.mid y) := by
  rw [B_c] at hx hy
  rw [B_apply, Q2R_apply, hx, hy]
  change (_ * 0 + 0 * _ - 2 * inner ℝ (D.mid x) (D.mid y)) / 2 = _
  ring

private theorem eq_smul_c {x : D.V} (hx : D.B D.c x = 0) (hu : D.mid x = 0) :
    x = (x.val.1 / 2) • D.c := by
  rw [B_c] at hx
  change x.val.2.1 = 0 at hu
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [c, hx, hu]

/-- Twice the projection onto the height-zero slice along the basepoint.
The factor of two ensures integrality because twice the cusp lies in the lattice. -/
private def slice : D.V →ₗ[ℝ] D.V :=
  (2 : ℝ) • LinearMap.id - (D.B (D.e - D.r)).smulRight D.e

private theorem slice_apply (x : D.V) :
    D.slice x = (2 : ℝ) • x - (2 * D.B D.c x) • D.e := by
  simp [slice, r_eq]

private theorem slice_height (x : D.V) : D.B D.c (D.slice x) = 0 := by
  simp [slice_apply, B_ce]

variable (G : Subgroup (D.V ≃ₗ[ℝ] D.V))

/-- Vector stabilizer of the vertical cusp inside a given group. -/
def cuspStab : Subgroup G where
  carrier := {g | g.val D.c = D.c}
  one_mem' := rfl
  mul_mem' {g h} hg hh := by change g.val (h.val D.c) = D.c; rw [hh, hg]
  inv_mem' {g} hg := by
    change g.val.symm D.c = D.c
    exact g.val.symm_apply_eq.mpr hg.symm

variable {G} (hG : ∀ g : G, ∀ x y, D.B (g.val x) (g.val y) = D.B x y)

include hG in
private theorem height_fixed {g : G} (hg : g ∈ D.cuspStab G) (x : D.V) :
    D.B D.c (g.val x) = D.B D.c x := by
  have h := hG g D.c x
  rwa [hg] at h

/-- The kernel of the action on the cusp's orthogonal complement modulo the cusp. -/
private def shears : Subgroup G where
  carrier := {g | g ∈ D.cuspStab G ∧ ∀ x, D.B D.c x = 0 → D.mid (g.val x) = D.mid x}
  one_mem' := ⟨(D.cuspStab G).one_mem, fun _ _ => rfl⟩
  mul_mem' {g h} hg hh := by
    refine ⟨(D.cuspStab G).mul_mem hg.1 hh.1, fun x hx => ?_⟩
    change D.mid (g.val (h.val x)) = _
    rw [hg.2 _ ((D.height_fixed hG hh.1 x).trans hx), hh.2 x hx]
  inv_mem' {g} hg := by
    have hi := (D.cuspStab G).inv_mem hg.1
    refine ⟨hi, fun x hx => ?_⟩
    have h := hg.2 _ ((D.height_fixed hG hi x).trans hx)
    change D.mid (g.val (g.val.symm x)) = _ at h
    rw [g.val.apply_symm_apply] at h
    exact h.symm

private theorem mid_shear {g : G} (hg : g ∈ D.shears hG) (x : D.V) :
    D.mid (g.val x) = D.mid x + D.B D.c x • D.mid (g.val D.e) := by
  have h := hg.2 (x - D.B D.c x • D.e) (by simp [B_ce])
  simp only [map_sub, map_smul, show D.mid D.e = 0 from rfl, smul_zero, sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

include hG in
private theorem cuspStab_ext {g h : G} (hg : g ∈ D.cuspStab G) (hh : h ∈ D.cuspStab G)
    (hu : ∀ x, D.mid (g.val x) = D.mid (h.val x)) : g = h := by
  have hdiff (x : D.V) : ∃ a : ℝ, g.val x = h.val x + a • D.c := by
    have hd := D.eq_smul_c (x := g.val x - h.val x)
      (by rw [map_sub, D.height_fixed hG hg, D.height_fixed hG hh, sub_self])
      (by rw [map_sub, hu, sub_self])
    exact ⟨_, sub_eq_iff_eq_add'.mp hd⟩
  have he : g.val D.e = h.val D.e := by
    obtain ⟨a, ha⟩ := hdiff D.e
    have hp := hG g D.e D.e
    rw [ha] at hp
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      D.B_symm.eq (h.val D.e) D.c, D.height_fixed hG hh, B_ce, B_cc, hG h] at hp
    have : a = 0 := by linarith
    simpa [this] using ha
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  obtain ⟨a, ha⟩ := hdiff x
  have hp := hG g x D.e
  rw [ha, he] at hp
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    D.height_fixed hG hh, B_ce, hG h] at hp
  have : a = 0 := by linarith
  simpa [this] using ha

private theorem shears_comm {g h : G} (hg : g ∈ D.shears hG) (hh : h ∈ D.shears hG) :
    g * h = h * g := by
  apply D.cuspStab_ext hG ((D.cuspStab G).mul_mem hg.1 hh.1) ((D.cuspStab G).mul_mem hh.1 hg.1)
  intro x
  change D.mid (g.val (h.val x)) = D.mid (h.val (g.val x))
  rw [D.mid_shear hG hg (h.val x), D.mid_shear hG hh (g.val x), D.mid_shear hG hh x,
    D.mid_shear hG hg x, D.height_fixed hG hh.1, D.height_fixed hG hg.1]
  abel

include hG in
private theorem shear_of_pairings {g h : G}
    (hg : g ∈ D.cuspStab G) (hh : h ∈ D.cuspStab G)
    {s : Set D.V} (hs : Submodule.span ℝ s = ⊤)
    (hp : ∀ x ∈ s, ∀ y ∈ s, D.B (g.val (D.slice x)) (D.slice y) =
      D.B (h.val (D.slice x)) (D.slice y)) : g⁻¹ * h ∈ D.shears hG := by
  let F (a : G) := D.B.comp (a.val.toLinearMap.comp D.slice) D.slice
  have hF : F g = F h := by
    apply LinearMap.ext_on hs
    intro x hx
    exact LinearMap.ext_on hs (hp x hx)
  have hpair (x y : D.V) (hx : D.B D.c x = 0) (hy : D.B D.c y = 0) :
      D.B (g.val x) y = D.B (h.val x) y := by
    have hxy := LinearMap.congr_fun (LinearMap.congr_fun hF x) y
    change D.B (g.val (D.slice x)) (D.slice y) = D.B (h.val (D.slice x)) (D.slice y) at hxy
    simp only [slice_apply, hx, hy, mul_zero, zero_smul, sub_zero, map_smul,
      LinearMap.smul_apply, smul_eq_mul] at hxy
    linarith
  have hi := (D.cuspStab G).inv_mem hg
  refine ⟨(D.cuspStab G).mul_mem hi hh, fun x hx => ?_⟩
  let y := h.val x - g.val x
  have hy : D.B D.c y = 0 := by
    rw [show y = h.val x - g.val x from rfl, map_sub, D.height_fixed hG hg,
      D.height_fixed hG hh, sub_self]
  have hy0 : D.B y y = 0 := by
    change D.B (h.val x - g.val x) y = 0
    rw [map_sub D.B, LinearMap.sub_apply, hpair x y hx hy, sub_self]
  have hm : D.mid y = 0 := by
    rw [D.B_slice hy hy, neg_eq_zero, inner_self_eq_zero] at hy0
    exact hy0
  have hd := congrArg g.val.symm (D.eq_smul_c hy hm)
  change g.val.symm (h.val x - g.val x) = _ at hd
  change g.val.symm D.c = D.c at hi
  rw [map_sub, g.val.symm_apply_apply, map_smul, hi] at hd
  change D.mid (g.val.symm (h.val x)) = D.mid x
  rw [sub_eq_iff_eq_add.mp hd, map_add, map_smul, show D.mid D.c = 0 from rfl,
    smul_zero, zero_add]

include hG in
private theorem abs_pairing_le {g : G} (hg : g ∈ D.cuspStab G) (x y : D.V)
    (hx : D.B D.c x = 0) (hy : D.B D.c y = 0) :
    |D.B (g.val x) y| ≤ ‖D.mid x‖ * ‖D.mid y‖ := by
  have hx' := (D.height_fixed hG hg x).trans hx
  have hn := hG g x x
  rw [D.B_slice hx' hx', D.B_slice hx hx, neg_inj, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hn
  have he : ‖D.mid (g.val x)‖ = ‖D.mid x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn
  rw [D.B_slice hx' hy, abs_neg, ← he]
  exact abs_real_inner_le_norm _ _

/-- A finite set of values distinguishing cosets bounds the index. -/
private theorem finiteIndex_of_values {A : Type*} [Group A] (H : Subgroup A)
    {α : Type*} (f : A → α) (hf : (Set.range f).Finite)
    (hinj : ∀ a b, f a = f b → a⁻¹ * b ∈ H) : H.index ≠ 0 := by
  letI := hf.to_subtype
  let p : (A ⧸ H) → Set.range f := fun q => ⟨f q.out, ⟨q.out, rfl⟩⟩
  have hi : Function.Injective p := by
    intro a b h
    have he : (a.out : A ⧸ H) = (b.out : A ⧸ H) :=
      QuotientGroup.eq.mpr (hinj _ _ (congrArg Subtype.val h))
    exact (Quotient.out_eq a).symm.trans (he.trans (Quotient.out_eq b))
  letI := Finite.of_injective p hi
  exact Subgroup.index_ne_zero_of_finite

include hG in
/-- A full integral vertical lattice containing the basepoint and sphere root has
virtually abelian cusp stabilizer, even in the full lattice isometry group. -/
theorem cuspStab_virtuallyAbelian (L : Submodule ℤ D.V) (he : D.e ∈ L) (hr : D.r ∈ L)
    (hfull : Submodule.span ℝ (L : Set D.V) = ⊤)
    (hint : ∀ x ∈ L, ∀ y ∈ L, ∃ a : ℤ, D.B x y = a)
    (hL : ∀ g : G, ∀ x ∈ L, g.val x ∈ L) : IsVirtuallyAbelian (D.cuspStab G) := by
  classical
  refine ⟨D.shears hG, fun _ hg => hg.1, ?_, fun _ hg _ hh => D.shears_comm hG hg hh⟩
  obtain ⟨s, hs, _, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (L : Set D.V)
  have hw (x : s) : D.slice x ∈ L := by
    obtain ⟨n, hn⟩ := hint _ (L.sub_mem he hr) x (hs x.property)
    change (2 : ℝ) • (x : D.V) - D.B (D.e - D.r) x • D.e ∈ L
    rw [hn, show (n : ℝ) • D.e = n • D.e from Int.cast_smul_eq_zsmul ℝ n D.e, two_smul]
    exact L.sub_mem (L.add_mem (hs x.property) (hs x.property)) (L.smul_mem _ he)
  let F (g : D.cuspStab G) (p : s × s) := D.B (g.val.val (D.slice p.1)) (D.slice p.2)
  let M (p : s × s) : ℤ := ⌈‖D.mid (D.slice p.1)‖ * ‖D.mid (D.slice p.2)‖⌉
  have hf : (Set.range F).Finite := by
    have hb : (Set.univ.pi fun p : s × s =>
        (fun n : ℤ => (n : ℝ)) '' Set.Icc (-M p) (M p)).Finite :=
      Set.Finite.pi fun p => (Set.finite_Icc _ _).image _
    refine hb.subset ?_
    rintro _ ⟨g, rfl⟩ p _
    obtain ⟨n, hn⟩ := hint _ (hL g.val _ (hw p.1)) _ (hw p.2)
    have hbound : |F g p| ≤ (M p : ℝ) :=
      (D.abs_pairing_le hG g.property _ _ (D.slice_height _) (D.slice_height _)).trans
        (Int.le_ceil _)
    change F g p = n at hn
    rw [hn, ← Int.cast_abs, Int.cast_le] at hbound
    exact ⟨n, abs_le.mp hbound, hn.symm⟩
  apply finiteIndex_of_values _ F hf
  intro g h hF
  apply D.shear_of_pairings hG g.property h.property (hspan.trans hfull)
  exact fun x hx y hy => congrFun hF (⟨x, hx⟩, ⟨y, hy⟩)


/-- Killing the sphere reflection identifies the image of J with that of Z. -/
theorem image_le_cuspStab {K : Type*} [Group K] (f : G →* K)
    (hX : D.X ∈ G) (hJ : D.J ∈ G) (hσ : D.σ ∈ G) (hf : f ⟨D.σ, hσ⟩ = 1) :
    (Subgroup.closure ({⟨D.X, hX⟩, ⟨D.J, hJ⟩} : Set G)).map f ≤
      (D.cuspStab G).map f := by
  rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
  rintro _ (rfl | rfl)
  · exact ⟨⟨D.X, hX⟩, D.X_c, rfl⟩
  · refine ⟨⟨D.J, hJ⟩ * ⟨D.σ, hσ⟩, D.Z_c, ?_⟩
    rw [map_mul, hf, mul_one]

variable (L : Submodule ℤ D.V)
  (hL : VerticalOrbitLattice.CuspLattice D.B D.X D.J D.σ D.Z L)

include hL in
/-- The stabilizer in O⁺(L) of the line through the cusp fixes the cusp itself.
Integrality of the first two iterates of twice the cusp rules out contraction
in either direction. -/
theorem cuspStab_iff_line (he : D.e ∈ L) (hr : D.r ∈ L) (g : D.orthPlus L) :
    g ∈ D.cuspStab (D.orthPlus L) ↔ ∃ a : ℝ, g.val D.c = a • D.c := by
  constructor
  · exact fun h => ⟨1, h.trans (one_smul ℝ D.c).symm⟩
  rintro ⟨a, ha⟩
  have hc : (2 : ℝ) • D.c ∈ L := by
    simpa [r_eq] using L.sub_mem he hr
  have hint (k : D.orthPlus L) (t : ℝ) (ht : k.val D.c = t • D.c) :
      ∃ n : ℤ, 2 * t = n := by
    obtain ⟨n, hn⟩ := hL.integral _ ((k.property.2.1 _).mpr hc) _ he
    refine ⟨n, ?_⟩
    simpa [map_smul, ht, B_ce] using hn
  have hle (k : D.orthPlus L) (t : ℝ) (ht : k.val D.c = t • D.c) : 1 ≤ t := by
    have hge : 0 < D.B D.c (k.val D.e) := by
      rw [B_c]
      exact (k.property.2.2 _ (by rw [B_ee]; norm_num)).mpr (by norm_num [e, eHatR])
    have hisom := k.property.1 D.c D.e
    rw [ht, LinearMap.BilinForm.smul_left, B_ce] at hisom
    have hpos : 0 < t := pos_of_mul_pos_left (by rw [hisom]; norm_num) hge.le
    have ht2 : (k * k).val D.c = (t * t) • D.c := by
      change k.val (k.val D.c) = _
      rw [ht, map_smul, ht, smul_smul]
    obtain ⟨n, hn⟩ := hint (k * k) _ ht2
    have hn' : 0 < n := Int.cast_pos.mp (show (0 : ℝ) < n by rw [← hn]; positivity)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    obtain ⟨m, hm⟩ := hint k t ht
    have hm' : 1 < m := by
      have : (1 : ℝ) < m := by nlinarith
      exact_mod_cast this
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    linarith
  have ha1 := hle g a ha
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hi : (g⁻¹).val D.c = a⁻¹ • D.c := by
    change g.val.symm D.c = _
    apply g.val.symm_apply_eq.mpr
    rw [map_smul, ha, smul_smul, inv_mul_cancel₀ ha0.ne', one_smul]
  have ha' : a = 1 := le_antisymm ((one_le_inv₀ ha0).mp (hle g⁻¹ _ hi)) ha1
  change g.val D.c = D.c
  rw [ha, ha', one_smul]

/-- The group generated by the vertical X and J inside O⁺(L). -/
def verticalGroup : Subgroup (D.orthPlus L) :=
  Subgroup.closure {⟨D.X, D.X_mem_orthPlus L hL.preserves_X⟩,
    ⟨D.J, D.J_mem_orthPlus L hL.preserves_J⟩}

theorem verticalGroup_map :
    (D.verticalGroup L hL).map (D.orthPlus L).subtype = Subgroup.closure {D.X, D.J} := by
  rw [verticalGroup, MonoidHom.map_closure, Set.image_pair]
  rfl

/-- Lemma 10.1(b), for every full even integral vertical lattice containing e and r
and preserved by the generators. This includes both choices in Lemma 10.1(a). -/
theorem reflectionQuotient_virtuallyAbelian (he : D.e ∈ L) (hr : D.r ∈ L) :
    IsVirtuallyAbelian ((D.verticalGroup L hL).map (QuotientGroup.mk' (D.reflections L))) := by
  let f := QuotientGroup.mk' (D.reflections L)
  have hc := D.cuspStab_virtuallyAbelian (G := D.orthPlus L) (fun g => g.property.1)
    L he hr hL.full hL.integral (fun g x hx => (g.property.2.1 x).mpr hx)
  apply (hc.map f).of_le
  have hσ := D.σ_mem_orthPlus L hL.preserves_S
  apply D.image_le_cuspStab f _ _ hσ
  exact (QuotientGroup.eq_one_iff _).mpr (D.σ_mem_reflections L hr hσ)

/-- A non-virtually-abelian reflection quotient forces infinite index in O⁺(L).
Finite quotients are automatically virtually abelian. -/
theorem reflectionQuotient_index_eq_zero (he : D.e ∈ L) (hr : D.r ∈ L)
    (hn : ¬ IsVirtuallyAbelian (⊤ : Subgroup (D.orthPlus L ⧸ D.reflections L))) :
    (D.verticalGroup L hL).index = 0 := by
  refine index_eq_zero_of_virtuallyAbelian_map _
    (D.reflectionQuotient_virtuallyAbelian L hL he hr) ?_
  rwa [MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]

include hL in
theorem reflectionQuotient_relIndex_eq_zero (he : D.e ∈ L) (hr : D.r ∈ L)
    (hn : ¬ IsVirtuallyAbelian (⊤ : Subgroup (D.orthPlus L ⧸ D.reflections L))) :
    (Subgroup.closure {D.X, D.J}).relIndex (D.orthPlus L) = 0 := by
  rw [← D.verticalGroup_map L hL, Subgroup.relIndex, Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective (D.orthPlus L).subtype_injective]
  exact D.reflectionQuotient_index_eq_zero L hL he hr hn

end HGM.Lorentzian.VerticalRealization.Data
