import Mathlib.LinearAlgebra.Reflection
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.List.Induction
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Generation of orthogonal groups by anisotropic reflections

A purely algebraic Cartan–Dieudonné argument, valid in particular over `ℂ`.
-/

noncomputable section
universe u v
namespace HGM.OrthogonalGeneration
open LinearMap (BilinForm)

variable {K : Type v} [Field K] [CharZero K]
variable {V : Type u} [AddCommGroup V] [Module K V]

/-- Reflection in the hyperplane perpendicular to an anisotropic vector. -/
def reflectionEquiv (B : BilinForm K V) (u : V) (hu : B u u ≠ 0) : V ≃ₗ[K] V :=
  Module.reflection (x := u) (f := (2 / B u u) • B u)
    (by simp only [LinearMap.smul_apply, smul_eq_mul]; field_simp)

@[simp] theorem reflectionEquiv_apply (B : BilinForm K V) (u : V) (hu : B u u ≠ 0) (x : V) :
    reflectionEquiv B u hu x = x - ((2 / B u u) * B u x) • u := rfl

@[simp] theorem reflectionEquiv_inv (B : BilinForm K V) (u : V) (hu : B u u ≠ 0) :
    (reflectionEquiv B u hu)⁻¹ = reflectionEquiv B u hu := rfl

@[simp] theorem reflectionEquiv_self (B : BilinForm K V) (u : V) (hu : B u u ≠ 0) :
    reflectionEquiv B u hu u = -u := Module.reflection_apply_self _

/-- Preservation of the symmetric bilinear form. -/
def Isometry (B : BilinForm K V) (g : V ≃ₗ[K] V) : Prop := ∀ x y, B (g x) (g y) = B x y

omit [CharZero K] in
theorem isometry_mul (B : BilinForm K V) {g h : V ≃ₗ[K] V}
    (hg : Isometry B g) (hh : Isometry B h) : Isometry B (g * h) := by
  intro x y
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hg, hh]

theorem reflectionEquiv_isometry (B : BilinForm K V) (hB : B.IsSymm)
    (u : V) (hu : B u u ≠ 0) : Isometry B (reflectionEquiv B u hu) := by
  intro x y
  simp only [reflectionEquiv_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [hB.eq x u]
  field_simp
  ring

/-- Conjugation transports a reflecting direction. -/
theorem reflectionEquiv_conjugate (B : BilinForm K V) (_hB : B.IsSymm)
    (g : V ≃ₗ[K] V) (hg : Isometry B g) (u : V) (hu : B u u ≠ 0) :
    g * reflectionEquiv B u hu * g⁻¹ =
      reflectionEquiv B (g u) (by rw [hg]; exact hu) := by
  ext x
  change g (reflectionEquiv B u hu (g.symm x)) = _
  have hp : B (g u) x = B u (g.symm x) := by simpa using hg u (g.symm x)
  have hnorm : B (g u) (g u) = B u u := hg u u
  simp only [reflectionEquiv_apply, map_sub, map_smul, g.apply_symm_apply, hnorm, hp]

/-- An isometry can send two anisotropic vectors of equal norm to one
another using at most two reflections. -/
theorem exists_send (B : BilinForm K V) (hB : B.IsSymm)
    (H : Subgroup (V ≃ₗ[K] V))
    (hH : ∀ u (hu : B u u ≠ 0), reflectionEquiv B u hu ∈ H)
    (x y : V) (hx : B x x ≠ 0) (hxy : B y y = B x x) :
    ∃ c ∈ H, Isometry B c ∧ c y = x := by
  by_cases hm : B (y - x) (y - x) = 0
  · have hp : B (y + x) (y + x) ≠ 0 := by
      simp only [map_sub, LinearMap.sub_apply, hB.eq y x, hxy] at hm
      simp only [map_add, LinearMap.add_apply, hB.eq y x, hxy]
      intro he
      apply hx
      linear_combination (1 / 4 : K) * hm + (1 / 4 : K) * he
    let r := reflectionEquiv B (y + x) hp
    have hry : r y = -x := by
      have hc : (2 / B (y + x) (y + x)) * B (y + x) y = 1 := by
        rw [div_mul_eq_mul_div]
        apply (div_eq_one_iff_eq hp).mpr
        simp only [map_add, LinearMap.add_apply]
        rw [hB.eq x y, hxy]
        ring
      simp only [r, reflectionEquiv_apply, hc, one_smul]
      abel
    refine ⟨reflectionEquiv B x hx * r, H.mul_mem (hH _ _) (hH _ _),
      isometry_mul B (reflectionEquiv_isometry B hB _ _) (reflectionEquiv_isometry B hB _ _), ?_⟩
    rw [LinearEquiv.mul_apply, hry, map_neg, reflectionEquiv_self, neg_neg]
  · have hc : (2 / B (y - x) (y - x)) * B (y - x) y = 1 := by
      rw [div_mul_eq_mul_div]
      apply (div_eq_one_iff_eq hm).mpr
      simp only [map_sub, LinearMap.sub_apply]
      rw [hB.eq x y, hxy]
      ring
    refine ⟨reflectionEquiv B (y - x) hm, hH _ _, reflectionEquiv_isometry B hB _ _, ?_⟩
    simp only [reflectionEquiv_apply, hc, one_smul]
    abel

/-- Nondegeneracy and symmetry provide an anisotropic direction. -/
theorem exists_anisotropic (B : BilinForm K V) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    [Nontrivial V] : ∃ x, B x x ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨y, hy⟩ : ∃ y, B x y ≠ 0 := by
    by_contra! h
    exact hx (hnd.1 x h)
  by_cases hxx : B x x = 0
  · by_cases hyy : B y y = 0
    · refine ⟨x + y, ?_⟩
      simp only [map_add, LinearMap.add_apply, hxx, hyy, hB.eq y x, zero_add, add_zero]
      simpa only [two_mul] using mul_ne_zero (by norm_num : (2 : K) ≠ 0) hy
    · exact ⟨y, hyy⟩
  · exact ⟨x, hxx⟩

/-- Extension by the identity on a chosen complementary subspace. -/
def extendEquiv {U W : Submodule K V} (hUW : IsCompl U W) (g : U ≃ₗ[K] U) : V ≃ₗ[K] V :=
  let e := U.prodEquivOfIsCompl W hUW
  (e.symm.trans (g.prodCongr (LinearEquiv.refl K W))).trans e

omit [CharZero K] in
@[simp] theorem extendEquiv_apply_add {U W : Submodule K V} (hUW : IsCompl U W)
    (g : U ≃ₗ[K] U) (u : U) (w : W) :
    extendEquiv hUW g ((u : V) + w) = (g u : V) + w := by
  let e := U.prodEquivOfIsCompl W hUW
  change e ((g.prodCongr (LinearEquiv.refl K W)) (e.symm (e (u, w)))) = _
  rw [e.symm_apply_apply]
  rfl

/-- Extension is a group homomorphism. -/
def extendHom {U W : Submodule K V} (hUW : IsCompl U W) : (U ≃ₗ[K] U) →* (V ≃ₗ[K] V) where
  toFun := extendEquiv hUW
  map_one' := by
    ext x
    obtain ⟨⟨u,w⟩, rfl⟩ := (U.prodEquivOfIsCompl W hUW).surjective x
    exact extendEquiv_apply_add hUW 1 u w
  map_mul' g h := by
    ext x
    obtain ⟨⟨u,w⟩, rfl⟩ := (U.prodEquivOfIsCompl W hUW).surjective x
    change extendEquiv hUW (g*h) ((u : V)+w) = extendEquiv hUW g (extendEquiv hUW h ((u : V)+w))
    rw [extendEquiv_apply_add, extendEquiv_apply_add, extendEquiv_apply_add]
    rfl

/-- The perpendicular hyperplane of an anisotropic direction. -/
def perp (B : BilinForm K V) (x : V) : Submodule K V := B.orthogonal (K ∙ x)

omit [CharZero K] in
@[simp] theorem mem_perp (B : BilinForm K V) (x y : V) :
    y ∈ perp B x ↔ B x y = 0 := by
  constructor
  · intro h
    exact h x (Submodule.mem_span_singleton_self x)
  · intro h z hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    change B (a • x) y = 0
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h, mul_zero]

/-- Restriction of an isometry fixing `x` to its perpendicular hyperplane. -/
def restrictEquiv (B : BilinForm K V) (x : V) (g : V ≃ₗ[K] V)
    (hg : Isometry B g) (hfix : g x = x) : perp B x ≃ₗ[K] perp B x where
  toFun u := ⟨g u, (mem_perp B x _).mpr (by
    have he := hg x (u : V)
    rw [hfix] at he
    exact he.trans ((mem_perp B x u).mp u.property))⟩
  invFun u := ⟨g.symm u, (mem_perp B x _).mpr (by
    have he := hg x (g.symm u)
    rw [hfix, g.apply_symm_apply] at he
    exact he.symm.trans ((mem_perp B x u).mp u.property))⟩
  left_inv u := Subtype.ext (g.symm_apply_apply u)
  right_inv u := Subtype.ext (g.apply_symm_apply u)
  map_add' u w := Subtype.ext (g.map_add u w)
  map_smul' a u := Subtype.ext (g.map_smul a u)

omit [CharZero K] in
/-- Extending the restricted isometry recovers the original isometry. -/
theorem extend_restrict (B : BilinForm K V) (x : V) (hx : B x x ≠ 0)
    (g : V ≃ₗ[K] V) (hg : Isometry B g) (hfix : g x = x) :
    extendEquiv (BilinForm.isCompl_span_singleton_orthogonal (B := B) hx).symm (restrictEquiv B x g hg hfix) = g := by
  ext v
  obtain ⟨⟨u,w⟩, rfl⟩ :=
    ((perp B x).prodEquivOfIsCompl (K ∙ x) (BilinForm.isCompl_span_singleton_orthogonal (B := B) hx).symm).surjective v
  change extendEquiv _ _ ((u : V) + w) = g ((u : V) + w)
  rw [extendEquiv_apply_add, g.map_add]
  change g u + (w : V) = g u + g w
  congr 1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp w.property
  rw [← ha, g.map_smul, hfix]

/-- Reflections in the perpendicular hyperplane extend to the same
reflections in the ambient space. -/
theorem extend_reflection (B : BilinForm K V) (hB : B.IsSymm)
    (x : V) (hx : B x x ≠ 0) (u : perp B x) (hu : B u u ≠ 0) :
    extendEquiv (BilinForm.isCompl_span_singleton_orthogonal (B := B) hx).symm
      (reflectionEquiv (B.restrict (perp B x)) u hu) = reflectionEquiv B u hu := by
  ext v
  obtain ⟨⟨z,w⟩, rfl⟩ :=
    ((perp B x).prodEquivOfIsCompl (K ∙ x) (BilinForm.isCompl_span_singleton_orthogonal (B := B) hx).symm).surjective v
  change extendEquiv _ _ ((z : V) + w) = reflectionEquiv B u hu ((z : V) + w)
  rw [extendEquiv_apply_add]
  have huw : B u w = 0 := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp w.property
    rw [← ha, map_smul, smul_eq_mul, hB.eq (u : V) x, (mem_perp B x u).mp u.property, mul_zero]
  change (z : V) - ((2 / B u u) * B u z) • (u : V) + (w : V) =
    (z : V) + w - ((2 / B u u) * B u ((z : V) + w)) • (u : V)
  rw [map_add, huw, add_zero]
  module

private theorem generation_aux (n : ℕ) :
    ∀ (E : Type u) [AddCommGroup E] [Module K E] [FiniteDimensional K E],
      Module.finrank K E = n → ∀ (B : BilinForm K E) (_hB : B.IsSymm) (_hnd : B.Nondegenerate)
      (H : Subgroup (E ≃ₗ[K] E)),
      (∀ u (hu : B u u ≠ 0), reflectionEquiv B u hu ∈ H) →
      ∀ (g : E ≃ₗ[K] E), Isometry B g → g ∈ H := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ _ hn B hB hnd H hH g hg
    by_cases hgid : g = 1
    · simp [hgid, H.one_mem]
    obtain ⟨z, hz⟩ : ∃ z, g z ≠ z := by
      by_contra! h
      apply hgid
      ext z
      exact h z
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    letI : Nontrivial E := ⟨⟨z, 0, hz0⟩⟩
    obtain ⟨x, hx⟩ := exists_anisotropic B hB hnd
    obtain ⟨c, hc, hciso, hcfix⟩ := exists_send B hB H hH x (g x) hx (hg x x)
    let k := c * g
    have hkiso : Isometry B k := isometry_mul B hciso hg
    have hkfix : k x = x := hcfix
    let U := perp B x
    have hcompl : IsCompl U (K ∙ x) := (BilinForm.isCompl_span_singleton_orthogonal (B := B) hx).symm
    have hUne : U ≠ ⊤ := by
      intro he
      have hxm : x ∈ U := by rw [he]; exact Submodule.mem_top
      exact hx ((mem_perp B x x).mp hxm)
    have hdim : Module.finrank K U < n := by
      rw [← hn]
      simpa only [finrank_top] using
        (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hUne))
    let HU : Subgroup (U ≃ₗ[K] U) := H.comap (extendHom hcompl)
    have hHU : ∀ u (hu : (B.restrict U) u u ≠ 0),
        reflectionEquiv (B.restrict U) u hu ∈ HU := by
      intro u hu
      change extendEquiv hcompl (reflectionEquiv (B.restrict U) u hu) ∈ H
      rw [extend_reflection B hB x hx u hu]
      exact hH u hu
    have hndU : (B.restrict U).Nondegenerate :=
      B.restrict_nondegenerate_orthogonal_spanSingleton hnd hB.isRefl hx
    have hkU := ih (Module.finrank K U) hdim U rfl (B.restrict U) (hB.restrict U) hndU
      HU hHU (restrictEquiv B x k hkiso hkfix) (fun u w => hkiso u w)
    have hkH : k ∈ H := by
      change extendEquiv hcompl (restrictEquiv B x k hkiso hkfix) ∈ H at hkU
      rwa [extend_restrict B x hx k hkiso hkfix] at hkU
    have hmem := H.mul_mem (H.inv_mem hc) hkH
    simpa only [k, inv_mul_cancel_left] using hmem

/-- **Cartan–Dieudonné generation**: any subgroup containing every
anisotropic reflection contains every isometry of a nondegenerate symmetric form. -/
theorem isometry_mem_of_reflections [FiniteDimensional K V]
    (B : BilinForm K V) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (H : Subgroup (V ≃ₗ[K] V))
    (hH : ∀ u (hu : B u u ≠ 0), reflectionEquiv B u hu ∈ H)
    (g : V ≃ₗ[K] V) (hg : Isometry B g) : g ∈ H :=
  generation_aux (Module.finrank K V) V rfl B hB hnd H hH g hg

/-- The orthogonal group as a subgroup of linear automorphisms. -/
def orthogonalGroup (B : BilinForm K V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | Isometry B g}
  one_mem' := by intro x y; rfl
  mul_mem' := isometry_mul B
  inv_mem' := by
    intro g hg x y
    have h := hg (g.symm x) (g.symm y)
    simpa using h.symm

/-- The subgroup generated by all anisotropic reflections. -/
def reflectionGroup (B : BilinForm K V) : Subgroup (V ≃ₗ[K] V) :=
  Subgroup.closure {g | ∃ (u : V) (hu : B u u ≠ 0), g = reflectionEquiv B u hu}

/-- The finite-dimensional orthogonal group is generated by anisotropic reflections. -/
theorem orthogonalGroup_eq_reflectionGroup [FiniteDimensional K V]
    (B : BilinForm K V) (hB : B.IsSymm) (hnd : B.Nondegenerate) :
    orthogonalGroup B = reflectionGroup B := by
  apply le_antisymm
  · intro g hg
    exact isometry_mem_of_reflections B hB hnd (reflectionGroup B)
      (fun u hu => Subgroup.subset_closure ⟨u, hu, rfl⟩) g hg
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨u, hu, rfl⟩
    exact reflectionEquiv_isometry B hB u hu

omit [CharZero K] in
/-- Determinants of automorphisms multiply in their composition order. -/
@[simp] theorem det_mul (g h : V ≃ₗ[K] V) :
    LinearMap.det (g * h).toLinearMap = LinearMap.det g.toLinearMap * LinearMap.det h.toLinearMap :=
  LinearMap.det_comp _ _

omit [CharZero K] in
@[simp] theorem det_one : LinearMap.det (1 : V ≃ₗ[K] V).toLinearMap = 1 := LinearMap.det_id

/-- An anisotropic reflection has determinant minus one. -/
theorem reflectionEquiv_det [FiniteDimensional K V] (B : BilinForm K V)
    (u : V) (hu : B u u ≠ 0) : LinearMap.det (reflectionEquiv B u hu).toLinearMap = -1 := by
  let U := perp B u
  let W := K ∙ u
  let hc : IsCompl U W := (BilinForm.isCompl_span_singleton_orthogonal (B := B) hu).symm
  let e := U.prodEquivOfIsCompl W hc
  let f : Module.End K (U × W) := LinearMap.prodMap LinearMap.id ((-1 : K) • LinearMap.id)
  have he : (reflectionEquiv B u hu).toLinearMap =
      e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap := by
    ext v
    obtain ⟨⟨z,w⟩, rfl⟩ := e.surjective v
    change reflectionEquiv B u hu ((z : V) + w) =
      e (f (e.symm (e (z,w))))
    rw [e.symm_apply_apply]
    have hz : reflectionEquiv B u hu z = z := by
      rw [reflectionEquiv_apply, (mem_perp B u z).mp z.property, mul_zero, zero_smul, sub_zero]
    have hw : reflectionEquiv B u hu w = -w := by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp w.property
      rw [← ha, map_smul, reflectionEquiv_self, smul_neg]
    rw [map_add, hz, hw]
    change (z : V) + -(w : V) = (z : V) + (-1 : K) • (w : V)
    rw [neg_one_smul]
  rw [he, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id,
    LinearMap.det_smul, LinearMap.det_id, one_mul, mul_one]
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  rw [show Module.finrank K W = 1 from finrank_span_singleton hu0, pow_one]

/-- A convenient type of reflecting directions, including anisotropy evidence. -/
abbrev Direction (B : BilinForm K V) := {u : V // B u u ≠ 0}

def reflect (B : BilinForm K V) (u : Direction B) : V ≃ₗ[K] V :=
  reflectionEquiv B u.val u.property

/-- Every orthogonal automorphism is a finite product of anisotropic reflections. -/
theorem exists_reflection_list [FiniteDimensional K V] (B : BilinForm K V)
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (g : V ≃ₗ[K] V) (hg : Isometry B g) :
    ∃ l : List (Direction B), (l.map (reflect B)).prod = g := by
  have hm : g ∈ reflectionGroup B := by
    rw [← orthogonalGroup_eq_reflectionGroup B hB hnd]
    exact hg
  clear hg
  induction hm using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨u, hu, rfl⟩ := hg
    exact ⟨[⟨u, hu⟩], by simp [reflect]⟩
  | one => exact ⟨[], rfl⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨l, rfl⟩ := ihg
    obtain ⟨m, rfl⟩ := ihh
    exact ⟨l ++ m, by rw [List.map_append, List.prod_append]⟩
  | inv g _ ih =>
    obtain ⟨l, rfl⟩ := ih
    refine ⟨l.reverse, ?_⟩
    simp only [List.prod_inv_reverse, List.map_reverse, List.map_map, Function.comp_def, reflect, reflectionEquiv_inv]
    rfl

/-- The determinant records the parity of a reflection factorization. -/
theorem reflection_list_det [FiniteDimensional K V] (B : BilinForm K V)
    (l : List (Direction B)) :
    LinearMap.det (l.map (reflect B)).prod.toLinearMap = (-1 : K) ^ l.length := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, det_mul]
    rw [reflect, reflectionEquiv_det, ih, pow_succ]
    ring

private theorem even_reflection_list_mem (B : BilinForm K V)
    (H : Subgroup (V ≃ₗ[K] V))
    (hH : ∀ (u v : Direction B), reflect B u * reflect B v ∈ H)
    (l : List (Direction B)) (heven : Even l.length) : (l.map (reflect B)).prod ∈ H := by
  induction l using List.twoStepInduction with
  | nil => exact H.one_mem
  | singleton u =>
    obtain ⟨n, hn⟩ := heven
    simp only [List.length_singleton] at hn
    omega
  | cons_cons u v l ih _ =>
    have hl : Even l.length := by
      obtain ⟨n, hn⟩ := heven
      simp only [List.length_cons] at hn
      refine ⟨n - 1, ?_⟩
      omega
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc]
    exact H.mul_mem (hH u v) (ih hl)

/-- The special orthogonal group is generated by products of two
anisotropic reflections. No connectedness or Lie-algebra generation is assumed. -/
theorem isometry_mem_of_reflection_pairs [FiniteDimensional K V]
    (B : BilinForm K V) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (H : Subgroup (V ≃ₗ[K] V))
    (hH : ∀ u (hu : B u u ≠ 0) v (hv : B v v ≠ 0),
      reflectionEquiv B u hu * reflectionEquiv B v hv ∈ H)
    (g : V ≃ₗ[K] V) (hg : Isometry B g) (hdet : LinearMap.det g.toLinearMap = 1) : g ∈ H := by
  obtain ⟨l, rfl⟩ := exists_reflection_list B hB hnd g hg
  rw [reflection_list_det] at hdet
  have heven : Even l.length :=
    (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : K) ≠ 1)).mp hdet
  exact even_reflection_list_mem B H (fun u v => hH u.val u.property v.val v.property) l heven

/-- The determinant-one orthogonal group. -/
def specialOrthogonalGroup (B : BilinForm K V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | Isometry B g ∧ LinearMap.det g.toLinearMap = 1}
  one_mem' := ⟨by intro x y; rfl, det_one⟩
  mul_mem' := by
    intro g h hg hh
    exact ⟨isometry_mul B hg.1 hh.1, by rw [det_mul, hg.2, hh.2, mul_one]⟩
  inv_mem' := by
    intro g hg
    refine ⟨?_, ?_⟩
    · intro x y
      have h := hg.1 (g.symm x) (g.symm y)
      simpa using h.symm
    · have hd := det_mul (g⁻¹) g
      rw [inv_mul_cancel, det_one, hg.2, mul_one] at hd
      exact hd.symm

/-- The subgroup generated by pairs of anisotropic reflections. -/
def pairReflectionGroup (B : BilinForm K V) : Subgroup (V ≃ₗ[K] V) :=
  Subgroup.closure {g | ∃ (u v : Direction B), g = reflect B u * reflect B v}

theorem specialOrthogonalGroup_eq_pairReflectionGroup [FiniteDimensional K V]
    (B : BilinForm K V) (hB : B.IsSymm) (hnd : B.Nondegenerate) :
    specialOrthogonalGroup B = pairReflectionGroup B := by
  apply le_antisymm
  · intro g hg
    exact isometry_mem_of_reflection_pairs B hB hnd (pairReflectionGroup B)
      (fun u hu v hv => Subgroup.subset_closure ⟨⟨u,hu⟩, ⟨v,hv⟩, rfl⟩) g hg.1 hg.2
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨u, v, rfl⟩
    refine ⟨isometry_mul B (reflectionEquiv_isometry B hB _ _) (reflectionEquiv_isometry B hB _ _), ?_⟩
    simp only [det_mul, reflect, reflectionEquiv_det, neg_one_mul, neg_neg]

end HGM.OrthogonalGeneration
