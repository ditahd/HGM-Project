import HGM.Lorentzian.RationalCore.EuclideanDefs
import HGM.Lorentzian.IntrinsicADE.ModelCoxeterStar

/-!
# Rational ambient coordinates for Theorem 8.2

Equations (8.2)–(8.4) use the normalized inner product on the companion
coordinates. The Euclidean embedding preserves this form and intertwines
both generators, hence identifies the two rational spans of the integer orbit.
-/

noncomputable section

namespace HGM.Lorentzian.RationalCore.Ambient

open McKeeSmyth
open scoped Polynomial

variable {P Q : ℤ[X]} (D : InterlacingData P Q) (b : Bool) (a : E D)
  (G : LinearMap.BilinForm ℚ (E D))

abbrev Space := ℚ × E D × ℚ

/-- Equation (8.2) with middle pairing `G`. -/
def form : LinearMap.BilinForm ℚ (Space D) :=
  LinearMap.mk₂ ℚ (fun x y => (x.1 * y.2.2 + x.2.2 * y.1) / 2 - G x.2.1 y.2.1)
    (by intros; simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      smul_eq_mul]; ring)
    (by intros; simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (by intros; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

theorem form_apply (x y : Space D) :
    form D G x y = (x.1 * y.2.2 + x.2.2 * y.1) / 2 - G x.2.1 y.2.1 := rfl

def e : Space D := (2, 0, 1)

def β : E D := a + R D b a

/-- The rational screw motion of (8.4). -/
def X : Space D ≃ₗ[ℚ] Space D :=
  let r := R D b
  let v := β D b a
  { toFun := fun x => (x.1 + 2 * G v (r x.2.1) + G v v * x.2.2, r x.2.1 + x.2.2 • v, x.2.2)
    invFun := fun x => (x.1 - 2 * G v x.2.1 + G v v * x.2.2, r.symm (x.2.1 - x.2.2 • v), x.2.2)
    left_inv := by
      rintro ⟨s, u, t⟩
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · simp only [map_add, map_smul, smul_eq_mul]; ring
      · simp
    right_inv := by
      rintro ⟨s, u, t⟩
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · simp only [LinearEquiv.apply_symm_apply, map_sub, map_smul, smul_eq_mul]; ring
      · simp
    map_add' := by
      rintro ⟨s, u, t⟩ ⟨s', u', t'⟩
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      · change r (u + u') + (t + t') • v = (r u + t • v) + (r u' + t' • v)
        rw [map_add, add_smul]; abel
    map_smul' := by
      rintro c ⟨s, u, t⟩
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_eq_mul]; ring
      · change r (c • u) + (c * t) • v = c • (r u + t • v)
        rw [map_smul, smul_add, smul_smul] }

/-- The involution of (8.4). -/
def J : Space D ≃ₗ[ℚ] Space D where
  toFun x := (2 * x.2.2, -x.2.1, x.1 / 2)
  invFun x := (2 * x.2.2, -x.2.1, x.1 / 2)
  left_inv x := by rcases x with ⟨s, u, t⟩; exact Prod.ext (by ring) (Prod.ext (neg_neg u) (by ring))
  right_inv x := by rcases x with ⟨s, u, t⟩; exact Prod.ext (by ring) (Prod.ext (neg_neg u) (by ring))
  map_add' x y := by refine Prod.ext (by simp; ring) (Prod.ext (by simp; abel) (by simp; ring))
  map_smul' c x := by refine Prod.ext (by simp; ring) (Prod.ext (by simp) (by simp; ring))

/-- The rational cyclic subspace of the companion-core ambient model. -/
def orbit : Submodule ℚ (Space D) :=
  Submodule.span ℚ (Set.range fun k : ℤ => (X D b a G ^ k) (e D))

variable {D b a G} (C : Euclidean D b a G)

/-- Extend the Euclidean embedding by scalar inclusion on both outer coordinates. -/
def emb : Space D →ₗ[ℚ] HatR D.m where
  toFun x := ((x.1 : ℝ), C.emb x.2.1, (x.2.2 : ℝ))
  map_add' x y := by simp
  map_smul' c x := by simp [Rat.smul_def]

theorem emb_injective : Function.Injective (emb C) := by
  rintro ⟨s, u, t⟩ ⟨s', u', t'⟩ h
  simpa only [emb, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq,
    Rat.cast_inj, C.injective.eq_iff] using h

theorem pairing (x y : Space D) :
    Q2R D.m (emb C x) (emb C y) = (form D G x y : ℝ) := by
  simp only [Q2R_apply, form_apply, emb, LinearMap.coe_mk, AddHom.coe_mk, C.pairing]
  push_cast
  ring

theorem map_e : emb C (e D) = eHatR D.m := by simp [emb, e, eHatR]

theorem map_J (x : Space D) : emb C (J D x) = JHatR D.m (emb C x) := by
  simp [emb, J, JHatR]

theorem map_X (x : Space D) :
    emb C (X D b a G x) = XHatR C.R C.hR (C.emb a + C.R (C.emb a)) (emb C x) := by
  have hr (u : E D) : C.emb (R D b u) = C.R (C.emb u) := by
    rw [R_apply, map_neg, C.map₀, neg_neg]
  have hβ : C.emb (β D b a) = C.emb a + C.R (C.emb a) := by rw [β, map_add, hr]
  rw [← hβ]
  simp only [emb, X, XHatR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    map_add, map_smul, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, ← hr, C.pairing,
    Rat.cast_smul_eq_qsmul]

include C in
theorem X_isom (x y : Space D) :
    form D G (X D b a G x) (X D b a G y) = form D G x y := by
  apply Rat.cast_injective (α := ℝ)
  rw [← pairing C, ← pairing C, map_X, map_X, XHatR_isom]

include C in
theorem J_isom (x y : Space D) : form D G (J D x) (J D y) = form D G x y := by
  apply Rat.cast_injective (α := ℝ)
  rw [← pairing C, ← pairing C, map_J, map_J, JHatR_isom]

theorem map_X_zpow (k : ℤ) (x : Space D) :
    emb C ((X D b a G ^ k) x) =
      (XHatR C.R C.hR (C.emb a + C.R (C.emb a)) ^ k) (emb C x) := by
  let Y := XHatR C.R C.hR (C.emb a + C.R (C.emb a))
  have hi (v : Space D) : emb C ((X D b a G)⁻¹ v) = Y⁻¹ (emb C v) := by
    apply Y.injective
    change Y (emb C ((X D b a G).symm v)) = Y (Y.symm (emb C v))
    rw [← map_X C, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one,
      LinearEquiv.mul_apply, LinearEquiv.mul_apply, map_X, ih]
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, zpow_add,
      zpow_neg_one, zpow_neg_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hi, ih]

theorem map_orbit :
    (orbit D b a G).map (emb C) = Submodule.span ℚ (Set.range fun k : ℤ =>
      (XHatR C.R C.hR (C.emb a + C.R (C.emb a)) ^ k) (eHatR D.m)) := by
  rw [orbit, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext k
  simp only [Function.comp_apply, map_X_zpow, map_e]

/-- The embedded rational orbit is precisely the rational span used in the
Euclidean realization. -/
def orbitEquiv :
    orbit D b a G ≃ₗ[ℚ] Submodule.span ℚ (Set.range fun k : ℤ =>
      (XHatR C.R C.hR (C.emb a + C.R (C.emb a)) ^ k) (eHatR D.m)) :=
  (Submodule.equivMapOfInjective (emb C) (emb_injective C) (orbit D b a G)).trans
    (LinearEquiv.ofEq _ _ (map_orbit C))

@[simp] theorem orbitEquiv_apply (x : orbit D b a G) :
    (orbitEquiv C x : HatR D.m) = emb C x := rfl

end HGM.Lorentzian.RationalCore.Ambient
