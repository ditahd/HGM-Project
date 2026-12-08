import HGM.Core.Model.CompanionThinness
import HGM.Core.Model.MeyerThinness
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Module.Rat
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.RingTheory.Flat.Localization

/-! # Full rank-(d - 2) Eichler parabolic subgroup in companion coordinates

Proposition 6.5(b) (`prop:ambient-obstructions`) uses the coefficient lattice
and the seed `(g-f)/g(1)`. The companion seed is `f-g`. With the lattice fixed,
the paper form is `g(1)^2` times the companion form. This changes individual
Eichler transformations, as `eichler_scale` shows.

`companion_eichler_parabolic` retains the original companion normalization.
`paper_eichler_parabolic` uses the paper normalization on the same lattice,
for any admissible choice of isotropic direction and clearing denominator.
The image has rank `d - 2` and the kernel consists of parameters parallel
to the direction. The proofs require no primitivity assumption.
-/

noncomputable section

open LinearMap (BilinForm)
open LinearMap Polynomial HGM HGM.CompanionCoordinates

namespace HGM.Core.CompanionEichlerRank

section LatticeRank

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

private theorem lattice_finrank (L : Submodule ℤ W) (hfg : L.FG)
    (hspan : Submodule.span ℚ (L : Set W) = ⊤) :
    Module.finrank ℤ L = Module.finrank ℚ W := by
  letI : IsAddTorsionFree W := IsAddTorsionFree.of_module_rat W
  letI : Module.Finite ℤ L := Module.Finite.of_fg hfg
  letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have h := L.finrank_span_eq_finrank (A := ℚ)
  rw [hspan, finrank_top] at h
  exact h.symm

private def latticeEquivZn (L : Submodule ℤ W) (hfg : L.FG)
    (hspan : Submodule.span ℚ (L : Set W) = ⊤) :
    L ≃+ (Fin (Module.finrank ℚ W) → ℤ) := by
  letI : IsAddTorsionFree W := IsAddTorsionFree.of_module_rat W
  letI : Module.Finite ℤ L := Module.Finite.of_fg hfg
  exact (Module.finBasisOfFinrankEq ℤ L (lattice_finrank L hfg hspan)).equivFun.toAddEquiv

end LatticeRank

section AbstractEichler

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Complement to the isotropic line `ℚ u` inside `(Q u).ker`: the `(d - 2)`-dimensional
slice `(Q u).ker ⊓ (Q x).ker` orthogonal to both `u` and a nonorthogonal witness `x`. -/
def slice (Q : BilinForm ℚ V) (u x : V) : Submodule ℚ V :=
  (Q u).ker ⊓ (Q x).ker

theorem slice_finrank [FiniteDimensional ℚ V] (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (u x : V) (hu : Q u u = 0) (hx : Q x u ≠ 0) :
    Module.finrank ℚ (slice Q u x) = Module.finrank ℚ V - 2 := by
  let f := (Q u).prod (Q x)
  have he : Q u x = Q x u := hQ.eq _ _
  have hs : Function.Surjective f := by
    rintro ⟨a, b⟩
    refine ⟨(a / Q x u) • x + ((b - (a / Q x u) * Q x x) / Q x u) • u, ?_⟩
    apply Prod.ext
    · change Q u _ = a
      simp only [map_add, map_smul, smul_eq_mul, hu, he, mul_zero, add_zero]
      field_simp
    · change Q x _ = b
      simp only [map_add, map_smul, smul_eq_mul]
      (field_simp; ring)
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hr
  have hk : f.ker = slice Q u x := LinearMap.ker_prod _ _
  rw [hk] at hr
  have hh : Module.finrank ℚ (ℚ × ℚ) = 2 := by simp
  rw [hh] at hr
  omega

/-- The integral perpendicular parameter lattice `(Q u).ker ∩ Λ` before scaling by `2 m²`. -/
def perpZ (Q : BilinForm ℚ V) (Λ : Submodule ℤ V) (u : V) : Submodule ℤ V :=
  Λ ⊓ ((Q u).ker.restrictScalars ℤ)

/-- Denominator-clearing factor `2 m²`. -/
abbrev eichlerDenom (m : ℤ) : ℚ := ((2 * m ^ 2 : ℤ) : ℚ)

theorem eichlerDenom_ne_zero {m : ℤ} (hm : m ≠ 0) : eichlerDenom m ≠ 0 :=
  Int.cast_ne_zero.mpr (mul_ne_zero (by decide) (pow_ne_zero _ hm))

/-- Pointwise dependence on the normalization of the form and both vectors. -/
theorem eichler_scale (Q : BilinForm ℚ V) (t a b : ℚ) (u w x : V) :
    eichler (t • Q) (a • u) (b • w) x =
      eichler Q u ((t * a * b) • w) x := by
  simp only [eichler, LinearMap.smul_apply, BilinForm.smul_left,
    BilinForm.smul_right, smul_eq_mul]
  module

/-- Group homomorphism from `Multiplicative (perpZ Q Λ u)` into `integralFormGroup Q Λ`
sending `w` to the Eichler transvection `E_{u, 2m²w}`. -/
def eichlerAction (Q : BilinForm ℚ V) (hs : Q.IsSymm) (Λ : Submodule ℤ V)
    (u : V) (hmemb : u ∈ Λ) (hi : Q u u = 0)
    (m : ℤ) (hint : ∀ a ∈ Λ, ∀ b ∈ Λ, ∃ z : ℤ, (m : ℚ) * Q a b = z) :
    Multiplicative (perpZ Q Λ u) →* HGM.integralFormGroup Q Λ where
  toFun w := ⟨eichlerLinearEquiv Q hs u (eichlerDenom m • w.toAdd.val) hi
    (by have hw : Q u w.toAdd.val = 0 := w.toAdd.property.2; simp [hw]),
    eichler_mem_integralFormGroup Q hs Λ m hint u w.toAdd.val hmemb
      w.toAdd.property.1 hi w.toAdd.property.2⟩
  map_one' := by
    apply Subtype.ext
    ext x
    change eichler Q u (eichlerDenom m • (0 : V)) x = x
    simp
  map_mul' w w' := by
    apply Subtype.ext
    ext x
    have hw : Q u w.toAdd.val = 0 := w.toAdd.property.2
    have hw' : Q u w'.toAdd.val = 0 := w'.toAdd.property.2
    change eichler Q u (eichlerDenom m • (w.toAdd.val + w'.toAdd.val)) x =
      eichler Q u _ (eichler Q u _ x)
    rw [eichler_add Q hs u _ _ x hi (by simp [hw]) (by simp [hw']), smul_add]

theorem eichlerAction_fixes_u (Q : BilinForm ℚ V) (hs : Q.IsSymm) (Λ : Submodule ℤ V)
    (u : V) (hmemb : u ∈ Λ) (hi : Q u u = 0)
    (m : ℤ) (hint : ∀ a ∈ Λ, ∀ b ∈ Λ, ∃ z : ℤ, (m : ℚ) * Q a b = z)
    (w : Multiplicative (perpZ Q Λ u)) :
    (eichlerAction Q hs Λ u hmemb hi m hint w).val u = u :=
  eichler_fixed_u Q u (eichlerDenom m • w.toAdd.val) hi
    (by have hw : Q u w.toAdd.val = 0 := w.toAdd.property.2; simp [hw])

theorem eichlerAction_ker_iff (Q : BilinForm ℚ V) (hs : Q.IsSymm) (Λ : Submodule ℤ V)
    (u x : V) (hmemb : u ∈ Λ) (hi : Q u u = 0) (hx : Q x u ≠ 0)
    (m : ℤ) (hm : m ≠ 0) (hint : ∀ a ∈ Λ, ∀ b ∈ Λ, ∃ z : ℤ, (m : ℚ) * Q a b = z)
    (w : Multiplicative (perpZ Q Λ u)) :
    w ∈ (eichlerAction Q hs Λ u hmemb hi m hint).ker ↔ ∃ c : ℚ, w.toAdd.val = c • u := by
  constructor
  · intro h
    change eichlerAction Q hs Λ u hmemb hi m hint w = 1 at h
    have hh := congrArg (fun g : integralFormGroup Q Λ => g.val x) h
    change eichler Q u (eichlerDenom m • w.toAdd.val) x = x at hh
    obtain ⟨c, hc⟩ := eichler_eq_id_imp_parallel Q u _ x hx hh
    refine ⟨(eichlerDenom m)⁻¹ * c, ?_⟩
    calc w.toAdd.val
        = (eichlerDenom m)⁻¹ • (eichlerDenom m • w.toAdd.val) := by
          rw [smul_smul, inv_mul_cancel₀ (eichlerDenom_ne_zero hm), one_smul]
      _ = _ := by rw [hc, smul_smul]
  · rintro ⟨c, hc⟩
    change eichlerAction Q hs Λ u hmemb hi m hint w = 1
    apply Subtype.ext
    ext y
    change eichler Q u (eichlerDenom m • w.toAdd.val) y = y
    rw [hc, smul_smul]
    exact eichler_parallel_eq_id Q u y hi _

private def projectAlong (Q : BilinForm ℚ V) (u x : V) : V →ₗ[ℚ] V :=
  LinearMap.id - (Q x).smulRight ((Q x u)⁻¹ • u)

private theorem projectAlong_apply (Q : BilinForm ℚ V) (u x w : V) :
    projectAlong Q u x w = w - (Q x w / Q x u) • u := by
  simp [projectAlong, div_eq_mul_inv, smul_smul]

private def sliceProjection (Q : BilinForm ℚ V) (Λ : Submodule ℤ V) (u x : V)
    (hi : Q u u = 0) (hx : Q x u ≠ 0) :
    perpZ Q Λ u →ₗ[ℤ] slice Q u x :=
  (((projectAlong Q u x).restrictScalars ℤ).comp (perpZ Q Λ u).subtype).codRestrict
    ((slice Q u x).restrictScalars ℤ) (by
      intro w
      change projectAlong Q u x w.val ∈ slice Q u x
      rw [projectAlong_apply]
      have hw : Q u w.val = 0 := w.property.2
      constructor
      · change Q u _ = 0
        simp [hw, hi]
      · change Q x _ = 0
        simp [hx])

private theorem sliceProjection_apply (Q : BilinForm ℚ V) (Λ : Submodule ℤ V) (u x : V)
    (hi : Q u u = 0) (hx : Q x u ≠ 0) (w : perpZ Q Λ u) :
    (sliceProjection Q Λ u x hi hx w).val = (w : V) - (Q x w.val / Q x u) • u :=
  projectAlong_apply Q u x w.val

private theorem sliceProjection_eq_zero_iff (Q : BilinForm ℚ V) (Λ : Submodule ℤ V) (u x : V)
    (hi : Q u u = 0) (hx : Q x u ≠ 0) (w : perpZ Q Λ u) :
    sliceProjection Q Λ u x hi hx w = 0 ↔ ∃ c : ℚ, w.val = c • u := by
  constructor
  · intro h
    refine ⟨Q x w.val / Q x u, ?_⟩
    exact sub_eq_zero.mp ((sliceProjection_apply Q Λ u x hi hx w).symm.trans (congrArg Subtype.val h))
  · rintro ⟨c, hc⟩
    apply Subtype.ext
    rw [sliceProjection_apply, hc]
    simp [hx]

private theorem sliceProjection_fg (Q : BilinForm ℚ V) (Λ : Submodule ℤ V) (hfg : Λ.FG)
    (u x : V) (hi : Q u u = 0) (hx : Q x u ≠ 0) :
    (sliceProjection Q Λ u x hi hx).range.FG := by
  have hp : (perpZ Q Λ u).FG := hfg.of_le inf_le_left
  letI : Module.Finite ℤ (perpZ Q Λ u) := Module.Finite.of_fg hp
  exact Submodule.fg_range _

private theorem sliceProjection_span (Q : BilinForm ℚ V) (Λ : Submodule ℤ V)
    (hspan : Submodule.span ℚ (Λ : Set V) = ⊤) (u x : V)
    (hi : Q u u = 0) (hx : Q x u ≠ 0) :
    Submodule.span ℚ ((sliceProjection Q Λ u x hi hx).range : Set (slice Q u x)) = ⊤ := by
  apply eq_top_iff.mpr
  intro v _
  obtain ⟨n, hn, hm⟩ := HGM.exists_int_smul_mem_of_mem_span Λ v.val
    (by rw [hspan]; exact Submodule.mem_top)
  have hvu : Q u v.val = 0 := v.property.1
  have hvx : Q x v.val = 0 := v.property.2
  let w : perpZ Q Λ u := ⟨(n : ℚ) • v.val, hm, by change Q u _ = 0; simp [hvu]⟩
  have hw : sliceProjection Q Λ u x hi hx w = (n : ℚ) • v := by
    apply Subtype.ext
    rw [sliceProjection_apply]
    change (n : ℚ) • v.val - (Q x ((n : ℚ) • v.val) / Q x u) • u = (n : ℚ) • v.val
    simp [hvx]
  have hmem : (n : ℚ) • v ∈ (sliceProjection Q Λ u x hi hx).range := ⟨w, hw⟩
  have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  simpa only [smul_smul, inv_mul_cancel₀ hn', one_smul] using
    (Submodule.span ℚ ((sliceProjection Q Λ u x hi hx).range : Set (slice Q u x))).smul_mem
      (n : ℚ)⁻¹ (Submodule.subset_span hmem)

/-- The image of the denominator-cleared Eichler family at an isotropic lattice vector
`u` with nonorthogonal witness `x` is free abelian of full rank `dim V - 2`. -/
def wholeEichlerRange [FiniteDimensional ℚ V] (Q : BilinForm ℚ V) (hs : Q.IsSymm)
    (Λ : Submodule ℤ V) (hfg : Λ.FG) (hspan : Submodule.span ℚ (Λ : Set V) = ⊤)
    (u x : V) (hmemb : u ∈ Λ) (hi : Q u u = 0) (hx : Q x u ≠ 0)
    (m : ℤ) (hm : m ≠ 0) (hint : ∀ a ∈ Λ, ∀ b ∈ Λ, ∃ z : ℤ, (m : ℚ) * Q a b = z) :
    (eichlerAction Q hs Λ u hmemb hi m hint).range ≃*
      Multiplicative (Fin (Module.finrank ℚ V - 2) → ℤ) := by
  let f := eichlerAction Q hs Λ u hmemb hi m hint
  let π := sliceProjection Q Λ u x hi hx
  let g : Multiplicative (perpZ Q Λ u) →* Multiplicative π.range :=
    π.rangeRestrict.toAddMonoidHom.toMultiplicative
  have hg : Function.Surjective g := by
    intro w
    obtain ⟨z, hz⟩ := w.toAdd.property
    exact ⟨Multiplicative.ofAdd z,
      congrArg Multiplicative.ofAdd (Subtype.ext hz : π.rangeRestrict z = w.toAdd)⟩
  have hk : f.ker = g.ker := by
    ext z
    rw [eichlerAction_ker_iff Q hs Λ u x hmemb hi hx m hm hint z]
    rw [← sliceProjection_eq_zero_iff Q Λ u x hi hx z.toAdd]
    change π z.toAdd = 0 ↔ π.rangeRestrict z.toAdd = 0
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let e := latticeEquivZn π.range (sliceProjection_fg Q Λ hfg u x hi hx)
    (sliceProjection_span Q Λ hspan u x hi hx)
  rw [← slice_finrank Q hs u x hi hx]
  exact ((QuotientGroup.quotientKerEquivRange f).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective g hg))).trans e.toMultiplicative

/-- Parameter-quotient formulation `(perpZ Q Λ u) / ker ≃* Multiplicative (Fin (dim V - 2) → ℤ)`. -/
def wholeEichlerQuotient [FiniteDimensional ℚ V] (Q : BilinForm ℚ V) (hs : Q.IsSymm)
    (Λ : Submodule ℤ V) (hfg : Λ.FG) (hspan : Submodule.span ℚ (Λ : Set V) = ⊤)
    (u x : V) (hmemb : u ∈ Λ) (hi : Q u u = 0) (hx : Q x u ≠ 0)
    (m : ℤ) (hm : m ≠ 0) (hint : ∀ a ∈ Λ, ∀ b ∈ Λ, ∃ z : ℤ, (m : ℚ) * Q a b = z) :
    Multiplicative (perpZ Q Λ u) ⧸ (eichlerAction Q hs Λ u hmemb hi m hint).ker ≃*
      Multiplicative (Fin (Module.finrank ℚ V - 2) → ℤ) :=
  (QuotientGroup.quotientKerEquivRange _).trans
    (wholeEichlerRange Q hs Λ hfg hspan u x hmemb hi hx m hm hint)

/-- Any finite-index subgroup of `integralFormGroup Q Λ` contains a free abelian
subgroup of rank `dim V - 2` inside the parabolic stabilizer of `u`. -/
theorem finiteIndex_contains_Zn [FiniteDimensional ℚ V] (Q : BilinForm ℚ V) (hs : Q.IsSymm)
    (Λ : Submodule ℤ V) (hfg : Λ.FG) (hspan : Submodule.span ℚ (Λ : Set V) = ⊤)
    (u x : V) (hmemb : u ∈ Λ) (hi : Q u u = 0) (hx : Q x u ≠ 0)
    (m : ℤ) (hm : m ≠ 0) (hint : ∀ a ∈ Λ, ∀ b ∈ Λ, ∃ z : ℤ, (m : ℚ) * Q a b = z)
    (H : Subgroup (integralFormGroup Q Λ)) (hH : H.index ≠ 0) :
    ∃ f : Multiplicative (Fin (Module.finrank ℚ V - 2) → ℤ) →* H, Function.Injective f := by
  let e := (wholeEichlerRange Q hs Λ hfg hspan u x hmemb hi hx m hm hint).symm
  let F := eichlerAction Q hs Λ u hmemb hi m hint
  exact finiteIndex_inherits_embedding H hH (F.range.subtype.comp e.toMonoidHom)
    (Subtype.val_injective.comp e.injective)

end AbstractEichler

section CompanionParabolic

private theorem positive_denominator {V : Type*} [AddCommGroup V] [Module ℚ V]
    (F : LinearMap.BilinForm ℚ V) (M : Submodule ℤ V) (hfg : M.FG) :
    ∃ m : ℤ, 1 ≤ m ∧ ∀ a ∈ M, ∀ b ∈ M, ∃ z : ℤ, (m : ℚ) * F a b = z := by
  obtain ⟨m, hm, hint⟩ := fg_bilinear_common_denominator F M hfg
  by_cases hp : 0 < m
  · exact ⟨m, by omega, hint⟩
  refine ⟨-m, by omega, ?_⟩
  intro a ha b hb
  obtain ⟨z, hz⟩ := hint a ha b hb
  exact ⟨-z, by simp only [Int.cast_neg, neg_mul, hz]⟩

/-- Rational form indefiniteness in both trace regimes (`|δ| > 2`) on `T.rationalStates`. -/
theorem signed_trace_form_data (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (ho : Odd T.d) (hd : 5 ≤ T.d) (htrace : 2 < |T.traceDifference|) :
    (T.integralOrthogonalForm P Q hP hQ).IsSymm ∧
    (T.integralOrthogonalForm P Q hP hQ).Nondegenerate ∧
    5 ≤ Module.finrank ℚ T.rationalStates ∧
    0 < T.integralOrthogonalForm P Q hP hQ
      (T.rationalSeed P Q hP hQ) (T.rationalSeed P Q hP hQ) ∧
    ∃ y : T.rationalStates, T.integralOrthogonalForm P Q hP hQ y y < 0 := by
  have hdim := T.rationalStates_finrank (Q.map (Int.castRingHom ℚ))
    ((HGM.Triple.intPolynomial_map_rat_real Q).trans hQ)
  refine ⟨(T.rationalOmegaForm_symmetric _ _ _ _ ho).neg,
    T.rationalOrthogonalForm_nondegenerate _ _ _ _, hdim.symm ▸ hd, ?_, ?_⟩
  · have hr : 0 < (T.integralOrthogonalForm P Q hP hQ
        (T.rationalSeed P Q hP hQ) (T.rationalSeed P Q hP hQ) : ℝ) := by
      rw [T.integralOrthogonalForm_cast, T.rationalSeed_coe, T.orthogonalForm_e_e ho]
      norm_num
    exact_mod_cast hr
  · have hsymm : T.orthogonalForm.IsSymm :=
      T.system.orthogonalForm_symmetric T.modelLaurentCyclic (T.system_sign_odd ho)
    have hAe : T.orthogonalForm (T.system.A T.e) (T.system.A T.e) = 2 :=
      (T.system.orthogonalForm_A T.modelLaurentCyclic T.e T.e).trans
        (T.orthogonalForm_e_e ho)
    have hswap : T.orthogonalForm (T.system.A T.e) T.e = T.traceDifference := by
      rw [hsymm.eq, T.orthogonalForm_e_Ae ho]
    rcases lt_abs.mp htrace with _ | _
    · let y := T.rationalTraceVector P Q hP hQ
      refine ⟨y, ?_⟩
      have hr : (T.integralOrthogonalForm P Q hP hQ y y : ℝ) < 0 := by
        rw [T.integralOrthogonalForm_cast]
        change T.orthogonalForm (T.e - T.system.A T.e) (T.e - T.system.A T.e) < 0
        simp only [map_sub, LinearMap.sub_apply, T.orthogonalForm_e_e ho,
          T.orthogonalForm_e_Ae ho, hswap, hAe]
        linarith
      exact_mod_cast hr
    · let y : T.rationalStates := ⟨T.e + T.system.A T.e, T.rationalStates.add_mem
        (T.rationalSeed P Q hP hQ).property (by
          simpa only [zpow_one] using T.rational_A_orbit
            (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
            ((HGM.Triple.intPolynomial_map_rat_real P).trans hP)
            ((HGM.Triple.intPolynomial_map_rat_real Q).trans hQ) 1)⟩
      refine ⟨y, ?_⟩
      have hr : (T.integralOrthogonalForm P Q hP hQ y y : ℝ) < 0 := by
        rw [T.integralOrthogonalForm_cast]
        change T.orthogonalForm (T.e + T.system.A T.e) (T.e + T.system.A T.e) < 0
        simp only [map_add, LinearMap.add_apply, T.orthogonalForm_e_e ho,
          T.orthogonalForm_e_Ae ho, hswap, hAe]
        linarith
      exact_mod_cast hr

/-- Meyer's theorem and isotropic spanning provide an isotropic vector `u` in any full
rational lattice of `T.rationalStates` pairing nontrivially with the seed `e`. -/
theorem parameter_exists (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (ho : Odd T.d) (hd : 5 ≤ T.d) (htrace : 2 < |T.traceDifference|)
    (Λ : Submodule ℤ T.rationalStates)
    (hspan : Submodule.span ℚ (Λ : Set T.rationalStates) = ⊤) :
    ∃ u ∈ Λ, u ≠ 0 ∧ T.integralOrthogonalForm P Q hP hQ u u = 0 ∧
      T.integralOrthogonalForm P Q hP hQ (T.rationalSeed P Q hP hQ) u ≠ 0 := by
  let F := T.integralOrthogonalForm P Q hP hQ
  let e := T.rationalSeed P Q hP hQ
  obtain ⟨hs, hn, hdim, hepos, hneg⟩ := signed_trace_form_data T P Q hP hQ ho hd htrace
  have he : e ≠ 0 := by
    change 0 < F e e at hepos
    intro hz
    simp [hz] at hepos
  obtain ⟨v, hv, hiso⟩ :=
    HGM.Core.Meyer.meyer_isotropic F hs hn hdim ⟨e, hepos⟩ hneg
  obtain ⟨w, hw, hew⟩ := HGM.exists_isotropic_pairing_ne_zero F hs hn v hv hiso e he
  have hwm : w ∈ Submodule.span ℚ (Λ : Set T.rationalStates) := by rw [hspan]; trivial
  obtain ⟨n, hn', hm⟩ := HGM.exists_int_smul_mem_of_mem_span Λ w hwm
  have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn'
  have hw0 : w ≠ 0 := by intro hz; simp [hz] at hew
  refine ⟨(n : ℚ) • w, hm, smul_ne_zero hnQ hw0, ?_, ?_⟩
  · change F _ _ = 0
    simp [hw]
  · change F e _ ≠ 0
    simpa only [LinearMap.BilinForm.smul_right] using mul_ne_zero hnQ hew

/-- Existence of a nonzero isotropic direction `u ∈ modelCompanionLattice` pairing
nontrivially with the seed `e`. -/
theorem companion_parameter_exists (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (ho : Odd T.d) (hd : 5 ≤ T.d) (htrace : 2 < |T.traceDifference|) :
    ∃ u ∈ modelCompanionLattice T (Q.map (Int.castRingHom ℚ))
        ((HGM.Triple.intPolynomial_map_rat_real Q).trans hQ),
      u ≠ 0 ∧ T.integralOrthogonalForm P Q hP hQ u u = 0 ∧
      T.integralOrthogonalForm P Q hP hQ (T.rationalSeed P Q hP hQ) u ≠ 0 :=
  parameter_exists T P Q hP hQ ho hd htrace _ (modelCompanionLattice_span T _ _)

private def finFunMulEquiv {m n : ℕ} (h : m = n) :
    Multiplicative (Fin m → ℤ) ≃* Multiplicative (Fin n → ℤ) :=
  AddEquiv.toMultiplicative
    { toFun := fun v i => v ⟨i.val, h ▸ i.isLt⟩
      invFun := fun v i => v ⟨i.val, h.symm ▸ i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }

set_option maxHeartbeats 800000 in
/-- The companion-normalized version of Proposition 6.5(b):
for an integral triple `T` of odd degree `d ≥ 5` with `|δ| > 2`, there exists a nonzero
isotropic vector `u` in `modelCompanionLattice` with `F(e, u) ≠ 0`, such that for every
denominator `m ≥ 1` clearing `F` on the lattice:
- the entire denominator-cleared Eichler family `E_{u, 2m²w}` (`w ∈ u^⊥ ∩ M`) maps into the
  parabolic stabilizer of `u` in `Orth(F)(ℤ)` with range isomorphic to `ℤ^{d - 2}`, and
- every finite-index subgroup of `Orth(F)(ℤ)` contains an isomorphic copy of `ℤ^{d - 2}`. -/
theorem companion_eichler_parabolic (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (ho : Odd T.d) (hd : 5 ≤ T.d) (htrace : 2 < |T.traceDifference|) :
    let F := T.integralOrthogonalForm P Q hP hQ
    let M := modelCompanionLattice T (Q.map (Int.castRingHom ℚ))
      ((HGM.Triple.intPolynomial_map_rat_real Q).trans hQ)
    let e := T.rationalSeed P Q hP hQ
    ∃ hs : F.IsSymm, ∃ u : T.rationalStates, ∃ hu : u ∈ M, ∃ hi : F u u = 0,
      u ≠ 0 ∧ F e u ≠ 0 ∧
      (∃ m : ℤ, 1 ≤ m ∧ ∀ a ∈ M, ∀ b ∈ M, ∃ z : ℤ, (m : ℚ) * F a b = z) ∧
      (∀ m : ℤ, 1 ≤ m → ∀ hint : ∀ a ∈ M, ∀ b ∈ M, ∃ z : ℤ, (m : ℚ) * F a b = z,
        Nonempty ((eichlerAction F hs M u hu hi m hint).range ≃*
          Multiplicative (Fin (T.d - 2) → ℤ)) ∧
        ∀ g ∈ (eichlerAction F hs M u hu hi m hint).range, g.val u = u) ∧
      ∀ H : Subgroup (integralFormGroup F M), H.index ≠ 0 →
        ∃ f : Multiplicative (Fin (T.d - 2) → ℤ) →* H, Function.Injective f := by
  intro F M e
  have hfg : M.FG := modelCompanionLattice_fg T _ _
  have hspan : Submodule.span ℚ (M : Set T.rationalStates) = ⊤ := modelCompanionLattice_span T _ _
  have hs : F.IsSymm := (signed_trace_form_data T P Q hP hQ ho hd htrace).1
  obtain ⟨u, hu, hu0, hi, hx⟩ := companion_parameter_exists T P Q hP hQ ho hd htrace
  have hrs := T.rationalStates_finrank (Q.map (Int.castRingHom ℚ))
    ((HGM.Triple.intPolynomial_map_rat_real Q).trans hQ)
  have denomExists := positive_denominator F M hfg
  refine ⟨hs, u, hu, hi, hu0, hx, denomExists, ?_, ?_⟩
  · intro m hm hint
    have r := wholeEichlerRange F hs M hfg hspan u e hu hi hx m (by omega) hint
    have r' : (eichlerAction F hs M u hu hi m hint).range ≃* Multiplicative (Fin (T.d - 2) → ℤ) :=
      r.trans (finFunMulEquiv (by rw [hrs]))
    refine ⟨⟨r'⟩, ?_⟩
    rintro g ⟨w, rfl⟩
    exact eichlerAction_fixes_u F hs M u hu hi m hint w
  · intro H hiH
    obtain ⟨m, hm, hint⟩ := denomExists
    obtain ⟨f, hf⟩ := finiteIndex_contains_Zn F hs M hfg hspan u e hu hi hx m (by omega) hint H hiH
    let φ : Multiplicative (Fin (T.d - 2) → ℤ) ≃*
        Multiplicative (Fin (Module.finrank ℚ T.rationalStates - 2) → ℤ) :=
      finFunMulEquiv (by rw [hrs])
    exact ⟨f.comp φ.toMonoidHom, hf.comp φ.injective⟩

end CompanionParabolic

section PaperNormalization

variable (T : HGM.Triple) (P Q : ℤ[X])
  (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
  (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)

/-- The rational value of the full denominator polynomial at 1. -/
def paperG1 : ℚ := 2 ^ T.kappa2 * (Q.eval 1 : ℤ)

include hQ in
theorem paperG1_cast : (paperG1 T Q : ℝ) = T.g.eval 1 := by
  simp [paperG1, Triple.g, ← hQ, Polynomial.eval_map]
  norm_num

include hQ in
theorem paperG1_ne_zero : paperG1 T Q ≠ 0 := by
  intro hz
  apply T.g_eval_one_ne_zero
  rw [← paperG1_cast T Q hQ, hz, Rat.cast_zero]

/-- Seed in the unscaled coefficient lattice coordinates. -/
def paperSeed : T.rationalStates := -(paperG1 T Q)⁻¹ • T.rationalSeed P Q hP hQ

/-- Invariant form normalized at the paper seed, in the same coefficient coordinates. -/
def paperForm : BilinForm ℚ T.rationalStates :=
  (paperG1 T Q)^2 • T.integralOrthogonalForm P Q hP hQ

/-- The seed has ascending coefficients of (g-f)/g(1). -/
theorem paperSeed_coordinates {n : ℕ} (hd : T.d = n + 1) :
    (paperSeed T P Q hP hQ : T.ModelSpace) =
      sigma T hd ((T.g.eval 1)⁻¹ • (coefficients T.g n - coefficients T.f n)) := by
  rw [paperSeed, Submodule.coe_smul_of_tower, T.rationalSeed_coe]
  change ((-(paperG1 T Q)⁻¹ : ℚ) : ℝ) • T.system.e = _
  rw [Rat.cast_neg, Rat.cast_inv, paperG1_cast T Q hQ, ← sigma_e T hd, system_e,
    seed, ← map_smul, neg_smul, ← smul_neg, neg_sub]

/-- The normalization in the scaled form is exactly g(1) times the constant coefficient. -/
theorem paperForm_seed (v : Fin (T.d - 1 + 1) → ℚ) :
    paperForm T P Q hP hQ (paperSeed T P Q hP hQ)
      ((rationalCoordinates T (Q.map (Int.castRingHom ℚ))
        ((Triple.intPolynomial_map_rat_real Q).trans hQ)).symm v) =
    paperG1 T Q * v 0 := by
  have hd : T.d = T.d - 1 + 1 := by have := T.dimension_pos; omega
  have hv := sigma_phi T hd (fun i => (v i : ℝ))
  rw [system_phi] at hv
  change -T.system.μ _ = (v 0 : ℝ) at hv
  apply Rat.cast_injective (α := ℝ)
  simp only [paperForm, paperSeed, LinearMap.smul_apply, BilinForm.smul_left, smul_eq_mul,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_inv,
    T.integralOrthogonalForm_cast, T.rationalSeed_coe, rationalCoordinates_symm_cast,
    T.orthogonalForm_e_left, paperG1_cast T Q hQ]
  rw [← hv]
  field_simp [T.g_eval_one_ne_zero]

/-- Invariance under the first companion matrix. Together with the seed pairing,
this identifies the paper form by cyclicity of the seed. -/
theorem paperForm_A (v w : RationalCoordinates T) :
    let C := rationalCoordinates T (Q.map (Int.castRingHom ℚ))
      ((Triple.intPolynomial_map_rat_real Q).trans hQ)
    let A := rationalA T (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      ((Triple.intPolynomial_map_rat_real P).trans hP) ((Triple.intPolynomial_map_rat_real Q).trans hQ)
    paperForm T P Q hP hQ (C.symm (A v)) (C.symm (A w)) =
      paperForm T P Q hP hQ (C.symm v) (C.symm w) := by
  have hd : T.d = T.d - 1 + 1 := by have := T.dimension_pos; omega
  dsimp only
  apply Rat.cast_injective (α := ℝ)
  simp only [paperForm, LinearMap.smul_apply, smul_eq_mul, Rat.cast_mul,
    T.integralOrthogonalForm_cast, rationalCoordinates_symm_cast, rationalA_cast,
    ← system_A T hd, LinearEquiv.coe_coe, sigma_A]
  rw [Triple.orthogonalForm, T.system.orthogonalForm_A]

set_option maxHeartbeats 800000 in
/-- Proposition 6.5(b) on the coefficient lattice with the manuscript normalization.
The range and kernel describe the action for **every** valid direction and clearing
denominator, including denominators that need not clear the core form. -/
theorem paper_eichler_parabolic (ho : Odd T.d) (hd : 5 ≤ T.d)
    (htrace : 2 < |T.traceDifference|) :
    let F := paperForm T P Q hP hQ
    let e := paperSeed T P Q hP hQ
    let M := modelCompanionLattice T (Q.map (Int.castRingHom ℚ))
      ((Triple.intPolynomial_map_rat_real Q).trans hQ)
    ∃ hs : F.IsSymm,
      0 < F e e ∧ (∃ y, F y y < 0) ∧
      (∃ u ∈ M, u ≠ 0 ∧ F u u = 0 ∧ F e u ≠ 0) ∧
      (∃ m : ℤ, 1 ≤ m ∧ ∀ a ∈ M, ∀ b ∈ M, ∃ z : ℤ, (m : ℚ) * F a b = z) ∧
      (∀ (u : T.rationalStates) (hu : u ∈ M) (hi : F u u = 0), F e u ≠ 0 →
        ∀ m : ℤ, 1 ≤ m → ∀ hint : ∀ a ∈ M, ∀ b ∈ M, ∃ z : ℤ, (m : ℚ) * F a b = z,
          let action := eichlerAction F hs M u hu hi m hint
          Nonempty (action.range ≃* Multiplicative (Fin (T.d - 2) → ℤ)) ∧
          (∀ w, w ∈ action.ker ↔ ∃ c : ℚ, w.toAdd.val = c • u) ∧
          ∀ g ∈ action.range, g.val u = u) ∧
      ∀ H : Subgroup (integralFormGroup F M), H.index ≠ 0 →
        ∃ f : Multiplicative (Fin (T.d - 2) → ℤ) →* H, Function.Injective f := by
  intro F e M
  let G := paperG1 T Q
  let F₀ := T.integralOrthogonalForm P Q hP hQ
  let e₀ := T.rationalSeed P Q hP hQ
  have hG : G ≠ 0 := paperG1_ne_zero T Q hQ
  have hscale (a b : T.rationalStates) : F a b = G^2 * F₀ a b := rfl
  have hseed (a : T.rationalStates) : F e a = -G * F₀ e₀ a := by
    rw [hscale]
    change G^2 * F₀ (-G⁻¹ • e₀) a = _
    rw [BilinForm.smul_left]
    field_simp
  have hee : F e e = F₀ e₀ e₀ := by
    rw [hseed]
    change -G * F₀ e₀ (-G⁻¹ • e₀) = _
    rw [BilinForm.smul_right]
    field_simp
  obtain ⟨hs₀, _, _, hpos, y, hy⟩ := signed_trace_form_data T P Q hP hQ ho hd htrace
  have hs : F.IsSymm := by
    constructor
    intro a b
    rw [hscale, hscale]
    exact congrArg _ (hs₀.eq a b)
  obtain ⟨u, hu, hu0, hi₀, hx₀⟩ := companion_parameter_exists T P Q hP hQ ho hd htrace
  have hi : F u u = 0 := by rw [hscale, show F₀ u u = 0 from hi₀, mul_zero]
  have hx : F e u ≠ 0 := by rw [hseed]; exact mul_ne_zero (neg_ne_zero.mpr hG) hx₀
  have hfg : M.FG := modelCompanionLattice_fg T _ _
  have hspan : Submodule.span ℚ (M : Set T.rationalStates) = ⊤ := modelCompanionLattice_span T _ _
  have hrs := T.rationalStates_finrank (Q.map (Int.castRingHom ℚ))
    ((Triple.intPolynomial_map_rat_real Q).trans hQ)
  let φ : Multiplicative (Fin (Module.finrank ℚ T.rationalStates - 2) → ℤ) ≃*
      Multiplicative (Fin (T.d - 2) → ℤ) := finFunMulEquiv (by rw [hrs])
  have hm := positive_denominator F M hfg
  refine ⟨hs, hee.symm ▸ hpos, ⟨y, ?_⟩, ⟨u, hu, hu0, hi, hx⟩, hm, ?_, ?_⟩
  · rw [hscale]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hG) hy
  · intro v hv hvi hvx m hm' hint
    have hn : m ≠ 0 := by omega
    refine ⟨⟨(wholeEichlerRange F hs M hfg hspan v e hv hvi hvx m hn hint).trans φ⟩,
      eichlerAction_ker_iff F hs M v e hv hvi hvx m hn hint, ?_⟩
    rintro g ⟨w, rfl⟩
    exact eichlerAction_fixes_u F hs M v hv hvi m hint w
  · intro H hH
    obtain ⟨m, hm', hint⟩ := hm
    obtain ⟨f, hf⟩ := finiteIndex_contains_Zn F hs M hfg hspan u e hu hi hx m (by omega) hint H hH
    exact ⟨f.comp φ.symm.toMonoidHom, hf.comp φ.symm.injective⟩

end PaperNormalization

end HGM.Core.CompanionEichlerRank
