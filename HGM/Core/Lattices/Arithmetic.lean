import HGM.Core.Zariski.ModelDensity
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Torsion
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Arithmetic obstructions

Elementary components of manuscript Lemma `lem:eichler` and Proposition
`prop:index`. The lattice and signature existence arguments are kept separate
from these unconditional identities.
-/

namespace HGM

open LinearMap (BilinForm)

section Eichler

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The rational Eichler transvection in the manuscript (`lem:eichler`). -/
def eichler (Q : BilinForm ℚ V) (u w x : V) : V :=
  x + Q x u • w - Q x w • u - ((1 / 2 : ℚ) * Q w w * Q x u) • u

@[simp] theorem eichler_zero (Q : BilinForm ℚ V) (u x : V) :
    eichler Q u 0 x = x := by
  simp [eichler]

/-- The isotropic direction is fixed. -/
theorem eichler_fixed_u (Q : BilinForm ℚ V) (u w : V)
    (hu : Q u u = 0) (hw : Q u w = 0) : eichler Q u w u = u := by
  simp [eichler, hu, hw]

/-- Pairing with the isotropic direction is unchanged. -/
theorem eichler_pair_u (Q : BilinForm ℚ V) (u w x : V)
    (hu : Q u u = 0) (hw : Q w u = 0) :
    Q (eichler Q u w x) u = Q x u := by
  simp [eichler, hu, hw]

/-- Eichler transformations preserve the symmetric bilinear form. -/
theorem eichler_preserves (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (u w x y : V) (hu : Q u u = 0) (hw : Q u w = 0) :
    Q (eichler Q u w x) (eichler Q u w y) = Q x y := by
  have hwu : Q w u = 0 := (hQ.eq w u).trans hw
  simp only [eichler, BilinForm.sub_left, BilinForm.add_left, BilinForm.smul_left,
    BilinForm.sub_right, BilinForm.add_right, BilinForm.smul_right, hu, hw, hwu]
  rw [hQ.eq u y, hQ.eq w y]
  ring

/-- The common family of isometries is additive in its perpendicular parameter. -/
theorem eichler_add (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (u w w' x : V) (hu : Q u u = 0) (hw : Q u w = 0)
    (hw' : Q u w' = 0) :
    eichler Q u w (eichler Q u w' x) = eichler Q u (w + w') x := by
  have hwu : Q w u = 0 := (hQ.eq w u).trans hw
  have hw'u : Q w' u = 0 := (hQ.eq w' u).trans hw'
  simp only [eichler, BilinForm.sub_left, BilinForm.add_left, BilinForm.smul_left,
    BilinForm.add_right, hu, hw, hw'u]
  rw [hQ.eq w' w]
  module

/-- Inverse transformation, with no nondegeneracy assumption needed. -/
theorem eichler_neg (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (u w x : V) (hu : Q u u = 0) (hw : Q u w = 0) :
    eichler Q u (-w) (eichler Q u w x) = x := by
  rw [eichler_add Q hQ u (-w) w x hu (by simp [hw]) hw]
  simp

/-- Pairing a vector with its image gives the quadratic orbit obstruction. -/
theorem eichler_self_pair (Q : BilinForm ℚ V)
    (u w e : V) :
    Q e (eichler Q u w e) =
      Q e e - (1 / 2 : ℚ) * Q w w * (Q e u) ^ 2 := by
  simp only [eichler, BilinForm.sub_right, BilinForm.add_right, BilinForm.smul_right]
  ring

/-- The exact formula for the integer parameter in `lem:eichler`(b). -/
theorem eichler_self_pair_smul (Q : BilinForm ℚ V)
    (u w e : V) (j : ℚ) :
    Q e (eichler Q u (j • w) e) =
      Q e e - (1 / 2 : ℚ) * j ^ 2 * Q w w * (Q e u) ^ 2 := by
  rw [eichler_self_pair Q]
  simp only [BilinForm.smul_left, BilinForm.smul_right]
  ring

/-- An identity Eichler transformation has parameter parallel to `u`, once a
vector pairing nontrivially with `u` is supplied. -/
theorem eichler_eq_id_imp_parallel (Q : BilinForm ℚ V) (u w x : V)
    (hx : Q x u ≠ 0) (h : eichler Q u w x = x) :
    ∃ c : ℚ, w = c • u := by
  refine ⟨(Q x u)⁻¹ * (Q x w + (1 / 2 : ℚ) * Q w w * Q x u), ?_⟩
  have he : Q x u • w =
      (Q x w + (1 / 2 : ℚ) * Q w w * Q x u) • u := by
    unfold eichler at h
    calc
      Q x u • w = (x + Q x u • w - Q x w • u -
        ((1 / 2 : ℚ) * Q w w * Q x u) • u) - x +
        (Q x w + (1 / 2 : ℚ) * Q w w * Q x u) • u := by module
      _ = _ := by rw [h]; simp
  calc
    w = (Q x u)⁻¹ • (Q x u • w) := by simp [smul_smul, hx]
    _ = _ := by rw [he, smul_smul]

/-- Parameters parallel to the isotropic direction act trivially. -/
theorem eichler_parallel_eq_id (Q : BilinForm ℚ V) (u x : V)
    (hu : Q u u = 0) (c : ℚ) : eichler Q u (c • u) x = x := by
  simp only [eichler, BilinForm.smul_left, BilinForm.smul_right, hu, mul_zero,
    zero_mul, zero_smul, sub_zero]
  module

/-- A rational hyperbolic partner obtained from an arbitrary vector with unit
pairing, as in the isotropic spanning argument of `lem:eichler`(b). -/
def hyperbolicPartner (Q : BilinForm ℚ V) (u x : V) : V :=
  x - ((1 / 2 : ℚ) * Q x x) • u

theorem hyperbolicPartner_pair (Q : BilinForm ℚ V) (u x : V)
    (hu : Q u u = 0) (hx : Q u x = 1) :
    Q u (hyperbolicPartner Q u x) = 1 := by
  simp [hyperbolicPartner, BilinForm.sub_right, hu, hx]

theorem hyperbolicPartner_isotropic (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (u x : V) (hu : Q u u = 0) (hx : Q u x = 1) :
    Q (hyperbolicPartner Q u x) (hyperbolicPartner Q u x) = 0 := by
  have hxu : Q x u = 1 := (hQ.eq x u).trans hx
  simp only [hyperbolicPartner, BilinForm.sub_left, BilinForm.sub_right,
    BilinForm.smul_left, BilinForm.smul_right, hu, hx, hxu]
  ring

/-- The additional isotropic vectors used to span the complement of a
hyperbolic plane. -/
theorem isotropic_from_hyperbolic_pair (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (u v w : V) (hu : Q u u = 0) (hv : Q v v = 0)
    (huv : Q u v = 1) (huw : Q u w = 0) (hvw : Q v w = 0) :
    Q (u + w - ((1 / 2 : ℚ) * Q w w) • v)
      (u + w - ((1 / 2 : ℚ) * Q w w) • v) = 0 := by
  have hvu : Q v u = 1 := (hQ.eq v u).trans huv
  have hwu : Q w u = 0 := (hQ.eq w u).trans huw
  have hwv : Q w v = 0 := (hQ.eq w v).trans hvw
  simp only [BilinForm.sub_left, BilinForm.sub_right, BilinForm.add_left,
    BilinForm.add_right, BilinForm.smul_left, BilinForm.smul_right,
    hu, hv, huv, huw, hvw, hvu, hwu, hwv]
  ring

/-- The transvection as a linear map. -/
def eichlerLinearMap (Q : BilinForm ℚ V) (u w : V) : V →ₗ[ℚ] V where
  toFun := eichler Q u w
  map_add' x y := by
    simp only [eichler, BilinForm.add_left]
    module
  map_smul' a x := by
    simp only [eichler, BilinForm.smul_left, RingHom.id_apply]
    module

/-- The inverse in the common family makes each transformation an actual
rational linear automorphism. -/
def eichlerLinearEquiv (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (u w : V) (hu : Q u u = 0) (hw : Q u w = 0) : V ≃ₗ[ℚ] V :=
  { eichlerLinearMap Q u w with
    invFun := eichler Q u (-w)
    left_inv := fun x => eichler_neg Q hQ u w x hu hw
    right_inv := fun x => by
      simpa using eichler_neg Q hQ u (-w) x hu (by simp [hw]) }

@[simp] theorem eichlerLinearEquiv_apply (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (u w : V) (hu : Q u u = 0) (hw : Q u w = 0) (x : V) :
    eichlerLinearEquiv Q hQ u w hu hw x = eichler Q u w x := rfl

/-- Powers in the orthogonal group have the expected scaled parameter. -/
theorem eichlerLinearEquiv_pow_apply (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (u w : V) (hu : Q u u = 0) (hw : Q u w = 0) (n : ℕ) (x : V) :
    (eichlerLinearEquiv Q hQ u w hu hw ^ n) x = eichler Q u ((n : ℚ) • w) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, LinearEquiv.mul_apply, ih, eichlerLinearEquiv_apply]
    rw [eichler_add Q hQ u ((n : ℚ) • w) w x hu (by simp [hw]) hw]
    congr 1
    push_cast
    module

/-- The exact pairing formula for powers of the linear automorphism. -/
theorem eichlerLinearEquiv_pow_self_pair (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (u w e : V) (hu : Q u u = 0) (hw : Q u w = 0) (n : ℕ) :
    Q e ((eichlerLinearEquiv Q hQ u w hu hw ^ n) e) =
      Q e e - (1 / 2 : ℚ) * (n : ℚ) ^ 2 * Q w w * (Q e u) ^ 2 := by
  rw [eichlerLinearEquiv_pow_apply, eichler_self_pair_smul Q]

/-- Rational isotropic vectors span every nondegenerate isotropic rational
symmetric space. This is the spanning argument in `lem:eichler`(b). -/
theorem isotropic_span_eq_top (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (hnd : Q.Nondegenerate) (u : V) (hu0 : u ≠ 0) (hu : Q u u = 0) :
    Submodule.span ℚ {x : V | Q x x = 0} = ⊤ := by
  have hex : ∃ x : V, Q u x ≠ 0 := by
    by_contra! h
    exact hu0 (hnd.1 u h)
  obtain ⟨x₀, hx₀⟩ := hex
  let x := (Q u x₀)⁻¹ • x₀
  have hx : Q u x = 1 := by simp [x, hx₀]
  let v := hyperbolicPartner Q u x
  have huv : Q u v = 1 := hyperbolicPartner_pair Q u x hu hx
  have hv : Q v v = 0 := hyperbolicPartner_isotropic Q hQ u x hu hx
  have hvu : Q v u = 1 := (hQ.eq v u).trans huv
  let S := Submodule.span ℚ {x : V | Q x x = 0}
  have huS : u ∈ S := Submodule.subset_span hu
  have hvS : v ∈ S := Submodule.subset_span hv
  apply top_unique
  intro z _
  let w := z - Q z v • u - Q z u • v
  have huw : Q u w = 0 := by
    simp only [w, BilinForm.sub_right, BilinForm.smul_right, hu, huv]
    rw [hQ.eq u z]
    ring
  have hvw : Q v w = 0 := by
    simp only [w, BilinForm.sub_right, BilinForm.smul_right, hvu, hv]
    rw [hQ.eq v z]
    ring
  have ht : Q (u + w - ((1 / 2 : ℚ) * Q w w) • v)
      (u + w - ((1 / 2 : ℚ) * Q w w) • v) = 0 :=
    isotropic_from_hyperbolic_pair Q hQ u v w hu hv huv huw hvw
  have htS : u + w - ((1 / 2 : ℚ) * Q w w) • v ∈ S :=
    Submodule.subset_span ht
  have hwS : w ∈ S := by
    have h := S.add_mem (S.sub_mem htS huS) (S.smul_mem ((1 / 2 : ℚ) * Q w w) hvS)
    convert h using 1; module
  have hz := S.add_mem (S.add_mem hwS (S.smul_mem (Q z v) huS))
    (S.smul_mem (Q z u) hvS)
  convert hz using 1; dsimp [w]; module

/-- Every nonzero vector pairs nontrivially with an isotropic rational vector,
once the rational form is isotropic and nondegenerate. -/
theorem exists_isotropic_pairing_ne_zero (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (hnd : Q.Nondegenerate) (u : V) (hu0 : u ≠ 0) (hu : Q u u = 0)
    (e : V) (he : e ≠ 0) : ∃ v : V, Q v v = 0 ∧ Q e v ≠ 0 := by
  by_contra! h
  have hle : Submodule.span ℚ {x : V | Q x x = 0} ≤ (Q e).ker := by
    apply Submodule.span_le.mpr
    intro v hv
    exact h v hv
  rw [isotropic_span_eq_top Q hQ hnd u hu0 hu] at hle
  exact he (hnd.1 e (fun v => hle (Submodule.mem_top : v ∈ (⊤ : Submodule ℚ V))))

/-- Clearing denominators by `2m²` makes every correction term integral. This
is the lattice calculation in the common family of `lem:eichler`. -/
theorem eichler_mem_lattice (Q : BilinForm ℚ V) (Λ : Submodule ℤ V) (m : ℤ)
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ z : ℤ, (m : ℚ) * Q x y = (z : ℚ))
    (u w₀ x : V) (hu : u ∈ Λ) (hw : w₀ ∈ Λ) (hx : x ∈ Λ) :
    eichler Q u (((2 * m ^ 2 : ℤ) : ℚ) • w₀) x ∈ Λ := by
  obtain ⟨a, ha⟩ := hint x hx u hu
  obtain ⟨b, hb⟩ := hint x hx w₀ hw
  obtain ⟨c, hc⟩ := hint w₀ hw w₀ hw
  have heq : eichler Q u (((2 * m ^ 2 : ℤ) : ℚ) • w₀) x =
      x + (2 * m * a : ℤ) • w₀ - (2 * m * b : ℤ) • u -
        (2 * m ^ 2 * c * a : ℤ) • u := by
    simp only [eichler, BilinForm.smul_left, BilinForm.smul_right]
    simp only [← Int.cast_smul_eq_zsmul ℚ, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat]
    match_scalars <;> first
    | rfl
    | linear_combination (2 * (m : ℚ)) * ha
    | linear_combination -(2 * (m : ℚ)) * hb -
        (2 * (m : ℚ) ^ 2 * c) * ha - (2 * (m : ℚ) ^ 3 * Q x u) * hc
  rw [heq]
  exact Λ.sub_mem (Λ.sub_mem (Λ.add_mem hx (Λ.smul_mem _ hw))
    (Λ.smul_mem _ hu)) (Λ.smul_mem _ hu)

end Eichler

section Index

variable {G A : Type*} [Group G] [CommGroup A] [IsMulTorsionFree A]

/-- Every finite-index subgroup inherits each embedded commutative torsion-free
group, by taking a common positive power. In particular this applies to ℤ². -/
theorem finiteIndex_inherits_embedding (H : Subgroup G) (hH : H.index ≠ 0)
    (f : A →* G) (hf : Function.Injective f) :
    ∃ g : A →* H, Function.Injective g := by
  let n := H.index.factorial
  let g₀ : A →* G := f.comp (powMonoidHom n)
  have hg : ∀ a, g₀ a ∈ H := by
    intro a
    change f (a ^ n) ∈ H
    rw [map_pow]
    exact H.pow_mem_of_index_ne_zero_of_dvd hH (f a)
      (fun m hm hm' => Nat.dvd_factorial hm hm')
  refine ⟨g₀.codRestrict H hg, ?_⟩
  intro a b hab
  apply pow_left_injective (Nat.factorial_ne_zero H.index)
  apply hf
  exact congrArg Subtype.val hab

/-- The abstract index contradiction in Proposition `prop:index`: an ambient
copy of ℤ² cannot coexist with its absence in a finite-index subgroup. -/
theorem index_eq_zero_of_no_embedding (H : Subgroup G)
    (f : A →* G) (hf : Function.Injective f)
    (hH : ∀ g : A →* H, ¬ Function.Injective g) : H.index = 0 := by
  by_contra hi
  obtain ⟨g, hg⟩ := finiteIndex_inherits_embedding H hi f hf
  exact hH g hg

/-- Quantitative Archimedean step for the negative orbit pairing. -/
theorem exists_nat_sq_mul_gt (a c : ℚ) (hc : 0 < c) :
    ∃ n : ℕ, a < (n : ℚ) ^ 2 * c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (a / c) 1)
  have hn1 : (1 : ℚ) < n := (le_max_right _ _).trans_lt hn
  have hna : a / c < (n : ℚ) := (le_max_left _ _).trans_lt hn
  have ha : a < (n : ℚ) * c := (div_lt_iff₀ hc).mp hna
  refine ⟨n, ?_⟩
  have hn2 : (n : ℚ) ≤ (n : ℚ) ^ 2 := by nlinarith
  exact ha.trans_le (mul_le_mul_of_nonneg_right hn2 hc.le)

/-- A group whose orbit pairing stays positive has infinite index whenever a
one-parameter orbit in the ambient group has a negative quadratic term. -/
theorem index_eq_zero_of_positive_quadratic_orbit (H : Subgroup G)
    (measure : G → ℚ) (a : G) (c b : ℚ) (hb : 0 < b)
    (hformula : ∀ n : ℕ, measure (a ^ n) = c - b * (n : ℚ) ^ 2)
    (hpositive : ∀ g ∈ H, 0 < measure g) : H.index = 0 := by
  by_contra hi
  obtain ⟨k, hk, _, hkH⟩ := H.exists_pow_mem_of_index_ne_zero hi a
  have hkQ : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have hbk : 0 < b * (k : ℚ) ^ 2 := mul_pos hb (sq_pos_of_pos hkQ)
  obtain ⟨n, hn⟩ := exists_nat_sq_mul_gt c (b * (k : ℚ) ^ 2) hbk
  have hmem : a ^ (k * n) ∈ H := by rw [pow_mul]; exact H.pow_mem hkH n
  have hp := hpositive (a ^ (k * n)) hmem
  rw [hformula] at hp
  push_cast at hp
  nlinarith

end Index

section RationalLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A vector in the rational span of an integral module has a nonzero integer
multiple in that module. -/
theorem exists_int_smul_mem_of_mem_span (Λ : Submodule ℤ V) (x : V)
    (hx : x ∈ Submodule.span ℚ (Λ : Set V)) :
    ∃ n : ℤ, n ≠ 0 ∧ (n : ℚ) • x ∈ Λ := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, one_ne_zero, by simpa using hy⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add y z hy hz ihy ihz =>
    obtain ⟨n, hn, hny⟩ := ihy
    obtain ⟨m, hm, hmz⟩ := ihz
    refine ⟨n * m, mul_ne_zero hn hm, ?_⟩
    have h := Λ.add_mem (Λ.smul_mem m hny) (Λ.smul_mem n hmz)
    convert h using 1
    simp only [← Int.cast_smul_eq_zsmul ℚ, Int.cast_mul]
    module
  | smul q y hy ih =>
    obtain ⟨n, hn, hny⟩ := ih
    have hd : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
    have hq : (q.den : ℚ) * q = (q.num : ℚ) := by
      have he := (eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q).symm
      simpa only [mul_comm] using he
    refine ⟨n * (q.den : ℤ), mul_ne_zero hn hd, ?_⟩
    have h := Λ.smul_mem q.num hny
    convert h using 1
    simp only [← Int.cast_smul_eq_zsmul ℚ, Int.cast_mul, Int.cast_natCast, smul_smul]
    congr 1
    calc
      ((n : ℚ) * (q.den : ℚ)) * q = (n : ℚ) * ((q.den : ℚ) * q) := by ring
      _ = _ := by rw [hq]; ring

/-- A finite set of rationals has a nonzero common integer denominator. -/
theorem finite_rat_common_denominator (s : Finset ℚ) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ q ∈ s, ∃ z : ℤ, (m : ℚ) * q = (z : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert q s hqs ih =>
    obtain ⟨m, hm, hmqs⟩ := ih
    have hd : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
    have hq : (q.den : ℚ) * q = (q.num : ℚ) := by
      have he := (eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q).symm
      simpa only [mul_comm] using he
    refine ⟨m * (q.den : ℤ), mul_ne_zero hm hd, ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with heq | hrs
    · subst r
      refine ⟨m * q.num, ?_⟩
      push_cast
      calc
        (m : ℚ) * (q.den : ℚ) * q = (m : ℚ) * ((q.den : ℚ) * q) := by ring
        _ = _ := by rw [hq]
    · obtain ⟨z, hz⟩ := hmqs r hrs
      refine ⟨(q.den : ℤ) * z, ?_⟩
      push_cast
      calc
        (m : ℚ) * (q.den : ℚ) * r = (q.den : ℚ) * ((m : ℚ) * r) := by ring
        _ = _ := by rw [hz]

/-- A rational bilinear form on a finitely generated integral module admits a
common integer pairing denominator. -/
theorem fg_bilinear_common_denominator (Q : BilinForm ℚ V) (Λ : Submodule ℤ V)
    (hfg : Λ.FG) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ x ∈ Λ, ∀ y ∈ Λ,
      ∃ z : ℤ, (m : ℚ) * Q x y = (z : ℚ) := by
  classical
  obtain ⟨s, hs⟩ := hfg
  let vals := (s.product s).image (fun xy => Q xy.1 xy.2)
  obtain ⟨m, hm, hvals⟩ := finite_rat_common_denominator vals
  refine ⟨m, hm, ?_⟩
  have hgen : ∀ x ∈ s, ∀ y ∈ s, ∃ z : ℤ, (m : ℚ) * Q x y = (z : ℚ) := by
    intro x hx y hy
    exact hvals _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
  have hright (x : V) (hx : x ∈ s) (y : V) (hy : y ∈ Λ) :
      ∃ z : ℤ, (m : ℚ) * Q x y = (z : ℚ) := by
    rw [← hs] at hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hgen x hx y hy
    | zero => exact ⟨0, by simp⟩
    | add y z hy hz ihy ihz =>
      obtain ⟨a, ha⟩ := ihy
      obtain ⟨b, hb⟩ := ihz
      refine ⟨a + b, ?_⟩
      simp only [map_add, Int.cast_add, mul_add, ha, hb]
    | smul a y hy ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨a * b, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℚ]
      simp only [map_smul, smul_eq_mul, Int.cast_mul]
      calc
        (m : ℚ) * ((a : ℚ) * Q x y) = (a : ℚ) * ((m : ℚ) * Q x y) := by ring
        _ = _ := by rw [hb]
  intro x hx y hy
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hright x hx y hy
  | zero => exact ⟨0, by simp⟩
  | add x z hx hz ihx ihz =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihz
    refine ⟨a + b, ?_⟩
    simp only [BilinForm.add_left, Int.cast_add, mul_add, ha, hb]
  | smul a x hx ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨a * b, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℚ]
    simp only [BilinForm.smul_left, Int.cast_mul]
    calc
      (m : ℚ) * ((a : ℚ) * Q x y) = (a : ℚ) * ((m : ℚ) * Q x y) := by ring
      _ = _ := by rw [hb]

/-- An alternating space of dimension at least four has an independent
perpendicular rational pair. Nondegeneracy is not needed for this selection. -/
theorem exists_independent_perpendicular_pair (Ω : BilinForm ℚ V)
    [FiniteDimensional ℚ V] (hdim : 4 ≤ Module.finrank ℚ V) :
    ∃ u v : V, Ω u v = 0 ∧
      (∀ a b : ℚ, a • u + b • v = 0 → a = 0 ∧ b = 0) := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℚ) (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have hker := (Ω u).finrank_range_add_finrank_ker
  have hrange : Module.finrank ℚ (LinearMap.range (Ω u)) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range (Ω u))
  have hnot : ¬ (Ω u).ker ≤ Submodule.span ℚ {u} := by
    intro hle
    have hle' := Submodule.finrank_mono hle
    rw [finrank_span_singleton hu] at hle'
    omega
  obtain ⟨v, hvker, hvspan⟩ := SetLike.not_le_iff_exists.mp hnot
  refine ⟨u, v, hvker, ?_⟩
  intro a b hab
  have hb : b = 0 := by
    by_contra hb
    have hv : v = (-b⁻¹ * a) • u := by
      calc
        v = b⁻¹ • (a • u + b • v) - (b⁻¹ * a) • u := by
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul]
          module
        _ = _ := by rw [hab]; simp [neg_mul, neg_smul]
    exact hvspan (hv ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u)))
  refine ⟨?_, hb⟩
  simpa [hb, hu] using hab

/-- The perpendicular independent pair can be chosen in any full integral
module, by clearing its two rational denominators. -/
theorem lattice_independent_perpendicular_pair (Ω : BilinForm ℚ V)
    [FiniteDimensional ℚ V] (hdim : 4 ≤ Module.finrank ℚ V)
    (Λ : Submodule ℤ V) (hspan : Submodule.span ℚ (Λ : Set V) = ⊤) :
    ∃ u ∈ Λ, ∃ v ∈ Λ, Ω u v = 0 ∧
      (∀ a b : ℚ, a • u + b • v = 0 → a = 0 ∧ b = 0) := by
  obtain ⟨u, v, huv, hlin⟩ := exists_independent_perpendicular_pair Ω hdim
  have hu : u ∈ Submodule.span ℚ (Λ : Set V) := by rw [hspan]; trivial
  have hv : v ∈ Submodule.span ℚ (Λ : Set V) := by rw [hspan]; trivial
  obtain ⟨n, hn, hnu⟩ := exists_int_smul_mem_of_mem_span Λ u hu
  obtain ⟨m, hm, hmv⟩ := exists_int_smul_mem_of_mem_span Λ v hv
  refine ⟨(n : ℚ) • u, hnu, (m : ℚ) • v, hmv, ?_, ?_⟩
  · simp [huv]
  · intro a b hab
    have hp := hlin (a * (n : ℚ)) (b * (m : ℚ)) (by simpa [smul_smul] using hab)
    exact ⟨(mul_eq_zero.mp hp.1).resolve_right (Int.cast_ne_zero.mpr hn),
      (mul_eq_zero.mp hp.2).resolve_right (Int.cast_ne_zero.mpr hm)⟩

/-- In dimension at least four, the perpendicular space of a fixed nonzero
vector contains two directions independent modulo that vector. -/
theorem exists_three_independent_perpendicular (Q : BilinForm ℚ V)
    [FiniteDimensional ℚ V] (hdim : 4 ≤ Module.finrank ℚ V)
    (u : V) (hu0 : u ≠ 0) :
    ∃ w₁ w₂ : V, Q u w₁ = 0 ∧ Q u w₂ = 0 ∧
      (∀ a b c : ℚ, a • u + b • w₁ + c • w₂ = 0 → a = 0 ∧ b = 0 ∧ c = 0) := by
  classical
  have hker := (Q u).finrank_range_add_finrank_ker
  have hrange : Module.finrank ℚ (LinearMap.range (Q u)) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range (Q u))
  have hnot₁ : ¬ (Q u).ker ≤ Submodule.span ℚ {u} := by
    intro hle
    have hle' := Submodule.finrank_mono hle
    rw [finrank_span_singleton hu0] at hle'
    omega
  obtain ⟨w₁, hw₁ker, hw₁span⟩ := SetLike.not_le_iff_exists.mp hnot₁
  have hlin₂ : ∀ a b : ℚ, a • u + b • w₁ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hb : b = 0 := by
      by_contra hb
      have heq : w₁ = (-b⁻¹ * a) • u := by
        calc
          w₁ = b⁻¹ • (a • u + b • w₁) - (b⁻¹ * a) • u := by
            rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul]
            module
          _ = _ := by rw [hab]; simp [neg_mul, neg_smul]
      exact hw₁span (heq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u)))
    refine ⟨?_, hb⟩
    simpa [hb, hu0] using hab
  have hspanrank : Module.finrank ℚ (Submodule.span ℚ {u, w₁}) ≤ 2 := by
    have hs := finrank_span_finset_le_card (R := ℚ) ({u, w₁} : Finset V)
    have hc := Finset.card_pair_eq_one_or_two (a := u) (b := w₁)
    change Module.finrank ℚ (Submodule.span ℚ (↑({u, w₁} : Finset V) : Set V)) ≤ _ at hs
    have hcoe : (↑({u, w₁} : Finset V) : Set V) = {u, w₁} := by ext x; simp
    rw [hcoe] at hs
    omega
  have hnot₂ : ¬ (Q u).ker ≤ Submodule.span ℚ {u, w₁} := by
    intro hle
    have hle' := Submodule.finrank_mono hle
    omega
  obtain ⟨w₂, hw₂ker, hw₂span⟩ := SetLike.not_le_iff_exists.mp hnot₂
  refine ⟨w₁, w₂, hw₁ker, hw₂ker, ?_⟩
  intro a b c hab
  have hc : c = 0 := by
    by_contra hc
    have heq : w₂ = (-c⁻¹ * a) • u + (-c⁻¹ * b) • w₁ := by
      calc
        w₂ = c⁻¹ • (a • u + b • w₁ + c • w₂) -
          (c⁻¹ * a) • u - (c⁻¹ * b) • w₁ := by
            simp only [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
            module
        _ = _ := by rw [hab]; module
    apply hw₂span
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hab' : a • u + b • w₁ = 0 := by simpa [hc] using hab
  exact ⟨(hlin₂ a b hab').1, (hlin₂ a b hab').2, hc⟩

/-- The three directions for the Eichler ℤ² construction can all be chosen
integral in any full lattice. -/
theorem lattice_three_independent_perpendicular (Q : BilinForm ℚ V)
    [FiniteDimensional ℚ V] (hdim : 4 ≤ Module.finrank ℚ V)
    (Λ : Submodule ℤ V) (hspan : Submodule.span ℚ (Λ : Set V) = ⊤)
    (u₀ : V) (hu₀ : u₀ ≠ 0) (hiso : Q u₀ u₀ = 0) :
    ∃ u ∈ Λ, ∃ w₁ ∈ Λ, ∃ w₂ ∈ Λ, u ≠ 0 ∧ Q u u = 0 ∧
      Q u w₁ = 0 ∧ Q u w₂ = 0 ∧
      (∀ a b c : ℚ, a • u + b • w₁ + c • w₂ = 0 → a = 0 ∧ b = 0 ∧ c = 0) := by
  obtain ⟨w₁, w₂, hw₁, hw₂, hlin⟩ := exists_three_independent_perpendicular Q hdim u₀ hu₀
  have hall (x : V) : x ∈ Submodule.span ℚ (Λ : Set V) := by rw [hspan]; trivial
  obtain ⟨n, hn, hnu⟩ := exists_int_smul_mem_of_mem_span Λ u₀ (hall u₀)
  obtain ⟨m₁, hm₁, hmw₁⟩ := exists_int_smul_mem_of_mem_span Λ w₁ (hall w₁)
  obtain ⟨m₂, hm₂, hmw₂⟩ := exists_int_smul_mem_of_mem_span Λ w₂ (hall w₂)
  have hnQ : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hm₁Q : (m₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm₁
  have hm₂Q : (m₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm₂
  refine ⟨(n : ℚ) • u₀, hnu, (m₁ : ℚ) • w₁, hmw₁, (m₂ : ℚ) • w₂, hmw₂,
    smul_ne_zero hnQ hu₀, ?_, ?_, ?_, ?_⟩
  · simp [hiso]
  · simp [hw₁]
  · simp [hw₂]
  · intro a b c hab
    have hp := hlin (a * (n : ℚ)) (b * (m₁ : ℚ)) (c * (m₂ : ℚ))
      (by simpa [smul_smul] using hab)
    exact ⟨(mul_eq_zero.mp hp.1).resolve_right hnQ,
      (mul_eq_zero.mp hp.2.1).resolve_right hm₁Q,
      (mul_eq_zero.mp hp.2.2).resolve_right hm₂Q⟩

end RationalLattice

section IntegralGroups

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Rational automorphisms preserving both a bilinear form and an integral
lattice. For symmetric `Q`, this is the manuscript's `Orth(Q)(ℤ)`. -/
def integralFormGroup (Q : BilinForm ℚ V) (Λ : Submodule ℤ V) :
    Subgroup (V ≃ₗ[ℚ] V) where
  carrier := {g | (∀ x y, Q (g x) (g y) = Q x y) ∧ ∀ x, g x ∈ Λ ↔ x ∈ Λ}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    refine ⟨?_, ?_⟩
    · intro x y
      change Q (g (h x)) (g (h y)) = Q x y
      rw [hg.1, hh.1]
    · intro x
      change g (h x) ∈ Λ ↔ x ∈ Λ
      rw [hg.2, hh.2]
  inv_mem' := by
    intro g hg
    refine ⟨?_, ?_⟩
    · intro x y
      simpa using (hg.1 (g.symm x) (g.symm y)).symm
    · intro x
      simpa using (hg.2 (g.symm x)).symm

/-- Integral membership of the denominator-cleared Eichler automorphism. -/
theorem eichler_mem_integralFormGroup (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (Λ : Submodule ℤ V) (m : ℤ)
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ z : ℤ, (m : ℚ) * Q x y = (z : ℚ))
    (u w₀ : V) (huΛ : u ∈ Λ) (hwΛ : w₀ ∈ Λ)
    (hu : Q u u = 0) (hw : Q u w₀ = 0) :
    eichlerLinearEquiv Q hQ u (((2 * m ^ 2 : ℤ) : ℚ) • w₀) hu
      (by simp [hw]) ∈ integralFormGroup Q Λ := by
  refine ⟨?_, ?_⟩
  · intro x y
    exact eichler_preserves Q hQ u _ x y hu (by simp [hw])
  · intro x
    constructor
    · intro hx
      have hi := eichler_mem_lattice Q Λ m hint u (-w₀)
        (eichler Q u (((2 * m ^ 2 : ℤ) : ℚ) • w₀) x) huΛ (Λ.neg_mem hwΛ) hx
      simp only [smul_neg] at hi
      rw [eichler_neg Q hQ u (((2 * m ^ 2 : ℤ) : ℚ) • w₀) x hu
        (by simp [hw])] at hi
      exact hi
    · exact eichler_mem_lattice Q Λ m hint u w₀ x huΛ hwΛ

/-- Symplectic transvection with an arbitrary rational parameter. -/
def symplecticTransvection (Ω : BilinForm ℚ V) (hΩ : Ω.IsAlt) (u : V) (a : ℚ) :
    V ≃ₗ[ℚ] V :=
  { (LinearMap.id + a • Density.transvection Ω u : V →ₗ[ℚ] V) with
    invFun := fun x => x - (a * Ω u x) • u
    left_inv := by
      intro x
      simp only [LinearMap.toFun_eq_coe, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.smul_apply, Density.transvection_apply, smul_smul,
        map_add, map_smul, hΩ.self_eq_zero u, smul_eq_mul,
        mul_zero, add_zero]
      module
    right_inv := by
      intro x
      simp only [LinearMap.toFun_eq_coe, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.smul_apply, Density.transvection_apply, smul_smul,
        map_sub, map_smul, hΩ.self_eq_zero u, mul_zero]
      module }

@[simp] theorem symplecticTransvection_apply (Ω : BilinForm ℚ V) (hΩ : Ω.IsAlt)
    (u : V) (a : ℚ) (x : V) :
    symplecticTransvection Ω hΩ u a x = x + (a * Ω u x) • u := by
  simp [symplecticTransvection, smul_smul]

/-- The transvection is symplectic. -/
theorem symplecticTransvection_preserves (Ω : BilinForm ℚ V) (hΩ : Ω.IsAlt)
    (u : V) (a : ℚ) (x y : V) :
    Ω (symplecticTransvection Ω hΩ u a x) (symplecticTransvection Ω hΩ u a y) =
      Ω x y := by
  simpa only [symplecticTransvection_apply, Density.transvection_apply, smul_smul] using
    Density.transvection_parameter_preserves Ω hΩ u x y a

/-- The one-parameter subgroup law. -/
theorem symplecticTransvection_add (Ω : BilinForm ℚ V) (hΩ : Ω.IsAlt)
    (u : V) (a b : ℚ) :
    symplecticTransvection Ω hΩ u a * symplecticTransvection Ω hΩ u b =
      symplecticTransvection Ω hΩ u (a + b) := by
  ext x
  simp only [LinearEquiv.mul_apply, symplecticTransvection_apply,
    map_add, map_smul, hΩ.self_eq_zero u]
  module

/-- Transvections in orthogonal directions commute, as used in `prop:index`(a). -/
theorem symplecticTransvection_commute (Ω : BilinForm ℚ V) (hΩ : Ω.IsAlt)
    (u v : V) (huv : Ω u v = 0) (a b : ℚ) :
    Commute (symplecticTransvection Ω hΩ u a) (symplecticTransvection Ω hΩ v b) := by
  have hvu : Ω v u = 0 := by rw [← hΩ.neg_eq u v, huv, neg_zero]
  apply LinearEquiv.ext
  intro x
  simp only [LinearEquiv.mul_apply, symplecticTransvection_apply,
    map_add, map_smul, huv, hvu, mul_zero]
  module

/-- Integrality of a transvection whose scalar pairings are integers. -/
theorem symplecticTransvection_mem_integralFormGroup (Ω : BilinForm ℚ V)
    (hΩ : Ω.IsAlt) (Λ : Submodule ℤ V) (u : V) (a : ℚ) (hu : u ∈ Λ)
    (hint : ∀ x ∈ Λ, ∃ z : ℤ, a * Ω u x = (z : ℚ)) :
    symplecticTransvection Ω hΩ u a ∈ integralFormGroup Ω Λ := by
  refine ⟨symplecticTransvection_preserves Ω hΩ u a, ?_⟩
  have hmap : ∀ x ∈ Λ, symplecticTransvection Ω hΩ u a x ∈ Λ := by
    intro x hx
    obtain ⟨z, hz⟩ := hint x hx
    rw [symplecticTransvection_apply, hz, Int.cast_smul_eq_zsmul]
    exact Λ.add_mem hx (Λ.smul_mem z hu)
  have hinv : ∀ x ∈ Λ, symplecticTransvection Ω hΩ u (-a) x ∈ Λ := by
    intro x hx
    obtain ⟨z, hz⟩ := hint x hx
    rw [symplecticTransvection_apply, neg_mul, hz, ← Int.cast_neg,
      Int.cast_smul_eq_zsmul]
    exact Λ.add_mem hx (Λ.smul_mem (-z) hu)
  intro x
  refine ⟨?_, hmap x⟩
  intro hx
  have hi := hinv _ hx
  have hid : symplecticTransvection Ω hΩ u (-a) * symplecticTransvection Ω hΩ u a = 1 := by
    rw [symplecticTransvection_add]
    ext y
    simp
  simpa only [← LinearEquiv.mul_apply, hid, LinearEquiv.coe_one, id_eq] using hi

/-- Two commuting symplectic transvections, with independent parameters. -/
def symplecticPair (Ω : BilinForm ℚ V) (hΩ : Ω.IsAlt) (u v : V) (a b : ℚ) :
    V ≃ₗ[ℚ] V :=
  symplecticTransvection Ω hΩ u a * symplecticTransvection Ω hΩ v b

/-- Explicit action of the commuting pair. -/
theorem symplecticPair_apply (Ω : BilinForm ℚ V) (hΩ : Ω.IsAlt)
    (u v : V) (huv : Ω u v = 0) (a b : ℚ) (x : V) :
    symplecticPair Ω hΩ u v a b x = x + (a * Ω u x) • u + (b * Ω v x) • v := by
  simp only [symplecticPair, LinearEquiv.mul_apply, symplecticTransvection_apply,
    map_add, map_smul, huv, mul_zero]
  module

/-- Addition of both parameters corresponds to multiplication in the ambient group. -/
theorem symplecticPair_add (Ω : BilinForm ℚ V) (hΩ : Ω.IsAlt)
    (u v : V) (huv : Ω u v = 0) (a b c d : ℚ) :
    symplecticPair Ω hΩ u v a b * symplecticPair Ω hΩ u v c d =
      symplecticPair Ω hΩ u v (a + c) (b + d) := by
  have hvu : Ω v u = 0 := by rw [← hΩ.neg_eq u v, huv, neg_zero]
  ext x
  simp only [LinearEquiv.mul_apply, symplecticPair_apply Ω hΩ u v huv,
    map_add, map_smul, smul_eq_mul, huv, hvu, hΩ.self_eq_zero u, hΩ.self_eq_zero v]
  module

/-- The integer two-parameter subgroup of commuting transvections. -/
def symplecticZTwoHom (Ω : BilinForm ℚ V) (hΩ : Ω.IsAlt)
    (u v : V) (huv : Ω u v = 0) (m : ℤ) :
    Multiplicative (ℤ × ℤ) →* (V ≃ₗ[ℚ] V) where
  toFun z := symplecticPair Ω hΩ u v ((m : ℚ) * (z.toAdd.1 : ℚ))
    ((m : ℚ) * (z.toAdd.2 : ℚ))
  map_one' := by ext x; simp [symplecticPair_apply Ω hΩ u v huv]
  map_mul' z z' := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add,
      Int.cast_add, mul_add, symplecticPair_add Ω hΩ u v huv]

/-- Independence of the two rational directions makes the integer parameter
map injective. Thus the commuting transvections really generate a copy of ℤ². -/
theorem symplecticZTwoHom_injective (Ω : BilinForm ℚ V) (hΩ : Ω.IsAlt)
    (hnd : Ω.Nondegenerate) (u v : V) (huv : Ω u v = 0) (m : ℤ) (hm : m ≠ 0)
    (hlin : ∀ a b : ℚ, a • u + b • v = 0 → a = 0 ∧ b = 0) :
    Function.Injective (symplecticZTwoHom Ω hΩ u v huv m) := by
  have hu0 : u ≠ 0 := by
    intro h
    exact one_ne_zero (hlin 1 0 (by simp [h])).1
  have hv0 : v ≠ 0 := by
    intro h
    exact one_ne_zero (hlin 0 1 (by simp [h])).2
  have hexu : ∃ x : V, Ω u x ≠ 0 := by
    by_contra! h
    exact hu0 (hnd.1 u h)
  have hexv : ∃ x : V, Ω v x ≠ 0 := by
    by_contra! h
    exact hv0 (hnd.1 v h)
  intro z z' hz
  have hcoeff (x : V) :
      ((m : ℚ) * (z.toAdd.1 : ℚ) - (m : ℚ) * (z'.toAdd.1 : ℚ)) * Ω u x = 0 ∧
      ((m : ℚ) * (z.toAdd.2 : ℚ) - (m : ℚ) * (z'.toAdd.2 : ℚ)) * Ω v x = 0 := by
    have he := congrArg (fun g : V ≃ₗ[ℚ] V => g x) hz
    change symplecticPair Ω hΩ u v _ _ x = symplecticPair Ω hΩ u v _ _ x at he
    rw [symplecticPair_apply Ω hΩ u v huv, symplecticPair_apply Ω hΩ u v huv] at he
    apply hlin
    calc
      _ = (x + ((m : ℚ) * (z.toAdd.1 : ℚ) * Ω u x) • u +
          ((m : ℚ) * (z.toAdd.2 : ℚ) * Ω v x) • v) -
        (x + ((m : ℚ) * (z'.toAdd.1 : ℚ) * Ω u x) • u +
          ((m : ℚ) * (z'.toAdd.2 : ℚ) * Ω v x) • v) := by module
      _ = 0 := sub_eq_zero.mpr he
  obtain ⟨xu, hxu⟩ := hexu
  obtain ⟨xv, hxv⟩ := hexv
  have h1 := (mul_eq_zero.mp (hcoeff xu).1).resolve_right hxu
  have h2 := (mul_eq_zero.mp (hcoeff xv).2).resolve_right hxv
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hz1 : z.toAdd.1 = z'.toAdd.1 := by
    apply Int.cast_injective (α := ℚ)
    exact mul_left_cancel₀ hmQ (sub_eq_zero.mp h1)
  have hz2 : z.toAdd.2 = z'.toAdd.2 := by
    apply Int.cast_injective (α := ℚ)
    exact mul_left_cancel₀ hmQ (sub_eq_zero.mp h2)
  exact Multiplicative.toAdd.injective (Prod.ext hz1 hz2)

/-- The exact integral commuting ℤ² construction in `prop:index`(a), for an
independent pair in the lattice with zero symplectic pairing. -/
theorem integral_symplectic_contains_zTwo (Ω : BilinForm ℚ V) (hΩ : Ω.IsAlt)
    (hnd : Ω.Nondegenerate) (Λ : Submodule ℤ V) (u v : V)
    (hu : u ∈ Λ) (hv : v ∈ Λ) (huv : Ω u v = 0)
    (hlin : ∀ a b : ℚ, a • u + b • v = 0 → a = 0 ∧ b = 0)
    (m : ℤ) (hm : m ≠ 0)
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ z : ℤ, (m : ℚ) * Ω x y = (z : ℚ)) :
    ∃ f : Multiplicative (ℤ × ℤ) →* integralFormGroup Ω Λ, Function.Injective f := by
  let f := symplecticZTwoHom Ω hΩ u v huv m
  have hfmem (z : Multiplicative (ℤ × ℤ)) : f z ∈ integralFormGroup Ω Λ := by
    have hmem (w : V) (hw : w ∈ Λ) (j : ℤ) :
        symplecticTransvection Ω hΩ w ((m : ℚ) * (j : ℚ)) ∈ integralFormGroup Ω Λ := by
      apply symplecticTransvection_mem_integralFormGroup Ω hΩ Λ w _ hw
      intro x hx
      obtain ⟨k, hk⟩ := hint w hw x hx
      refine ⟨j * k, ?_⟩
      push_cast
      calc
        (m : ℚ) * (j : ℚ) * Ω w x = (j : ℚ) * ((m : ℚ) * Ω w x) := by ring
        _ = _ := by rw [hk]
    exact (integralFormGroup Ω Λ).mul_mem (hmem u hu z.toAdd.1) (hmem v hv z.toAdd.2)
  refine ⟨f.codRestrict _ hfmem, ?_⟩
  intro a b hab
  exact symplecticZTwoHom_injective Ω hΩ hnd u v huv m hm hlin
    (congrArg Subtype.val hab)

/-- The resulting infinite-index criterion used by Proposition `prop:index`(a).
Only existence of the independent perpendicular integral pair and a common
pairing denominator remains to apply it to a particular sequence lattice. -/
theorem symplectic_index_eq_zero (Ω : BilinForm ℚ V) (hΩ : Ω.IsAlt)
    (hnd : Ω.Nondegenerate) (Λ : Submodule ℤ V) (u v : V)
    (hu : u ∈ Λ) (hv : v ∈ Λ) (huv : Ω u v = 0)
    (hlin : ∀ a b : ℚ, a • u + b • v = 0 → a = 0 ∧ b = 0)
    (m : ℤ) (hm : m ≠ 0)
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ z : ℤ, (m : ℚ) * Ω x y = (z : ℚ))
    (H : Subgroup (integralFormGroup Ω Λ))
    (hH : ∀ f : Multiplicative (ℤ × ℤ) →* H, ¬ Function.Injective f) : H.index = 0 := by
  obtain ⟨f, hf⟩ := integral_symplectic_contains_zTwo Ω hΩ hnd Λ u v hu hv huv hlin m hm hint
  exact index_eq_zero_of_no_embedding H f hf hH

/-- The symplectic arithmetic obstruction of `prop:index`(a): in dimension
at least four, absence of a subgroup isomorphic to ℤ² forces infinite index
in the full group of integral symplectic isometries. -/
theorem symplectic_integral_index_eq_zero (Ω : BilinForm ℚ V) (hΩ : Ω.IsAlt)
    (hnd : Ω.Nondegenerate) [FiniteDimensional ℚ V]
    (hdim : 4 ≤ Module.finrank ℚ V) (Λ : Submodule ℤ V) (hfg : Λ.FG)
    (hspan : Submodule.span ℚ (Λ : Set V) = ⊤)
    (H : Subgroup (integralFormGroup Ω Λ))
    (hH : ∀ f : Multiplicative (ℤ × ℤ) →* H, ¬ Function.Injective f) : H.index = 0 := by
  obtain ⟨u, hu, v, hv, huv, hlin⟩ :=
    lattice_independent_perpendicular_pair Ω hdim Λ hspan
  obtain ⟨m, hm, hint⟩ := fg_bilinear_common_denominator Ω Λ hfg
  exact symplectic_index_eq_zero Ω hΩ hnd Λ u v hu hv huv hlin m hm hint H hH

/-- The two-parameter part of the Eichler family. -/
def eichlerZTwoHom (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (u w₁ w₂ : V) (hu : Q u u = 0) (hw₁ : Q u w₁ = 0) (hw₂ : Q u w₂ = 0)
    (k : ℚ) : Multiplicative (ℤ × ℤ) →* (V ≃ₗ[ℚ] V) where
  toFun z := eichlerLinearEquiv Q hQ u
    (k • ((z.toAdd.1 : ℚ) • w₁ + (z.toAdd.2 : ℚ) • w₂)) hu (by simp [hw₁, hw₂])
  map_one' := by ext x; simp
  map_mul' z z' := by
    ext x
    change eichler Q u _ x = eichler Q u _ (eichler Q u _ x)
    rw [eichler_add Q hQ u _ _ x hu (by simp [hw₁, hw₂]) (by simp [hw₁, hw₂])]
    congr 1
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Int.cast_add]
    module

/-- Independence modulo the isotropic direction makes the Eichler parameter
map injective. -/
theorem eichlerZTwoHom_injective (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (hnd : Q.Nondegenerate) (u w₁ w₂ : V) (hu0 : u ≠ 0)
    (hu : Q u u = 0) (hw₁ : Q u w₁ = 0) (hw₂ : Q u w₂ = 0)
    (hlin : ∀ a b c : ℚ, a • u + b • w₁ + c • w₂ = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (k : ℚ) (hk : k ≠ 0) :
    Function.Injective (eichlerZTwoHom Q hQ u w₁ w₂ hu hw₁ hw₂ k) := by
  let f := eichlerZTwoHom Q hQ u w₁ w₂ hu hw₁ hw₂ k
  apply f.ker_eq_bot_iff.mp
  apply bot_unique
  intro z hz
  change z = 1
  change f z = 1 at hz
  have hex : ∃ x : V, Q x u ≠ 0 := by
    by_contra! h
    exact hu0 (hnd.2 u h)
  obtain ⟨x, hx⟩ := hex
  have hz' := congrArg (fun g : V ≃ₗ[ℚ] V => g x) hz
  change eichler Q u (k • ((z.toAdd.1 : ℚ) • w₁ + (z.toAdd.2 : ℚ) • w₂)) x = x at hz'
  obtain ⟨c, hc⟩ := eichler_eq_id_imp_parallel Q u _ x hx hz'
  have hi := hlin (-c) (k * (z.toAdd.1 : ℚ)) (k * (z.toAdd.2 : ℚ)) (by
    calc
      _ = k • ((z.toAdd.1 : ℚ) • w₁ + (z.toAdd.2 : ℚ) • w₂) - c • u := by module
      _ = 0 := sub_eq_zero.mpr hc)
  have hz1 : z.toAdd.1 = 0 := by
    apply Int.cast_injective (α := ℚ)
    simpa using (mul_eq_zero.mp hi.2.1).resolve_left hk
  have hz2 : z.toAdd.2 = 0 := by
    apply Int.cast_injective (α := ℚ)
    simpa using (mul_eq_zero.mp hi.2.2).resolve_left hk
  apply Multiplicative.toAdd.injective
  exact Prod.ext hz1 hz2

/-- Integral orthogonal points contain ℤ² when three independent lattice
directions `u,w₁,w₂` have the manuscript's isotropic/perpendicular relations. -/
theorem integral_orthogonal_contains_zTwo (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (hnd : Q.Nondegenerate) (Λ : Submodule ℤ V) (hfg : Λ.FG)
    (u w₁ w₂ : V) (huΛ : u ∈ Λ) (hw₁Λ : w₁ ∈ Λ) (hw₂Λ : w₂ ∈ Λ)
    (hu0 : u ≠ 0) (hu : Q u u = 0) (hw₁ : Q u w₁ = 0) (hw₂ : Q u w₂ = 0)
    (hlin : ∀ a b c : ℚ, a • u + b • w₁ + c • w₂ = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    ∃ f : Multiplicative (ℤ × ℤ) →* integralFormGroup Q Λ, Function.Injective f := by
  obtain ⟨m, hm, hint⟩ := fg_bilinear_common_denominator Q Λ hfg
  let k : ℚ := ((2 * m ^ 2 : ℤ) : ℚ)
  have hk : k ≠ 0 := by
    dsimp [k]
    exact Int.cast_ne_zero.mpr (mul_ne_zero (by decide) (pow_ne_zero _ hm))
  let f := eichlerZTwoHom Q hQ u w₁ w₂ hu hw₁ hw₂ k
  have hfmem (z : Multiplicative (ℤ × ℤ)) : f z ∈ integralFormGroup Q Λ := by
    have hwΛ : (z.toAdd.1 : ℚ) • w₁ + (z.toAdd.2 : ℚ) • w₂ ∈ Λ := by
      simp only [Int.cast_smul_eq_zsmul]
      exact Λ.add_mem (Λ.smul_mem _ hw₁Λ) (Λ.smul_mem _ hw₂Λ)
    exact eichler_mem_integralFormGroup Q hQ Λ m hint u _ huΛ hwΛ hu (by simp [hw₁, hw₂])
  refine ⟨f.codRestrict _ hfmem, ?_⟩
  intro a b hab
  exact eichlerZTwoHom_injective Q hQ hnd u w₁ w₂ hu0 hu hw₁ hw₂ hlin k hk
    (congrArg Subtype.val hab)

/-- Lemma `lem:eichler`(a): each finite-index subgroup of the integral
orthogonal group of a nondegenerate isotropic rational form in dimension at
least four contains a copy of ℤ². -/
theorem orthogonal_finiteIndex_contains_zTwo (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (hnd : Q.Nondegenerate) [FiniteDimensional ℚ V]
    (hdim : 4 ≤ Module.finrank ℚ V) (Λ : Submodule ℤ V) (hfg : Λ.FG)
    (hspan : Submodule.span ℚ (Λ : Set V) = ⊤)
    (u₀ : V) (hu₀ : u₀ ≠ 0) (hiso : Q u₀ u₀ = 0)
    (H : Subgroup (integralFormGroup Q Λ)) (hH : H.index ≠ 0) :
    ∃ f : Multiplicative (ℤ × ℤ) →* H, Function.Injective f := by
  obtain ⟨u, huΛ, w₁, hw₁Λ, w₂, hw₂Λ, hu0, hu, hw₁, hw₂, hlin⟩ :=
    lattice_three_independent_perpendicular Q hdim Λ hspan u₀ hu₀ hiso
  obtain ⟨f, hf⟩ := integral_orthogonal_contains_zTwo Q hQ hnd Λ hfg
    u w₁ w₂ huΛ hw₁Λ hw₂Λ hu0 hu hw₁ hw₂ hlin
  exact finiteIndex_inherits_embedding H hH f hf

/-- The orbit-pairing index obstruction of `lem:eichler`(b), with its rational
isotropic direction and positive perpendicular direction made explicit. -/
theorem eichler_orbit_index_obstruction (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (Λ : Submodule ℤ V) (m : ℤ)
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ z : ℤ, (m : ℚ) * Q x y = (z : ℚ))
    (u w₀ e : V) (huΛ : u ∈ Λ) (hwΛ : w₀ ∈ Λ)
    (hu : Q u u = 0) (hw : Q u w₀ = 0)
    (hwpos : 0 < Q (((2 * m ^ 2 : ℤ) : ℚ) • w₀) (((2 * m ^ 2 : ℤ) : ℚ) • w₀))
    (heu : Q e u ≠ 0)
    (H : Subgroup (integralFormGroup Q Λ))
    (hpositive : ∀ g ∈ H, 0 < Q e (g.val e)) : H.index = 0 := by
  let w := (((2 * m ^ 2 : ℤ) : ℚ) • w₀)
  have hwp : Q u w = 0 := by simp [w, hw]
  let T : integralFormGroup Q Λ :=
    ⟨eichlerLinearEquiv Q hQ u w hu hwp,
      eichler_mem_integralFormGroup Q hQ Λ m hint u w₀ huΛ hwΛ hu hw⟩
  apply index_eq_zero_of_positive_quadratic_orbit H
    (fun g => Q e (g.val e)) T (Q e e) ((1 / 2 : ℚ) * Q w w * (Q e u) ^ 2)
  · exact mul_pos (mul_pos (by norm_num) hwpos) (sq_pos_of_ne_zero heu)
  · intro n
    change Q e ((eichlerLinearEquiv Q hQ u w hu hwp ^ n) e) = _
    rw [eichlerLinearEquiv_pow_self_pair Q hQ u w e hu hwp]
    ring
  · exact hpositive

/-- A positive definite rational plane supplies a positive rational vector
perpendicular to any prescribed direction. -/
theorem positive_plane_perpendicular_vector (Q : BilinForm ℚ V)
    [FiniteDimensional ℚ V] (P : Submodule ℚ V) (hdim : 2 ≤ Module.finrank ℚ P)
    (hpos : ∀ x ∈ P, x ≠ 0 → 0 < Q x x) (u : V) :
    ∃ w : V, Q u w = 0 ∧ 0 < Q w w := by
  let f : P →ₗ[ℚ] ℚ := (Q u).comp P.subtype
  have hker := f.finrank_range_add_finrank_ker
  have hrange : Module.finrank ℚ f.range ≤ 1 := by
    simpa using Submodule.finrank_le f.range
  have hkerpos : 0 < Module.finrank ℚ f.ker := by omega
  obtain ⟨w, hw⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℚ)).mp hkerpos
  have hwV : (w.1 : V) ≠ 0 := by
    intro hz
    apply hw
    apply Subtype.ext
    exact Subtype.ext hz
  refine ⟨(w.1 : V), w.2, hpos _ w.1.2 hwV⟩

/-- All of the orbit obstruction in `lem:eichler`(b), expressed using a
positive definite rational plane. Translating the real signature condition
`a ≥ 2` into such a plane is the separate rational-density bridge. -/
theorem orthogonal_index_eq_zero_of_positive_plane (Q : BilinForm ℚ V)
    (hQ : Q.IsSymm) (hnd : Q.Nondegenerate) [FiniteDimensional ℚ V]
    (Λ : Submodule ℤ V) (hfg : Λ.FG)
    (hspan : Submodule.span ℚ (Λ : Set V) = ⊤)
    (u₀ : V) (hu₀ : u₀ ≠ 0) (hiso : Q u₀ u₀ = 0)
    (P : Submodule ℚ V) (hPdim : 2 ≤ Module.finrank ℚ P)
    (hPpos : ∀ x ∈ P, x ≠ 0 → 0 < Q x x)
    (e : V) (H : Subgroup (integralFormGroup Q Λ))
    (hpositive : ∀ g ∈ H, 0 < Q e (g.val e)) : H.index = 0 := by
  have hepos : 0 < Q e e := by simpa using hpositive 1 H.one_mem
  have he : e ≠ 0 := by intro he; simp [he] at hepos
  obtain ⟨u, hu, heu⟩ := exists_isotropic_pairing_ne_zero Q hQ hnd u₀ hu₀ hiso e he
  have hall (x : V) : x ∈ Submodule.span ℚ (Λ : Set V) := by rw [hspan]; trivial
  obtain ⟨n, hn, hnΛ⟩ := exists_int_smul_mem_of_mem_span Λ u (hall u)
  let u' := (n : ℚ) • u
  have hu' : Q u' u' = 0 := by simp [u', hu]
  have heu' : Q e u' ≠ 0 := by
    simp only [u', BilinForm.smul_right]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) heu
  obtain ⟨w, hw, hwpos⟩ := positive_plane_perpendicular_vector Q P hPdim hPpos u'
  obtain ⟨j, hj, hjΛ⟩ := exists_int_smul_mem_of_mem_span Λ w (hall w)
  let w' := (j : ℚ) • w
  have hwp : Q u' w' = 0 := by simp [w', hw]
  have hw'pos : 0 < Q w' w' := by
    simp only [w', BilinForm.smul_left, BilinForm.smul_right]
    have hjQ : (j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hj
    nlinarith [sq_pos_of_ne_zero hjQ]
  obtain ⟨m, hm, hint⟩ := fg_bilinear_common_denominator Q Λ hfg
  have hk : (((2 * m ^ 2 : ℤ) : ℚ)) ≠ 0 := by
    exact Int.cast_ne_zero.mpr (mul_ne_zero (by decide) (pow_ne_zero _ hm))
  apply eichler_orbit_index_obstruction Q hQ Λ m hint u' w' e hnΛ hjΛ hu' hwp
    ?_ heu' H hpositive
  simp only [BilinForm.smul_left, BilinForm.smul_right]
  nlinarith [sq_pos_of_ne_zero hk]

/-- The last nonzero vector in a nilpotent Jordan chain belongs to both the
image and the kernel. This argument needs no Jordan decomposition theorem. -/
theorem nilpotent_exists_nonzero_fixed_image (J : Module.End ℚ V)
    (hJ : J ≠ 0) (hnil : IsNilpotent J) : ∃ x : V, J x ≠ 0 ∧ J (J x) = 0 := by
  classical
  have hexv : ∃ v : V, J v ≠ 0 := by
    by_contra! h
    exact hJ (LinearMap.ext h)
  obtain ⟨v, hv⟩ := hexv
  obtain ⟨N, hN⟩ := hnil
  have hex : ∃ n : ℕ, (J ^ n) v = 0 := ⟨N, by rw [hN]; rfl⟩
  let n := Nat.find hex
  have hn : (J ^ n) v = 0 := Nat.find_spec hex
  have hn2 : 2 ≤ n := by
    by_contra h
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with hzero | hone
    · have hv0 : v = 0 := by simpa [hzero] using hn
      exact hv (by simp [hv0])
    · exact hv (by simpa [hone] using hn)
  have hprev : (J ^ (n - 1)) v ≠ 0 := Nat.find_min hex (by omega)
  refine ⟨(J ^ (n - 2)) v, ?_, ?_⟩
  · have hpow : J ((J ^ (n - 2)) v) = (J ^ (n - 1)) v := by
      change (J * J ^ (n - 2)) v = _
      rw [← pow_succ']
      congr 2
      omega
    rwa [hpow]
  · have hpow : J (J ((J ^ (n - 2)) v)) = (J ^ n) v := by
      change (J * (J * J ^ (n - 2))) v = _
      rw [← pow_succ', ← pow_succ']
      congr 2
      omega
    rw [hpow, hn]

/-- A nontrivial rational unipotent isometry supplies the rational isotropic
vector needed in `prop:index`(b). Only the rational Jordan decomposition from
an arbitrary non-semisimple isometry remains outside this lemma. -/
theorem nontrivial_unipotent_isometry_isotropic (Q : BilinForm ℚ V)
    (g : V ≃ₗ[ℚ] V) (hg : ∀ x y, Q (g x) (g y) = Q x y)
    (hne : g ≠ 1) (hnil : IsNilpotent (g.toLinearMap - 1 : Module.End ℚ V)) :
    ∃ u : V, u ≠ 0 ∧ Q u u = 0 := by
  let J : Module.End ℚ V := g.toLinearMap - 1
  have hJ : J ≠ 0 := by
    intro h
    apply hne
    ext x
    have he := congrArg (fun L : Module.End ℚ V => L x) h
    simpa only [J, LinearMap.sub_apply, LinearEquiv.coe_coe,
      Module.End.one_apply, LinearMap.zero_apply, sub_eq_zero] using he
  obtain ⟨x, hx, hfix⟩ := nilpotent_exists_nonzero_fixed_image J hJ hnil
  have hfixg : g (J x) = J x := by
    change g (J x) - J x = 0 at hfix
    exact sub_eq_zero.mp hfix
  have hp := hg x (J x)
  rw [hfixg] at hp
  refine ⟨J x, hx, ?_⟩
  change Q (g x - x) (J x) = 0
  rw [BilinForm.sub_left, hp, sub_self]

/-- The orthogonal infinite-index obstruction given a concrete nontrivial
unipotent isometry; its dimension and lattice assumptions are the manuscript's. -/
theorem orthogonal_index_eq_zero_of_unipotent (Q : BilinForm ℚ V) (hQ : Q.IsSymm)
    (hnd : Q.Nondegenerate) [FiniteDimensional ℚ V]
    (hdim : 4 ≤ Module.finrank ℚ V) (Λ : Submodule ℤ V) (hfg : Λ.FG)
    (hspan : Submodule.span ℚ (Λ : Set V) = ⊤)
    (g : V ≃ₗ[ℚ] V) (hg : ∀ x y, Q (g x) (g y) = Q x y)
    (hne : g ≠ 1) (hnil : IsNilpotent (g.toLinearMap - 1 : Module.End ℚ V))
    (H : Subgroup (integralFormGroup Q Λ))
    (hH : ∀ f : Multiplicative (ℤ × ℤ) →* H, ¬ Function.Injective f) : H.index = 0 := by
  obtain ⟨u, hu, hiso⟩ := nontrivial_unipotent_isometry_isotropic Q g hg hne hnil
  by_contra hi
  obtain ⟨f, hf⟩ := orthogonal_finiteIndex_contains_zTwo Q hQ hnd hdim Λ hfg hspan u hu hiso H hi
  exact hH f hf

end IntegralGroups

end HGM
