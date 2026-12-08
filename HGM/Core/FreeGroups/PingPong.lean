import HGM.Core.Companion.Basic
import HGM.Core.Reversible.RankOne
import HGM.Core.Reversible.Separation
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# Ping-pong and the finite-order obstruction

Group-theoretic lemmas used in `prop:pingpong`, `prop:base-group` and
`lem:finite-order` of Part I. The geometric construction of the projective
ping-pong domains is a separate obligation.
-/

noncomputable section

namespace HGM
namespace PingPong

universe u

open Monoid CoprodI
open scoped Pointwise

/-- A nonempty reduced word in a free product never represents the identity. -/
theorem neWord_prod_ne_one {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {i j : ι} (w : CoprodI.NeWord G i j) : w.prod ≠ 1 := by
  classical
  intro hw
  have he : w.toWord = CoprodI.Word.empty := by
    apply (CoprodI.Word.equiv (M := G)).symm.injective
    change w.toWord.prod = CoprodI.Word.empty.prod
    simpa [CoprodI.NeWord.prod] using hw
  exact w.toList_ne_nil (congrArg CoprodI.Word.toList he)

/-- The word `(a b)^(n+1)` is reduced when its letters belong to distinct factors. -/
def alternatingWord {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {i j : ι} (hij : i ≠ j) (a : G i) (b : G j) (ha : a ≠ 1) (hb : b ≠ 1) :
    ℕ → CoprodI.NeWord G i j
  | 0 => .append (.singleton a ha) hij (.singleton b hb)
  | n + 1 => .append (alternatingWord hij a b ha hb n) hij.symm
      (.append (.singleton a ha) hij (.singleton b hb))

@[simp] theorem alternatingWord_prod {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {i j : ι} (hij : i ≠ j) (a : G i) (b : G j) (ha : a ≠ 1) (hb : b ≠ 1)
    (n : ℕ) :
    (alternatingWord hij a b ha hb n).prod =
      (CoprodI.of a * CoprodI.of b) ^ (n + 1) := by
  induction n with
  | zero => simp [alternatingWord]
  | succ n ih => simp [alternatingWord, ih, pow_succ]

/-- The group-theoretic fact in `lem:finite-order`: a product of nonidentity
letters from two distinct free factors has infinite order. -/
theorem not_isOfFinOrder_mul_of {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {i j : ι} (hij : i ≠ j) (a : G i) (b : G j) (ha : a ≠ 1) (hb : b ≠ 1) :
    ¬ IsOfFinOrder (CoprodI.of a * CoprodI.of b) := by
  intro hfin
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  rcases n with _ | n
  · exact (Nat.lt_irrefl 0 hn)
  · exact neWord_prod_ne_one (alternatingWord hij a b ha hb n)
      ((alternatingWord_prod hij a b ha hb n).trans he)

/-- Consequently a homomorphism identifying a product of nontrivial free-factor
letters with a finite-order element cannot be injective (`lem:finite-order`). -/
theorem not_injective_of_finite_order_product {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] {K : Type*} [Group K] (f : CoprodI G →* K)
    {i j : ι} (hij : i ≠ j) (a : G i) (b : G j) (ha : a ≠ 1) (hb : b ≠ 1)
    (hfin : IsOfFinOrder (f (CoprodI.of a) * f (CoprodI.of b))) :
    ¬ Function.Injective f := by
  intro hf
  apply not_isOfFinOrder_mul_of hij a b ha hb
  exact hf.isOfFinOrder_iff.mp (by simpa using hfin)

/-- The two factors in the four designs of `prop:pingpong`. -/
def Factors (H K : Type u) : Bool → Type u
  | false => H
  | true => K

instance factorsGroup {H K : Type u} [Group H] [Group K] (i : Bool) :
    Group (Factors H K i) := by
  cases i <;> simp only [Factors] <;> infer_instance

/-- A pair of homomorphisms, viewed as the family for the free-product lift. -/
def factorMaps {H K : Type u} {G : Type*} [Group H] [Group K] [Group G]
    (f : H →* G) (g : K →* G) : ∀ i, Factors H K i →* G
  | false => f
  | true => g

/-- The group-theoretic ping-pong theorem used in all four manuscript designs.
The power inclusions are formulated for every nonidentity element of each
factor, so this applies equally to finite and infinite cyclic factors. -/
theorem injective_lift_of_two_domains
    {H K : Type u} {G Ω : Type*} [Group H] [Group K] [Group G] [MulAction G Ω]
    (f : H →* G) (g : K →* G) (C Y : Set Ω)
    (hC : C.Nonempty) (hY : Y.Nonempty) (hdis : Disjoint C Y)
    (hcard : 3 ≤ Cardinal.mk H ∨ 3 ≤ Cardinal.mk K)
    (hreturn : ∀ h : H, h ≠ 1 → f h • Y ⊆ C)
    (hshift : ∀ k : K, k ≠ 1 → g k • C ⊆ Y) :
    Function.Injective (CoprodI.lift (factorMaps f g)) := by
  let D : Bool → Set Ω := fun i => if i then Y else C
  apply CoprodI.lift_injective_of_ping_pong (factorMaps f g) ?_ D ?_ ?_ ?_
  · right
    rcases hcard with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · intro i
    cases i
    · exact hC
    · exact hY
  · intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hij rfl).elim
  · intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hreturn
    · exact hshift
    · exact (hij rfl).elim

/-- The canonical map from the free product of the two cyclic subgroups. -/
def cyclicLift {G : Type*} [Group G] (u b : G) :
    CoprodI (Factors (Subgroup.zpowers u) (Subgroup.zpowers b)) →* G :=
  CoprodI.lift (factorMaps (Subgroup.zpowers u).subtype (Subgroup.zpowers b).subtype)

/-- The canonical free-product map has exactly the subgroup generated by the
cyclic factors as its image. -/
theorem cyclicLift_range {G : Type*} [Group G] (u b : G) :
    (cyclicLift u b).range = Subgroup.zpowers u ⊔ Subgroup.zpowers b := by
  rw [cyclicLift, CoprodI.range_eq_iSup, iSup_bool_eq]
  simp only [factorMaps]
  rw [Subgroup.range_subtype, Subgroup.range_subtype, sup_comm]

/-- The precise free-product assertion, with its canonical marked generators. -/
def IsFreePair {G : Type*} [Group G] (u b : G) : Prop :=
  Function.Injective (cyclicLift u b)

/-- An injective marked free-product map identifies the generated subgroup
with the free product. -/
def freeProductEquiv {G : Type*} [Group G] (u b : G) (h : IsFreePair u b) :
    CoprodI (Factors (Subgroup.zpowers u) (Subgroup.zpowers b)) ≃*
      ↥(Subgroup.zpowers u ⊔ Subgroup.zpowers b) :=
  (MonoidHom.ofInjective h).trans (MulEquiv.subgroupCongr (cyclicLift_range u b))

/-- Two-domain version specialized to the two cyclic subgroups. -/
theorem isFreePair_of_domains {G Ω : Type*} [Group G] [MulAction G Ω]
    (u b : G) (C Y : Set Ω) (hC : C.Nonempty) (hY : Y.Nonempty)
    (hdis : Disjoint C Y)
    (hcard : 3 ≤ Cardinal.mk (Subgroup.zpowers u) ∨
      3 ≤ Cardinal.mk (Subgroup.zpowers b))
    (hreturn : ∀ h : Subgroup.zpowers u, h ≠ 1 → (h : G) • Y ⊆ C)
    (hshift : ∀ k : Subgroup.zpowers b, k ≠ 1 → (k : G) • C ⊆ Y) :
    IsFreePair u b :=
  injective_lift_of_two_domains _ _ C Y hC hY hdis hcard hreturn hshift

/-- The exact abstract obstruction used in both parts of `lem:finite-order`.
This states failure of the marked free product of the actual cyclic subgroups. -/
theorem not_isFreePair_of_finite_order_mul {G : Type*} [Group G]
    (u b : G) (hu : u ≠ 1) (hb : b ≠ 1) (hfin : IsOfFinOrder (u * b)) :
    ¬ IsFreePair u b := by
  let a : Subgroup.zpowers u := ⟨u, Subgroup.mem_zpowers u⟩
  let k : Subgroup.zpowers b := ⟨b, Subgroup.mem_zpowers b⟩
  apply not_injective_of_finite_order_product (cyclicLift u b)
    (i := false) (j := true) (by decide) a k
  · intro h
    exact hu (congrArg Subtype.val h)
  · intro h
    exact hb (congrArg Subtype.val h)
  · simpa [cyclicLift, factorMaps, a, k] using hfin

/-- Part (a) of `lem:finite-order`, once the concrete matrices have supplied
nontrivial projective generators. -/
theorem finite_order_A_obstruction {G P : Type*} [Group G] [Group P]
    (π : G →* P) (A U B : G) (hA : A = U * B)
    (hU : π U ≠ 1) (hB : π B ≠ 1) (hfin : IsOfFinOrder A) :
    ¬ IsFreePair (π U) (π B) := by
  apply not_isFreePair_of_finite_order_mul (π U) (π B) hU hB
  simpa [hA] using π.isOfFinOrder hfin

/-- Part (b) of `lem:finite-order`, using `B=UA`, which follows from `U²=1`. -/
theorem finite_order_B_obstruction {G P : Type*} [Group G] [Group P]
    (π : G →* P) (A U B : G) (hB : B = U * A)
    (hU : π U ≠ 1) (hA : π A ≠ 1) (hfin : IsOfFinOrder B) :
    ¬ IsFreePair (π U) (π A) := by
  apply not_isFreePair_of_finite_order_mul (π U) (π A) hU hA
  simpa [hB] using π.isOfFinOrder hfin

/-- Iterating a first transfer followed by preservation gives every positive power. -/
theorem positive_power_transfer {G Ω : Type*} [Group G] [MulAction G Ω]
    (g : G) {C Y : Set Ω} (hfirst : ∀ x ∈ C, g • x ∈ Y)
    (hstable : ∀ y ∈ Y, g • y ∈ Y) (n : ℕ) :
    ∀ x ∈ C, g ^ (n + 1) • x ∈ Y := by
  induction n with
  | zero => simpa using hfirst
  | succ n ih =>
    intro x hx
    rw [pow_succ', mul_smul]
    exact hstable _ (ih x hx)

/-- Forward and backward one-step transfers give every nonzero integer power. -/
theorem nonzero_zpow_transfer {G Ω : Type*} [Group G] [MulAction G Ω]
    (g : G) {C Y : Set Ω}
    (hfirst : ∀ x ∈ C, g • x ∈ Y) (hstable : ∀ y ∈ Y, g • y ∈ Y)
    (hinvfirst : ∀ x ∈ C, g⁻¹ • x ∈ Y) (hinvstable : ∀ y ∈ Y, g⁻¹ • y ∈ Y)
    (k : ℤ) (hk : k ≠ 0) : ∀ x ∈ C, g ^ k • x ∈ Y := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact (hk rfl).elim
    | succ n =>
      change ∀ x ∈ C, g ^ ((n + 1 : ℕ) : ℤ) • x ∈ Y
      rw [zpow_natCast]
      exact positive_power_transfer g hfirst hstable n
  | negSucc n =>
    simpa only [zpow_negSucc, ← inv_pow] using
      positive_power_transfer g⁻¹ hinvfirst hinvstable n

/-- Reversing a forward inclusion gives the inverse inclusion. -/
theorem inverse_transfer_of_reversal {G Ω : Type*} [Group G] [MulAction G Ω]
    (e g : G) {C Y : Set Ω}
    (hrev : ∀ x : Ω, e • (g • (e • x)) = g⁻¹ • x)
    (hC : ∀ x ∈ C, e • x ∈ C) (hY : ∀ y ∈ Y, e • y ∈ Y)
    (hforward : ∀ x ∈ C, g • x ∈ Y) : ∀ x ∈ C, g⁻¹ • x ∈ Y := by
  intro x hx
  rw [← hrev]
  exact hY _ (hforward _ (hC _ hx))

/-- A disjoint-domain transfer under every positive power forces infinite order. -/
theorem not_isOfFinOrder_of_positive_transfers {G Ω : Type*} [Group G] [MulAction G Ω]
    (g : G) {C Y : Set Ω} (hC : C.Nonempty) (hdis : Disjoint C Y)
    (hfirst : ∀ x ∈ C, g • x ∈ Y) (hstable : ∀ y ∈ Y, g • y ∈ Y) :
    ¬ IsOfFinOrder g := by
  intro hfin
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  obtain ⟨x, hx⟩ := hC
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn)
  | succ n =>
    have hy := positive_power_transfer g hfirst hstable n x hx
    rw [he, one_smul] at hy
    exact Set.disjoint_left.mp hdis hx hy

/-- An infinite-order generator has a cyclic factor satisfying the cardinality
condition of ping-pong. -/
theorem three_le_card_zpowers_of_infinite_order {G : Type u} [Group G]
    (g : G) (hg : ¬ IsOfFinOrder g) : 3 ≤ Cardinal.mk (Subgroup.zpowers g) := by
  let f : ULift.{u} (Fin 3) → Subgroup.zpowers g := fun n =>
    ⟨g ^ (n.down : ℕ), Subgroup.npow_mem_zpowers g n.down⟩
  have hf : Function.Injective f := by
    intro n m hnm
    apply ULift.ext
    apply Fin.ext
    exact (injective_pow_iff_not_isOfFinOrder.mpr hg) (congrArg Subtype.val hnm)
  simpa using Cardinal.mk_le_of_injective hf

/-- Cyclic membership reduces the factor inclusions to the integer powers. -/
theorem isFreePair_of_zpow_domains {G Ω : Type*} [Group G] [MulAction G Ω]
    (u b : G) (C Y : Set Ω) (hC : C.Nonempty) (hY : Y.Nonempty)
    (hdis : Disjoint C Y)
    (hcard : 3 ≤ Cardinal.mk (Subgroup.zpowers u) ∨
      3 ≤ Cardinal.mk (Subgroup.zpowers b))
    (hreturn : ∀ k : ℤ, u ^ k ≠ 1 → ∀ y ∈ Y, u ^ k • y ∈ C)
    (hshift : ∀ k : ℤ, b ^ k ≠ 1 → ∀ x ∈ C, b ^ k • x ∈ Y) :
    IsFreePair u b := by
  apply isFreePair_of_domains u b C Y hC hY hdis hcard
  · rintro ⟨h, k, rfl⟩ hne _ ⟨y, hy, rfl⟩
    exact hreturn k (fun he => hne (Subtype.ext he)) y hy
  · rintro ⟨h, k, rfl⟩ hne _ ⟨x, hx, rfl⟩
    exact hshift k (fun he => hne (Subtype.ext he)) x hx

/-- The two infinite-order cyclic factors of the even paired design follow
from its one-step transfer, stability and reversal rules. -/
theorem even_reversible_domains_isFreePair {G Ω : Type*} [Group G] [MulAction G Ω]
    (u b e : G) (C Y : Set Ω) (hC : C.Nonempty) (hY : Y.Nonempty)
    (hdis : Disjoint C Y)
    (heC : ∀ x ∈ C, e • x ∈ C) (heY : ∀ y ∈ Y, e • y ∈ Y)
    (hru : ∀ x : Ω, e • (u • (e • x)) = u⁻¹ • x)
    (hrb : ∀ x : Ω, e • (b • (e • x)) = b⁻¹ • x)
    (huY : ∀ y ∈ Y, u • y ∈ C) (huC : ∀ x ∈ C, u • x ∈ C)
    (hbC : ∀ x ∈ C, b • x ∈ Y) (hbY : ∀ y ∈ Y, b • y ∈ Y) :
    IsFreePair u b ∧ ¬ IsOfFinOrder u ∧ ¬ IsOfFinOrder b := by
  have huinf := not_isOfFinOrder_of_positive_transfers u hY hdis.symm huY huC
  have hbinf := not_isOfFinOrder_of_positive_transfers b hC hdis hbC hbY
  refine ⟨?_, huinf, hbinf⟩
  apply isFreePair_of_zpow_domains u b C Y hC hY hdis
    (Or.inl (three_le_card_zpowers_of_infinite_order u huinf))
  · intro k hk
    apply nonzero_zpow_transfer u huY huC
      (inverse_transfer_of_reversal e u hru heY heC huY)
      (inverse_transfer_of_reversal e u hru heC heC huC) k
    intro he
    exact hk (by simp [he])
  · intro k hk
    apply nonzero_zpow_transfer b hbC hbY
      (inverse_transfer_of_reversal e b hrb heC heY hbC)
      (inverse_transfer_of_reversal e b hrb heY heY hbY) k
    intro he
    exact hk (by simp [he])

/-- Powers of an involution are the identity or the involution itself. -/
theorem zpow_eq_one_or_self_of_square_one {G : Type*} [Group G] (u : G)
    (hu : u ^ 2 = 1) (k : ℤ) : u ^ k = 1 ∨ u ^ k = u := by
  have hinv : u⁻¹ = u := inv_eq_iff_mul_eq_one.mpr (by simpa [pow_two] using hu)
  have hnat : ∀ n : ℕ, u ^ n = 1 ∨ u ^ n = u := by
    intro n
    induction n with
    | zero => exact Or.inl (pow_zero u)
    | succ n ih =>
      rcases ih with ih | ih
      · right; simp [pow_succ, ih]
      · left; simpa [pow_succ, ih, pow_two] using hu
  cases k with
  | ofNat n =>
    change u ^ (n : ℤ) = 1 ∨ u ^ (n : ℤ) = u
    simpa only [zpow_natCast] using hnat n
  | negSucc n =>
    rcases hnat (n + 1) with h | h
    · left; simp only [zpow_negSucc, h, inv_one]
    · right; simp only [zpow_negSucc, h, hinv]

/-- The odd paired design: the rank-one factor is an involution and the shift
factor has infinite order. -/
theorem odd_reversible_domains_isFreePair {G Ω : Type*} [Group G] [MulAction G Ω]
    (u b e : G) (C Y : Set Ω) (hC : C.Nonempty) (hY : Y.Nonempty)
    (hdis : Disjoint C Y) (hu2 : u ^ 2 = 1)
    (heC : ∀ x ∈ C, e • x ∈ C) (heY : ∀ y ∈ Y, e • y ∈ Y)
    (hrb : ∀ x : Ω, e • (b • (e • x)) = b⁻¹ • x)
    (huY : ∀ y ∈ Y, u • y ∈ C)
    (hbC : ∀ x ∈ C, b • x ∈ Y) (hbY : ∀ y ∈ Y, b • y ∈ Y) :
    IsFreePair u b ∧ u ≠ 1 ∧ ¬ IsOfFinOrder b := by
  have hbinf := not_isOfFinOrder_of_positive_transfers b hC hdis hbC hbY
  have hune : u ≠ 1 := by
    intro hu
    obtain ⟨y, hy⟩ := hY
    have hc := huY y hy
    rw [hu, one_smul] at hc
    exact Set.disjoint_left.mp hdis hc hy
  refine ⟨?_, hune, hbinf⟩
  apply isFreePair_of_zpow_domains u b C Y hC hY hdis
    (Or.inr (three_le_card_zpowers_of_infinite_order b hbinf))
  · intro k hk
    rcases zpow_eq_one_or_self_of_square_one u hu2 k with h | h
    · exact (hk h).elim
    · simpa only [h] using huY
  · intro k hk
    apply nonzero_zpow_transfer b hbC hbY
      (inverse_transfer_of_reversal e b hrb heC heY hbC)
      (inverse_transfer_of_reversal e b hrb heY heY hbY) k
    intro he
    exact hk (by simp [he])

/-- The least antiperiod has no smaller positive identity power. This is the
division-with-remainder step in the even phased projective-order argument. -/
theorem no_small_identity_power_of_least_antiperiod {G : Type*} [Group G]
    (x z : G) (hz : z ≠ 1) (n : ℕ) (hn : x ^ n = z)
    (hmin : ∀ k, 0 < k → x ^ k = z → n ≤ k)
    {k : ℕ} (hk : 0 < k) (hkn : k < n) : x ^ k ≠ 1 := by
  intro hid
  have heq : x ^ (n % k) = z := by
    calc
      x ^ (n % k) = x ^ n := pow_eq_pow_of_modEq (Nat.mod_mod n k) hid
      _ = z := hn
  have hrpos : 0 < n % k := by
    by_contra h
    have hrzero : n % k = 0 := Nat.eq_zero_of_not_pos h
    rw [hrzero, pow_zero] at heq
    exact hz heq.symm
  have hnr := hmin (n % k) hrpos heq
  have hrk := Nat.mod_lt n hk
  exact (not_lt_of_ge hnr) (hrk.trans hkn)

/-- Returning from the projective free product to the linear group: if the
composite is injective, the original homomorphism is injective. -/
theorem injective_of_projective_injective {F G P : Type*}
    [Group F] [Group G] [Group P] (f : F →* G) (π : G →* P)
    (h : Function.Injective (π.comp f)) : Function.Injective f :=
  fun _ _ he => h (congrArg π he)

/-- The central-scalar argument in the even-antiperiod case of
`prop:base-group`: a projectively trivial element is either `1` or `z`, and
`z` has nontrivial linear image, so the linear map is injective. -/
theorem injective_of_two_element_projective_kernel {F G P : Type*}
    [Group F] [Group G] [Group P] (f : F →* G) (π : G →* P) (z : F)
    (hker : ∀ x, π (f x) = 1 → x = 1 ∨ x = z) (hz : f z ≠ 1) :
    Function.Injective f := by
  apply (injective_iff_map_eq_one f).mpr
  intro x hx
  rcases hker x (by simp [hx]) with h | h
  · exact h
  · exact (hz (h ▸ hx)).elim

section ProjectiveDomains

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The projective image of a subset, discarding zero as in the manuscript. -/
def projectivize (C : Set V) : Set (Projectivization ℝ V) :=
  {p | ∃ (v : V) (hv : v ≠ 0), v ∈ C ∧ Projectivization.mk ℝ v hv = p}

/-- A nonempty domain containing a nonzero vector has nonempty projective image. -/
theorem projectivize_nonempty {C : Set V} (h : ∃ v ∈ C, v ≠ 0) :
    (projectivize C).Nonempty := by
  obtain ⟨v, hv, hv0⟩ := h
  exact ⟨Projectivization.mk ℝ v hv0, v, hv0, hv, rfl⟩

/-- An invertible linear map carries projective images to projective images. -/
theorem projectivize_smul_subset (T : V ≃ₗ[ℝ] V) {C D : Set V}
    (h : ∀ v ∈ C, T v ∈ D) :
    T • projectivize C ⊆ projectivize D := by
  rintro _ ⟨p, ⟨v, hv0, hvC, rfl⟩, rfl⟩
  exact ⟨T v, (T.map_ne_zero_iff).2 hv0, h v hvC, rfl⟩

/-- Opposite signs of a homogeneous quadratic expression separate the two
projective domains in the even designs of `prop:pingpong`. -/
theorem projectivize_disjoint_of_quadratic_sign
    (s : V → ℝ) (hhom : ∀ (r : ℝ) v, s (r • v) = r ^ 2 * s v)
    {C Y : Set V} (hC : ∀ v ∈ C, 0 < s v) (hY : ∀ v ∈ Y, s v < 0) :
    Disjoint (projectivize C) (projectivize Y) := by
  rw [Set.disjoint_left]
  rintro _ ⟨v, hv0, hvC, hvp⟩ ⟨w, hw0, hwY, hwp⟩
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' ℝ v w hv0 hw0).mp
    (hvp.trans hwp.symm)
  have hn : s v ≤ 0 := by
    rw [← hr, hhom]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (le_of_lt (hY w hwY))
  exact (not_lt_of_ge hn) (hC v hvC)

/-- In the odd designs, strict positivity of a linear observation rules out
identification by negative scalars. Positive scaling closure and disjointness
then suffice to separate the projective domains. -/
theorem projectivize_disjoint_of_positive_form
    (c : V →ₗ[ℝ] ℝ) {C Y : Set V}
    (hC : ∀ v ∈ C, 0 < c v) (hY : ∀ v ∈ Y, 0 < c v)
    (hscale : ∀ (r : ℝ), 0 < r → ∀ v ∈ Y, r • v ∈ Y)
    (hdis : Disjoint C Y) : Disjoint (projectivize C) (projectivize Y) := by
  rw [Set.disjoint_left]
  rintro _ ⟨v, hv0, hvC, hvp⟩ ⟨w, hw0, hwY, hwp⟩
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' ℝ v w hv0 hw0).mp
    (hvp.trans hwp.symm)
  have hpos : 0 < r := by
    have hcv := hC v hvC
    rw [← hr, map_smul, smul_eq_mul] at hcv
    exact (mul_pos_iff_of_pos_right (hY w hwY)).mp hcv
  exact Set.disjoint_left.mp hdis hvC (hr ▸ hscale r hpos w hwY)

end ProjectiveDomains

section ProjectiveAction

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The faithful realization of the projective image as permutations of
projective points. Its kernel is precisely the scalar linear automorphisms. -/
def projectiveAction : (V ≃ₗ[ℝ] V) →* Equiv.Perm (Projectivization ℝ V) :=
  MulAction.toPermHom (V ≃ₗ[ℝ] V) (Projectivization ℝ V)

/-- Fixing every projective point forces a linear automorphism to be scalar. -/
theorem scalar_of_projectiveAction_eq_one (T : V ≃ₗ[ℝ] V)
    (hT : projectiveAction T = 1) : ∃ r : ℝ, T.toLinearMap = r • LinearMap.id := by
  apply LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
  intro v
  by_cases hv : v = 0
  · intro hli
    exact hli.ne_zero (0 : Fin 2) (by simp [hv])
  · intro hli
    have hp := congrArg (fun f : Equiv.Perm (Projectivization ℝ V) =>
      f (Projectivization.mk ℝ v hv)) hT
    change Projectivization.mk ℝ (T v) (T.map_ne_zero_iff.mpr hv) =
      Projectivization.mk ℝ v hv at hp
    obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' ℝ (T v) v
      (T.map_ne_zero_iff.mpr hv) hv).mp hp
    exact (LinearIndependent.pair_iff' hv).mp hli r hr

/-- Scalar linear automorphisms fix every projective point. -/
theorem projectiveAction_eq_one_of_scalar (T : V ≃ₗ[ℝ] V) (r : ℝ)
    (hT : T.toLinearMap = r • LinearMap.id) : projectiveAction T = 1 := by
  ext p
  induction p using Projectivization.ind with
  | h v hv =>
    change Projectivization.mk ℝ (T v) (T.map_ne_zero_iff.mpr hv) =
      Projectivization.mk ℝ v hv
    apply (Projectivization.mk_eq_mk_iff' ℝ (T v) v (T.map_ne_zero_iff.mpr hv) hv).mpr
    refine ⟨r, ?_⟩
    exact (congrArg (fun F : V →ₗ[ℝ] V => F v) hT).symm

/-- The kernel of the projective action is exactly the scalar subgroup. -/
theorem projectiveAction_eq_one_iff_scalar (T : V ≃ₗ[ℝ] V) :
    projectiveAction T = 1 ↔ ∃ r : ℝ, T.toLinearMap = r • LinearMap.id :=
  ⟨scalar_of_projectiveAction_eq_one T,
    fun ⟨r, hr⟩ => projectiveAction_eq_one_of_scalar T r hr⟩

/-- A cyclic linear operator in dimension greater than one is nonscalar,
and therefore has nontrivial projective image. -/
theorem projective_nontrivial_of_cyclic [FiniteDimensional ℝ V]
    (T : V ≃ₗ[ℝ] V) (e : V) (he : e ≠ 0)
    (hcyc : Companion.Cyclic T.toLinearMap e) (hd : 1 < Module.finrank ℝ V) :
    projectiveAction T ≠ 1 := by
  intro ht
  obtain ⟨r, hr⟩ := scalar_of_projectiveAction_eq_one T ht
  have htop : Submodule.span ℝ {e} = ⊤ := by
    apply Companion.eq_top_of_cyclic hcyc
    · intro w hw
      change T.toLinearMap w ∈ Submodule.span ℝ {e}
      rw [hr, LinearMap.smul_apply, LinearMap.id_apply]
      exact Submodule.smul_mem _ r hw
    · exact Submodule.subset_span (by simp)
  have hedim := finrank_span_singleton (K := ℝ) he
  rw [htop, finrank_top] at hedim
  exact (ne_of_gt hd) hedim

end ProjectiveAction

section InteriorDomains

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

omit [IsTopologicalAddGroup V] in
/-- The interior of a cone is stable under positive scalar multiplication. -/
theorem smul_mem_interior_cone (C : PointedCone ℝ V) {r : ℝ} (hr : 0 < r)
    {v : V} (hv : v ∈ interior (C : Set V)) : r • v ∈ interior (C : Set V) := by
  have hsub : r • (C : Set V) ⊆ C := by
    rintro _ ⟨w, hw, rfl⟩
    exact C.smul_mem (le_of_lt hr) hw
  apply interior_mono hsub
  rw [interior_smul₀ (ne_of_gt hr)]
  exact ⟨v, hv, rfl⟩

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- Positivity excludes zero from each interior used as a projective domain. -/
theorem ne_zero_of_positive_form (c : V →ₗ[ℝ] ℝ) {v : V} (h : 0 < c v) : v ≠ 0 := by
  intro hv
  simp [hv] at h

/-- A cone with nonempty interior and a nonzero nonnegative observation
has nonempty projective interior. -/
theorem projectivize_interior_nonempty (C : PointedCone ℝ V)
    (c : V →ₗ[ℝ] ℝ) (hc : c ≠ 0) (hC : ∀ v ∈ C, 0 ≤ c v)
    (hInt : (interior (C : Set V)).Nonempty) :
    (projectivize (interior (C : Set V))).Nonempty := by
  obtain ⟨v, hv⟩ := hInt
  exact projectivize_nonempty ⟨v, hv, ne_zero_of_positive_form c
    (Separation.positive_on_interior c hc hC hv)⟩

/-- The projective interiors of separated positive cones are disjoint.
This is the odd-design disjointness argument in `prop:pingpong`. -/
theorem projectivize_interiors_disjoint (C Y : PointedCone ℝ V)
    (c : V →ₗ[ℝ] ℝ) (hc : c ≠ 0)
    (hC : ∀ v ∈ C, 0 ≤ c v) (hY : ∀ v ∈ Y, 0 ≤ c v)
    (hdis : Disjoint (interior (C : Set V)) (interior (Y : Set V))) :
    Disjoint (projectivize (interior (C : Set V)))
      (projectivize (interior (Y : Set V))) := by
  apply projectivize_disjoint_of_positive_form c
  · exact fun _ hv => Separation.positive_on_interior c hc hC hv
  · exact fun _ hv => Separation.positive_on_interior c hc hY hv
  · exact fun _ hr _ hv => smul_mem_interior_cone Y hr hv
  · exact hdis

end InteriorDomains

section RankOneIdentities

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : RankOneSystem V)

/-- The relation `A=UB` used to return from the ping-pong generators. -/
theorem A_eq_U_mul_B : S.A = S.U * S.B := by
  ext v
  change -S.U (S.X v) = S.U (-S.X v)
  rw [map_neg]

/-- The relation `B=UA` in odd dimension, used in `lem:finite-order` (b). -/
theorem B_eq_U_mul_A_of_odd (hν : S.ν = -1) : S.B = S.U * S.A := by
  ext v
  change -S.X v = S.U (-S.U (S.X v))
  rw [map_neg, (S.U_involutive_of_odd hν) (S.X v)]

/-- Changing a linear operator's sign preserves finite order. -/
theorem B_finite_order_iff_X : IsOfFinOrder S.B ↔ IsOfFinOrder S.X := by
  let z : V ≃ₗ[ℝ] V := LinearEquiv.neg ℝ
  have hz : IsOfFinOrder z := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨2, by decide, ?_⟩
    ext v
    simp [z, pow_succ]
  have hcomm : Commute z S.X := by
    ext v
    simp [z]
  have hB : S.B = z * S.X := by ext v; rfl
  constructor
  · intro hfin
    have hX : S.X = z * S.B := by
      ext v
      simp [z]
    rw [hX]
    apply (show Commute z S.B by ext v; simp [z]).isOfFinOrder_mul hz hfin
  · intro hfin
    rw [hB]
    exact hcomm.isOfFinOrder_mul hz hfin

/-- In dimension greater than one, the odd rank-one reflection cannot be
scalar. The witness formulation applies without finite-dimensional hypotheses. -/
theorem odd_U_not_scalar_of_not_mem_span (hν : S.ν = -1)
    {w : V} (hw : w ∉ Submodule.span ℝ {S.e}) (r : ℝ) :
    S.U.toLinearMap ≠ r • LinearMap.id := by
  intro heq
  have hr : r = -1 := by
    have he := congrArg (fun T : V →ₗ[ℝ] V => S.c (T S.e)) heq
    simp only [LinearEquiv.coe_coe, S.U_e, hν, map_smul, S.c_e,
      smul_eq_mul, mul_one, LinearMap.smul_apply, LinearMap.id_apply] at he
    exact he.symm
  have hspan : (r - 1) • w ∈ Submodule.span ℝ {S.e} := by
    have hmem := S.U_sub_mem_span_e w
    have hpoint := congrArg (fun T : V →ₗ[ℝ] V => T w) heq
    change S.U w = r • w at hpoint
    simpa only [hpoint, sub_smul, one_smul] using hmem
  apply hw
  exact ((Submodule.span ℝ {S.e}).smul_mem_iff (by rw [hr]; norm_num)).mp hspan

/-- A non-scalar odd reflection has nontrivial image in the projective group. -/
theorem odd_U_projective_nontrivial_of_not_mem_span (hν : S.ν = -1)
    {w : V} (hw : w ∉ Submodule.span ℝ {S.e}) : projectiveAction S.U ≠ 1 := by
  intro hu
  obtain ⟨r, hr⟩ := scalar_of_projectiveAction_eq_one S.U hu
  exact odd_U_not_scalar_of_not_mem_span S hν hw r hr

/-- Every odd reflection in dimension greater than one is projectively nontrivial. -/
theorem odd_U_projective_nontrivial [FiniteDimensional ℝ V]
    (hν : S.ν = -1) (hd : 1 < Module.finrank ℝ V) : projectiveAction S.U ≠ 1 := by
  have hw : ∃ w, w ∉ Submodule.span ℝ {S.e} := by
    by_contra hn
    push_neg at hn
    have htop : Submodule.span ℝ {S.e} = ⊤ := by ext v; simp [hn v]
    have he := finrank_span_singleton (K := ℝ) S.e_ne_zero
    rw [htop, finrank_top] at he
    exact (ne_of_gt hd) he
  obtain ⟨w, hw⟩ := hw
  exact odd_U_projective_nontrivial_of_not_mem_span S hν hw

/-- `lem:finite-order` (a) for an abstract odd rank-one realization, after
nontriviality of its projective generators is supplied by the companion model. -/
theorem rankOne_finite_order_A_obstruction {P : Type*} [Group P]
    (π : (V ≃ₗ[ℝ] V) →* P) (hU : π S.U ≠ 1) (hB : π S.B ≠ 1)
    (hfin : IsOfFinOrder S.A) : ¬ IsFreePair (π S.U) (π S.B) :=
  finite_order_A_obstruction π S.A S.U S.B (A_eq_U_mul_B S) hU hB hfin

/-- `lem:finite-order` (b) for an abstract odd rank-one realization. -/
theorem rankOne_finite_order_X_obstruction {P : Type*} [Group P]
    (π : (V ≃ₗ[ℝ] V) →* P) (hν : S.ν = -1)
    (hU : π S.U ≠ 1) (hA : π S.A ≠ 1) (hfin : IsOfFinOrder S.X) :
    ¬ IsFreePair (π S.U) (π S.A) :=
  finite_order_B_obstruction π S.A S.U S.B (B_eq_U_mul_A_of_odd S hν) hU hA
    ((B_finite_order_iff_X S).mpr hfin)

/-- The projective free-product obstruction in `lem:finite-order` for any
cyclic rank-one realization of dimension at least two. No target free-product
assertion is assumed: the marked canonical map is proved noninjective. -/
theorem finite_order_generators [FiniteDimensional ℝ V] (hν : S.ν = -1)
    (hd : 1 < Module.finrank ℝ V)
    (hcycA : Companion.Cyclic S.A.toLinearMap S.e)
    (hcycB : Companion.Cyclic S.B.toLinearMap S.e) :
    (IsOfFinOrder S.A → ¬ IsFreePair (projectiveAction S.U) (projectiveAction S.B)) ∧
    (IsOfFinOrder S.X → ¬ IsFreePair (projectiveAction S.U) (projectiveAction S.A)) := by
  have hu := odd_U_projective_nontrivial S hν hd
  have ha := projective_nontrivial_of_cyclic S.A S.e S.e_ne_zero hcycA hd
  have hb := projective_nontrivial_of_cyclic S.B S.e S.e_ne_zero hcycB hd
  constructor
  · exact fun hfin => rankOne_finite_order_A_obstruction S projectiveAction hu hb hfin
  · exact fun hfin => rankOne_finite_order_X_obstruction S projectiveAction hν hu ha hfin

end RankOneIdentities

section ConeDisjointness

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  (S : RankOneSystem V)

/-- The homogeneous quadratic sign function `s=-ch` of the ping-pong proof. -/
def separationSign (v : V) : ℝ := -(S.c v * S.h v)

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
@[simp] theorem separationSign_smul (r : ℝ) (v : V) :
    separationSign S (r • v) = r ^ 2 * separationSign S v := by
  simp only [separationSign, map_smul, smul_eq_mul]
  ring

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
@[simp] theorem separationSign_E (v : V) :
    separationSign S (S.E v) = separationSign S v := by
  simp only [separationSign, S.c_E, S.h_E, RankOneSystem.h_apply]
  ring

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
theorem observation_ne_zero : S.c ≠ 0 := by
  intro hc
  have he := S.c_e
  simp [hc] at he

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
theorem previous_observation_ne_zero : S.h ≠ 0 := by
  intro hh
  have he := S.h_e
  rw [hh, LinearMap.zero_apply] at he
  exact S.ν_ne_zero (neg_eq_zero.mp he.symm)

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
 theorem neg_previous_observation_ne_zero : -S.h ≠ 0 :=
  neg_ne_zero.mpr (previous_observation_ne_zero S)

/-- The central interior and its reversal in the manuscript domains. -/
def reversedInterior (C : Set V) : Set V := interior C ∪ S.E '' interior C

/-- Strict positivity of `s` on the central domain of an even paired design. -/
theorem evenPaired_sign_central
    (T : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ) :
    ∀ v ∈ reversedInterior S T.C, 0 < separationSign S v := by
  have hp : ∀ v ∈ interior (T.C : Set V), 0 < separationSign S v := by
    intro v hv
    have hc := Separation.positive_on_interior S.c (observation_ne_zero S) T.c_C hv
    have hh : 0 < (-S.h) v := by
      apply Separation.positive_on_interior (-S.h) (neg_previous_observation_ne_zero S)
        (C := (T.C : Set V)) ?_ hv
      intro w hw
      have hc' := T.c_C w hw
      have hphi := T.phi_C w hw
      simp only [RankOneSystem.φ_apply, LinearMap.neg_apply] at *
      linarith
    simpa only [separationSign, LinearMap.neg_apply, mul_neg] using mul_pos hc hh
  intro v hv
  rcases hv with hv | ⟨w, hw, rfl⟩
  · exact hp v hv
  · simpa using hp w hw

/-- Strict negativity of `s` on the auxiliary domain of an even paired design. -/
theorem evenPaired_sign_auxiliary
    (T : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ) :
    ∀ v ∈ reversedInterior S T.Y, separationSign S v < 0 := by
  have hn : ∀ v ∈ interior (T.Y : Set V), separationSign S v < 0 := by
    intro v hv
    exact neg_neg_of_pos (mul_pos
      (Separation.positive_on_interior S.c (observation_ne_zero S) T.c_Y hv)
      (Separation.positive_on_interior S.h (previous_observation_ne_zero S) T.h_Y hv))
  intro v hv
  rcases hv with hv | ⟨w, hw, rfl⟩
  · exact hn v hv
  · simpa using hn w hw

/-- The even paired projective domains of `prop:pingpong` are disjoint. -/
theorem evenPaired_projective_domains_disjoint
    (T : ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ) :
    Disjoint (projectivize (reversedInterior S T.C))
      (projectivize (reversedInterior S T.Y)) :=
  projectivize_disjoint_of_quadratic_sign (separationSign S)
    (separationSign_smul S) (evenPaired_sign_central S T) (evenPaired_sign_auxiliary S T)

/-- The odd paired projective interiors are disjoint under exactly the
manuscript separation condition. -/
theorem oddPaired_projective_domains_disjoint
    (T : ConeSystems.OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h) (hsep : T.Separated) :
    Disjoint (projectivize (interior (T.C : Set V)))
      (projectivize (interior (T.Y : Set V))) :=
  projectivize_interiors_disjoint T.C T.Y S.c (observation_ne_zero S)
    T.c_C T.c_Y hsep.2

end ConeDisjointness

end PingPong
end HGM
