import HGM.Core.FreeGroups.PingPongOdd
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.NoncommCoprod

/-!
# The central amalgam in the positive-base group

The group-theoretic argument of `prop:base-group`.  The pushout used below is
Mathlib's genuine amalgamated free product, with its universal property.  Its
central quotient and the kernel calculation are proved here rather than
assumed as part of the conclusion.
-/

noncomputable section

namespace HGM.PingPong

open Monoid

section CentralPushout

variable {ι : Type*} [Nonempty ι]
variable {C : Type*} [Group C]
variable {F Q : ι → Type*} [∀ i, Group (F i)] [∀ i, Group (Q i)]
variable (φ : ∀ i, C →* F i)

/-- A common central subgroup remains central in the amalgamated product. -/
theorem pushout_base_central
    (hc : ∀ i c, φ i c ∈ Subgroup.center (F i)) (c : C) :
    PushoutI.base φ c ∈ Subgroup.center (PushoutI φ) := by
  rw [Subgroup.mem_center_iff]
  intro x
  induction x using PushoutI.induction_on with
  | of i g =>
    rw [← PushoutI.of_apply_eq_base φ i c, ← map_mul, ← map_mul]
    exact congrArg (PushoutI.of (φ := φ) i) (Subgroup.mem_center_iff.mp (hc i c) g)
  | base d =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    calc
      PushoutI.base φ d * PushoutI.base φ c =
          PushoutI.of i (φ i d) * PushoutI.of i (φ i c) := by
        rw [PushoutI.of_apply_eq_base, PushoutI.of_apply_eq_base]
      _ = PushoutI.of i (φ i d * φ i c) := (map_mul (PushoutI.of i) _ _).symm
      _ = PushoutI.of i (φ i c * φ i d) :=
        congrArg (PushoutI.of (φ := φ) i) (Subgroup.mem_center_iff.mp (hc i c) (φ i d))
      _ = PushoutI.of i (φ i c) * PushoutI.of i (φ i d) := map_mul (PushoutI.of i) _ _
      _ = PushoutI.base φ c * PushoutI.base φ d := by
        rw [PushoutI.of_apply_eq_base, PushoutI.of_apply_eq_base]
  | mul x y hx hy =>
    calc
      x * y * PushoutI.base φ c = x * (y * PushoutI.base φ c) := mul_assoc _ _ _
      _ = x * (PushoutI.base φ c * y) := by rw [hy]
      _ = x * PushoutI.base φ c * y := (mul_assoc _ _ _).symm
      _ = PushoutI.base φ c * x * y := by rw [hx]
      _ = PushoutI.base φ c * (x * y) := mul_assoc _ _ _

/-- The image of a central amalgamating group is normal. -/
def pushout_base_normal (hc : ∀ i c, φ i c ∈ Subgroup.center (F i)) :
    (PushoutI.base φ).range.Normal where
  conj_mem x hx g := by
    obtain ⟨c, rfl⟩ := hx
    refine ⟨c, ?_⟩
    rw [Subgroup.mem_center_iff.mp (pushout_base_central φ hc c) g]
    simp [mul_assoc]

variable (q : ∀ i, F i →* Q i)
variable (hker : ∀ i, (q i).ker = (φ i).range)

/-- Quotienting each factor by the common group defines the canonical map
from the amalgamated product to the free product of the factor quotients. -/
def centralPushoutProjection : PushoutI φ →* CoprodI Q :=
  PushoutI.lift (fun i => CoprodI.of.comp (q i)) 1 (by
    intro i
    ext c
    have h : q i (φ i c) = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [hker i]
      exact ⟨c, rfl⟩
    simp [h])

omit [Nonempty ι] in
@[simp] theorem centralPushoutProjection_of (i : ι) (x : F i) :
    centralPushoutProjection φ q hker (PushoutI.of i x) = CoprodI.of (q i x) := by
  simp [centralPushoutProjection]

omit [Nonempty ι] in
@[simp] theorem centralPushoutProjection_base (c : C) :
    centralPushoutProjection φ q hker (PushoutI.base φ c) = 1 := by
  simp [centralPushoutProjection]

/-- The central quotient of an amalgamated product is exactly the free
product of the corresponding factor quotients: the canonical map has no
additional kernel. -/
theorem centralPushoutProjection_ker
    (hc : ∀ i c, φ i c ∈ Subgroup.center (F i))
    (hsurj : ∀ i, Function.Surjective (q i)) :
    (centralPushoutProjection φ q hker).ker = (PushoutI.base φ).range := by
  let N := (PushoutI.base φ).range
  letI : N.Normal := pushout_base_normal φ hc
  let p : PushoutI φ →* PushoutI φ ⧸ N := QuotientGroup.mk' N
  let f : ∀ i, Q i →* PushoutI φ ⧸ N := fun i =>
    (q i).liftOfSurjective (hsurj i) ⟨p.comp (PushoutI.of i), by
      intro x hx
      rw [hker i] at hx
      obtain ⟨c, rfl⟩ := hx
      change p (PushoutI.of i (φ i c)) = 1
      rw [PushoutI.of_apply_eq_base]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨c, rfl⟩⟩
  let inv : CoprodI Q →* PushoutI φ ⧸ N := CoprodI.lift f
  have hcomp : inv.comp (centralPushoutProjection φ q hker) = p := by
    apply PushoutI.hom_ext_nonempty
    intro i
    apply MonoidHom.ext
    intro x
    simp [centralPushoutProjection, inv, f, MonoidHom.liftOfSurjective]
  apply le_antisymm
  · intro x hx
    change x ∈ N
    apply (QuotientGroup.eq_one_iff _).mp
    change p x = 1
    rw [← hcomp]
    simp only [MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  · rintro x ⟨c, rfl⟩
    exact centralPushoutProjection_base φ q hker c

/-- Faithfulness of the linear lift of a central amalgam follows from
faithfulness of its projective free product and of the central subgroup. -/
theorem centralPushoutLift_injective
    (hker : ∀ i, (q i).ker = (φ i).range)
    {G P : Type*} [Group G] [Group P]
    (hc : ∀ i c, φ i c ∈ Subgroup.center (F i))
    (hsurj : ∀ i, Function.Surjective (q i))
    (f : ∀ i, F i →* G) (k : C →* G)
    (hf : ∀ i, (f i).comp (φ i) = k)
    (π : G →* P) (r : ∀ i, Q i →* P)
    (hproj : ∀ i, π.comp (f i) = (r i).comp (q i))
    (hfree : Function.Injective (CoprodI.lift r))
    (hk : Function.Injective k) :
    Function.Injective (PushoutI.lift f k hf) := by
  let ψ := PushoutI.lift f k hf
  have hcomp : π.comp ψ = (CoprodI.lift r).comp
      (centralPushoutProjection φ q hker) := by
    apply PushoutI.hom_ext_nonempty
    intro i
    apply MonoidHom.ext
    intro x
    simpa [ψ] using DFunLike.congr_fun (hproj i) x
  apply (injective_iff_map_eq_one ψ).mpr
  intro x hx
  have hpx : centralPushoutProjection φ q hker x = 1 := by
    apply hfree
    rw [map_one]
    have h := DFunLike.congr_fun hcomp x
    simpa [hx] using h.symm
  have hxN : x ∈ (PushoutI.base φ).range := by
    rw [← centralPushoutProjection_ker φ q hker hc hsurj]
    exact hpx
  obtain ⟨c, rfl⟩ := hxN
  have hkc : k c = 1 := by simpa [ψ] using hx
  have hc1 : c = 1 := hk (hkc.trans k.map_one.symm)
  simp [hc1]

end CentralPushout

section CyclicLifts

variable {G P : Type*} [Group G] [Group P]

/-- Restriction of a homomorphism to a cyclic subgroup, with its natural
cyclic codomain. -/
def cyclicMap (π : G →* P) (g : G) :
    Subgroup.zpowers g →* Subgroup.zpowers (π g) where
  toFun x := ⟨π x, by
    obtain ⟨k, hk⟩ := x.property
    exact ⟨k, by rw [← hk, map_zpow]⟩⟩
  map_one' := Subtype.ext π.map_one
  map_mul' x y := Subtype.ext (π.map_mul x y)

@[simp] theorem cyclicMap_coe (π : G →* P) (g : G) (x : Subgroup.zpowers g) :
    (cyclicMap π g x : P) = π x := rfl

theorem cyclicMap_surjective (π : G →* P) (g : G) :
    Function.Surjective (cyclicMap π g) := by
  rintro ⟨x, k, rfl⟩
  exact ⟨⟨g ^ k, k, rfl⟩, Subtype.ext (π.map_zpow g k)⟩

/-- Equal orders imply faithfulness on the cyclic factor, including the
infinite-order case, in which both orders are zero. -/
theorem cyclicMap_injective (π : G →* P) (g : G)
    (ho : orderOf g = orderOf (π g)) : Function.Injective (cyclicMap π g) := by
  apply (injective_iff_map_eq_one _).mpr
  rintro ⟨x, k, rfl⟩ hx
  apply Subtype.ext
  apply orderOf_dvd_iff_zpow_eq_one.mp
  rw [ho]
  apply orderOf_dvd_iff_zpow_eq_one.mpr
  simpa only [cyclicMap_coe, map_zpow, Subgroup.coe_one] using congrArg Subtype.val hx

/-- The canonical marked cyclic-factor equivalence. -/
def cyclicMapEquiv (π : G →* P) (g : G)
    (ho : orderOf g = orderOf (π g)) :
    Subgroup.zpowers g ≃* Subgroup.zpowers (π g) :=
  MulEquiv.ofBijective (cyclicMap π g)
    ⟨cyclicMap_injective π g ho, cyclicMap_surjective π g⟩

/-- A faithful projective free product lifts faithfully whenever neither
cyclic factor acquires additional relations under projectivization. -/
theorem injective_comp_cyclicLift_of_orders_eq
    (π : G →* P) (u b : G) (hfree : IsFreePair (π u) (π b))
    (hu : orderOf u = orderOf (π u)) (hb : orderOf b = orderOf (π b)) :
    Function.Injective (π.comp (cyclicLift u b)) := by
  let E := factorsFreeProductEquiv (cyclicMapEquiv π u hu) (cyclicMapEquiv π b hb)
  have he : π.comp (cyclicLift u b) = (cyclicLift (π u) (π b)).comp E.toMonoidHom := by
    apply CoprodI.ext_hom
    intro i
    apply MonoidHom.ext
    intro x
    cases i <;> simp [E, factorsFreeProductEquiv, cyclicMapEquiv, cyclicLift, factorMaps] <;> rfl
  rw [he]
  exact hfree.comp E.injective

/-- The corresponding linear free-product assertion. -/
theorem linear_isFreePair_of_orders_eq
    (π : G →* P) (u b : G) (hfree : IsFreePair (π u) (π b))
    (hu : orderOf u = orderOf (π u)) (hb : orderOf b = orderOf (π b)) :
    IsFreePair u b :=
  injective_of_projective_injective _ _
    (injective_comp_cyclicLift_of_orders_eq π u b hfree hu hb)

/-- The odd-antiperiod branch of `prop:base-group`, in its exact abstract
linear/projective formulation. -/
def oddAntiperiod_linearEquiv
    (π : G →* P) (u b : G) (n : ℕ)
    (hfree : IsFreePair (π u) (π b)) (hu : ¬ IsOfFinOrder (π u))
    (hb : orderOf (π b) = n) (hbn : b ^ n = 1) :
    CoprodI (Factors (Multiplicative ℤ) (Multiplicative (ZMod n))) ≃*
      ↥(Subgroup.zpowers u ⊔ Subgroup.zpowers b) := by
  have hu' : ¬ IsOfFinOrder u := fun h => hu (π.isOfFinOrder h)
  have hoU : orderOf u = orderOf (π u) := by
    rw [orderOf_eq_zero hu', orderOf_eq_zero hu]
  have hoB : orderOf b = n := by
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hbn)
    simpa only [hb] using orderOf_map_dvd π b
  let eU : Multiplicative ℤ ≃* Subgroup.zpowers u := by
    change Multiplicative (ZMod 0) ≃* Subgroup.zpowers u
    exact (orderOf_eq_zero hu') ▸ cyclicFactorZModEquiv u
  let eB : Multiplicative (ZMod n) ≃* Subgroup.zpowers b :=
    hoB ▸ cyclicFactorZModEquiv b
  exact (factorsFreeProductEquiv eU eB).trans
    (freeProductEquiv u b (linear_isFreePair_of_orders_eq π u b hfree hoU (hoB.trans hb.symm)))

end CyclicLifts

section StandardCyclic

variable {G : Type*} [Group G]

/-- The marked map from a cyclic group of a prescribed order to a group.
Unlike an unmarked cyclic-group equivalence, it sends the class of one to
exactly the specified generator. -/
def cyclicPowerHom (g : G) (n : ℕ) (hn : g ^ n = 1) :
    Multiplicative (ZMod n) →* G :=
  (ZMod.lift n ⟨(zpowersHom G g).toAdditiveRight, by
    change g ^ (n : ℤ) = 1
    simpa only [zpow_natCast] using hn⟩).toMultiplicativeLeft

@[simp] theorem cyclicPowerHom_int (g : G) (n : ℕ) (hn : g ^ n = 1) (k : ℤ) :
    cyclicPowerHom g n hn (Multiplicative.ofAdd (k : ZMod n)) = g ^ k := by
  let f : { f : ℤ →+ Additive G // f n = 0 } :=
    ⟨(zpowersHom G g).toAdditiveRight, by
      change g ^ (n : ℤ) = 1
      simpa only [zpow_natCast] using hn⟩
  change Additive.toMul (ZMod.lift n f (k : ZMod n)) = g ^ k
  rw [ZMod.lift_coe]
  rfl

@[simp] theorem cyclicPowerHom_one (g : G) (n : ℕ) (hn : g ^ n = 1) :
    cyclicPowerHom g n hn (Multiplicative.ofAdd (1 : ZMod n)) = g := by
  simpa only [Int.cast_one, zpow_one] using cyclicPowerHom_int g n hn 1

@[simp] theorem cyclicPowerHom_nat (g : G) (n : ℕ) (hn : g ^ n = 1) (k : ℕ) :
    cyclicPowerHom g n hn (Multiplicative.ofAdd (k : ZMod n)) = g ^ k := by
  simpa only [Int.cast_natCast, zpow_natCast] using cyclicPowerHom_int g n hn (k : ℤ)

/-- A marked cyclic map is injective when the order is exact. -/
theorem cyclicPowerHom_injective (g : G) (n : ℕ) (hn : g ^ n = 1)
    (ho : orderOf g = n) : Function.Injective (cyclicPowerHom g n hn) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
  have hxk : x = Multiplicative.ofAdd (k : ZMod n) := congrArg Multiplicative.ofAdd hk.symm
  rw [hxk, cyclicPowerHom_int] at hx
  apply Multiplicative.toAdd.injective
  rw [hxk]
  change (k : ZMod n) = 0
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd k n).mpr
  simpa only [ho] using orderOf_dvd_iff_zpow_eq_one.mpr hx

/-- The marked infinite cyclic map with its image as codomain. -/
def intPowerCyclicHom (g : G) : Multiplicative ℤ →* Subgroup.zpowers g where
  toFun k := ⟨g ^ k.toAdd, k.toAdd, rfl⟩
  map_one' := Subtype.ext (zpow_zero g)
  map_mul' k l := Subtype.ext (zpow_add g k.toAdd l.toAdd)

theorem intPowerCyclicHom_surjective (g : G) : Function.Surjective (intPowerCyclicHom g) := by
  rintro ⟨x, k, rfl⟩
  exact ⟨Multiplicative.ofAdd k, rfl⟩

theorem intPowerCyclicHom_injective (g : G) (hg : ¬ IsOfFinOrder g) :
    Function.Injective (intPowerCyclicHom g) := by
  apply (injective_iff_map_eq_one _).mpr
  intro k hk
  apply Multiplicative.toAdd.injective
  change k.toAdd = 0
  have hd := orderOf_dvd_iff_zpow_eq_one.mpr (congrArg Subtype.val hk)
  simpa only [orderOf_eq_zero hg, Nat.cast_zero, zero_dvd_iff] using hd

end StandardCyclic

/-- The two standard factors in the even branch of `prop:base-group`. -/
abbrev EvenAmalgamFactors (n : ℕ) :=
  Factors (Multiplicative ℤ × Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * n)))

/-- The order-two element in the cyclic group of order `2n`. -/
def evenHalf (n : ℕ) : Multiplicative (ZMod (2 * n)) := Multiplicative.ofAdd (n : ZMod (2 * n))

theorem evenHalf_sq (n : ℕ) : evenHalf n ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  change 2 • (n : ZMod (2 * n)) = 0
  simpa only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] using
    (show ((2 * n : ℕ) : ZMod (2 * n)) = 0 by simp)

/-- The common `C₂` is the second direct factor on the left and the
`n`th power of the standard generator of `C₂ₙ` on the right. -/
def evenAmalgamMaps (n : ℕ) : ∀ i, Multiplicative (ZMod 2) →* EvenAmalgamFactors n i
  | false => MonoidHom.inr _ _
  | true => cyclicPowerHom (evenHalf n) 2 (evenHalf_sq n)

/-- For a positive antiperiod both standard amalgamating maps are
embeddings, so this pushout is an amalgamated free product. -/
theorem evenAmalgamMaps_injective (n : ℕ) (hn : n ≠ 0) :
    ∀ i, Function.Injective (evenAmalgamMaps n i) := by
  intro i
  cases i
  · intro a b hab
    exact congrArg Prod.snd hab
  · apply cyclicPowerHom_injective (evenHalf n) 2 (evenHalf_sq n)
    apply orderOf_eq_prime (evenHalf_sq n)
    intro he
    have he0 : (n : ZMod (2 * n)) = 0 := congrArg Multiplicative.toAdd he
    have hd : 2 * n ∣ n := (ZMod.natCast_eq_zero_iff n (2 * n)).mp he0
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    omega

/-- The precise standard amalgam `(ℤ × C₂) *_{C₂} C₂ₙ`. -/
abbrev EvenAmalgam (n : ℕ) := PushoutI (evenAmalgamMaps n)

/-- The lift of an element of exact projective order `n` whose `n`th power
is a nontrivial involution has exact linear order `2n`. -/
theorem orderOf_eq_twice_of_projective_order
    {G P : Type*} [Group G] [Group P] (π : G →* P) (b z : G) (n : ℕ)
    (hn : n ≠ 0) (hb : orderOf (π b) = n) (hbn : b ^ n = z)
    (hz2 : z ^ 2 = 1) (hz : z ≠ 1) : orderOf b = 2 * n := by
  have hd : n ∣ orderOf b := by simpa only [hb] using orderOf_map_dvd π b
  have he : orderOf b / n = 2 := by
    rw [← orderOf_pow_of_dvd hn hd, hbn]
    exact orderOf_eq_prime hz2 hz
  calc
    orderOf b = orderOf b / n * n := (Nat.div_mul_cancel hd).symm
    _ = 2 * n := by rw [he]

/-- The even branch of `prop:base-group`, with the displayed standard
amalgam, its canonical two generators and the actual central scalar.
The only freeness hypothesis is the projective free product established
by ping-pong. -/
def evenAntiperiod_linearEquiv
    {G P : Type*} [Group G] [Group P] (π : G →* P) (u b z : G) (n : ℕ)
    (hfree : IsFreePair (π u) (π b)) (hu : ¬ IsOfFinOrder (π u))
    (hb : orderOf (π b) = n) (hbn : b ^ n = z)
    (hz2 : z ^ 2 = 1) (hz : z ≠ 1) (hzc : z ∈ Subgroup.center G) :
    EvenAmalgam n ≃* ↥(Subgroup.zpowers u ⊔ Subgroup.zpowers b) := by
  have hb2n : b ^ (2 * n) = 1 := by
    rw [mul_comm 2 n, pow_mul, hbn, hz2]
  have hπz : π z = 1 := by
    rw [← hbn, map_pow, ← hb, pow_orderOf_eq_one]
  let β : Subgroup.zpowers (π b) := ⟨π b, Subgroup.mem_zpowers _⟩
  have hβ2n : β ^ (2 * n) = 1 := Subtype.ext (by
    change (π b) ^ (2 * n) = 1
    rw [← map_pow, hb2n, map_one])
  let C := Multiplicative (ZMod 2)
  let Q := Factors (Subgroup.zpowers (π u)) (Subgroup.zpowers (π b))
  let qU : Multiplicative ℤ × C →* Subgroup.zpowers (π u) :=
    (intPowerCyclicHom (π u)).comp (MonoidHom.fst _ _)
  let qB : Multiplicative (ZMod (2 * n)) →* Subgroup.zpowers (π b) :=
    cyclicPowerHom β (2 * n) hβ2n
  let q : ∀ i, EvenAmalgamFactors n i →* Q i := fun i => match i with
    | false => qU
    | true => qB
  have hqsurj : ∀ i, Function.Surjective (q i) := by
    intro i
    cases i
    · intro x
      obtain ⟨k, hk⟩ := intPowerCyclicHom_surjective (π u) x
      exact ⟨(k, 1), hk⟩
    · rintro ⟨x, k, rfl⟩
      refine ⟨Multiplicative.ofAdd (k : ZMod (2 * n)), ?_⟩
      apply Subtype.ext
      change (qB (Multiplicative.ofAdd (k : ZMod (2 * n))) : P) = (π b) ^ k
      have he := congrArg Subtype.val (cyclicPowerHom_int β (2 * n) hβ2n k)
      simpa only [Subgroup.coe_zpow, β] using he
  have hqker : ∀ i, (q i).ker = (evenAmalgamMaps n i).range := by
    intro i
    cases i
    · ext x
      constructor
      · intro hx
        have hqx : qU x = 1 := hx
        have hx1 : x.1 = 1 := intPowerCyclicHom_injective (π u) hu
          (by simpa only [qU, MonoidHom.comp_apply, map_one] using hqx)
        refine ⟨x.2, ?_⟩
        change (1, x.2) = x
        exact Prod.ext hx1.symm rfl
      · rintro ⟨c, rfl⟩
        change intPowerCyclicHom (π u) 1 = 1
        exact map_one _
    · apply Subgroup.ext
      intro x
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
      have hxk : x = Multiplicative.ofAdd (k : ZMod (2 * n)) := congrArg Multiplicative.ofAdd hk.symm
      rw [hxk]
      constructor
      · intro hx
        have hp : (π b) ^ k = 1 := by
          have hx' : qB (Multiplicative.ofAdd (k : ZMod (2 * n))) = 1 := hx
          have he := congrArg Subtype.val (cyclicPowerHom_int β (2 * n) hβ2n k)
          calc
            (π b) ^ k = (qB (Multiplicative.ofAdd (k : ZMod (2 * n))) : P) := by
              simpa only [Subgroup.coe_zpow, β] using he.symm
            _ = 1 := congrArg Subtype.val hx' 
        have hd : (n : ℤ) ∣ k := by
          simpa only [hb] using orderOf_dvd_iff_zpow_eq_one.mpr hp
        obtain ⟨t, ht⟩ := hd
        refine ⟨Multiplicative.ofAdd (t : ZMod 2), ?_⟩
        change cyclicPowerHom (evenHalf n) 2 (evenHalf_sq n)
          (Multiplicative.ofAdd (t : ZMod 2)) = Multiplicative.ofAdd (k : ZMod (2 * n))
        rw [cyclicPowerHom_int]
        apply Multiplicative.toAdd.injective
        change t • (n : ZMod (2 * n)) = (k : ZMod (2 * n))
        simp only [ht, Int.cast_mul, Int.cast_natCast, zsmul_eq_mul]
        exact mul_comm _ _
      · rintro ⟨c, hc⟩
        obtain ⟨t, ht⟩ := ZMod.intCast_surjective c.toAdd
        have hct : c = Multiplicative.ofAdd (t : ZMod 2) := congrArg Multiplicative.ofAdd ht.symm
        rw [← hc, hct]
        change qB (cyclicPowerHom (evenHalf n) 2 (evenHalf_sq n)
          (Multiplicative.ofAdd (t : ZMod 2))) = 1
        rw [cyclicPowerHom_int, map_zpow]
        have hhalf : qB (evenHalf n) = 1 := by
          apply Subtype.ext
          change ((cyclicPowerHom β (2 * n) hβ2n) (Multiplicative.ofAdd (n : ZMod (2 * n))) : P) = 1
          rw [cyclicPowerHom_nat]
          change (π b) ^ n = 1
          rw [← hb, pow_orderOf_eq_one]
        simp [hhalf]
  have hcentral : ∀ i c, evenAmalgamMaps n i c ∈ Subgroup.center (EvenAmalgamFactors n i) := by
    intro i c
    rw [Subgroup.mem_center_iff]
    intro x
    cases i
    · exact @mul_comm (Multiplicative ℤ × Multiplicative (ZMod 2)) _ x
        (evenAmalgamMaps n false c)
    · exact @mul_comm (Multiplicative (ZMod (2 * n))) _ x (evenAmalgamMaps n true c)
  let k : C →* G := cyclicPowerHom z 2 hz2
  let fU : Multiplicative ℤ × C →* G := (zpowersHom G u).noncommCoprod k (by
    intro a c
    have hkc : k c ∈ Subgroup.center G := by
      obtain ⟨t, ht⟩ := ZMod.intCast_surjective c.toAdd
      have hc : c = Multiplicative.ofAdd (t : ZMod 2) := congrArg Multiplicative.ofAdd ht.symm
      rw [hc]
      change cyclicPowerHom z 2 hz2 (Multiplicative.ofAdd (t : ZMod 2)) ∈ Subgroup.center G
      rw [cyclicPowerHom_int]
      exact (Subgroup.center G).zpow_mem hzc t
    exact Subgroup.mem_center_iff.mp hkc _)
  let fB : Multiplicative (ZMod (2 * n)) →* G := cyclicPowerHom b (2 * n) hb2n
  let f : ∀ i, EvenAmalgamFactors n i →* G := factorMaps fU fB
  have hf : ∀ i, (f i).comp (evenAmalgamMaps n i) = k := by
    intro i
    cases i
    · apply MonoidHom.ext
      intro c
      change u ^ (0 : ℤ) * k c = k c
      simp
    · apply MonoidHom.ext
      intro c
      obtain ⟨t, ht⟩ := ZMod.intCast_surjective c.toAdd
      have hc : c = Multiplicative.ofAdd (t : ZMod 2) := congrArg Multiplicative.ofAdd ht.symm
      rw [hc]
      change fB (cyclicPowerHom (evenHalf n) 2 (evenHalf_sq n)
        (Multiplicative.ofAdd (t : ZMod 2))) = k (Multiplicative.ofAdd (t : ZMod 2))
      rw [cyclicPowerHom_int, map_zpow]
      have hfBn : fB (evenHalf n) = z := by
        change cyclicPowerHom b (2 * n) hb2n (Multiplicative.ofAdd (n : ZMod (2 * n))) = z
        rw [cyclicPowerHom_nat, hbn]
      rw [hfBn]
      exact (cyclicPowerHom_int z 2 hz2 t).symm
  let r : ∀ i, Q i →* P := factorMaps (Subgroup.zpowers (π u)).subtype
    (Subgroup.zpowers (π b)).subtype
  have hproj : ∀ i, π.comp (f i) = (r i).comp (q i) := by
    intro i
    cases i
    · apply MonoidHom.ext
      intro x
      obtain ⟨t, ht⟩ := ZMod.intCast_surjective x.2.toAdd
      have hc : x.2 = Multiplicative.ofAdd (t : ZMod 2) := congrArg Multiplicative.ofAdd ht.symm
      change π (u ^ x.1.toAdd * k x.2) = (π u) ^ x.1.toAdd
      rw [hc]
      change π (u ^ x.1.toAdd * cyclicPowerHom z 2 hz2 (Multiplicative.ofAdd (t : ZMod 2))) = _
      rw [cyclicPowerHom_int, map_mul, map_zpow, map_zpow, hπz, one_zpow, mul_one]
    · apply MonoidHom.ext
      intro x
      obtain ⟨t, ht⟩ := ZMod.intCast_surjective x.toAdd
      have hc : x = Multiplicative.ofAdd (t : ZMod (2 * n)) := congrArg Multiplicative.ofAdd ht.symm
      change π (fB x) = (qB x : P)
      rw [hc]
      change π (cyclicPowerHom b (2 * n) hb2n (Multiplicative.ofAdd (t : ZMod (2 * n)))) =
        ((cyclicPowerHom β (2 * n) hβ2n) (Multiplicative.ofAdd (t : ZMod (2 * n))) : P)
      rw [cyclicPowerHom_int, cyclicPowerHom_int]
      simp only [map_zpow, Subgroup.coe_zpow, β]
  let ψ : EvenAmalgam n →* G := PushoutI.lift f k hf
  have hinj : Function.Injective ψ := centralPushoutLift_injective (evenAmalgamMaps n) q
    hqker hcentral hqsurj f k hf π r hproj hfree
    (cyclicPowerHom_injective z 2 hz2 (orderOf_eq_prime hz2 hz))
  let S := Subgroup.zpowers u ⊔ Subgroup.zpowers b
  have hzS : z ∈ S := by
    rw [← hbn]
    exact (show Subgroup.zpowers b ≤ S from le_sup_right) (Subgroup.npow_mem_zpowers b n)
  have hkS : ∀ c, k c ∈ S := by
    intro c
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective c.toAdd
    have hc : c = Multiplicative.ofAdd (t : ZMod 2) := congrArg Multiplicative.ofAdd ht.symm
    rw [hc]
    change cyclicPowerHom z 2 hz2 (Multiplicative.ofAdd (t : ZMod 2)) ∈ S
    rw [cyclicPowerHom_int]
    exact S.zpow_mem hzS t
  have hrange : ψ.range = S := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      induction x using PushoutI.induction_on with
      | of i x =>
        simp only [ψ, PushoutI.lift_of]
        cases i
        · change (zpowersHom G u) x.1 * k x.2 ∈ S
          exact S.mul_mem ((show Subgroup.zpowers u ≤ S from le_sup_left)
            (Subgroup.zpow_mem_zpowers u x.1.toAdd)) (hkS _)
        · obtain ⟨t, ht⟩ := ZMod.intCast_surjective x.toAdd
          have hc : x = Multiplicative.ofAdd (t : ZMod (2 * n)) := congrArg Multiplicative.ofAdd ht.symm
          change fB x ∈ S
          rw [hc]
          change cyclicPowerHom b (2 * n) hb2n (Multiplicative.ofAdd (t : ZMod (2 * n))) ∈ S
          rw [cyclicPowerHom_int]
          exact (show Subgroup.zpowers b ≤ S from le_sup_right) (Subgroup.zpow_mem_zpowers b t)
      | base c => simpa [ψ] using hkS c
      | mul x y hx hy => simpa only [map_mul] using S.mul_mem hx hy
    · apply sup_le
      · apply Subgroup.zpowers_le.mpr
        refine ⟨PushoutI.of false (Multiplicative.ofAdd 1, 1), ?_⟩
        change ψ (PushoutI.of false (Multiplicative.ofAdd 1, 1)) = u
        simp only [ψ, PushoutI.lift_of]
        change u ^ (1 : ℤ) * k 1 = u
        simp
      · apply Subgroup.zpowers_le.mpr
        refine ⟨PushoutI.of true (Multiplicative.ofAdd (1 : ZMod (2 * n))), ?_⟩
        simp only [ψ, PushoutI.lift_of]
        exact cyclicPowerHom_one b (2 * n) hb2n
  exact (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)

/-- The common involution of the displayed amalgam maps to the actual
linear scalar `z`, as stated in `prop:base-group`. -/
@[simp] theorem evenAntiperiod_linearEquiv_scalar
    {G P : Type*} [Group G] [Group P] (π : G →* P) (u b z : G) (n : ℕ)
    (hfree : IsFreePair (π u) (π b)) (hu : ¬ IsOfFinOrder (π u))
    (hb : orderOf (π b) = n) (hbn : b ^ n = z)
    (hz2 : z ^ 2 = 1) (hz : z ≠ 1) (hzc : z ∈ Subgroup.center G) :
    ((evenAntiperiod_linearEquiv π u b z n hfree hu hb hbn hz2 hz hzc
      (PushoutI.base (evenAmalgamMaps n) (Multiplicative.ofAdd (1 : ZMod 2))) :
      ↥(Subgroup.zpowers u ⊔ Subgroup.zpowers b)) : G) = z := by
  simpa only [evenAntiperiod_linearEquiv, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply, PushoutI.lift_base] using
      cyclicPowerHom_one z 2 hz2

end HGM.PingPong
