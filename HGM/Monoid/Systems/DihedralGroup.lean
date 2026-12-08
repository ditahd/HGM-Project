import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! # Actual dihedral groups acting through a reversing involution

The rotation map is constructed by the universal property of `ZMod n`.
Consequently its integer formulas do not depend on a choice of representatives.
-/

noncomputable section

namespace HGM.ReversibleDihedral

open DihedralGroup

variable {G : Type*} [Group G]

/-- The integer powers of one element, regarded as an additive homomorphism. -/
def integerPowers (x : G) : ℤ →+ Additive G where
  toFun z := Additive.ofMul (x ^ z)
  map_zero' := by change x ^ (0 : ℤ) = 1; exact zpow_zero x
  map_add' i j := by change x ^ (i + j) = x ^ i * x ^ j; exact zpow_add x i j

/-- Rotations modulo any period of `x`. -/
def rotation (x : G) (n : ℕ) (hn : x ^ n = 1) (i : ZMod n) : G :=
  Additive.toMul (ZMod.lift n ⟨integerPowers x, by
    change x ^ (n : ℤ) = 1
    simpa only [zpow_natCast] using hn⟩ i)

@[simp] theorem rotation_intCast (x : G) (n : ℕ) (hn : x ^ n = 1) (i : ℤ) :
    rotation x n hn (i : ZMod n) = x ^ i := by
  simp [rotation, integerPowers]

@[simp] theorem rotation_zero (x : G) (n : ℕ) (hn : x ^ n = 1) :
    rotation x n hn 0 = 1 := by
  have h := rotation_intCast x n hn 0
  simpa using h

theorem rotation_add (x : G) (n : ℕ) (hn : x ^ n = 1) (i j : ZMod n) :
    rotation x n hn (i + j) = rotation x n hn i * rotation x n hn j := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective i
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective j
  rw [← Int.cast_add, rotation_intCast, rotation_intCast, rotation_intCast, zpow_add]

/-- A reversal and a rotation homomorphism give a homomorphism from
Mathlib's dihedral group, with `sr i = s r^i`. -/
def liftRotations {n : ℕ} (ρ : ZMod n → G) (hzero : ρ 0 = 1)
    (hadd : ∀ i j, ρ (i + j) = ρ i * ρ j)
    (e : G) (hee : e * e = 1) (hrev : ∀ i, e * ρ i = ρ (-i) * e) :
    DihedralGroup n →* G where
  toFun
    | r i => ρ i
    | sr i => e * ρ i
  map_one' := hzero
  map_mul' := by
    have hcross (i : ZMod n) : ρ i * e = e * ρ (-i) := by
      simpa only [neg_neg] using (hrev (-i)).symm
    rintro (i | i) (j | j)
    · exact hadd i j
    · change e * ρ (j - i) = ρ i * (e * ρ j)
      calc
        e * ρ (j - i) = e * (ρ (-i) * ρ j) := by
          rw [← hadd]
          congr 1
          congr 1
          abel
        _ = (e * ρ (-i)) * ρ j := (mul_assoc _ _ _).symm
        _ = (ρ i * e) * ρ j := by rw [hrev, neg_neg]
        _ = ρ i * (e * ρ j) := mul_assoc _ _ _
    · change e * ρ (i + j) = (e * ρ i) * ρ j
      rw [hadd, mul_assoc]
    · change ρ (j - i) = (e * ρ i) * (e * ρ j)
      symm
      calc
        (e * ρ i) * (e * ρ j) = (e * (ρ i * e)) * ρ j := by
          simp only [mul_assoc]
        _ = (e * (e * ρ (-i))) * ρ j := by rw [hcross]
        _ = ρ (-i) * ρ j := by rw [← mul_assoc e e, hee, one_mul]
        _ = ρ (-i + j) := (hadd _ _).symm
        _ = ρ (j - i) := congrArg ρ (by abel)

@[simp] theorem liftRotations_r {n : ℕ} (ρ : ZMod n → G) hzero hadd e hee hrev (i) :
    liftRotations ρ hzero hadd e hee hrev (r i) = ρ i := rfl

@[simp] theorem liftRotations_sr {n : ℕ} (ρ : ZMod n → G) hzero hadd e hee hrev (i) :
    liftRotations ρ hzero hadd e hee hrev (sr i) = e * ρ i := rfl

/-- The action of `D_n` when `x^n=1`; for `n=0` there is no order constraint. -/
def action (x e : G) (hee : e * e = 1)
    (hrev : ∀ i : ℤ, e * x ^ i = x ^ (-i) * e)
    (n : ℕ) (hn : x ^ n = 1) : DihedralGroup n →* G :=
  liftRotations (rotation x n hn) (rotation_zero x n hn) (rotation_add x n hn) e hee (by
    intro i
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
    rw [← Int.cast_neg, rotation_intCast, rotation_intCast]
    exact hrev z)

@[simp] theorem action_r_intCast (x e : G) hee hrev (n : ℕ) hn (i : ℤ) :
    action x e hee hrev n hn (r (i : ZMod n)) = x ^ i := by
  simp only [action, liftRotations_r, rotation_intCast]

@[simp] theorem action_sr_intCast (x e : G) hee hrev (n : ℕ) hn (i : ℤ) :
    action x e hee hrev n hn (sr (i : ZMod n)) = e * x ^ i := by
  simp only [action, liftRotations_sr, rotation_intCast]

/-- The infinite dihedral action associated to a reversing involution. -/
def infiniteAction (x e : G) (hee : e * e = 1)
    (hrev : ∀ i : ℤ, e * x ^ i = x ^ (-i) * e) : DihedralGroup 0 →* G :=
  action x e hee hrev 0 (pow_zero x)

@[simp] theorem infiniteAction_r (x e : G) hee hrev (i : ℤ) :
    infiniteAction x e hee hrev (r i) = x ^ i :=
  action_r_intCast x e hee hrev 0 (pow_zero x) i

@[simp] theorem infiniteAction_sr (x e : G) hee hrev (i : ℤ) :
    infiniteAction x e hee hrev (sr i) = e * x ^ i :=
  action_sr_intCast x e hee hrev 0 (pow_zero x) i

/-- The canonical reduction of integer rotations modulo `n`. -/
def quotient (n : ℕ) : DihedralGroup 0 →* DihedralGroup n where
  toFun
    | r i => r (ZMod.castHom (dvd_zero n) (ZMod n) i)
    | sr i => sr (ZMod.castHom (dvd_zero n) (ZMod n) i)
  map_one' := by
    change r (ZMod.castHom (dvd_zero n) (ZMod n) (0 : ZMod 0)) = r (0 : ZMod n)
    rw [map_zero]
  map_mul' := by
    rintro (i | i) (j | j) <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, map_add, map_sub]

@[simp] theorem quotient_r (n : ℕ) (i : ℤ) :
    quotient n (r i) = r (i : ZMod n) := by
  change r (ZMod.castHom (dvd_zero n) (ZMod n) (i : ZMod 0)) = _
  exact congrArg r (map_intCast (ZMod.castHom (dvd_zero n) (ZMod n)) i)

@[simp] theorem quotient_sr (n : ℕ) (i : ℤ) :
    quotient n (sr i) = sr (i : ZMod n) := by
  change sr (ZMod.castHom (dvd_zero n) (ZMod n) (i : ZMod 0)) = _
  exact congrArg sr (map_intCast (ZMod.castHom (dvd_zero n) (ZMod n)) i)

theorem quotient_surjective (n : ℕ) : Function.Surjective (quotient n) := by
  rintro (i | i)
  · obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
    exact ⟨r z, quotient_r n z⟩
  · obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
    exact ⟨sr z, quotient_sr n z⟩

/-- The constructed action factors through the canonical reduction map. -/
theorem action_comp_quotient (x e : G) hee hrev (n : ℕ) (hn : x ^ n = 1) :
    (action x e hee hrev n hn).comp (quotient n) = infiniteAction x e hee hrev := by
  apply MonoidHom.ext
  intro d
  cases d with
  | r i => simp
  | sr i => simp

/-- Factorization through this exact dihedral quotient is equivalent to
the corresponding rotation relation. -/
theorem exists_factor_iff_pow_eq_one (x e : G) hee hrev (n : ℕ) :
    (∃ f : DihedralGroup n →* G,
      f.comp (quotient n) = infiniteAction x e hee hrev) ↔ x ^ n = 1 := by
  constructor
  · rintro ⟨f, hf⟩
    have hg : f (r (1 : ZMod n)) = x := by
      have h := congrArg (fun F : DihedralGroup 0 →* G => F (r 1)) hf
      simpa using h
    rw [← hg, ← map_pow, DihedralGroup.r_one_pow_n, map_one]
  · intro hn
    exact ⟨action x e hee hrev n hn, action_comp_quotient x e hee hrev n hn⟩

/-- Factoring through an actual finite dihedral group via its canonical
quotient, rather than merely having finite image. -/
def FactorsThroughFinite (F : DihedralGroup 0 →* G) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ f : DihedralGroup n →* G, f.comp (quotient n) = F

theorem finite_dihedral_of_pos (n : ℕ) (hn : 0 < n) : Finite (DihedralGroup n) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  infer_instance

/-- The action factors through a finite dihedral group exactly when the
rotation has finite order. -/
theorem infiniteAction_factorsThroughFinite_iff (x e : G) hee hrev :
    FactorsThroughFinite (infiniteAction x e hee hrev) ↔ IsOfFinOrder x := by
  unfold FactorsThroughFinite
  simp_rw [exists_factor_iff_pow_eq_one]
  exact isOfFinOrder_iff_pow_eq_one.symm

/-- The order of the rotation gives a concrete finite quotient. -/
theorem factor_orderOf (x e : G) hee hrev (hx : IsOfFinOrder x) :
    0 < orderOf x ∧
      ∃ f : DihedralGroup (orderOf x) →* G,
        f.comp (quotient (orderOf x)) = infiniteAction x e hee hrev :=
  ⟨hx.orderOf_pos, action x e hee hrev (orderOf x) (pow_orderOf_eq_one x),
    action_comp_quotient x e hee hrev (orderOf x) (pow_orderOf_eq_one x)⟩

end HGM.ReversibleDihedral
