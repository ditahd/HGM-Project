import HGM.Core.Meyer.HilbertGenerators
import HGM.Core.Meyer.HilbertArithmetic

/-! # Evaluation of the generator tables on actual coefficient data -/

noncomputable section
open scoped BigOperators

namespace HGM.Core.MeyerHilbert

def Generator.negativeExponent : Generator → ℕ
  | .minusOne => 1
  | _ => 0

def Generator.twoExponent : Generator → ℕ
  | .two => 1
  | _ => 0

def Generator.twoUnit : Generator → ℤ
  | .two => 1
  | g => g.value

def Generator.oddExponent (r : OddPrime) : Generator → ℕ
  | .oddPrime p => if p = r then 1 else 0
  | _ => 0

def Generator.oddUnit (r : OddPrime) : Generator → ℤ
  | .oddPrime p => if p = r then 1 else p.val
  | g => g.value

def exponentSum (e : Generator → ℕ) (L : List Generator) : ℕ := (L.map e).sum
def unitProduct (u : Generator → ℤ) (L : List Generator) : ℤ := (L.map u).prod

theorem unitProduct_property (P : ℤ → Prop) (h1 : P 1)
    (hm : ∀ a b, P a → P b → P (a * b))
    (u : Generator → ℤ) (hu : ∀ g, P (u g)) (L : List Generator) :
    P (unitProduct u L) := by
  induction L with
  | nil => exact h1
  | cons g L ih => exact hm _ _ (hu g) ih

/-- Any explicit bimultiplicative local formula agrees with the finite
pair table once it agrees on individual generators. -/
theorem localFormula_listPair
    (P : ℤ → Prop) (h1 : P 1) (hm : ∀ a b, P a → P b → P (a * b))
    (e : Generator → ℕ) (u : Generator → ℤ) (hu : ∀ g, P (u g))
    (F : ℕ → ℕ → ℤ → ℤ → ℤ) (f : Generator → Generator → ℤ)
    (hzeroL : ∀ β v, F 0 β 1 v = 1)
    (hzeroR : ∀ α u, F α 0 u 1 = 1)
    (hleft : ∀ α γ β u w v, P u → P w →
      F (α + γ) β (u * w) v = F α β u v * F γ β w v)
    (hright : ∀ α β γ u v w, P v → P w →
      F α (β + γ) u (v * w) = F α β u v * F α γ u w)
    (hgen : ∀ g h, F (e g) (e h) (u g) (u h) = f g h)
    (L M : List Generator) :
    F (exponentSum e L) (exponentSum e M) (unitProduct u L) (unitProduct u M) =
      listPair f L M := by
  have hs (g : Generator) :
      F (e g) (exponentSum e M) (u g) (unitProduct u M) =
        (M.map fun h => f g h).prod := by
    induction M with
    | nil => exact hzeroR _ _
    | cons h M ih =>
      change F (e g) (e h + exponentSum e M) (u g) (u h * unitProduct u M) =
        f g h * (M.map fun h => f g h).prod
      rw [hright (e g) (e h) (exponentSum e M) (u g) (u h) (unitProduct u M) (hu h)
        (unitProduct_property P h1 hm u hu M), hgen, ih]
  induction L with
  | nil => exact hzeroL _ _
  | cons g L ih =>
    change F (e g + exponentSum e L) (exponentSum e M)
      (u g * unitProduct u L) (unitProduct u M) =
        (M.map fun h => f g h).prod * listPair f L M
    rw [hleft (e g) (exponentSum e L) (exponentSum e M)
      (u g) (unitProduct u L) (unitProduct u M) (hu g)
      (unitProduct_property P h1 hm u hu L), hs, ih]

theorem Generator.twoUnit_odd (g : Generator) : Odd g.twoUnit := by
  cases g with
  | minusOne => norm_num [Generator.twoUnit, Generator.value]
  | two => norm_num [Generator.twoUnit]
  | oddPrime p =>
    change Odd (p.val : ℤ)
    exact_mod_cast p.property.1.odd_of_ne_two p.property.2

theorem pairTwo_eq_formula (g h : Generator) :
    twoAdicSign g.twoExponent h.twoExponent g.twoUnit h.twoUnit = pairTwo g h := by
  rcases g with _ | _ | p <;> rcases h with _ | _ | q
  · norm_num [Generator.twoExponent, Generator.twoUnit, Generator.value, pairTwo,
      twoAdicSign, epsilon, omega]
  · norm_num [Generator.twoExponent, Generator.twoUnit, Generator.value, pairTwo,
      twoAdicSign, epsilon, omega]
  · letI : Fact q.val.Prime := ⟨q.property.1⟩
    have hq := Generator.twoUnit_odd (.oddPrime q)
    change Odd (q.val : ℤ) at hq
    simpa only [Generator.twoExponent, Generator.twoUnit, Generator.value, pairTwo,
      twoAdicSign, show epsilon (-1) = 1 from rfl, zero_mul, zero_add, add_zero,
      one_mul, oddLegendre] using
      (neg_one_pow_epsilon (q.val : ℤ) hq).trans (legendreSym.at_neg_one q.property.2).symm
  · norm_num [Generator.twoExponent, Generator.twoUnit, Generator.value, pairTwo,
      twoAdicSign, epsilon, omega]
  · norm_num [Generator.twoExponent, Generator.twoUnit, Generator.value, pairTwo,
      twoAdicSign, epsilon, omega]
  · letI : Fact q.val.Prime := ⟨q.property.1⟩
    have hq := Generator.twoUnit_odd (.oddPrime q)
    change Odd (q.val : ℤ) at hq
    simpa only [Generator.twoExponent, Generator.twoUnit, Generator.value, pairTwo,
      twoAdicSign, show epsilon 1 = 0 from rfl, zero_mul, zero_add, add_zero,
      one_mul, oddLegendre] using
      (neg_one_pow_omega (q.val : ℤ) hq).trans (legendreSym.at_two q.property.2).symm
  · letI : Fact p.val.Prime := ⟨p.property.1⟩
    have hp := Generator.twoUnit_odd (.oddPrime p)
    change Odd (p.val : ℤ) at hp
    simpa only [Generator.twoExponent, Generator.twoUnit, Generator.value, pairTwo,
      twoAdicSign, show epsilon (-1) = 1 from rfl, mul_one, mul_zero, zero_mul,
      zero_add, add_zero, oddLegendre] using
      (neg_one_pow_epsilon (p.val : ℤ) hp).trans (legendreSym.at_neg_one p.property.2).symm
  · letI : Fact p.val.Prime := ⟨p.property.1⟩
    have hp := Generator.twoUnit_odd (.oddPrime p)
    change Odd (p.val : ℤ) at hp
    simpa only [Generator.twoExponent, Generator.twoUnit, Generator.value, pairTwo,
      twoAdicSign, show epsilon 1 = 0 from rfl, mul_zero, zero_mul, mul_one,
      one_mul, zero_add, add_zero, oddLegendre] using
      (neg_one_pow_omega (p.val : ℤ) hp).trans (legendreSym.at_two p.property.2).symm
  · simpa only [Generator.twoExponent, Generator.twoUnit, Generator.value, pairTwo,
      twoAdicSign, zero_mul, add_zero] using neg_one_pow_epsilon_nat_mul p.val q.val
      (p.property.1.odd_of_ne_two p.property.2)
      (q.property.1.odd_of_ne_two q.property.2)

theorem twoAdicSign_listPair (L M : List Generator) :
    twoAdicSign (exponentSum Generator.twoExponent L)
      (exponentSum Generator.twoExponent M)
      (unitProduct Generator.twoUnit L) (unitProduct Generator.twoUnit M) =
      listPair pairTwo L M := by
  apply localFormula_listPair (fun u => Odd u) (by norm_num)
    (fun _ _ ha hb => ha.mul hb) Generator.twoExponent Generator.twoUnit
    Generator.twoUnit_odd twoAdicSign pairTwo
  · intro β v
    simp [twoAdicSign, epsilon, omega]
  · intro α u
    simp [twoAdicSign, epsilon, omega]
  · exact twoAdicSign_mul_left
  · exact twoAdicSign_mul_right
  · exact pairTwo_eq_formula

theorem pairOdd_eq_formula (r : OddPrime) (g h : Generator) :
    @oddSign r.val ⟨r.property.1⟩ (g.oddExponent r) (h.oddExponent r)
      (g.oddUnit r) (h.oddUnit r) = pairOdd r g h := by
  letI : Fact r.val.Prime := ⟨r.property.1⟩
  rcases g with _ | _ | p <;> rcases h with _ | _ | q
  · simp [Generator.oddExponent, Generator.oddUnit, oddSign, pairOdd]
  · simp [Generator.oddExponent, Generator.oddUnit, oddSign, pairOdd]
  · by_cases hqr : q = r
    · subst q
      simp [Generator.oddExponent, Generator.oddUnit, Generator.value,
        oddSign, oddLegendre, pairOdd]
    · simp [Generator.oddExponent, Generator.oddUnit, Generator.value,
        oddSign, pairOdd, hqr, Ne.symm hqr]
  · simp [Generator.oddExponent, Generator.oddUnit, oddSign, pairOdd]
  · simp [Generator.oddExponent, Generator.oddUnit, oddSign, pairOdd]
  · by_cases hqr : q = r
    · subst q
      simp [Generator.oddExponent, Generator.oddUnit, Generator.value,
        oddSign, oddLegendre, pairOdd]
    · simp [Generator.oddExponent, Generator.oddUnit, Generator.value,
        oddSign, pairOdd, hqr, Ne.symm hqr]
  · by_cases hpr : p = r
    · subst p
      simp [Generator.oddExponent, Generator.oddUnit, Generator.value,
        oddSign, oddLegendre, pairOdd]
    · simp [Generator.oddExponent, Generator.oddUnit, Generator.value,
        oddSign, pairOdd, hpr, Ne.symm hpr]
  · by_cases hpr : p = r
    · subst p
      simp [Generator.oddExponent, Generator.oddUnit, Generator.value,
        oddSign, oddLegendre, pairOdd]
    · simp [Generator.oddExponent, Generator.oddUnit, Generator.value,
        oddSign, pairOdd, hpr, Ne.symm hpr]
  · by_cases hpr : p = r <;> by_cases hqr : q = r
    · subst p; subst q
      simpa [Generator.oddExponent, Generator.oddUnit, oddSign, pairOdd] using
        (oddLegendre_neg_one r).symm
    · simp [Generator.oddExponent, Generator.oddUnit, oddSign, oddLegendre,
        pairOdd, hpr, hqr, Ne.symm hqr]
    · simp [Generator.oddExponent, Generator.oddUnit, oddSign, oddLegendre,
        pairOdd, hpr, hqr, Ne.symm hpr]
    · by_cases hpq : p = q <;>
        simp [Generator.oddExponent, Generator.oddUnit, oddSign,
          pairOdd, hpr, hqr, hpq, Ne.symm hpr, Ne.symm hqr]

theorem oddSign_listPair (r : OddPrime) (L M : List Generator) :
    @oddSign r.val ⟨r.property.1⟩ (exponentSum (Generator.oddExponent r) L)
      (exponentSum (Generator.oddExponent r) M)
      (unitProduct (Generator.oddUnit r) L) (unitProduct (Generator.oddUnit r) M) =
      listPair (pairOdd r) L M := by
  letI : Fact r.val.Prime := ⟨r.property.1⟩
  apply localFormula_listPair (fun _ => True) trivial (fun _ _ _ _ => trivial)
    (Generator.oddExponent r) (Generator.oddUnit r) (fun _ => trivial)
    (oddSign r.val) (pairOdd r)
  · intro β v
    simp [oddSign]
  · intro α u
    simp [oddSign]
  · intro α γ β u w v _ _
    exact oddSign_mul_left _ _ _ _ _ _ _
  · intro α β γ u v w _ _
    exact oddSign_mul_right _ _ _ _ _ _ _
  · exact pairOdd_eq_formula r

theorem realSign_listPair (L M : List Generator) :
    (-1 : ℤ) ^ (exponentSum Generator.negativeExponent L *
      exponentSum Generator.negativeExponent M) = listPair pairReal L M := by
  apply localFormula_listPair (fun _ => True) trivial (fun _ _ _ _ => trivial)
    Generator.negativeExponent (fun _ => 1) (fun _ => trivial)
    (fun α β _ _ => (-1 : ℤ) ^ (α * β)) pairReal
  · simp
  · simp
  · intro α γ β u w v _ _
    simp [Nat.add_mul, pow_add]
  · intro α β γ u v w _ _
    simp [Nat.mul_add, pow_add]
  · intro g h
    cases g <;> cases h <;> norm_num [Generator.negativeExponent, pairReal]

theorem explicit_list_product_formula (S : Finset OddPrime) (L M : List Generator)
    (hL : ∀ g ∈ L, g.primeSupport ⊆ S)
    (hM : ∀ h ∈ M, h.primeSupport ⊆ S) :
    (-1 : ℤ) ^ (exponentSum Generator.negativeExponent L *
      exponentSum Generator.negativeExponent M) *
      twoAdicSign (exponentSum Generator.twoExponent L)
        (exponentSum Generator.twoExponent M)
        (unitProduct Generator.twoUnit L) (unitProduct Generator.twoUnit M) *
      ∏ r ∈ S, @oddSign r.val ⟨r.property.1⟩
        (exponentSum (Generator.oddExponent r) L)
        (exponentSum (Generator.oddExponent r) M)
        (unitProduct (Generator.oddUnit r) L)
        (unitProduct (Generator.oddUnit r) M) = 1 := by
  simp_rw [realSign_listPair, twoAdicSign_listPair, oddSign_listPair]
  exact list_product_formula S L M hL hM

end HGM.Core.MeyerHilbert
