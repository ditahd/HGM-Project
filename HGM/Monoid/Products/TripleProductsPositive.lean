import HGM.Core.Reversible.Positivity
import HGM.Monoid.Products.Products
import HGM.Monoid.Products.ProductsFinite
import HGM.Monoid.Triples.Examples
import HGM.Monoid.Products.ModelCoupled
import HGM.Core.Reversible.RealizationCones

/-!
# Positivity of actual products of admissible triples

The positivity assertions of `thm:products` (a), (b) and all lift
instances in `cor:lifts` (a), with gcd cancellation included. The paired
realization certificates are restricted to their reachable subspace and
transported to the canonical product model by the actual observation map.
-/

noncomputable section

namespace HGM.Triple

open HGM.ConeSystems HGM.Coupled

private theorem canonical_sign_even (T : HGM.Triple) (h : Even T.d) :
    T.system.ν = 1 := by
  change (-1 : ℝ) ^ T.d = 1
  exact h.neg_one_pow

private theorem canonical_sign_odd (T : HGM.Triple) (h : Odd T.d) :
    T.system.ν = -1 := by
  change (-1 : ℝ) ^ T.d = -1
  exact h.neg_one_pow

/-- Transport an actual even paired product certificate to the canonical
product triple. This uses the response equality, including cancellation. -/
def productEvenSystem (T U : HGM.Triple)
    (P : EvenPaired (coupled T.system U.system).X.toLinearMap
      (coupled T.system U.system).U.toLinearMap
      (coupled T.system U.system).E.toLinearMap (coupled T.system U.system).e
      (coupled T.system U.system).c (coupled T.system U.system).h
      (coupled T.system U.system).φ) : (T.product U).EvenPairedSystem :=
  Realization.evenTo _ _ (T.product U).system_reachable
    (T.product U).system_observable (by simp [coupled_ν])
    (T.paired_system_response U) P

/-- Transport the actual odd paired certificate by the same observation map. -/
def productOddSystem (T U : HGM.Triple)
    (P : OddPaired (coupled T.system U.system).X.toLinearMap
      (coupled T.system U.system).U.toLinearMap
      (coupled T.system U.system).E.toLinearMap (coupled T.system U.system).e
      (coupled T.system U.system).c (coupled T.system U.system).h) :
    (T.product U).OddPairedSystem :=
  Realization.oddTo _ _ (T.product U).system_reachable
    (T.product U).system_observable (by simp [coupled_ν])
    (T.paired_system_response U) P

/-- The even--even case, on the actual canonical product. -/
def evenEvenProductSystem (T U : HGM.Triple) (hU : Even U.d)
    (PT : T.EvenPairedSystem) (PU : U.EvenPairedSystem) :
    (T.product U).EvenPairedSystem :=
  productEvenSystem T U (Products.even_even T.system U.system
    (U.canonical_sign_even hU) PT PU)

/-- The odd--even case, on the actual canonical product. -/
def oddEvenProductSystem (T U : HGM.Triple) (hT : Odd T.d) (hU : Even U.d)
    (hpos : T.system.PositiveOdd) (PU : U.EvenPairedSystem) :
    (T.product U).OddPairedSystem :=
  productOddSystem T U (Products.odd_even T.system U.system
    (T.canonical_sign_odd hT) (U.canonical_sign_even hU) hpos PU)

/-- The odd--odd case, on the actual canonical product. -/
def oddOddProductSystem (T U : HGM.Triple) (hT : Odd T.d) (hU : Odd U.d)
    (hposT : T.system.PositiveOdd) (hposU : U.system.PositiveOdd) :
    (T.product U).EvenPairedSystem :=
  productEvenSystem T U (Products.odd_odd T.system U.system
    (T.canonical_sign_odd hT) (U.canonical_sign_odd hU) hposT hposU)

private theorem even_of_nu_one (T : HGM.Triple) (h : T.nu = 1) : Even T.d :=
  (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp h

private theorem odd_of_nu_neg_one (T : HGM.Triple) (h : T.nu = -1) : Odd T.d :=
  (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℝ) ≠ 1)).mp h

private theorem product_even_even (T U : HGM.Triple) (hT : Even T.d) (hU : Even U.d) :
    Even (T.product U).d := by
  apply even_of_nu_one
  rw [product_nu]
  simp only [nu, hT.neg_one_pow, hU.neg_one_pow, mul_one]

private theorem product_odd_odd (T U : HGM.Triple) (hT : Odd T.d) (hU : Odd U.d) :
    Even (T.product U).d := by
  apply even_of_nu_one
  rw [product_nu]
  simp only [nu, hT.neg_one_pow, hU.neg_one_pow, neg_mul_neg, one_mul]

private theorem product_odd_even (T U : HGM.Triple) (hT : Odd T.d) (hU : Even U.d) :
    Odd (T.product U).d := by
  apply odd_of_nu_neg_one
  rw [product_nu]
  simp only [nu, hT.neg_one_pow, hU.neg_one_pow, mul_one]

private theorem product_positive_odd_even (T U : HGM.Triple) (ha : T.Admissible)
    (hT : Odd T.d) (hU : Even U.d) (hposT : T.system.PositiveOdd)
    (PU : U.EvenPairedSystem) : (T.product U).PositiveAdmissible := by
  have hodd := product_odd_even T U hT hU
  refine ⟨(product_admissible_iff T U).mpr (Or.inl ha), Or.inr ⟨hodd, ?_⟩⟩
  exact (T.product U).system.positiveOdd_of_oddPaired
    ((T.product U).canonical_sign_odd hodd)
    (T.oddEvenProductSystem U hT hU hposT PU)

/-- Theorem `thm:products` (a), first assertion: products of positive
admissible triples are positive admissible triples, even with cancellation. -/
theorem product_positiveAdmissible (T U : HGM.Triple)
    (hT : T.PositiveAdmissible) (hU : U.PositiveAdmissible) :
    (T.product U).PositiveAdmissible := by
  rcases hT.2 with ⟨hTe,⟨PT⟩⟩ | ⟨hTo,hTp⟩
  · rcases hU.2 with ⟨hUe,⟨PU⟩⟩ | ⟨hUo,hUp⟩
    · exact ⟨(product_admissible_iff T U).mpr (Or.inl hT.1),
        Or.inl ⟨product_even_even T U hTe hUe, ⟨T.evenEvenProductSystem U hUe PT PU⟩⟩⟩
    · rw [product_comm T U]
      exact product_positive_odd_even U T hU.1 hUo hTe hUp PT
  · rcases hU.2 with ⟨hUe,⟨PU⟩⟩ | ⟨hUo,hUp⟩
    · exact product_positive_odd_even T U hT.1 hTo hUe hTp PU
    · exact ⟨(product_admissible_iff T U).mpr (Or.inl hT.1),
        Or.inl ⟨product_odd_odd T U hTo hUo, ⟨T.oddOddProductSystem U hTo hUo hTp hUp⟩⟩⟩

theorem product_positive (T U : HGM.Triple)
    (hT : T.PositiveAdmissible) (hU : U.PositiveAdmissible) :
    (T.product U).Positive := Or.inl (T.product_positiveAdmissible U hT hU)

/-- The elementary lifting triple is positive on its full signed orbit. -/
theorem elementary_positiveAdmissible : elementary.PositiveAdmissible :=
  ⟨elementary_admissible, Or.inr ⟨odd_one, Examples.lifting_positive⟩⟩

/-- The admissible first-lift instance of `cor:lifts` (a). -/
theorem lift_positiveAdmissible (T : HGM.Triple) (hT : T.PositiveAdmissible) :
    T.lift.PositiveAdmissible := by
  rw [← product_elementary]
  exact T.product_positiveAdmissible elementary hT elementary_positiveAdmissible

/-- All nonnegative lifts of a positive admissible triple remain positive. -/
theorem raise_positiveAdmissible (T : HGM.Triple) (hT : T.PositiveAdmissible) (k : ℕ) :
    (T.raise k).PositiveAdmissible := by
  induction k with
  | zero => simpa only [raise_zero] using hT
  | succ k ih =>
    rw [raise_succ]
    exact (T.raise k).lift_positiveAdmissible ih

/-- The positivity assertion of `thm:products` (b), in the canonical model,
with the manuscript's matching-order condition. -/
theorem product_positiveAdmissible_of_finiteOrderBase (T U : HGM.Triple)
    (hT : T.PositiveAdmissible) (hTodd : Odd T.d) (hU : U.Base) {n : ℕ}
    (L : U.EvenPhasedSystem n) (hperiod : T.system.X.toLinearMap ^ n = 1) :
    (T.product U).PositiveAdmissible := by
  have hTp : T.system.PositiveOdd := by
    rcases hT.2 with h | h
    · exact False.elim ((Nat.not_even_iff_odd.mpr hTodd) h.1)
    · exact h.2
  have hUeven := U.base_even hU
  have hprododd := product_odd_even T U hTodd hUeven
  have hS : T.system.ν = -1 := T.canonical_sign_odd hTodd
  have hR : U.system.ν = 1 := U.canonical_sign_even hUeven
  refine ⟨(product_admissible_iff T U).mpr (Or.inl hT.1),
    Or.inr ⟨hprododd, ?_⟩⟩
  exact Realization.positiveOddTo (coupled T.system U.system) (T.product U).system
    (T.product U).system_reachable (T.product U).system_observable
    (by simp [coupled_ν]) (T.paired_system_response U) (by rw [coupled_ν, hS, hR]; norm_num)
    (ProductsFinite.positive T.system U.system hS hR hTp L hperiod)

/-- The first lift of a positive base is positive and admissible. -/
theorem lift_positiveBase (T : HGM.Triple) (hT : T.PositiveBase) :
    T.lift.PositiveAdmissible := by
  obtain ⟨n,⟨L⟩⟩ := hT.2
  have hp := product_positiveAdmissible_of_finiteOrderBase elementary T
    elementary_positiveAdmissible odd_one hT.1 L (by
      rw [Examples.lifting_X]
      change (1 : Module.End ℝ elementary.ModelSpace) ^ n = 1
      exact one_pow n)
  rw [product_comm elementary T, product_elementary] at hp
  exact hp

/-- Corollary `cor:lifts` (a), including bases and every nonnegative lift. -/
theorem raise_positive (T : HGM.Triple) (hT : T.Positive) (k : ℕ) :
    (T.raise k).Positive := by
  cases k with
  | zero => simpa only [raise_zero] using hT
  | succ k =>
    have hfirst : T.lift.PositiveAdmissible := by
      rcases hT with h | h
      · exact T.lift_positiveAdmissible h
      · exact T.lift_positiveBase h
    have hraise : T.raise (k+1) = T.lift.raise k := by
      apply HGM.Triple.ext
      · rfl
      · rfl
      · change T.d + (k+1) = (T.d+1)+k
        omega
    rw [hraise]
    exact Or.inl (T.lift.raise_positiveAdmissible hfirst k)

end HGM.Triple
