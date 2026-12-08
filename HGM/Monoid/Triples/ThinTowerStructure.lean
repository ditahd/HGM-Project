import HGM.Monoid.Products.TripleProductsSeparated

/-!
# Structural certificates for positive lift towers

The factorization used in `cor:thin-tower`: every strictly higher member
is the product of the starting triple and a positive unit-defect triple,
with no cancellation.  The separated odd and paired even certificates
are constructed here independently of thinness or density.
-/

noncomputable section
namespace HGM.Triple

open HGM.ConeSystems

/-- The positive unit-defect triple of dimension `k`, for `k>0`. -/
def raisingFactor (k : ℕ) : HGM.Triple := elementary.raise (k-1)

@[simp] theorem raisingFactor_p (k : ℕ) : (raisingFactor k).p = CorePoly.one := rfl
@[simp] theorem raisingFactor_q (k : ℕ) : (raisingFactor k).q = CorePoly.one := rfl

@[simp] theorem raisingFactor_d (k : ℕ) (hk : 0 < k) : (raisingFactor k).d = k := by
  change 1 + (k-1) = k
  omega

/-- Example `ex:L` and lift positivity supply the elementary factor. -/
theorem raisingFactor_positive (k : ℕ) : (raisingFactor k).PositiveAdmissible :=
  elementary.raise_positiveAdmissible elementary_positiveAdmissible (k-1)

/-- The unit-defect factor is admissible as well as positive. -/
theorem raisingFactor_admissible (k : ℕ) : (raisingFactor k).Admissible :=
  (raisingFactor_positive k).1

@[simp] theorem raise_d (T : HGM.Triple) (k : ℕ) : (T.raise k).d = T.d+k := rfl

/-- Both opposite-color coprimality conditions are automatic for this factor. -/
theorem raisingFactor_cross_coprime (T : HGM.Triple) (k : ℕ) :
    IsCoprime T.p.poly (raisingFactor k).q.poly ∧
      IsCoprime (raisingFactor k).p.poly T.q.poly :=
  ⟨isCoprime_one_right, isCoprime_one_left⟩

/-- The displayed factorization is literally a no-cancellation product. -/
theorem raise_factorization_noCancellation (T : HGM.Triple) (k : ℕ) (hk : 0 < k) :
    T.raise k = T.productNoCancellation (raisingFactor k)
      (raisingFactor_cross_coprime T k).1 (raisingFactor_cross_coprime T k).2 := by
  apply HGM.Triple.ext
  · apply CorePoly.ext
    change T.p.poly = T.p.poly * 1
    exact (mul_one _).symm
  · apply CorePoly.ext
    change T.q.poly = T.q.poly * 1
    exact (mul_one _).symm
  · change T.d + k = T.d + (1 + (k-1))
    omega

/-- The exact gcd-cancelled product agrees with the no-cancellation factorization. -/
theorem raise_factorization (T : HGM.Triple) (k : ℕ) (hk : 0 < k) :
    T.raise k = T.product (raisingFactor k) := by
  rw [product_eq_productNoCancellation T (raisingFactor k)
    (raisingFactor_cross_coprime T k).1 (raisingFactor_cross_coprime T k).2]
  exact T.raise_factorization_noCancellation k hk

/-- The product has the full expected dimension, with no degree lost. -/
theorem raise_product_dimension (T : HGM.Triple) (k : ℕ) (hk : 0 < k) :
    (T.product (raisingFactor k)).d = T.d+k := by
  rw [← T.raise_factorization k hk]
  rfl

/-- No colored roots cancel in the lift-tower factorization. -/
theorem raise_cancellation_one (T : HGM.Triple) (k : ℕ) :
    (T.cancellation (raisingFactor k)).poly = 1 :=
  (T.cancellation_eq_one_iff (raisingFactor k)).mpr (raisingFactor_cross_coprime T k)

/-- The structural data in `cor:thin-tower`, with both factors positive admissible. -/
theorem raise_factorization_positive (T : HGM.Triple) (hT : T.PositiveAdmissible)
    (k : ℕ) (hk : 0 < k) :
    T.raise k = T.product (raisingFactor k) ∧
      T.PositiveAdmissible ∧ (raisingFactor k).PositiveAdmissible ∧
      (raisingFactor k).d = k ∧ (T.cancellation (raisingFactor k)).poly = 1 :=
  ⟨T.raise_factorization k hk, hT, raisingFactor_positive k,
    raisingFactor_d k hk, T.raise_cancellation_one k⟩

/-- In even dimension, positivity supplies an actual paired cone certificate. -/
theorem positive_evenPaired (T : HGM.Triple) (hT : T.PositiveAdmissible)
    (he : Even T.d) : Nonempty T.EvenPairedSystem := by
  rcases hT.2 with h | h
  · exact h.2
  · exact False.elim ((Nat.not_even_iff_odd.mpr h.1) he)

/-- Every even member of a positive admissible lift tower has a paired certificate. -/
theorem raise_evenPaired (T : HGM.Triple) (hT : T.PositiveAdmissible) (k : ℕ)
    (he : Even (T.raise k).d) : Nonempty (T.raise k).EvenPairedSystem :=
  (T.raise k).positive_evenPaired (T.raise_positiveAdmissible hT k) he

/-- Every strictly higher odd member has the separated paired certificate
needed in Lemma T(ii), obtained from the no-cancellation product. -/
theorem raise_odd_separated (T : HGM.Triple) (hT : T.PositiveAdmissible)
    (k : ℕ) (hk : 0 < k) (ho : Odd (T.raise k).d) :
    ∃ P : (T.raise k).OddPairedSystem, P.Separated := by
  have hsum : Odd (T.d+k) := ho
  have hfactor := raisingFactor_positive k
  rcases Nat.even_or_odd T.d with hTe | hTo
  · have hkodd : Odd k := by
      rcases Nat.even_or_odd k with hke | hko
      · exact False.elim ((Nat.not_even_iff_odd.mpr hsum) (hTe.add hke))
      · exact hko
    have hFo : Odd (raisingFactor k).d := by rw [raisingFactor_d k hk]; exact hkodd
    have hcop : IsCoprime T.p.poly (raisingFactor k).q.poly :=
      (raisingFactor_cross_coprime T k).1
    have hsep := ((raisingFactor k).product_odd_even_separated T
      hfactor hT hFo hTe hcop).2
    have heq : (raisingFactor k).product T = T.raise k := by
      rw [product_comm]
      exact (T.raise_factorization k hk).symm
    rwa [heq] at hsep
  · have hkeven : Even k := by
      rcases Nat.even_or_odd k with hke | hko
      · exact hke
      · exact False.elim ((Nat.not_even_iff_odd.mpr hsum) (hTo.add_odd hko))
    have hFe : Even (raisingFactor k).d := by rw [raisingFactor_d k hk]; exact hkeven
    have hcop : IsCoprime (raisingFactor k).p.poly T.q.poly :=
      (raisingFactor_cross_coprime T k).2
    have hsep := (T.product_odd_even_separated (raisingFactor k)
      hT hfactor hTo hFe hcop).2
    rwa [← T.raise_factorization k hk] at hsep

/-- Reindexing a tower after its first lift. -/
theorem raise_from_lift (T : HGM.Triple) (k : ℕ) (hk : 0 < k) :
    T.raise k = T.lift.raise (k-1) := by
  apply HGM.Triple.ext
  · rfl
  · rfl
  · change T.d+k = (T.d+1)+(k-1)
    omega

/-- Every positive-height lift of a positive base is positive and admissible. -/
theorem base_raise_positiveAdmissible (T : HGM.Triple) (hT : T.PositiveBase)
    (k : ℕ) (hk : 0 < k) : (T.raise k).PositiveAdmissible := by
  rw [T.raise_from_lift k hk]
  exact T.lift.raise_positiveAdmissible (T.lift_positiveBase hT) (k-1)

/-- Higher base lifts factor through the first admissible lift and a second
positive admissible unit-defect factor. -/
theorem base_raise_factorization (T : HGM.Triple) (hT : T.PositiveBase)
    (k : ℕ) (hk : 2 ≤ k) :
    T.raise k = T.lift.product (raisingFactor (k-1)) ∧
      T.lift.PositiveAdmissible ∧ (raisingFactor (k-1)).PositiveAdmissible ∧
      (T.lift.cancellation (raisingFactor (k-1))).poly = 1 := by
  refine ⟨?_, T.lift_positiveBase hT, raisingFactor_positive (k-1),
    T.lift.raise_cancellation_one (k-1)⟩
  rw [T.raise_from_lift k (by omega)]
  exact T.lift.raise_factorization (k-1) (by omega)

/-- The separated odd certificate for every base lift above the first lift. -/
theorem base_raise_odd_separated (T : HGM.Triple) (hT : T.PositiveBase)
    (k : ℕ) (hk : 2 ≤ k) (ho : Odd (T.raise k).d) :
    ∃ P : (T.raise k).OddPairedSystem, P.Separated := by
  have heq := T.raise_from_lift k (by omega)
  rw [heq] at ho ⊢
  exact T.lift.raise_odd_separated (T.lift_positiveBase hT) (k-1) (by omega) ho

/-- The even paired certificate for every positive-height base lift. -/
theorem base_raise_evenPaired (T : HGM.Triple) (hT : T.PositiveBase)
    (k : ℕ) (hk : 0 < k) (he : Even (T.raise k).d) :
    Nonempty (T.raise k).EvenPairedSystem :=
  (T.raise k).positive_evenPaired (T.base_raise_positiveAdmissible hT k hk) he

end HGM.Triple
