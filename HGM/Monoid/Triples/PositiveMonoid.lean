import HGM.Monoid.Products.TripleProductsPositive
import HGM.Monoid.Products.DualityPositive
import HGM.Monoid.Heights.Group

/-!
# The actual positive monoid of rational functions

The carrier is exactly the identity together with functions of positive
admissible triples whose defects have unit-circle roots, as in `thm:A`.
The group of exponent data is used through its proved faithful equivalence
with the literal rational-function group. Product positivity and duality
are supplied by the actual triple theorems, not assumed for this carrier.
-/

noncomputable section

namespace HGM.Triple

/-- The root-location hypothesis is preserved by the actual cancelled product. -/
theorem product_unitCircleRoots (T U : HGM.Triple)
    (hTp : UnitCircle.UnitCircleRoots T.p.poly)
    (hTq : UnitCircle.UnitCircleRoots T.q.poly)
    (hUp : UnitCircle.UnitCircleRoots U.p.poly)
    (hUq : UnitCircle.UnitCircleRoots U.q.poly) :
    UnitCircle.UnitCircleRoots (T.product U).p.poly ∧
      UnitCircle.UnitCircleRoots (T.product U).q.poly := by
  constructor
  · apply UnitCircle.roots_of_dvd (UnitCircle.roots_mul hTp hUp)
    refine ⟨(T.cancellation U).poly, ?_⟩
    change T.p.poly * U.p.poly =
      ((T.p.poly * U.p.poly) / (T.cancellation U).poly) * (T.cancellation U).poly
    exact (EuclideanDomain.mul_div_cancel' (T.cancellation U).ne_zero
      (T.cancellation_dvd_p U)).symm.trans (mul_comm _ _)
  · apply UnitCircle.roots_of_dvd (UnitCircle.roots_mul hTq hUq)
    refine ⟨(T.cancellation U).poly, ?_⟩
    change T.q.poly * U.q.poly =
      ((T.q.poly * U.q.poly) / (T.cancellation U).poly) * (T.cancellation U).poly
    exact (EuclideanDomain.mul_div_cancel' (T.cancellation U).ne_zero
      (T.cancellation_dvd_q U)).symm.trans (mul_comm _ _)

end HGM.Triple

namespace HGM.FunctionGroup

/-- Positivity on the faithful exponent-data presentation of `𝓖`. -/
def PositiveData (a : Data) : Prop := a = 1 ∨
  ∃ T : HGM.Triple, T.PositiveAdmissible ∧
    UnitCircle.UnitCircleRoots T.p.poly ∧ UnitCircle.UnitCircleRoots T.q.poly ∧
    a.function = T.W

/-- A positive admissible unit-circle triple defines a positive group element. -/
theorem positiveData_triple (T : HGM.Triple) (hT : T.PositiveAdmissible)
    (hp : UnitCircle.UnitCircleRoots T.p.poly) (hq : UnitCircle.UnitCircleRoots T.q.poly) :
    PositiveData (UnitCircle.tripleData T hp hq) :=
  Or.inr ⟨T, hT, hp, hq, UnitCircle.tripleData_function T hp hq⟩

private theorem dataFunction_mul (a b : Data) :
    (a * b).function = a.function * b.function := by
  change (Data.mul a b).function = _
  exact Data.function_mul a b

/-- The closure assertion of `thm:A(a)`, derived from the actual product theorem. -/
theorem positiveData_mul {a b : Data} (ha : PositiveData a) (hb : PositiveData b) :
    PositiveData (a * b) := by
  rcases ha with rfl | ⟨T, hT, hTp, hTq, ha⟩
  · simpa using hb
  rcases hb with rfl | ⟨U, hU, hUp, hUq, hb⟩
  · simpa using (Or.inr ⟨T, hT, hTp, hTq, ha⟩ : PositiveData a)
  have hroots := T.product_unitCircleRoots U hTp hTq hUp hUq
  refine Or.inr ⟨T.product U, T.product_positiveAdmissible U hT hU,
    hroots.1, hroots.2, ?_⟩
  rw [dataFunction_mul, ha, hb, HGM.Triple.product_W]

/-- The actual positive submonoid in the exponent-data presentation. -/
def positiveDataMonoid : Submonoid Data where
  carrier := PositiveData
  one_mem' := Or.inl rfl
  mul_mem' := positiveData_mul

@[simp] theorem mem_positiveDataMonoid (a : Data) :
    a ∈ positiveDataMonoid ↔ PositiveData a := Iff.rfl

/-- The elementary lifting function is positive (`thm:A(a)`). -/
theorem positiveData_L : Data.L ∈ positiveDataMonoid := by
  have hroots : UnitCircle.UnitCircleRoots HGM.Triple.elementary.p.poly ∧
      UnitCircle.UnitCircleRoots HGM.Triple.elementary.q.poly := by
    constructor <;> intro z hz <;> change Polynomial.aeval z (1 : Polynomial ℝ) = 0 at hz <;>
      simp at hz
  refine Or.inr ⟨HGM.Triple.elementary, HGM.Triple.elementary_positiveAdmissible,
    hroots.1, hroots.2, ?_⟩
  rw [Data.function_L, HGM.Triple.elementary_W]
  rfl

/-- Nonidentity positive elements have the two strictly positive endpoint multiplicities
of their actual positive admissible triple. -/
theorem positiveData_codefects {a : Data} (ha : a ∈ positiveDataMonoid) (ha1 : a ≠ 1) :
    1 ≤ a.kappa1 ∧ 1 ≤ a.kappa2 := by
  rcases ha with ha | ⟨T, hT, hp, hq, hfun⟩
  · exact (ha1 ha).elim
  have heq : a = UnitCircle.tripleData T hp hq := Data.function_injective
    (hfun.trans (UnitCircle.tripleData_function T hp hq).symm)
  rw [heq]
  exact UnitCircle.tripleData_codefects_positive T hp hq hT.1

/-- The first endpoint multiplicity is nonnegative on the whole actual positive monoid. -/
theorem positiveData_kappa1_nonneg {a : Data} (ha : a ∈ positiveDataMonoid) :
    0 ≤ a.kappa1 := by
  by_cases h : a = 1
  · subst a
    exact le_rfl
  · have hpos := (positiveData_codefects ha h).1
    omega

/-- The second endpoint multiplicity is nonnegative on the actual positive monoid as well. -/
theorem positiveData_kappa2_nonneg {a : Data} (ha : a ∈ positiveDataMonoid) :
    0 ≤ a.kappa2 := by
  by_cases h : a = 1
  · subst a
    exact le_rfl
  · have hpos := (positiveData_codefects ha h).2
    omega

/-- Duality preserves the actual positive carrier, by `thm:duality`. -/
theorem positiveData_dual {a : Data} (ha : a ∈ positiveDataMonoid) :
    a.dual ∈ positiveDataMonoid := by
  rcases ha with rfl | ⟨T, hT, hp, hq, hfun⟩
  · exact Or.inl Data.dual_one
  have hadm := hT.1
  have hpos := (T.positiveAdmissible_dual_iff hadm hp hq).1 hT
  have hpdual : UnitCircle.UnitCircleRoots (T.dual hadm).p.poly :=
    UnitCircle.roots_comp_neg hq
  have hqdual : UnitCircle.UnitCircleRoots (T.dual hadm).q.poly :=
    UnitCircle.roots_comp_neg hp
  refine Or.inr ⟨T.dual hadm, hpos, hpdual, hqdual, ?_⟩
  rw [Data.function_dual, hfun, negSubstitution_eq_negX, HGM.Triple.dual_W]

/-- Duality is an equivalence of the positive carrier (`thm:A(b)`). -/
theorem positiveData_dual_iff (a : Data) :
    a.dual ∈ positiveDataMonoid ↔ a ∈ positiveDataMonoid := by
  constructor
  · intro h
    simpa only [Data.dual_dual] using positiveData_dual h
  · exact positiveData_dual

/-- The actual positive monoid in the literal group of rational-function units. -/
def positiveMonoid : Submonoid rationalGroup :=
  positiveDataMonoid.map modelEquiv.toMonoidHom

/-- Membership in the literal positive monoid is exactly positivity of the
faithful group coordinates. -/
@[simp] theorem mem_positiveMonoid (w : rationalGroup) :
    w ∈ positiveMonoid ↔ modelEquiv.symm w ∈ positiveDataMonoid := by
  constructor
  · rintro ⟨a, ha, hmap⟩
    change modelEquiv a = w at hmap
    simpa only [← hmap, MulEquiv.symm_apply_apply] using ha
  · intro h
    exact ⟨modelEquiv.symm w, h, modelEquiv.apply_symm_apply w⟩

/-- Literal function evaluation of the faithful rational-group equivalence. -/
@[simp] theorem modelEquiv_function (a : Data) :
    ((modelEquiv a : (RatFunc ℝ)ˣ) : RatFunc ℝ) = a.function := rfl

/-- `𝓜` has precisely the manuscript carrier: identity and functions of
positive admissible unit-circle triples. -/
theorem positiveMonoid_iff (w : rationalGroup) : w ∈ positiveMonoid ↔
    w = 1 ∨ ∃ T : HGM.Triple, T.PositiveAdmissible ∧
      UnitCircle.UnitCircleRoots T.p.poly ∧ UnitCircle.UnitCircleRoots T.q.poly ∧
      ((w : (RatFunc ℝ)ˣ) : RatFunc ℝ) = T.W := by
  rw [mem_positiveMonoid]
  change PositiveData (modelEquiv.symm w) ↔ _
  have hw : ((w : (RatFunc ℝ)ˣ) : RatFunc ℝ) = (modelEquiv.symm w).function := by
    rw [← modelEquiv_function, modelEquiv.apply_symm_apply]
  simp only [PositiveData, hw]
  constructor
  · rintro (h | h)
    · exact Or.inl (modelEquiv.symm.injective (by simpa using h))
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl (map_one _)
    · exact Or.inr h

/-- The actual lifting element in `𝓖`. -/
def liftingElement : rationalGroup := modelEquiv Data.L

theorem liftingElement_mem : liftingElement ∈ positiveMonoid := by
  rw [mem_positiveMonoid]
  simpa only [liftingElement, MulEquiv.symm_apply_apply] using positiveData_L

@[simp] theorem liftingElement_function :
    ((liftingElement : (RatFunc ℝ)ˣ) : RatFunc ℝ) = HGM.Triple.L := Data.function_L

/-- Duality preserves the literal positive monoid. -/
theorem dual_mem_positiveMonoid_iff (w : rationalGroup) :
    dualEquiv w ∈ positiveMonoid ↔ w ∈ positiveMonoid := by
  rw [mem_positiveMonoid, mem_positiveMonoid]
  have hdual : modelEquiv.symm (dualEquiv w) = (modelEquiv.symm w).dual := by
    simp [dualEquiv, Data.dualEquiv]
  rw [hdual]
  exact positiveData_dual_iff _

@[simp] theorem dual_liftingElement : dualEquiv liftingElement = liftingElement := by
  simp [dualEquiv, liftingElement, Data.dualEquiv]

end HGM.FunctionGroup
