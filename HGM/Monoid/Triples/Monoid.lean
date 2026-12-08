import HGM.Monoid.Triples.Basic

/-! # The monoid of unit-circle triples

This is the paper's unit-circle monoid, with a formal identity adjoined.
The rational positive carrier below is characterized using the new uniform
path predicate, so it contains ordinary positive triples and the identity.
-/

noncomputable section

namespace HGM.Monoid.Triples

namespace Triple

abbrev W (T : Triple) : RatFunc ℝ := T.toTriple.W

theorem W_injective : Function.Injective W := by
  intro T U h
  exact Subtype.ext (HGM.Triple.W_injective h)

theorem product_W (T U : Triple) : (T.product U).W = T.W * U.W :=
  T.toTriple.product_W U.toTriple

theorem lift_W (T : Triple) : T.lift.W = HGM.Triple.L * T.W := T.toTriple.lift_W

theorem raise_W (T : Triple) (k : ℕ) :
    (T.raise k).W = HGM.Triple.L ^ k * T.W := T.toTriple.raise_W k

theorem dual_W (T : Triple) (ha : T.Admissible) :
    (T.dual ha).W = (HGM.Triple.negX T.W)⁻¹ := T.toTriple.dual_W ha

theorem dual_colored_roots (T : Triple) (ha : T.Admissible) :
    (T.dual ha).toTriple.f.aroots ℂ = (T.toTriple.g.aroots ℂ).map Neg.neg ∧
    (T.dual ha).toTriple.g.aroots ℂ = (T.toTriple.f.aroots ℂ).map Neg.neg :=
  ⟨T.toTriple.dual_f_aroots ha, T.toTriple.dual_g_aroots ha⟩

theorem product_admissible_iff (T U : Triple) :
    (T.product U).Admissible ↔ T.Admissible ∨ U.Admissible :=
  T.toTriple.product_admissible_iff U.toTriple

theorem product_base_iff (T U : Triple) :
    (T.product U).Base ↔ T.Base ∧ U.Base := T.toTriple.product_base_iff U.toTriple

theorem product_codefects (T U : Triple) :
    (T.product U).toTriple.kappa1 = T.toTriple.kappa1 + U.toTriple.kappa1 ∧
    (T.product U).toTriple.kappa2 = T.toTriple.kappa2 + U.toTriple.kappa2 :=
  ⟨T.toTriple.product_kappa1 U.toTriple, T.toTriple.product_kappa2 U.toTriple⟩

theorem product_spectral_polynomials (T U : Triple) :
    (T.product U).toTriple.nu = T.toTriple.nu * U.toTriple.nu ∧
    (T.product U).toTriple.f = T.toTriple.f * U.toTriple.f /
      (T.toTriple.cancellation U.toTriple).poly ∧
    (T.product U).toTriple.g = T.toTriple.g * U.toTriple.g /
      (T.toTriple.cancellation U.toTriple).poly :=
  ⟨T.toTriple.product_nu U.toTriple, T.toTriple.product_f U.toTriple,
    T.toTriple.product_g U.toTriple⟩

theorem product_colored_roots (T U : Triple) :
    (T.toTriple.cancellation U.toTriple).poly.aroots ℂ +
        (T.product U).toTriple.f.aroots ℂ =
      T.toTriple.f.aroots ℂ + U.toTriple.f.aroots ℂ ∧
    (T.toTriple.cancellation U.toTriple).poly.aroots ℂ +
        (T.product U).toTriple.g.aroots ℂ =
      T.toTriple.g.aroots ℂ + U.toTriple.g.aroots ℂ :=
  ⟨T.toTriple.product_f_aroots U.toTriple, T.toTriple.product_g_aroots U.toTriple⟩

def elementary : Triple := ⟨HGM.Triple.elementary, by
  constructor <;> change HGM.UnitCircle.UnitCircleRoots (1 : Polynomial ℝ) <;>
    intro z hz <;> simp at hz⟩

theorem elementary_positive : elementary.Positive :=
  elementary.positive_iff_positiveAdmissible.mpr HGM.Triple.elementary_positiveAdmissible

theorem product_elementary (T : Triple) : T.product elementary = T.lift :=
  Subtype.ext (T.toTriple.product_elementary)

def least (T : Triple) : Triple := ⟨T.toTriple.least, T.unitCircle⟩

theorem least_admissible (T : Triple) : T.least.Admissible := T.toTriple.least_admissible

@[simp] theorem least_d (T : Triple) :
    T.least.d = max T.p.poly.natDegree T.q.poly.natDegree + 1 := rfl

theorem least_raise (T : Triple) (ha : T.Admissible) :
    T.least.raise (T.d - T.least.d) = T := Subtype.ext (T.toTriple.least_raise ha)

/-- Every admissible member with the given defects is in the orbit of the
unique least-dimensional seed, completing `prop:monoid-triples`(c). -/
theorem family_orbit (T U : Triple) (hU : U.Admissible)
    (hp : U.p.poly = T.p.poly) (hq : U.q.poly = T.q.poly) :
    ∃ k : ℕ, U = T.least.raise k := by
  have hl : U.least = T.least := by
    apply Subtype.ext
    apply HGM.Triple.ext
    · exact HGM.CorePoly.ext hp
    · exact HGM.CorePoly.ext hq
    · change max U.p.poly.natDegree U.q.poly.natDegree + 1 =
        max T.p.poly.natDegree T.q.poly.natDegree + 1
      rw [hp, hq]
  refine ⟨U.d - U.least.d, ?_⟩
  rw [← hl]
  exact (U.least_raise hU).symm

end Triple

abbrev AdmissibleTriple := {T : Triple // T.Admissible}

namespace AdmissibleTriple

instance : CommSemigroup AdmissibleTriple where
  mul T U := ⟨T.val.product U.val,
    (HGM.Triple.product_admissible_iff _ _).mpr (Or.inl T.property)⟩
  mul_assoc T U V := Subtype.ext (Subtype.ext
    (HGM.Triple.product_assoc T.val.toTriple U.val.toTriple V.val.toTriple))
  mul_comm T U := Subtype.ext (Subtype.ext
    (HGM.Triple.product_comm T.val.toTriple U.val.toTriple))

def dualEquiv : AdmissibleTriple ≃* AdmissibleTriple where
  toFun T := ⟨T.val.dual T.property, T.val.toTriple.dual_admissible T.property⟩
  invFun T := ⟨T.val.dual T.property, T.val.toTriple.dual_admissible T.property⟩
  left_inv T := Subtype.ext (Subtype.ext (HGM.Triple.dual_dual T.val.toTriple T.property))
  right_inv T := Subtype.ext (Subtype.ext (HGM.Triple.dual_dual T.val.toTriple T.property))
  map_mul' T U := Subtype.ext (Subtype.ext
    (HGM.Triple.dual_product T.val.toTriple U.val.toTriple T.property U.property))

def W : AdmissibleTriple →ₙ* RatFunc ℝ where
  toFun T := T.val.toTriple.W
  map_mul' T U := HGM.Triple.product_W T.val.toTriple U.val.toTriple

end AdmissibleTriple

/-- Proposition `prop:monoid-triples`: the formal unit is separate from the
triples, all of which have positive dimension. -/
abbrev TripleMonoid := WithOne AdmissibleTriple

namespace TripleMonoid

instance : CommMonoid TripleMonoid := inferInstanceAs (CommMonoid (WithOne AdmissibleTriple))

def W : TripleMonoid →* RatFunc ℝ := WithOne.lift AdmissibleTriple.W

@[simp] theorem W_coe (T : AdmissibleTriple) : W (T : TripleMonoid) = T.val.toTriple.W := rfl

def dual : TripleMonoid ≃* TripleMonoid := AdmissibleTriple.dualEquiv.withOneCongr

theorem dual_involutive : Function.Involutive dual := by
  intro T
  cases T with
  | none => rfl
  | some T =>
    change some _ = some T
    congr 1
    exact Subtype.ext (Subtype.ext (HGM.Triple.dual_dual T.val.toTriple T.property))

/-- The identity and every ordinary triple are distinguished by their
literal rational functions. -/
theorem W_injective : Function.Injective W := by
  intro T U h
  cases T with
  | none =>
    cases U with
    | none => rfl
    | some U =>
      change 1 = U.val.toTriple.W at h
      exact False.elim (U.val.toTriple.W_ne_one h.symm)
  | some T =>
    cases U with
    | none =>
      change T.val.toTriple.W = 1 at h
      exact False.elim (T.val.toTriple.W_ne_one h)
    | some U =>
      change T.val.toTriple.W = U.val.toTriple.W at h
      congr 1
      exact Subtype.ext (Subtype.ext (HGM.Triple.W_injective h))

theorem dual_W (T : TripleMonoid) :
    W (dual T) = (HGM.Triple.negX (W T))⁻¹ := by
  cases T with
  | none => change 1 = (HGM.Triple.negX 1)⁻¹; simp
  | some T => exact HGM.Triple.dual_W T.val.toTriple T.property

def elementary : TripleMonoid :=
  (⟨Triple.elementary, Triple.elementary_positive.admissible⟩ : AdmissibleTriple)

/-- The fixed-defect family is precisely the elementary-multiplication
orbit, as asserted in `prop:monoid-triples`(c). -/
theorem coe_raise (T : AdmissibleTriple) (k : ℕ) :
    ((⟨T.val.raise k, T.val.toTriple.raise_admissible T.property k⟩ :
      AdmissibleTriple) : TripleMonoid) = (T : TripleMonoid) * elementary ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, mul_one]
    change some _ = some T
    exact congrArg Option.some (Subtype.ext (Subtype.ext (HGM.Triple.raise_zero T.val.toTriple)))
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ← ih]
    change some _ = some _
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    exact (HGM.Triple.raise_succ _ _).trans (HGM.Triple.product_elementary _).symm

/-- Ordinary positivity as a submonoid of the unit-adjoined triple monoid. -/
def positive : Submonoid TripleMonoid where
  carrier := fun T => match T with
    | none => True
    | some T => T.val.Positive
  one_mem' := trivial
  mul_mem' := by
    intro T U hT hU
    cases T with
    | none =>
      cases U with
      | none => trivial
      | some U => exact hU
    | some T =>
      cases U with
      | none => exact hT
      | some U => exact T.val.product_positive U.val hT hU

end TripleMonoid

/-- The literal rational-function positive monoid. -/
abbrev rationalPositiveMonoid := HGM.FunctionGroup.positiveMonoid

theorem mem_rationalPositiveMonoid_iff (w : HGM.FunctionGroup.rationalGroup) :
    w ∈ rationalPositiveMonoid ↔ w = 1 ∨
      ∃ T : Triple, T.Positive ∧ ((w : (RatFunc ℝ)ˣ) : RatFunc ℝ) = T.toTriple.W := by
  rw [HGM.FunctionGroup.positiveMonoid_iff]
  constructor
  · rintro (h | ⟨T, hT, hp, hq, hw⟩)
    · exact Or.inl h
    · let U : Triple := ⟨T, hp, hq⟩
      exact Or.inr ⟨U, U.positive_iff_positiveAdmissible.mpr hT, hw⟩
  · rintro (h | ⟨T, hT, hw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨T.toTriple, T.positive_iff_positiveAdmissible.mp hT,
        T.unitCircle.1, T.unitCircle.2, hw⟩

end HGM.Monoid.Triples
