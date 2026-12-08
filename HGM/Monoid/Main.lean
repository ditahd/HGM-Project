import HGM.Monoid.TheoremA
import HGM.Monoid.TheoremB
import HGM.Monoid.TheoremC
import HGM.Monoid.Triples.MonoidThreshold
import HGM.Monoid.Triples.IsotropicIndex
import HGM.Monoid.Systems.IteratesOrbit
import HGM.Monoid.Systems.PositivityEven

/-!
# Part I Public Entrypoint (`HGM.Monoid`)

Theorem-numbered facade for Part I (*A Monoid of Positive Triples*, §§2–6).

Exports direct wrappers for:
- **Theorem A** (`thm:main`): height-function thinness threshold `τ(p, q)`
- **Theorem B** (`thm:monoid`): closure, duality, Lorentzian blocks, and sharp factorization
- **Theorem C** (`thm:thin`): positivity implies thinness (all three cases + upward propagation)
- **Proposition 5.15** (`prop:saturation`): saturation and positivity threshold `N_+` in `𝒢`
- **Corollary 6.8** (`cor:finite-products`): groups and thinness for finite-order products
- **Theorem 6.9** (`thm:base-families`): thin families from finite-order positive base triples
-/

noncomputable section

namespace HGM.Monoid

open Polynomial HGM.Monoid.Triples

abbrev PTriple := HGM.Monoid.Triples.Triple
abbrev PCorePoly := HGM.Monoid.Triples.CorePoly
abbrev PAdmissibleTriple := HGM.Monoid.Triples.AdmissibleTriple
abbrev PTripleMonoid := HGM.Monoid.Triples.TripleMonoid

/-! ## Theorem A (`thm:main`) -/

/-- **Part I, Theorem A** (`thm:main`): For coprime integer cyclotomic products `P, Q ∈ ℤ[X]`
and every `d ≥ τ(P, Q)`, the companion monodromy group `Γ_d(P, Q)` is infinite, thin, free on
its two generators (even `d`) or isomorphic to `ℤ/2ℤ * ℤ` (odd `d`), and Zariski dense in the
symplectic or orthogonal group; moreover `τ(P, Q) ≤ max(4, (3/2)(deg P + deg Q))`. -/
theorem theorem_A (P Q : ℤ[X])
    (hP : IntegerCyclotomicProduct P) (hQ : IntegerCyclotomicProduct Q)
    (hc : IsCoprime (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)))
    (d : ℕ)
    (hd : (HGM.Monoid.Triples.Triple.ofIntegerCyclotomic P Q hP hQ hc).thinThreshold ≤ (d : ℤ)) :
    let T := HGM.Monoid.Triples.Triple.ofIntegerCyclotomic P Q hP hQ hc
    let S := T.atThinDimension d hd
    S.d = d ∧
      S.p.poly = P.map (Int.castRingHom ℝ) ∧
      S.q.poly = Q.map (Int.castRingHom ℝ) ∧
      Infinite S.toTriple.companionRealGroup ∧
      HGM.CompanionCoordinates.Thin S.toTriple P Q
        (HGM.Monoid.Triples.Triple.ofIntegerCyclotomic_p_poly P Q hP hQ hc).symm
        (HGM.Monoid.Triples.Triple.ofIntegerCyclotomic_q_poly P Q hP hQ hc).symm ∧
      (Even d → EvenCompanionStructure S.toTriple) ∧
      (Odd d → OddCompanionStructure S.toTriple) ∧
      (T.thinThreshold : ℚ) ≤ max 4 ((3 : ℚ) / 2 *
        ((P.natDegree : ℚ) + Q.natDegree)) :=
  theorem_A_from_integer_polynomials P Q hP hQ hc d hd

/-! ## Theorem B (`thm:monoid`) -/

/-- **Part I, Theorem B(a)**: The product of two positive triples is positive, and lifting
preserves positivity. -/
theorem theorem_B_a (T U : PTriple) (hT : T.Positive) (hU : U.Positive) :
    (T.product U).Positive ∧ T.lift.Positive :=
  HGM.Monoid.Triples.Triple.theorem_B_a T U hT hU

/-- **Part I, Theorem B(b)** (positivity): An admissible triple is positive iff its dual is. -/
theorem theorem_B_b (T : PTriple) (ha : T.Admissible) :
    T.Positive ↔ (T.dual ha).Positive :=
  HGM.Monoid.Triples.Triple.theorem_B_b T ha

/-- **Part I, Theorem B(b)** (thinness): An integral admissible triple is thin iff its dual is. -/
theorem theorem_B_b_thin (T : PTriple) (ha : T.Admissible) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    (Infinite T.toTriple.companionRealGroup ∧
      HGM.CompanionCoordinates.Thin T.toTriple P Q hP hQ) ↔
    (Infinite (T.dual ha).toTriple.companionRealGroup ∧
      HGM.CompanionCoordinates.Thin (T.dual ha).toTriple
        (Q.comp (-Polynomial.X)) (P.comp (-Polynomial.X))
        (T.toTriple.dual_p_map_int ha Q hQ) (T.toTriple.dual_q_map_int ha P hP)) :=
  HGM.Monoid.Triples.Triple.theorem_B_b_thin_literal T ha P Q hP hQ

/-- **Part I, Theorem B(c)**: Every Lorentzian block is positive. -/
theorem theorem_B_c (T : PTriple) (hT : T.LorentzianBlock) : T.Positive :=
  HGM.Monoid.Triples.Triple.theorem_B_c T hT

/-- **Part I, Theorem B(d)** (factorization): `(p, q, D(p, q))` is a product of `R(p, q)`
Lorentzian blocks without cancellation. -/
theorem theorem_B_d_factorization (T : PTriple) (hne : T.p.poly ≠ 1 ∨ T.q.poly ≠ 1) :
    let S := HGM.Height.factorIndices T.toTriple T.unitCircle.1 T.unitCircle.2
    ∃ U : PTriple, ∃ hU : U.Positive, ∃ B : S → PTriple, ∃ hB : ∀ k, (B k).Positive,
      U.p.poly = T.p.poly ∧ U.q.poly = T.q.poly ∧ (U.d : ℤ) = T.heightDimension ∧
      Nonempty S ∧ (∀ k, (B k).LorentzianBlock) ∧
      ((⟨U, hU.admissible⟩ : PAdmissibleTriple) : PTripleMonoid) =
        ∏ k, ((⟨B k, (hB k).admissible⟩ : PAdmissibleTriple) : PTripleMonoid) ∧
      (∏ k, (B k).p.poly) = T.p.poly ∧
      (∏ k, (B k).q.poly) = T.q.poly ∧
      (∑ k, ((B k).d : ℤ)) = T.heightDimension ∧
      (∀ i j, IsCoprime (B i).p.poly (B j).q.poly) ∧
      (Fintype.card S : ℤ) = T.heightRange :=
  HGM.Monoid.Triples.Triple.theorem_B_d T hne

/-- **Part I, Theorem B(d)** (all dimensions `d ≥ D(p, q)`): `(p, q, d)` is positive for every
`d ≥ D(p, q)`. -/
theorem theorem_B_d_all_dimensions (p q : PCorePoly) (hc : IsCoprime p.poly q.poly)
    (hne : p.poly ≠ 1 ∨ q.poly ≠ 1) (d : ℤ)
    (hd : (HGM.Monoid.Triples.Triple.defectPairCarrier p q hc).heightDimension ≤ d) :
    ∃ V : PTriple, V.p.poly = p.poly ∧ V.q.poly = q.poly ∧
      (V.d : ℤ) = d ∧ V.Positive :=
  HGM.Monoid.Triples.Triple.theorem_B_d_from_defects p q hc hne d hd

/-- **Part I, Theorem B(d)** (optimality): No monoid product of Lorentzian blocks and powers of
`(1, 1, 1)` with core `(p, q)` has dimension less than `D(p, q)`, even allowing cancellation. -/
theorem theorem_B_d_optimal (T : PTriple) (V : PAdmissibleTriple)
    (ts : List PAdmissibleTriple) (hblock : ∀ U ∈ ts, U.val.LorentzianBlock) (k : ℕ)
    (hp : V.val.p.poly = T.p.poly) (hq : V.val.q.poly = T.q.poly)
    (hprod : (V : PTripleMonoid) =
      (ts.map (fun (U : PAdmissibleTriple) => (U : PTripleMonoid))).prod *
        HGM.Monoid.Triples.TripleMonoid.elementary ^ k) :
    T.heightDimension ≤ (V.val.d : ℤ) :=
  HGM.Monoid.Triples.Triple.theorem_B_d_optimal_product T V ts hblock k hp hq hprod

/-! ## Theorem C (`thm:thin`) -/

/-- **Part I, Theorem C(a)** (all three cases (i), (ii), (iii)). -/
theorem theorem_C_a (T : PTriple) (hT : T.Positive) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (hd : 4 ≤ T.d) :
    (Even T.d → Infinite T.toTriple.companionRealGroup ∧
      HGM.CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧ EvenCompanionStructure T.toTriple) ∧
    (Odd T.d → T.BinaryPositiveProduct → Infinite T.toTriple.companionRealGroup ∧
      HGM.CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧ OddCompanionStructure T.toTriple) ∧
    (Odd T.d → ¬ T.toTriple.Lorentzian → Infinite T.toTriple.companionRealGroup ∧
      HGM.CompanionCoordinates.Thin T.toTriple P Q hP hQ ∧
        HGM.Zariski.linearClosure (HGM.CompanionCoordinates.complexBasis T.toTriple)
          (HGM.CompanionCoordinates.complexGeneratedGroup T.toTriple) =
            HGM.OrthogonalGeneration.orthogonalGroup T.toTriple.companionComplexOmega) :=
  HGM.Monoid.Triples.Triple.theorem_C_a_complete T hT P Q hP hQ hd

/-- **Part I, Theorem C(b)**: Upward thinness propagation for every `d ≥ max {d₀ + 1, 4}`,
and also at `d = d₀` when `d₀ ≥ 4` is even. -/
theorem theorem_C_b (T : PTriple) (hT : T.Positive) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (d : ℕ) (hd : T.d + 1 ≤ d ∨ (d = T.d ∧ Even T.d)) (hd4 : 4 ≤ d) :
    (T.toTriple.raise (d - T.d)).d = d ∧
      Infinite (T.toTriple.raise (d - T.d)).companionRealGroup ∧
      HGM.CompanionCoordinates.Thin (T.toTriple.raise (d - T.d)) P Q hP hQ ∧
      CompanionFamilyStructure (T.toTriple.raise (d - T.d)) ∧
      (Even d → EvenCompanionStructure (T.toTriple.raise (d - T.d))) ∧
      (Odd d → OddCompanionStructure (T.toTriple.raise (d - T.d))) := by
  have h := T.thin_families hT P Q hP hQ d hd hd4
  have hi := (T.toTriple.raise (d - T.d)).companionRealGroup_infinite_of_positive
    (T.toTriple.raise_positiveAdmissible (T.positive_iff_positiveAdmissible.mp hT) _)
    (by rw [h.1]; omega)
  exact ⟨h.1, hi, h.2.1, h.2.2,
    fun he => by
      rcases h.2.2 with hev | hod
      · exact hev
      · exfalso
        have hod' : Odd d := h.1 ▸ hod.dimension_odd
        exact (Nat.not_odd_iff_even.mpr he) hod',
    fun ho => by
      rcases h.2.2 with hev | hod
      · exfalso
        have hev' : Even d := h.1 ▸ hev.dimension_even
        exact (Nat.not_even_iff_odd.mpr ho) hev'
      · exact hod⟩

/-! ## Proposition 5.15 (`prop:saturation`) -/

/-- **Part I, Proposition 5.15** (saturation of `𝒜⁺` inside `𝒢`). -/
theorem monoid_saturation :
    (Set.univ : Set HGM.FunctionGroup.rationalGroup) =
      ⋃ N : ℕ, (fun v : HGM.FunctionGroup.rationalGroup =>
        liftingElement ^ (-(N : ℤ)) * v) ''
          (rationalPositiveMonoid : Set HGM.FunctionGroup.rationalGroup) :=
  positive_localization

/-- **Part I, Proposition 5.15** (positivity threshold `N_+` characterization). -/
theorem monoid_threshold (w : HGM.FunctionGroup.rationalGroup) :
    IsLeast {N : ℤ | liftingElement ^ N * w ∈ rationalPositiveMonoid} (Npos w) :=
  threshold_isLeast w

/-- **Part I, Proposition 5.15 (`prop:saturation`, complete bundled statement)**:
invariance of `𝒜⁺` under lifting and duality, `N ≥ ψ(W) ⇒ L^N W ∈ 𝒜⁺`, saturation
`𝒢 = ⋃_{N ≥ 0} L^{-N} 𝒜⁺`, exact `IsLeast` and iff threshold characterization for `N_+`,
and the four identities/bounds `N_+(L W) = N_+(W) - 1`, `N_+(W^∨) = N_+(W)`,
`N_+(W) ≤ ψ(W)`, and `N_+(W₁ W₂) ≤ N_+(W₁) + N_+(W₂)`. -/
theorem monoid_saturation_and_threshold :
    liftingElement ∈ rationalPositiveMonoid ∧
      (∀ w : HGM.FunctionGroup.rationalGroup,
        HGM.FunctionGroup.dualEquiv w ∈ rationalPositiveMonoid ↔ w ∈ rationalPositiveMonoid) ∧
      (∀ (w : HGM.FunctionGroup.rationalGroup) (N : ℤ),
        HGM.FunctionGroup.blockCost w ≤ N → liftingElement ^ N * w ∈ rationalPositiveMonoid) ∧
      ((Set.univ : Set HGM.FunctionGroup.rationalGroup) =
        ⋃ N : ℕ, (fun v : HGM.FunctionGroup.rationalGroup =>
          liftingElement ^ (-(N : ℤ)) * v) ''
            (rationalPositiveMonoid : Set HGM.FunctionGroup.rationalGroup)) ∧
      (∀ w : HGM.FunctionGroup.rationalGroup,
        IsLeast {N : ℤ | liftingElement ^ N * w ∈ rationalPositiveMonoid} (Npos w)) ∧
      (∀ (w : HGM.FunctionGroup.rationalGroup) (N : ℤ),
        liftingElement ^ N * w ∈ rationalPositiveMonoid ↔ Npos w ≤ N) ∧
      (∀ w : HGM.FunctionGroup.rationalGroup, Npos (liftingElement * w) = Npos w - 1) ∧
      (∀ w : HGM.FunctionGroup.rationalGroup, Npos (HGM.FunctionGroup.dualEquiv w) = Npos w) ∧
      (∀ w : HGM.FunctionGroup.rationalGroup, Npos w ≤ HGM.FunctionGroup.blockCost w) ∧
      (∀ v w : HGM.FunctionGroup.rationalGroup, Npos (v * w) ≤ Npos v + Npos w) :=
  ⟨liftingElement_mem_positive, rationalPositive_dual_iff, positive_lift_of_cost_le,
    positive_localization, threshold_isLeast, positive_lift_iff_threshold,
    threshold_lift_mul, threshold_dual, threshold_upper_bound, threshold_mul_le⟩

/-! ## Corollary 6.8 (`cor:finite-products`) -/

/-- **Part I, Corollary 6.8** (real group presentation): Product of an odd-dimensional positive
triple `T` with `X^n = I` and a finite-order positive base triple `U` of least antiperiod `n`
with `gcd(q₁, p₂) = 1` satisfies `Γ ≅ ℤ/2ℤ * ℤ/(2n)ℤ`. -/
theorem finite_order_products_group (T U : PTriple) (hT : T.Positive)
    (ho : Odd T.d) (hU : U.PhasedPositiveBase) {n : ℕ}
    (C : U.toTriple.EvenPhasedSystem n)
    (hperiod : T.system.X.toLinearMap ^ n = 1)
    (hcop : IsCoprime U.p.poly T.q.poly) :
    FiniteOddCompanionStructure (T.product U).toTriple (2 * n) :=
  HGM.Monoid.Triples.Triple.phased_product_groups T U hT ho hU C hperiod hcop

/-- **Part I, Corollary 6.8** (integral thinness and Zariski density for `d ≥ 5`). -/
theorem finite_order_products_thin (T U : PTriple) (hT : T.Positive)
    (ho : Odd T.d) (hU : U.PhasedPositiveBase) {n : ℕ}
    (C : U.toTriple.EvenPhasedSystem n)
    (hperiod : T.system.X.toLinearMap ^ n = 1)
    (hcop : IsCoprime U.p.poly T.q.poly)
    (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = (T.product U).p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = (T.product U).q.poly)
    (hd5 : 5 ≤ (T.product U).d) :
    FiniteOddCompanionStructure (T.product U).toTriple (2 * n) ∧
      HGM.CompanionCoordinates.Thin (T.product U).toTriple P Q hP hQ ∧
      HGM.Zariski.linearClosure
        (HGM.CompanionCoordinates.complexBasis (T.product U).toTriple)
        (HGM.CompanionCoordinates.complexGeneratedGroup (T.product U).toTriple) =
          HGM.OrthogonalGeneration.orthogonalGroup
            (T.product U).toTriple.companionComplexOmega := by
  let TU := T.product U
  have hpos : TU.toTriple.PositiveAdmissible :=
    (TU.positive_iff_positiveAdmissible).mp
      (T.product_phasedPositiveBase U hT ho hU.1 C hperiod)
  obtain ⟨Pcert, hsep⟩ := T.toTriple.product_odd_base_finiteOrder U.toTriple
    (T.positive_iff_positiveAdmissible.mp hT) ho hU.1 C hperiod hcop
  have hodd_TU : Odd TU.toTriple.d := by
    have hevU : Even U.toTriple.d := by
      have hb : U.toTriple.kappa2 = 0 := hU.1
      have hle : U.toTriple.q.poly.natDegree ≤ U.toTriple.d := U.toTriple.q_degree_le
      have hdeq : U.toTriple.d = U.toTriple.q.poly.natDegree := by
        unfold HGM.Triple.kappa2 at hb; omega
      rw [hdeq]; exact U.toTriple.q.even_degree
    have hprod_d : TU.toTriple.d = T.toTriple.d + U.toTriple.d -
        (T.toTriple.cancellation U.toTriple).poly.natDegree := rfl
    have hcancel_even : Even (T.toTriple.cancellation U.toTriple).poly.natDegree :=
      (T.toTriple.cancellation U.toTriple).even_degree
    have hd_pos : 5 ≤ TU.toTriple.d := hd5
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := hevU
    obtain ⟨c, hc⟩ := hcancel_even
    refine ⟨a + b - c, ?_⟩
    change TU.toTriple.d = 2 * (a + b - c) + 1
    have hTd : T.toTriple.d = 2 * a + 1 := ha
    have hUd : U.toTriple.d = b + b := hb
    have hcd : (T.toTriple.cancellation U.toTriple).poly.natDegree = c + c := hc
    omega
  have hTU_d5 : 5 ≤ TU.toTriple.d := hd5
  have hno : ∀ f : Multiplicative (ℤ × ℤ) →* TU.toTriple.modelGeneratedGroup,
      ¬ Function.Injective f :=
    TU.toTriple.oddFiniteOrder_no_zTwo Pcert hsep ⟨n, by omega⟩
  have hdens_model :
      HGM.Zariski.linearClosure TU.toTriple.modelComplexBasis TU.toTriple.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup TU.toTriple.complexOmega :=
    TU.toTriple.model_positive_density_odd (Or.inl hpos) hodd_TU (by omega)
  have hdens_neg :
      HGM.Zariski.linearClosure TU.toTriple.modelComplexBasis TU.toTriple.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup (-TU.toTriple.complexOmega) := by
    rw [HGM.OrthogonalGeneration.orthogonalGroup_neg]
    exact hdens_model
  obtain ⟨u, hu, hiso⟩ := TU.toTriple.positive_odd_rational_isotropic P Q hP hQ hpos hodd_TU
    (by omega)
  have hthin := (HGM.Monoid.IsotropicIndex.index_from_orthogonal_isotropic TU.toTriple P Q hP hQ
    (by omega) u hu hiso hno hdens_neg).2.2
  have hdens_comp :
      HGM.Zariski.linearClosure (HGM.CompanionCoordinates.complexBasis TU.toTriple)
        (HGM.CompanionCoordinates.complexGeneratedGroup TU.toTriple) =
          HGM.OrthogonalGeneration.orthogonalGroup TU.toTriple.companionComplexOmega := by
    rw [HGM.CompanionCoordinates.complexClosure_eq_map, hdens_model,
      TU.toTriple.companion_orthogonalGroup]
  exact ⟨finite_order_products_group T U hT ho hU C hperiod hcop, hthin, hdens_comp⟩

/-! ## Theorem 6.9 (`thm:base-families`) -/

/-- **Part I, Theorem 6.9** (`thm:base-families`): Thin families from an integral finite-order
positive base triple `(p, q, d₀)` with prescribed least antiperiod `n ≥ 2`. -/
theorem base_triple_thin_families (T : PTriple) (hT : T.PhasedPositiveBase)
    {n : ℕ} (C : T.toTriple.EvenPhasedSystem n) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    BaseCompanionStructure T.toTriple n ∧
      BaseLiftCompanionStructure T.toTriple n ∧
      (∀ d : ℕ, max T.d 4 ≤ d →
        (T.toTriple.raise (d - T.d)).d = d ∧
          HGM.CompanionCoordinates.Thin (T.toTriple.raise (d - T.d)) P Q hP hQ) ∧
      (∀ k : ℕ, 2 ≤ k →
        CompanionFamilyStructure (T.toTriple.raise k)) := by
  have h := HGM.Monoid.Triples.Triple.base_families_with_antiperiod T hT C P Q hP hQ
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro d hd
    exact HGM.Monoid.Triples.Triple.base_families_at_dimension T hT P Q hP hQ d hd
  · intro k hk
    have hd2 : 2 ≤ T.toTriple.d := by
      have hpos := T.toTriple.dimension_pos
      have hb : T.toTriple.kappa2 = 0 := hT.1
      have hle : T.toTriple.q.poly.natDegree ≤ T.toTriple.d := T.toTriple.q_degree_le
      have hdeq : T.toTriple.d = T.toTriple.q.poly.natDegree := by
        unfold HGM.Triple.kappa2 at hb; omega
      have hev : Even T.toTriple.d := by rw [hdeq]; exact T.toTriple.q.even_degree
      obtain ⟨m, hm⟩ := hev
      omega
    exact (h.2.2 k (by change 4 ≤ T.toTriple.d + k; omega)).2 hk

/-! ## Manuscript-Direct Orbit Entrypoints for Corollary 6.8 and Theorem 6.9 -/

/-- Derive a finite-order cone certificate directly from the Definition 3.9(a) orbit
observations on any reduced even-dimensional reversible system (no pre-bundled cone). -/
theorem evenPhased_of_orbit_observations {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : HGM.RankOneSystem V) (hν : S.ν = 1) (hred : HGM.Reversible.Reduced S)
    {n : ℕ} (hn : 0 < n)
    (ha : S.X.toLinearMap ^ n = -LinearMap.id)
    (least : ∀ k, 0 < k → S.X.toLinearMap ^ k = -LinearMap.id → n ≤ k)
    (obs : ∀ v, HGM.Reversible.PhasedMonoidOrbit S n v →
      ∀ j : ℕ, j < n → 0 ≤ S.observation v (j : ℤ)) :
    Nonempty (HGM.Reversible.SymplecticPhasedTable S n) := by
  apply (HGM.Reversible.phased_orbit_criterion_monoid hred hn ha least).mpr
  intro v hv
  refine ⟨obs v hv, ?_⟩
  have stay (k : ℕ) : HGM.Reversible.PhasedMonoidOrbit S n ((S.U^[k]) v) := by
    induction k with
    | zero => exact hv
    | succ k ih => simpa only [Function.iterate_succ_apply'] using ih.U
  by_contra hneg
  have hp : 0 < -S.φ v := neg_pos.mpr (lt_of_not_ge hneg)
  obtain ⟨k, hk⟩ := exists_nat_gt (S.c v / (-S.φ v))
  have hm := (div_lt_iff₀ hp).mp hk
  have hc := obs _ (stay k) 0 hn
  change 0 ≤ S.c ((S.U^[k]) v) at hc
  rw [HGM.Reversible.c_U_iterate_of_even S hν] at hc
  nlinarith

/-- **Part I, Corollary 6.8 (`cor:finite-products`, orbit-direct)**: assumes only the
Definition 3.9(a) orbit-positivity observations for the base triple `U` (no pre-bundled
cone certificate). -/
theorem finite_order_products_from_manuscript (T U : PTriple)
    (hT : T.Positive) (ho : Odd T.d) (hb : U.Base)
    {n : ℕ} (hn : 2 ≤ n)
    (hUanti : U.system.X.toLinearMap ^ n = -LinearMap.id)
    (hUleast : ∀ k, 0 < k → U.system.X.toLinearMap ^ k = -LinearMap.id → n ≤ k)
    (obs : ∀ v, HGM.Reversible.PhasedMonoidOrbit U.system n v →
      ∀ j : ℕ, j < n → 0 ≤ U.system.observation v (j : ℤ))
    (hperiod : T.system.X.toLinearMap ^ n = 1)
    (hcop : IsCoprime T.q.poly U.p.poly) :
    FiniteOddCompanionStructure (T.product U).toTriple (2 * n) ∧
    (∀ (P Q : ℤ[X])
      (hP : P.map (Int.castRingHom ℝ) = (T.product U).p.poly)
      (hQ : Q.map (Int.castRingHom ℝ) = (T.product U).q.poly),
      5 ≤ (T.product U).d →
      HGM.CompanionCoordinates.Thin (T.product U).toTriple P Q hP hQ ∧
      HGM.Zariski.linearClosure
        (HGM.CompanionCoordinates.complexBasis (T.product U).toTriple)
        (HGM.CompanionCoordinates.complexGeneratedGroup (T.product U).toTriple) =
          HGM.OrthogonalGeneration.orthogonalGroup
            (T.product U).toTriple.companionComplexOmega) := by
  obtain ⟨C⟩ := evenPhased_of_orbit_observations U.system
    (U.toTriple.system_sign_even (U.toTriple.base_even hb))
    U.system_reduced (by omega) hUanti hUleast obs
  have hp : U.PhasedPositiveBase := ⟨hb, n, ⟨C⟩⟩
  refine ⟨finite_order_products_group T U hT ho hp C hperiod hcop.symm, ?_⟩
  intro P Q hP hQ hd5
  exact (finite_order_products_thin T U hT ho hp C hperiod hcop.symm P Q hP hQ hd5).2

/-- **Part I, Theorem 6.9 (`thm:base-families`, orbit-direct)**: assumes only the
Definition 3.9(a) orbit-positivity observations for the integral base triple `T`
(no pre-bundled cone certificate). -/
theorem base_triple_thin_families_from_manuscript (T : PTriple) (hb : T.Base)
    {n : ℕ} (hn : 2 ≤ n)
    (hTanti : T.system.X.toLinearMap ^ n = -LinearMap.id)
    (hTleast : ∀ k, 0 < k → T.system.X.toLinearMap ^ k = -LinearMap.id → n ≤ k)
    (obs : ∀ v, HGM.Reversible.PhasedMonoidOrbit T.system n v →
      ∀ j : ℕ, j < n → 0 ≤ T.system.observation v (j : ℤ))
    (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    BaseCompanionStructure T.toTriple n ∧
      BaseLiftCompanionStructure T.toTriple n ∧
      (∀ d : ℕ, max T.d 4 ≤ d →
        (T.toTriple.raise (d - T.d)).d = d ∧
          HGM.CompanionCoordinates.Thin (T.toTriple.raise (d - T.d)) P Q hP hQ) ∧
      (∀ k : ℕ, 2 ≤ k →
        CompanionFamilyStructure (T.toTriple.raise k)) := by
  obtain ⟨C⟩ := evenPhased_of_orbit_observations T.system
    (T.toTriple.system_sign_even (T.toTriple.base_even hb))
    T.system_reduced (by omega) hTanti hTleast obs
  exact base_triple_thin_families T ⟨hb, n, ⟨C⟩⟩ C P Q hP hQ

end HGM.Monoid
