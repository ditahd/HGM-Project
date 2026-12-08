import HGM.Monoid.Triples.MonoidBlocks
import HGM.Monoid.Triples.CompanionInfinitude

/-! # Literal polynomial and product interfaces for Theorem B

These bridges expose the manuscript's raw polynomial domain, all integer
target dimensions, and products in the actual unit-adjoined triple monoid.
-/

noncomputable section

namespace HGM.Monoid.Triples

namespace CorePoly

/-- Every monic real polynomial allowed by the manuscript's defect
definition is represented, without a supplied reciprocity or parity proof. -/
theorem exists_of_polynomial (p : Polynomial ℝ) (hm : p.Monic)
    (hu : HGM.UnitCircle.UnitCircleRoots p)
    (h1 : p.eval 1 ≠ 0) (hn1 : p.eval (-1) ≠ 0) :
    ∃ P : CorePoly, P.poly = p :=
  ⟨ofPolynomial p hm hu h1 hn1, ofPolynomial_poly p hm hu h1 hn1⟩

end CorePoly

namespace Triple

/-- Theorem B(b) with the paper's infinitude requirement displayed on both
sides, for the actual real companion groups in every admissible dimension. -/
theorem theorem_B_b_thin_literal (T : Triple) (ha : T.Admissible) (P Q : Polynomial ℤ)
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    (Infinite T.toTriple.companionRealGroup ∧
      HGM.CompanionCoordinates.Thin T.toTriple P Q hP hQ) ↔
    (Infinite (T.dual ha).toTriple.companionRealGroup ∧
      HGM.CompanionCoordinates.Thin (T.dual ha).toTriple
        (Q.comp (-Polynomial.X)) (P.comp (-Polynomial.X))
        (T.toTriple.dual_p_map_int ha Q hQ) (T.toTriple.dual_q_map_int ha P hP)) := by
  have hdual := theorem_B_b_thin T ha P Q hP hQ
  constructor
  · intro h
    have hd := hdual.mp h.2
    exact ⟨HGM.CompanionCoordinates.infinite_realGroup_of_thin (T.dual ha).toTriple
      (Q.comp (-Polynomial.X)) (P.comp (-Polynomial.X))
      (T.toTriple.dual_p_map_int ha Q hQ) (T.toTriple.dual_q_map_int ha P hP) hd, hd⟩
  · intro h
    have ht := hdual.mpr h.2
    exact ⟨HGM.CompanionCoordinates.infinite_realGroup_of_thin T.toTriple P Q hP hQ ht, ht⟩

/-- The exact raw-polynomial domain of a triple, with the dimension supplied
as an integer as in the manuscript. The weak second degree bound allows bases. -/
theorem exists_of_polynomials (p q : Polynomial ℝ)
    (hpm : p.Monic) (hqm : q.Monic)
    (hpu : HGM.UnitCircle.UnitCircleRoots p) (hqu : HGM.UnitCircle.UnitCircleRoots q)
    (hp1 : p.eval 1 ≠ 0) (hpn1 : p.eval (-1) ≠ 0)
    (hq1 : q.eval 1 ≠ 0) (hqn1 : q.eval (-1) ≠ 0)
    (hc : IsCoprime p q) (d : ℤ)
    (hp : (p.natDegree : ℤ) < d) (hq : (q.natDegree : ℤ) ≤ d) :
    ∃ T : Triple, T.p.poly = p ∧ T.q.poly = q ∧ (T.d : ℤ) = d := by
  let P := CorePoly.ofPolynomial p hpm hpu hp1 hpn1
  let Q := CorePoly.ofPolynomial q hqm hqu hq1 hqn1
  have hP : P.poly = p := CorePoly.ofPolynomial_poly p hpm hpu hp1 hpn1
  have hQ : Q.poly = q := CorePoly.ofPolynomial_poly q hqm hqu hq1 hqn1
  have hd : 0 ≤ d := by omega
  have hdn : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
  have hpN : P.poly.natDegree < d.toNat := by rw [hP]; omega
  have hqN : Q.poly.natDegree ≤ d.toNat := by rw [hQ]; omega
  refine ⟨ofCorePolys P Q d.toNat ?_ hpN hqN, hP, hQ, hdn⟩
  rwa [hP, hQ]

/-- A carrier for every coprime pair of manuscript defects. Its auxiliary
dimension imposes no restriction on the block target dimension. -/
def defectPairCarrier (p q : CorePoly) (hc : IsCoprime p.poly q.poly) : Triple :=
  ofCorePolys p q (p.poly.natDegree + q.poly.natDegree + 1) hc (by omega) (by omega)

@[simp] theorem defectPairCarrier_p_poly (p q : CorePoly) (hc) :
    (defectPairCarrier p q hc).p.poly = p.poly := rfl

@[simp] theorem defectPairCarrier_q_poly (p q : CorePoly) (hc) :
    (defectPairCarrier p q hc).q.poly = q.poly := rfl

/-- Theorem B(d) constructs a positive triple at every integer dimension
at least `D`, rather than presupposing the degree bounds at that dimension. -/
theorem theorem_B_d_at_integer_dimension (T : Triple)
    (hne : T.p.poly ≠ 1 ∨ T.q.poly ≠ 1) (d : ℤ) (hd : T.heightDimension ≤ d) :
    ∃ V : Triple, V.p.poly = T.p.poly ∧ V.q.poly = T.q.poly ∧
      (V.d : ℤ) = d ∧ V.Positive := by
  obtain ⟨U, hU, _, _, hp, hq, hdim, _⟩ := theorem_B_d T hne
  have hnonneg : 0 ≤ d - (U.d : ℤ) := by omega
  let k : ℕ := (d - (U.d : ℤ)).toNat
  refine ⟨U.raise k, hp, hq, ?_, U.raise_positive hU k⟩
  change ((U.d + k : ℕ) : ℤ) = d
  dsimp only [k]
  rw [Nat.cast_add, Int.toNat_of_nonneg hnonneg]
  omega

/-- The same all-integer-dimension conclusion starts from a bare coprime
defect pair, without an assumed source triple or degree-condition witness. -/
theorem theorem_B_d_from_defects (p q : CorePoly) (hc : IsCoprime p.poly q.poly)
    (hne : p.poly ≠ 1 ∨ q.poly ≠ 1) (d : ℤ)
    (hd : (defectPairCarrier p q hc).heightDimension ≤ d) :
    ∃ V : Triple, V.p.poly = p.poly ∧ V.q.poly = q.poly ∧
      (V.d : ℤ) = d ∧ V.Positive :=
  theorem_B_d_at_integer_dimension (defectPairCarrier p q hc) hne d hd

end Triple

namespace TripleMonoid

/-- The transfer function of an actual finite product is the product of the
transfer functions, including when the triple multiplication cancels roots. -/
theorem W_list_product (ts : List AdmissibleTriple) :
    W (ts.map (fun (U : AdmissibleTriple) => (U : TripleMonoid))).prod =
      (ts.map (fun (U : AdmissibleTriple) => U.val.toTriple.W)).prod := by
  induction ts with
  | nil => simp only [List.map_nil, List.prod_nil, map_one]
  | cons U ts ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, W_coe, ih]

/-- An actual product in the triple monoid supplies the Levelt-function
equality used by the cancellation-permitting lower bound. -/
theorem actual_product_W (V : AdmissibleTriple) (ts : List AdmissibleTriple) (k : ℕ)
    (hprod : (V : TripleMonoid) =
      (ts.map (fun (U : AdmissibleTriple) => (U : TripleMonoid))).prod * elementary ^ k) :
    V.val.toTriple.W = (ts.map (fun U => U.val.toTriple.W)).prod * HGM.Triple.L ^ (k : ℤ) := by
  have he : W elementary = HGM.Triple.L := HGM.Triple.elementary_W
  have hW := congrArg W hprod
  rw [map_mul, W_list_product, map_pow, he] at hW
  simpa only [W_coe, zpow_natCast] using hW

end TripleMonoid

namespace Triple

/-- Theorem B(d)'s lower bound directly for a literal monoid product of
blocks and a nonnegative elementary power. No cancellation restriction occurs. -/
theorem theorem_B_d_optimal_product (T : Triple) (V : AdmissibleTriple)
    (ts : List AdmissibleTriple) (hblock : ∀ U ∈ ts, U.val.LorentzianBlock) (k : ℕ)
    (hp : V.val.p.poly = T.p.poly) (hq : V.val.q.poly = T.q.poly)
    (hprod : (V : TripleMonoid) =
      (ts.map (fun (U : AdmissibleTriple) => (U : TripleMonoid))).prod *
        TripleMonoid.elementary ^ k) :
    T.heightDimension ≤ (V.val.d : ℤ) := by
  apply theorem_B_d_optimal T V.val (ts.map Subtype.val)
    (by
      intro U hU
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hU
      exact hblock A hA)
    (k : ℤ) (Int.natCast_nonneg k) hp hq
  simpa only [List.map_map, Function.comp_def] using
    TripleMonoid.actual_product_W V ts k hprod

end Triple
end HGM.Monoid.Triples
