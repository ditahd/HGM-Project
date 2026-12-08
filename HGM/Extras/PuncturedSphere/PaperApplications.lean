import HGM.Extras.PuncturedSphere.ProjectiveRepresentationCone
import HGM.Monoid.Triples.Families

/-! # The paper's even and product monodromy faithfulness applications

These theorems use precisely ordinary positivity or a noncancelling binary
positive product. Their source is the actual native three-punctured projective
line or its marked order-two cone-point quotient. No independent higher
Teichmüller theorem or analytic differential-equation comparison is needed.
-/

noncomputable section

namespace HGM.Monoid.Triples.Triple

open HGM.Extras.PuncturedSphere.Projective

/-- The introduction's even-dimensional three-point representation is
faithful, without the integrality and dimension bounds used for thinness. -/
theorem even_faithful_monodromy (T : Triple) (hT : T.Positive) (he : Even T.d) :
    Function.Injective (representationFromAB T.system.A T.system.B) :=
  evenPositive_representation_faithful hT.pathPositive T.system_reduced
    (T.toTriple.system_sign_even he)

/-- The same faithful representation in the original companion coordinates. -/
theorem even_companion_faithful_monodromy (T : Triple) (hT : T.Positive) (he : Even T.d) :
    Function.Injective (representationFromAB
      (CompanionSystem T.toTriple).A (CompanionSystem T.toTriple).B) := by
  have h := T.theorem_C_even_structure hT he
  exact representationFromAB_injective_of_freePair _ _ h.free h.infinite_A h.infinite_B

/-- The introduction's odd-product three-point representation descends
faithfully to the actual marked order-two cone-point group. -/
theorem odd_product_faithful_orbifold_monodromy (T : Triple)
    (hprod : T.BinaryPositiveProduct) (ho : Odd T.d) :
    ∃ hsq : (T.system.A * T.system.B⁻¹) ^ 2 = 1,
      Function.Injective (coneRepresentationFromAB T.system.A T.system.B hsq) := by
  obtain ⟨A, B, hA, hB, hpq, hqp, rfl⟩ := hprod
  obtain ⟨C, hsep⟩ := A.toTriple.positive_product_odd_separated B.toTriple
    (A.positive_iff_positiveAdmissible.mp hA)
    (B.positive_iff_positiveAdmissible.mp hB) hpq hqp ho
  exact oddPaired_cone_representation_faithful
    ((A.product B).toTriple.system_sign_odd ho) C hsep

end HGM.Monoid.Triples.Triple
