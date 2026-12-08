import HGM.Core.Model.Signature
import HGM.Monoid.Systems.IteratesOrthogonal
import HGM.Monoid.Triples.Monoid
import HGM.Monoid.Triples.Examples

/-!
# Conventions in the combined manuscript

The ordinary and finite-order positivity predicates have different domains.
The period-one case uses the dimension-free orthogonal table.
In §5.1 the Hermitian extension conjugates the second argument.
-/

noncomputable section

namespace HGM.Monoid.Triples.Triple

/-- On admissible triples the legacy predicate agrees with path positivity. -/
theorem legacy_positive_iff_of_admissible (T : Triple) (h : T.Admissible) :
    T.toTriple.Positive ↔ T.Positive := by
  rw [T.positive_iff_positiveAdmissible]
  constructor
  · rintro (ord | phase)
    · exact ord
    · exact False.elim ((Nat.ne_of_gt h) phase.1)
  · exact Or.inl

end HGM.Monoid.Triples.Triple

namespace HGM.Triple

/-- The elementary triple (1,1,1) admits a separated table at its least
period 1, including the nonempty-interior condition of `Disjoint`. -/
theorem elementary_orthogonalFiniteOrder :
    ∃ P : Reversible.OrthogonalFiniteOrderTable elementary.system 1, P.Disjoint := by
  have hp : elementary.system.X.toLinearMap ^ 1 = LinearMap.id := by
    rw [Examples.lifting_X]
    exact one_pow 1
  refine ⟨Reversible.orthogonalPhasedFromPositive elementary.system (elementary.system_sign_odd odd_one)
    Monoid.Triples.Triple.elementary_positive.2 (by decide : 0 < 1) hp (fun k hk _ => hk), ?_, ?_⟩
  · apply elementary.system.oddOrbitCone_interior_nonempty
    simpa only [Companion.Cyclic, Companion.cyclicSpan, LinearEquiv.pow_apply,
      Module.End.pow_apply] using elementary.model_cyclic_A_B.1
  · intro k hk hk1
    omega

/-- Evaluate the complex bilinear extension of the actual model form at
`(y, conj z)` as in the paragraph following Theorem 5.1. -/
def paperSignatureForm (T : Triple) (y z : T.SignatureSpace) : ℂ :=
  Matrix.toLinearMap₂' ℂ (SignatureComplexification.complexMatrix T.signatureGram) y (star z)

theorem paperSignatureForm_eq_conj (T : Triple) (y z : T.SignatureSpace) :
    T.paperSignatureForm y z = star (T.signatureForm y z) := by
  unfold paperSignatureForm signatureForm
  rw [Matrix.toLinearMap₂'_apply, SignatureComplexification.complexForm_apply]
  simp [SignatureComplexification.complexMatrix, mul_assoc]

/-- Interchanging arguments translates the two Hermitian conventions. -/
theorem paperSignatureForm_eq_swap (T : Triple) (ho : Odd T.d) (y z : T.SignatureSpace) :
    T.paperSignatureForm y z = T.signatureForm z y := by
  rw [paperSignatureForm_eq_conj]
  exact (T.signatureForm_symm ho).eq y z

theorem paperSignatureForm_self (T : Triple) (ho : Odd T.d) (z : T.SignatureSpace) :
    T.paperSignatureForm z z = T.signatureForm z z :=
  T.paperSignatureForm_eq_swap ho z z

/-- A non-real pair distinguishes the conventions even though all diagonal
values agree in odd dimension. -/
theorem paperSignatureForm_seed_I (T : Triple) (ho : Odd T.d) :
    T.paperSignatureForm T.signatureSeed (Complex.I • T.signatureSeed) = -(Complex.I * 2) ∧
    T.signatureForm T.signatureSeed (Complex.I • T.signatureSeed) = Complex.I * 2 := by
  have h : T.signatureForm T.signatureSeed (Complex.I • T.signatureSeed) = Complex.I * 2 := by
    rw [map_smul, signatureSeed, T.signatureForm_cast, T.orthogonalForm_e_e ho]
    simp
  refine ⟨?_, h⟩
  rw [paperSignatureForm_eq_conj, h]
  simp

end HGM.Triple
