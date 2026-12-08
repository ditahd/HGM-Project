import HGM.Monoid.Systems.Forms
import HGM.Monoid.Systems.SpectralComplex

/-!
# The spectral nondegeneracy clause of the Levelt form theorem

Disjointness here is the disjointness of the actual complex spectra of the
real generators, including nonreal eigenvalues.
-/

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem normalizedForm_nondegenerate (S : System V) (h : Reduced S)
    (hdis : DisjointGeneratorSpectra S) : (normalizedForm S h).Nondegenerate :=
  normalizedForm_nondegenerate_of_coprime S h
    ((disjointGeneratorSpectra_iff_charpoly_isCoprime S).mp hdis)

theorem orthogonalForm_nondegenerate (S : System V) (h : Reduced S)
    (hdis : DisjointGeneratorSpectra S) : (orthogonalForm S h).Nondegenerate :=
  orthogonalForm_nondegenerate_of_coprime S h
    ((disjointGeneratorSpectra_iff_charpoly_isCoprime S).mp hdis)

end HGM.Reversible
