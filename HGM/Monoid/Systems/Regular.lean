import HGM.Monoid.Systems.RegularSpectra
import HGM.Monoid.Systems.RegularOdd
import HGM.Monoid.Systems.RegularEndpoints
import HGM.Monoid.Systems.RegularProduct
import HGM.Monoid.Systems.FormsRegular

/-! # Standing reversible linear systems

This entry point contains every clause of `lem:standing` in Part I.
The standing spectral exclusions, endpoint characterization, disjoint
generator spectra, nondegenerate normalized form, rank-one correction,
and closure under reduced products.
-/

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The consequence half of the standing-assumptions lemma. -/
theorem Standing.consequences {S : System V} (h : Standing S) :
    DisjointGeneratorSpectra S ∧ (normalizedForm S h.reduced).Nondegenerate ∧
      Module.finrank ℝ (LinearMap.range (S.U.toLinearMap - LinearMap.id)) = 1 ∧
      (S.ν = -1 → Module.End.HasEigenvalue S.X.toLinearMap 1) :=
  ⟨h.disjointGeneratorSpectra, h.normalizedForm_nondegenerate,
    h.U_sub_identity_finrank, h.shift_hasEigenvalue_one_of_odd⟩

end HGM.Reversible
