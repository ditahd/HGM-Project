import HGM.Monoid.Systems.RegularAlgebra
import HGM.Monoid.Systems.SpectralComplex
import HGM.Core.LinearAlgebra.SpectralBaseChange
import HGM.Core.LinearAlgebra.SpectralRankOne

/-! # Disjoint complex generator spectra under the regularity hypotheses -/

open scoped TensorProduct

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem Reduced.charpoly_coprime_of_shift_add_bijective {S : System V}
    (hred : Reduced S) (hX : Function.Bijective (fun v : V => v + S.X v)) :
    IsCoprime S.A.toLinearMap.charpoly S.B.toLinearMap.charpoly := by
  apply (complexSpectrum_disjoint_iff_charpoly_isCoprime _ _).mp
  exact spectra_disjoint_of_rankOne
    (S.A.toLinearMap.baseChange ℂ) (S.B.toLinearMap.baseChange ℂ)
    ((1 : ℂ) ⊗ₜ[ℝ] S.e) (Module.Dual.baseChange ℂ (S.φ.comp S.B.toLinearMap))
    (rankOne_baseChange S.A.toLinearMap S.B.toLinearMap S.e
      (S.φ.comp S.B.toLinearMap) S.A_sub_B)
    (cyclic_baseChange S.B.toLinearMap S.e hred.cyclic_B)
    (observable_baseChange S.B.toLinearMap (S.φ.comp S.B.toLinearMap)
      (correction_comp_B_observable S hred hX.1))

theorem Standing.charpoly_coprime {S : System V} (h : Standing S) :
    IsCoprime S.A.toLinearMap.charpoly S.B.toLinearMap.charpoly :=
  h.reduced.charpoly_coprime_of_shift_add_bijective h.shift_add_bijective

theorem Standing.disjointGeneratorSpectra {S : System V} (h : Standing S) :
    DisjointGeneratorSpectra S :=
  (disjointGeneratorSpectra_iff_charpoly_isCoprime S).mpr h.charpoly_coprime

end HGM.Reversible
