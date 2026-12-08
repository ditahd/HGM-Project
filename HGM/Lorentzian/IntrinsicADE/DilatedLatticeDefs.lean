import HGM.Lorentzian.Classification.McKeeSmythLattice

/-! The moment Gram in orbit coordinates, for either order of a polynomial pair. -/

namespace HGM.Lorentzian

open Polynomial

/-- The denominator is `Q`. When `D : InterlacingData P Q` and `m = D.m`,
this is the matrix `D.gramMatrix`. -/
noncomputable def momentGram (P Q : ℤ[X]) (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => McKeeSmyth.InterlacingData.momentSeq P Q m (Int.natAbs ((i.val : ℤ) - j.val))

end HGM.Lorentzian
