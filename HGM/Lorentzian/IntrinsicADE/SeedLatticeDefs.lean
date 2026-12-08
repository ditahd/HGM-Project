import HGM.Lorentzian.IntrinsicADE.DilatedLatticeDefs

/-! # Integral isometries for seed pairs -/

namespace HGM.Lorentzian

open Polynomial HGM.Core.RootLatticeADE

/-- In one ordering of the seed pair the integral moment lattice is isometric
to the specified Euclidean lattice. The denominator is `Q`. -/
def HasSeedIsometry (pair : ℤ[X] × ℤ[X]) (m : ℕ) {d : ℕ}
    (L : Submodule ℤ (Fin d → ℤ)) : Prop :=
  ∃ P Q, ((P, Q) = pair ∨ (Q, P) = pair) ∧
    ∃ Φ : (Fin m → ℤ) ≃ₗ[ℤ] L,
      ∀ u v, stdDot (Φ u).val (Φ v).val = BZ (momentGram P Q m) u v

end HGM.Lorentzian
