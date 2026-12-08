import HGM.Lorentzian.RationalCore.Euclidean
import HGM.Lorentzian.RationalCore.OrbitLattice
import HGM.Lorentzian.RationalCore.Basic


/-! # Constructing the finite core from the two interlacing polynomials -/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Polynomial Classification McKeeSmyth

variable {P Q : ℤ[X]}

/-- Unpack the ordered circle roots. No form or matrix data is needed. -/
theorem data_of_interlacing (hi : InterlacingPair P Q) : Nonempty (InterlacingData P Q) := by
  obtain ⟨m, hm, hp, hq, hpd, hqd, θ, φ, h₀, h₁, h₂, h₃, hqf, hpf⟩ := hi
  exact ⟨⟨m, hm, hp, hq, hpd, hqd, θ, φ, h₀, h₁, h₂, h₃, hqf, hpf⟩⟩

/-- The normalized rational companion form, its orbit lattice and real extension.
General classification of the irreducible root components is separate. -/
structure Model (D : InterlacingData P Q) (b : Bool) (a : E D) where
  form : LinearMap.BilinForm ℚ (E D)
  normalized : Normalized (S D b) (S D (!b)) a form
  unique : ∀ H, Normalized (S D b) (S D (!b)) a H → H = form
  reflection : ∀ x, S D (!b) ((S D b).symm x) = x - form a x • a
  orbit : LatticeProperties D b a form
  space : Euclidean D b a form

/-- Proposition 8.1, through the normalized form and integral orbit lattice,
for every nonzero rational generator of the exceptional line. -/
theorem exists_model (D : InterlacingData P Q) (b : Bool) (a : E D) (ha : a ≠ 0)
    (he : ∃ x, x - S D (!b) ((S D b).symm x) = a) : Nonempty (Model D b a) := by
  obtain ⟨G, hG, hu⟩ := core_form D b a ha he
  have hr := core_reflection D b a ha he hG
  exact ⟨⟨G, hG, hu, hr, core_orbit_lattice D b a ha he hG, euclidean D b a G hG hr⟩⟩

end HGM.Lorentzian.RationalCore
