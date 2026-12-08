import HGM.Lorentzian.IntrinsicADE.CompanionCore
import HGM.Lorentzian.IntrinsicADE.AD
import HGM.Lorentzian.OriginInterlace.Basic

/-! # Theorem 8.6(b) from the seed, sign and dilation -/

noncomputable section

namespace HGM.Lorentzian.RationalCore

open Classification McKeeSmyth

/-- Construct the companion model and the integral isometry of its orbit
lattice. Interlacing is derived from the seed and dilation. The conclusion
works for either order and every permitted exceptional vector, without an
output degree or surgery condition. -/
theorem lattice_of_pureAD_origin (o : FiniteCoreOrigin)
    (hs : match o.seed with | .inl g => g.Admissible | .inr _ => True)
    (hℓ : 0 < o.dilation) (had : o.isPureAD = true) :
    ∃ D : InterlacingData o.dilatedPair.1 o.dilatedPair.2,
      ∀ (b : Bool) (a : E D), a ≠ 0 → (∃ x, x - S D (!b) ((S D b).symm x) = a) →
        ∃ M : Model D b a, OriginLatticeType D b a M.form o.seed o.dilation := by
  obtain ⟨D⟩ := data_of_interlacing (o.interlacingPair_pureAD hs hℓ had)
  refine ⟨D, fun b a ha he => ?_⟩
  obtain ⟨M⟩ := exists_model D b a ha he
  exact ⟨M, origin_orbit_lattice o hs hℓ had D b a ha he M.normalized⟩

end HGM.Lorentzian.RationalCore
