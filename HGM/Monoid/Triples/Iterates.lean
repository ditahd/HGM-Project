import HGM.Monoid.Triples.Basic
import HGM.Monoid.Systems.Iterates

/-! # The exact phased-base interface

The canonical phased tables and the new generic symplectic phased tables
are the same data. A base has even dimension and hence type `+1`; this
supplies the type condition in the generic phased-positivity definition.
-/

noncomputable section

namespace HGM.Monoid.Triples.Triple

def symplecticPhasedTableEquiv (T : Triple) (n : ℕ) :
    T.toTriple.EvenPhasedSystem n ≃ HGM.Reversible.SymplecticPhasedTable T.system n :=
  Equiv.refl _

theorem phasedPositiveBase_iff (T : Triple) :
    T.PhasedPositiveBase ↔ T.Base ∧ HGM.Reversible.PhasedPositive T.system := by
  constructor
  · rintro ⟨hb, n, ⟨P⟩⟩
    exact ⟨hb, T.toTriple.system_sign_even (T.toTriple.base_even hb), n,
      ⟨T.symplecticPhasedTableEquiv n P⟩⟩
  · rintro ⟨hb, _, n, ⟨P⟩⟩
    exact ⟨hb, n, ⟨(T.symplecticPhasedTableEquiv n).symm P⟩⟩

theorem phasedPositiveBase_iff_core (T : Triple) :
    T.PhasedPositiveBase ↔ T.toTriple.PositiveBase := Iff.rfl

end HGM.Monoid.Triples.Triple
