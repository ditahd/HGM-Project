import HGM.Core.Meyer.GlobalSelection
import HGM.Core.Meyer.GlobalTernary
import HGM.Core.Meyer.Legendre
import HGM.Core.Meyer.HilbertAllButOne

/-!
# Meyer's rational isotropy theorem

The ternary Legendre theorem and the Hilbert product formula discharge the
two arithmetic inputs to the proved four- and five-variable induction.
The final theorem applies to arbitrary indefinite nondegenerate rational
symmetric forms of dimension at least five.
-/

namespace HGM.Core.Meyer

/-- Rational ternary local-to-global in the finite-coordinate interface. -/
theorem rationalLocalGlobal_three : RationalLocalGlobal 3 :=
  rationalLocalGlobal_three_of_scalar
    HGM.Core.MeyerLegendre.ternary_rational_localGlobal

/-- Actual ternary solubility at all but one odd prime forces solubility
at that remaining prime through the proved finite Hilbert product formula. -/
theorem ternaryPrimeCompletion : TernaryPrimeCompletion := by
  apply ternaryPrimeCompletion_of_scalar
  intro A B C hA hB hC q hq hq2 hreal hlocal
  letI : Fact q.Prime := ⟨hq⟩
  exact HGM.Core.MeyerHilbert.rational_ternary_all_primes
    A B C hA hB hC q hq2 hreal hlocal

/-- Every indefinite rational diagonal form in five nonzero coefficients
has a nonzero rational zero. -/
theorem diagonal_five_isotropic (a : Fin 5 → ℚ) (ha : ∀ i, a i ≠ 0)
    (hpos : ∃ i, 0 < a i) (hneg : ∃ i, a i < 0) : Isotropic a :=
  diagonal_five_of_two_ternary_inputs rationalLocalGlobal_three
    ternaryPrimeCompletion a ha hpos hneg

/-- **Meyer's theorem**: an indefinite nondegenerate rational symmetric
form in dimension at least five has a nonzero rational isotropic vector. -/
theorem meyer_isotropic {V : Type*} [AddCommGroup V] [Module ℚ V]
    (Q : LinearMap.BilinForm ℚ V) (hQ : Q.IsSymm) (hnd : Q.Nondegenerate)
    [FiniteDimensional ℚ V] (hdim : 5 ≤ Module.finrank ℚ V)
    (hpos : ∃ x : V, 0 < Q x x) (hneg : ∃ x : V, Q x x < 0) :
    ∃ u : V, u ≠ 0 ∧ Q u u = 0 :=
  meyer_of_two_ternary_inputs rationalLocalGlobal_three
    ternaryPrimeCompletion Q hQ hnd hdim hpos hneg

end HGM.Core.Meyer
