import HGM.Lorentzian.Poincare.BarrierEngine
import HGM.Lorentzian.Poincare.Polyhedron
import HGM.Lorentzian.Poincare.Certificates

/-!
# Part II, §11.3: A Dirichlet Fundamental Polyhedron in Degree 9 (`A1.1.1.3.5_B2.30`)

Unconditional facade combining `PoincareBarrierEngine`, the proved Epstein–Petronio
Poincaré polyhedron theorem (`PoincarePolyhedron.epsteinPetronioPoincareCore_proved`),
and the 100% pure-kernel GMP-SIMD verification of the `A1.1.1.3.5_B2.30` `D_2`-reduced Dirichlet
certificate (`PoincareCertificates.A1_1_1_3_5_B2_30_cert_core_proved`).
-/

open HGM.Lorentzian.OrbitBridge

namespace HGM.Lorentzian.PoincareBarrier

/-- **Unconditional Part II Theorem 11.10 (`A1.1.1.3.5_B2.30`)**:
The degree-9 `U ⊕ A_7` hypergeometric monodromy group `A1.1.1.3.5_B2.30` (`p = Φ_3 Φ_5`, `q = Φ_30`, `d = 9`)
is Lorentzian of signature `(1, 8)`, Zariski dense in `O(Q)`, and **thin** in `O(Q)(ℤ)`, proved
unconditionally with zero external hypotheses. -/
theorem poincare_A1_1_1_3_5_B2_30_thin :
    let T := mkCycTriple [3, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T (cycProdZ [3, 5]) (cycProdZ [30])
      (mkCycTriple_p_map [3, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide))
      (mkCycTriple_q_map [3, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)) :=
  poincare_A1_1_1_3_5_B2_30_of_core PoincarePolyhedron.epsteinPetronioPoincareCore_proved
    PoincareCertificates.A1_1_1_3_5_B2_30_cert_core_proved

end HGM.Lorentzian.PoincareBarrier
