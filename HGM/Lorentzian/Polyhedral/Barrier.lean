import HGM.Lorentzian.Polyhedral.BarrierEngine
import HGM.Lorentzian.Polyhedral.Certificates

/-!
# Part II, §11.2: Unconditional Degree-9 `U ⊕ A_7` Polyhedral & Automaton Barriers (Theorem 11.7)

Re-exports the engine and certificate interfaces from `HGM.Lorentzian.PolyhedralBarrierEngine`
together with the sharded pure-`Nat` kernel proofs of `A1_1_1_7_B2_24_Cert`, `A1_1_1_7_B2_20_Cert`,
`A1_1_1_9_B2_15_Cert`, and `A1_1_1_3_12_B2_20_Cert` from `HGM.Lorentzian.PolyhedralCertificates`, discharging
**Theorem 11.7 (`polyhedral_deg9_eight_thin`)** across all 8 degree-9 classes unconditionally.
-/

open HGM.Lorentzian.OrbitBridge

namespace HGM.Lorentzian.PolyhedralBarrier

/-- **Theorem 11.7 (Eight reflective degree-9 groups in `U ⊕ A_7`)** — **unconditionally
pure-kernel verified in Lean 4** (zero `native_decide`, zero external hypotheses):
- `A1.1.1.3.12_B2.30`, `A1.1.1.9_B2.24`, `A1.1.1.9_B2.20`, `A1.1.1.7_B2.30`, `A1.1.1.7_B2.24`, `A1.1.1.7_B2.20`: projective free-product ping-pong cones;
- `A1.1.1.9_B2.15`: 1,469-wall single-cone orbit barrier with Eichler escape;
- `A1.1.1.3.12_B2.20`: 19-state / 3,828-wall minimal-`J`-count DFA orbit barrier with order-9 relators and Eichler escape. -/
theorem polyhedral_deg9_eight_thin :
    (let T := mkCycTriple [3, 12] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 12]) (cycProdZ [30]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧ ProjFreeProd T 15) ∧
    (let T := mkCycTriple [9] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [9]) (cycProdZ [24]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧ ProjFreeProd T 24) ∧
    (let T := mkCycTriple [9] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [9]) (cycProdZ [20]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧ ProjFreeProd T 20) ∧
    (let T := mkCycTriple [7] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [7]) (cycProdZ [30]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧ ProjFreeProd T 15) ∧
    (let T := mkCycTriple [7] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [7]) (cycProdZ [24]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧ ProjFreeProd T 24) ∧
    (let T := mkCycTriple [7] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     (T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [7]) (cycProdZ [20]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧ ProjFreeProd T 20) ∧
    (let T := mkCycTriple [9] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [9]) (cycProdZ [15]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    (let T := mkCycTriple [3, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
     T.Lorentzian ∧ HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup = HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧ HGM.CompanionCoordinates.Thin T (cycProdZ [3, 12]) (cycProdZ [20]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) :=
  ⟨thin_A1_1_1_3_12_B2_30, thin_A1_1_1_9_B2_24, thin_A1_1_1_9_B2_20, thin_A1_1_1_7_B2_30,
   thin_A1_1_1_7_B2_24 PolyhedralCertificates.A1_1_1_7_B2_24_cert_proved,
   thin_A1_1_1_7_B2_20 PolyhedralCertificates.A1_1_1_7_B2_20_cert_proved,
   thin_A1_1_1_9_B2_15 PolyhedralCertificates.A1_1_1_9_B2_15_cert_proved,
   thin_A1_1_1_3_12_B2_20 PolyhedralCertificates.A1_1_1_3_12_B2_20_cert_proved⟩

end HGM.Lorentzian.PolyhedralBarrier
