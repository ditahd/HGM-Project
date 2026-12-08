import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_7_B2_24
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_7_B2_20
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_9_B2_15
import HGM.Lorentzian.PolyhedralCertificates.A1_1_1_3_12_B2_20

/-!
# Unconditional Pure-Kernel Degree-9 Polyhedral & Automaton Certificates (`Theorem 6.7`)

Re-exports unconditional pure-kernel (`decide +kernel`, zero `native_decide`, zero custom axioms)
proofs of all four large-data degree-9 `U ⊕ A_7` certificates:

- `A1_1_1_7_B2_24_cert_proved : PolyhedralBarrier.A1_1_1_7_B2_24_Cert` (`ordX = 24`, 383 walls, ping-pong cone)
- `A1_1_1_7_B2_20_cert_proved : PolyhedralBarrier.A1_1_1_7_B2_20_Cert` (`ordX = 20`, 492 walls, ping-pong cone)
- `A1_1_1_9_B2_15_cert_proved : PolyhedralBarrier.A1_1_1_9_B2_15_Cert` (`ordX = 30`, 1,469 walls, single-cone orbit barrier)
- `A1_1_1_3_12_B2_20_cert_proved : PolyhedralBarrier.A1_1_1_3_12_B2_20_Cert` (`ordX = 20`, 19-state / 3,828-wall DFA orbit barrier)

Together with the four smaller unconditionally verified classes in `PolyhedralBarrierEngine`
(`A1.1.1.3.12_B2.30`, `A1.1.1.9_B2.24`, `A1.1.1.9_B2.20`, `A1.1.1.7_B2.30`), these discharge
`HGM.Lorentzian.PolyhedralBarrier.polyhedral_deg9_eight_thin` unconditionally across all 8 classes.
-/
