import HGM.Lorentzian.Separators.SeparatorCert

/-!
# Part II, Corollary 9.7: All 49 Low-Degree Canonical Light-Cone Separator Certificates

Kernel-verified unconditional proofs via `separator_cert_finite` and `separator_cert_infinite` for all
49 low-degree (`n ∈ {5, 7, 9}`) Lorentzian spectral classes proved thin by the Canonical
Light-Cone Separator Lemma (45 primary separator classes plus the 4 overlap classes `A1.1.1.10_B2.6.12`,
`A1.1.1.18_B2.30`, `A1.1.1.18_B2.24`, `A1.1.1.18_B2.20`), matching `certificates/separator/cases.sage` 1-to-1.
-/

noncomputable section

open HGM.PingPong HGM.Lorentzian.OrbitBridge HGM.Lorentzian.CyclotomicTable HGM.Lorentzian.SeparatorCert

namespace HGM.Lorentzian.SeparatorCases

/-- Projective free-product presentation `PΓ(T) ≅ ℤ/2ℤ * ℤ/Mℤ` (Corollary 4.7, finite order). -/
abbrev FreeProdFinite (T : HGM.Triple) (M : ℕ) : Prop :=
  IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
  Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod M))) ≃*
    ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
      Subgroup.zpowers (projectiveAction T.system.B)))

/-- Projective free-product presentation `PΓ(T) ≅ ℤ/2ℤ * ℤ` (Corollary 4.7, infinite order). -/
abbrev FreeProdInf (T : HGM.Triple) : Prop :=
  IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) ∧
  Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
    ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
      Subgroup.zpowers (projectiveAction T.system.B)))

/-- Canonical triple for `A1.1.1.6_B2.12` (`d = 5`, core `[6]` / `[12]`). -/
def triple_A1_1_1_6_B2_12 : HGM.Triple :=
  mkCycTriple [6] [12] 5 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_6_B2_12 : Fin 5 → ℤ := ![2, 5, 13, 24, 35]
private def S_A1_1_1_6_B2_12 : Matrix (Fin 5) (Fin 5) ℤ := ![![1, -5, 1, -103, -61], ![0, 2, -55, 275, 96], ![0, 0, 21, -293, 25], ![0, 0, 0, 110, -132], ![0, 0, 0, 0, 71]]
private def d_A1_1_1_6_B2_12 : Fin 5 → ℤ := ![2, -42, -4620, -15620, -1704]
private def QM_A1_1_1_6_B2_12 : List ℤ := [-1, -1, -2, -2, -2, -2, -1, -1]
private def RM_A1_1_1_6_B2_12 : List ℤ := [1, -1]
private def NH_A1_1_1_6_B2_12 : List ℤ := [0, 1, 1, -1]
private def c_A1_1_1_6_B2_12 : List ℤ := [0, 1, 2, 2, 3, 2, 2, 1, 0, 0]

theorem cert_A1_1_1_6_B2_12 :
    (triple_A1_1_1_6_B2_12.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_6_B2_12.modelComplexBasis triple_A1_1_1_6_B2_12.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_6_B2_12.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_6_B2_12 (cycProdZ [6]) (cycProdZ [12])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_6_B2_12 12 := by
  have h := separator_cert_finite (m := 4) [6] [12] 12
    (by decide) ⟨2, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_6_B2_12 RM_A1_1_1_6_B2_12 NH_A1_1_1_6_B2_12 c_A1_1_1_6_B2_12 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_6_B2_12 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_6_B2_12 d_A1_1_1_6_B2_12 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.6_B2.10` (`d = 5`, core `[6]` / `[10]`). -/
def triple_A1_1_1_6_B2_10 : HGM.Triple :=
  mkCycTriple [6] [10] 5 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_6_B2_10 : Fin 5 → ℤ := ![2, 4, 7, 7, 4]
private def S_A1_1_1_6_B2_10 : Matrix (Fin 5) (Fin 5) ℤ := ![![1, -2, -1, -64, -53], ![0, 1, -10, 95, 19], ![0, 0, 6, -106, 19], ![0, 0, 0, 70, -53], ![0, 0, 0, 0, 67]]
private def d_A1_1_1_6_B2_10 : Fin 5 → ℤ := ![2, -6, -210, -4690, -1608]
private def QM_A1_1_1_6_B2_10 : List ℤ := [-1]
private def RM_A1_1_1_6_B2_10 : List ℤ := [1, -1]
private def NH_A1_1_1_6_B2_10 : List ℤ := [0, 0, 0, -1]
private def c_A1_1_1_6_B2_10 : List ℤ := [0, 0, 0]

theorem cert_A1_1_1_6_B2_10 :
    (triple_A1_1_1_6_B2_10.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_6_B2_10.modelComplexBasis triple_A1_1_1_6_B2_10.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_6_B2_10.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_6_B2_10 (cycProdZ [6]) (cycProdZ [10])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_6_B2_10 5 := by
  have h := separator_cert_finite (m := 4) [6] [10] 5
    (by decide) ⟨2, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_6_B2_10 RM_A1_1_1_6_B2_10 NH_A1_1_1_6_B2_10 c_A1_1_1_6_B2_10 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_6_B2_10 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_6_B2_10 d_A1_1_1_6_B2_10 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.6_B2.8` (`d = 5`, core `[6]` / `[8]`). -/
def triple_A1_1_1_6_B2_8 : HGM.Triple :=
  mkCycTriple [6] [8] 5 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_6_B2_8 : Fin 5 → ℤ := ![2, 5, 12, 19, 22]
private def S_A1_1_1_6_B2_8 : Matrix (Fin 5) (Fin 5) ℤ := ![![1, -5, -1, -103, -49], ![0, 2, -50, 240, 48], ![0, 0, 21, -257, 48], ![0, 0, 0, 110, -120], ![0, 0, 0, 0, 71]]
private def d_A1_1_1_6_B2_8 : Fin 5 → ℤ := ![2, -42, -4620, -15620, -3408]
private def QM_A1_1_1_6_B2_8 : List ℤ := [-1, -1, -1, -1]
private def RM_A1_1_1_6_B2_8 : List ℤ := [1, -1]
private def NH_A1_1_1_6_B2_8 : List ℤ := [1, 1, 1, -1]
private def c_A1_1_1_6_B2_8 : List ℤ := [1, 2, 3, 2, 1, 0]

theorem cert_A1_1_1_6_B2_8 :
    (triple_A1_1_1_6_B2_8.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_6_B2_8.modelComplexBasis triple_A1_1_1_6_B2_8.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_6_B2_8.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_6_B2_8 (cycProdZ [6]) (cycProdZ [8])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_6_B2_8 8 := by
  have h := separator_cert_finite (m := 4) [6] [8] 8
    (by decide) ⟨2, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_6_B2_8 RM_A1_1_1_6_B2_8 NH_A1_1_1_6_B2_8 c_A1_1_1_6_B2_8 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_6_B2_8 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_6_B2_8 d_A1_1_1_6_B2_8 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.4_B2.8` (`d = 5`, core `[4]` / `[8]`). -/
def triple_A1_1_1_4_B2_8 : HGM.Triple :=
  mkCycTriple [4] [8] 5 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_4_B2_8 : Fin 5 → ℤ := ![2, 4, 8, 12, 14]
private def S_A1_1_1_4_B2_8 : Matrix (Fin 5) (Fin 5) ℤ := ![![1, -2, 0, -2, -9], ![0, 1, -2, 4, 8], ![0, 0, 1, -6, 8], ![0, 0, 0, 3, -24], ![0, 0, 0, 0, 15]]
private def d_A1_1_1_4_B2_8 : Fin 5 → ℤ := ![2, -6, -6, -30, -480]
private def QM_A1_1_1_4_B2_8 : List ℤ := [-1, -1, -1, -1]
private def RM_A1_1_1_4_B2_8 : List ℤ := [1, -1]
private def NH_A1_1_1_4_B2_8 : List ℤ := [0, 0, 2, -2]
private def c_A1_1_1_4_B2_8 : List ℤ := [0, 0, 2, 0, 0, 0]

theorem cert_A1_1_1_4_B2_8 :
    (triple_A1_1_1_4_B2_8.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_4_B2_8.modelComplexBasis triple_A1_1_1_4_B2_8.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_B2_8.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_4_B2_8 (cycProdZ [4]) (cycProdZ [8])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_4_B2_8 8 := by
  have h := separator_cert_finite (m := 4) [4] [8] 8
    (by decide) ⟨2, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_4_B2_8 RM_A1_1_1_4_B2_8 NH_A1_1_1_4_B2_8 c_A1_1_1_4_B2_8 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_4_B2_8 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_4_B2_8 d_A1_1_1_4_B2_8 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.4_B2.3.6` (`d = 5`, core `[4]` / `[3, 6]`). -/
def triple_A1_1_1_4_B2_3_6 : HGM.Triple :=
  mkCycTriple [4] [3, 6] 5 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_4_B2_3_6 : Fin 5 → ℤ := ![2, 4, 7, 8, 7]
private def S_A1_1_1_4_B2_3_6 : Matrix (Fin 5) (Fin 5) ℤ := ![![1, -2, -1, -52, -19], ![0, 1, -10, 75, -16], ![0, 0, 6, -108, 45], ![0, 0, 0, 70, -80], ![0, 0, 0, 0, 61]]
private def d_A1_1_1_4_B2_3_6 : Fin 5 → ℤ := ![2, -6, -210, -12810, -8784]
private def QM_A1_1_1_4_B2_3_6 : List ℤ := [-1, -1]
private def RM_A1_1_1_4_B2_3_6 : List ℤ := [1, 0, 0, -1]
private def NH_A1_1_1_4_B2_3_6 : List ℤ := [1, -1, 2, -2]
private def c_A1_1_1_4_B2_3_6 : List ℤ := [1, 0, 1, 0]

theorem cert_A1_1_1_4_B2_3_6 :
    (triple_A1_1_1_4_B2_3_6.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_4_B2_3_6.modelComplexBasis triple_A1_1_1_4_B2_3_6.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_B2_3_6.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_4_B2_3_6 (cycProdZ [4]) (cycProdZ [3, 6])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_4_B2_3_6 6 := by
  have h := separator_cert_finite (m := 4) [4] [3, 6] 6
    (by decide) ⟨2, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_4_B2_3_6 RM_A1_1_1_4_B2_3_6 NH_A1_1_1_4_B2_3_6 c_A1_1_1_4_B2_3_6 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_4_B2_3_6 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_4_B2_3_6 d_A1_1_1_4_B2_3_6 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.4_B2.2.2.6` (`d = 5`, core `[4]` / `[6]`). -/
def triple_A1_1_1_4_B2_2_2_6 : HGM.Triple :=
  mkCycTriple [4] [6] 5 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_4_B2_2_2_6 : Fin 5 → ℤ := ![2, 5, 13, 26, 45]
private def S_A1_1_1_4_B2_2_2_6 : Matrix (Fin 5) (Fin 5) ℤ := ![![1, -5, 1, -41, -3], ![0, 2, -55, 110, 2], ![0, 0, 21, -146, 10], ![0, 0, 0, 55, -19], ![0, 0, 0, 0, 8]]
private def d_A1_1_1_4_B2_2_2_6 : Fin 5 → ℤ := ![2, -42, -4620, -14080, -256]
private def QP_A1_1_1_4_B2_2_2_6 : List ℤ := [1, 2, 3, 5, 7, 9, 9, 9, 9, 7, 5, 3, 2, 1]
private def R_A1_1_1_4_B2_2_2_6 : List ℤ := [2, 4, 10, 16, 22, 32, 36, 40, 36, 32, 28, 16, 10, 4, 2, 0, -2]

theorem cert_A1_1_1_4_B2_2_2_6 :
    (triple_A1_1_1_4_B2_2_2_6.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_4_B2_2_2_6.modelComplexBasis triple_A1_1_1_4_B2_2_2_6.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_B2_2_2_6.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_4_B2_2_2_6 (cycProdZ [4]) (cycProdZ [6])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdInf triple_A1_1_1_4_B2_2_2_6 := by
  have h := separator_cert_infinite (m := 4) [4] [6] 6
    (by decide) ⟨2, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    QP_A1_1_1_4_B2_2_2_6 R_A1_1_1_4_B2_2_2_6 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_4_B2_2_2_6 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_4_B2_2_2_6 d_A1_1_1_4_B2_2_2_6 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.4_B2.5` (`d = 5`, core `[4]` / `[5]`). -/
def triple_A1_1_1_4_B2_5 : HGM.Triple :=
  mkCycTriple [4] [5] 5 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_4_B2_5 : Fin 5 → ℤ := ![2, 5, 12, 20, 27]
private def S_A1_1_1_4_B2_5 : Matrix (Fin 5) (Fin 5) ℤ := ![![1, -5, -1, -37, -5], ![0, 2, -50, 86, -11], ![0, 0, 21, -103, 43], ![0, 0, 0, 44, -59], ![0, 0, 0, 0, 27]]
private def d_A1_1_1_4_B2_5 : Fin 5 → ℤ := ![2, -42, -4620, -5940, -2160]
private def QM_A1_1_1_4_B2_5 : List ℤ := [-1, -2, -2, -2, -2, -1]
private def RM_A1_1_1_4_B2_5 : List ℤ := [1, -1]
private def NH_A1_1_1_4_B2_5 : List ℤ := [3, -1, 4, -2]
private def c_A1_1_1_4_B2_5 : List ℤ := [3, 5, 8, 10, 8, 5, 3, 0]

theorem cert_A1_1_1_4_B2_5 :
    (triple_A1_1_1_4_B2_5.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_4_B2_5.modelComplexBasis triple_A1_1_1_4_B2_5.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_B2_5.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_4_B2_5 (cycProdZ [4]) (cycProdZ [5])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_4_B2_5 10 := by
  have h := separator_cert_finite (m := 4) [4] [5] 10
    (by decide) ⟨2, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_4_B2_5 RM_A1_1_1_4_B2_5 NH_A1_1_1_4_B2_5 c_A1_1_1_4_B2_5 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_4_B2_5 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_4_B2_5 d_A1_1_1_4_B2_5 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.3_B2.2.2.6` (`d = 5`, core `[3]` / `[6]`). -/
def triple_A1_1_1_3_B2_2_2_6 : HGM.Triple :=
  mkCycTriple [3] [6] 5 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_3_B2_2_2_6 : Fin 5 → ℤ := ![2, 4, 8, 14, 24]
private def S_A1_1_1_3_B2_2_2_6 : Matrix (Fin 5) (Fin 5) ℤ := ![![1, -2, 0, -1, 0], ![0, 1, -2, 2, -1], ![0, 0, 1, -6, 2], ![0, 0, 0, 3, -6], ![0, 0, 0, 0, 3]]
private def d_A1_1_1_3_B2_2_2_6 : Fin 5 → ℤ := ![2, -6, -6, -48, -48]
private def QP_A1_1_1_3_B2_2_2_6 : List ℤ := [1, 2, 3, 5, 7, 9, 9, 9, 9, 7, 5, 3, 2, 1]
private def R_A1_1_1_3_B2_2_2_6 : List ℤ := [1, 0, 5, 8, 9, 16, 18, 24, 18, 16, 18, 8, 5, 0, 1, 0, -3]

theorem cert_A1_1_1_3_B2_2_2_6 :
    (triple_A1_1_1_3_B2_2_2_6.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_3_B2_2_2_6.modelComplexBasis triple_A1_1_1_3_B2_2_2_6.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_B2_2_2_6.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_3_B2_2_2_6 (cycProdZ [3]) (cycProdZ [6])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdInf triple_A1_1_1_3_B2_2_2_6 := by
  have h := separator_cert_infinite (m := 4) [3] [6] 6
    (by decide) ⟨2, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    QP_A1_1_1_3_B2_2_2_6 R_A1_1_1_3_B2_2_2_6 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_3_B2_2_2_6 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_3_B2_2_2_6 d_A1_1_1_3_B2_2_2_6 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.3_B2.5` (`d = 5`, core `[3]` / `[5]`). -/
def triple_A1_1_1_3_B2_5 : HGM.Triple :=
  mkCycTriple [3] [5] 5 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_3_B2_5 : Fin 5 → ℤ := ![2, 4, 7, 9, 12]
private def S_A1_1_1_3_B2_5 : Matrix (Fin 5) (Fin 5) ℤ := ![![1, -2, -1, -8, 3], ![0, 1, -10, 11, -11], ![0, 0, 6, -22, 11], ![0, 0, 0, 14, -19], ![0, 0, 0, 0, 11]]
private def d_A1_1_1_3_B2_5 : Fin 5 → ℤ := ![2, -6, -210, -770, -440]
private def QM_A1_1_1_3_B2_5 : List ℤ := [-1, -2, -2, -2, -2, -1]
private def RM_A1_1_1_3_B2_5 : List ℤ := [1, -1]
private def NH_A1_1_1_3_B2_5 : List ℤ := [2, -4, 6, -3]
private def c_A1_1_1_3_B2_5 : List ℤ := [2, 0, 2, 5, 2, 0, 2, 0]

theorem cert_A1_1_1_3_B2_5 :
    (triple_A1_1_1_3_B2_5.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_3_B2_5.modelComplexBasis triple_A1_1_1_3_B2_5.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_B2_5.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_3_B2_5 (cycProdZ [3]) (cycProdZ [5])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_3_B2_5 10 := by
  have h := separator_cert_finite (m := 4) [3] [5] 10
    (by decide) ⟨2, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_3_B2_5 RM_A1_1_1_3_B2_5 NH_A1_1_1_3_B2_5 c_A1_1_1_3_B2_5 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_3_B2_5 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_3_B2_5 d_A1_1_1_3_B2_5 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.10_B2.18` (`d = 7`, core `[10]` / `[18]`). -/
def triple_A1_1_1_10_B2_18 : HGM.Triple :=
  mkCycTriple [10] [18] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_10_B2_18 : Fin 7 → ℤ := ![2, 5, 12, 19, 23, 23, 19]
private def S_A1_1_1_10_B2_18 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -5, -1, -103, 12, -222, -267], ![0, 2, -50, 240, -161, 567, 480], ![0, 0, 21, -257, 336, -938, -360], ![0, 0, 0, 110, -343, 1113, -67], ![0, 0, 0, 0, 142, -898, 480], ![0, 0, 0, 0, 0, 364, -560], ![0, 0, 0, 0, 0, 0, 293]]
private def d_A1_1_1_10_B2_18 : Fin 7 → ℤ := ![2, -42, -4620, -15620, -25844, -106652, -11720]
private def QM_A1_1_1_10_B2_18 : List ℤ := [-1, -1, -1]
private def RM_A1_1_1_10_B2_18 : List ℤ := [1, -1]
private def NH_A1_1_1_10_B2_18 : List ℤ := [0, 1, 0, 0, 1, -1]
private def c_A1_1_1_10_B2_18 : List ℤ := [0, 1, 1, 1, 1, 0, 0]

theorem cert_A1_1_1_10_B2_18 :
    (triple_A1_1_1_10_B2_18.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_10_B2_18.modelComplexBasis triple_A1_1_1_10_B2_18.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_10_B2_18.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_10_B2_18 (cycProdZ [10]) (cycProdZ [18])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_10_B2_18 9 := by
  have h := separator_cert_finite (m := 6) [10] [18] 9
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_10_B2_18 RM_A1_1_1_10_B2_18 NH_A1_1_1_10_B2_18 c_A1_1_1_10_B2_18 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_10_B2_18 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_10_B2_18 d_A1_1_1_10_B2_18 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.10_B2.14` (`d = 7`, core `[10]` / `[14]`). -/
def triple_A1_1_1_10_B2_14 : HGM.Triple :=
  mkCycTriple [10] [14] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_10_B2_14 : Fin 7 → ℤ := ![2, 4, 7, 8, 8, 7, 4]
private def S_A1_1_1_10_B2_14 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -2, -1, -52, 13, -415, -263], ![0, 1, -10, 75, -156, 696, 177], ![0, 0, 6, -108, 210, -882, -63], ![0, 0, 0, 70, -292, 900, -63], ![0, 0, 0, 0, 183, -789, 177], ![0, 0, 0, 0, 0, 476, -263], ![0, 0, 0, 0, 0, 0, 297]]
private def d_A1_1_1_10_B2_14 : Fin 7 → ℤ := ![2, -6, -210, -12810, -87108, -141372, -11880]
private def QM_A1_1_1_10_B2_14 : List ℤ := [-1]
private def RM_A1_1_1_10_B2_14 : List ℤ := [1, -1]
private def NH_A1_1_1_10_B2_14 : List ℤ := [0, 0, 0, 0, 0, -1]
private def c_A1_1_1_10_B2_14 : List ℤ := [0, 0, 0, 0, 0]

theorem cert_A1_1_1_10_B2_14 :
    (triple_A1_1_1_10_B2_14.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_10_B2_14.modelComplexBasis triple_A1_1_1_10_B2_14.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_10_B2_14.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_10_B2_14 (cycProdZ [10]) (cycProdZ [14])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_10_B2_14 7 := by
  have h := separator_cert_finite (m := 6) [10] [14] 7
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_10_B2_14 RM_A1_1_1_10_B2_14 NH_A1_1_1_10_B2_14 c_A1_1_1_10_B2_14 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_10_B2_14 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_10_B2_14 d_A1_1_1_10_B2_14 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.10_B2.6.12` (`d = 7`, core `[10]` / `[6, 12]`). -/
def triple_A1_1_1_10_B2_6_12 : HGM.Triple :=
  mkCycTriple [10] [6, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_10_B2_6_12 : Fin 7 → ℤ := ![2, 4, 8, 13, 19, 23, 24]
private def S_A1_1_1_10_B2_6_12 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -2, 0, -1, -4, -444, -387], ![0, 1, -2, 2, -1, 736, 213], ![0, 0, 1, -4, 14, -371, 400], ![0, 0, 0, 2, -34, 384, -53], ![0, 0, 0, 0, 18, -774, -240], ![0, 0, 0, 0, 0, 462, -387], ![0, 0, 0, 0, 0, 0, 453]]
private def d_A1_1_1_10_B2_6_12 : Fin 7 → ℤ := ![2, -6, -6, -18, -1386, -69762, -18120]
private def QM_A1_1_1_10_B2_6_12 : List ℤ := [-1, 0, -1, -1, 0, -1]
private def RM_A1_1_1_10_B2_6_12 : List ℤ := [1, 0, 0, -1]
private def NH_A1_1_1_10_B2_6_12 : List ℤ := [0, 0, 1, 1, 0, -1]
private def c_A1_1_1_10_B2_6_12 : List ℤ := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0]

theorem cert_A1_1_1_10_B2_6_12 :
    (triple_A1_1_1_10_B2_6_12.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_10_B2_6_12.modelComplexBasis triple_A1_1_1_10_B2_6_12.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_10_B2_6_12.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_10_B2_6_12 (cycProdZ [10]) (cycProdZ [6, 12])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_10_B2_6_12 12 := by
  have h := separator_cert_finite (m := 6) [10] [6, 12] 12
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_10_B2_6_12 RM_A1_1_1_10_B2_6_12 NH_A1_1_1_10_B2_6_12 c_A1_1_1_10_B2_6_12 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_10_B2_6_12 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_10_B2_6_12 d_A1_1_1_10_B2_6_12 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.10_B2.4.12` (`d = 7`, core `[10]` / `[4, 12]`). -/
def triple_A1_1_1_10_B2_4_12 : HGM.Triple :=
  mkCycTriple [10] [4, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_10_B2_4_12 : Fin 7 → ℤ := ![2, 5, 12, 20, 28, 35, 38]
private def S_A1_1_1_10_B2_4_12 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -5, -1, -37, 19, -880, -321], ![0, 2, -50, 86, -158, 2307, 500], ![0, 0, 21, -103, 301, -3150, -180], ![0, 0, 0, 44, -332, 3293, -180], ![0, 0, 0, 0, 135, -2620, 500], ![0, 0, 0, 0, 0, 1015, -700], ![0, 0, 0, 0, 0, 0, 379]]
private def d_A1_1_1_10_B2_4_12 : Fin 7 → ℤ := ![2, -42, -4620, -5940, -54810, -769370, -30320]
private def QM_A1_1_1_10_B2_4_12 : List ℤ := [-1, -1, -1, -1, -1, -1]
private def RM_A1_1_1_10_B2_4_12 : List ℤ := [1, -1, 1, -1]
private def NH_A1_1_1_10_B2_4_12 : List ℤ := [1, 1, 1, 1, 1, -1]
private def c_A1_1_1_10_B2_4_12 : List ℤ := [1, 2, 3, 4, 5, 4, 3, 2, 1, 0]

theorem cert_A1_1_1_10_B2_4_12 :
    (triple_A1_1_1_10_B2_4_12.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_10_B2_4_12.modelComplexBasis triple_A1_1_1_10_B2_4_12.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_10_B2_4_12.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_10_B2_4_12 (cycProdZ [10]) (cycProdZ [4, 12])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_10_B2_4_12 12 := by
  have h := separator_cert_finite (m := 6) [10] [4, 12] 12
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_10_B2_4_12 RM_A1_1_1_10_B2_4_12 NH_A1_1_1_10_B2_4_12 c_A1_1_1_10_B2_4_12 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_10_B2_4_12 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_10_B2_4_12 d_A1_1_1_10_B2_4_12 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.8_B2.4.12` (`d = 7`, core `[8]` / `[4, 12]`). -/
def triple_A1_1_1_8_B2_4_12 : HGM.Triple :=
  mkCycTriple [8] [4, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_8_B2_4_12 : Fin 7 → ℤ := ![2, 4, 7, 8, 9, 12, 14]
private def S_A1_1_1_8_B2_4_12 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -2, -1, -52, 83, -34, -33], ![0, 1, -10, 75, -264, 107, 52], ![0, 0, 6, -108, 285, -190, -20], ![0, 0, 0, 70, -344, 197, -20], ![0, 0, 0, 0, 183, -194, 52], ![0, 0, 0, 0, 0, 95, -76], ![0, 0, 0, 0, 0, 0, 43]]
private def d_A1_1_1_8_B2_4_12 : Fin 7 → ℤ := ![2, -6, -210, -12810, -69540, -16340, -1376]
private def QM_A1_1_1_8_B2_4_12 : List ℤ := [-1, -1, -1, -1, -1, -1]
private def RM_A1_1_1_8_B2_4_12 : List ℤ := [1, -1, 1, -1]
private def NH_A1_1_1_8_B2_4_12 : List ℤ := [0, 0, 0, 0, 2, -2]
private def c_A1_1_1_8_B2_4_12 : List ℤ := [0, 0, 0, 0, 2, 0, 0, 0, 0, 0]

theorem cert_A1_1_1_8_B2_4_12 :
    (triple_A1_1_1_8_B2_4_12.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_8_B2_4_12.modelComplexBasis triple_A1_1_1_8_B2_4_12.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_8_B2_4_12.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_8_B2_4_12 (cycProdZ [8]) (cycProdZ [4, 12])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_8_B2_4_12 12 := by
  have h := separator_cert_finite (m := 6) [8] [4, 12] 12
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_8_B2_4_12 RM_A1_1_1_8_B2_4_12 NH_A1_1_1_8_B2_4_12 c_A1_1_1_8_B2_4_12 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_8_B2_4_12 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_8_B2_4_12 d_A1_1_1_8_B2_4_12 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.8_B2.3.12` (`d = 7`, core `[8]` / `[3, 12]`). -/
def triple_A1_1_1_8_B2_3_12 : HGM.Triple :=
  mkCycTriple [8] [3, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_8_B2_3_12 : Fin 7 → ℤ := ![2, 5, 12, 19, 23, 24, 24]
private def S_A1_1_1_8_B2_3_12 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -5, -1, -103, 12, 62, -73], ![0, 2, -50, 240, -161, -119, 201], ![0, 0, 21, -257, 336, -266, -208], ![0, 0, 0, 110, -343, 791, -57], ![0, 0, 0, 0, 142, -874, 352], ![0, 0, 0, 0, 0, 364, -375], ![0, 0, 0, 0, 0, 0, 151]]
private def d_A1_1_1_8_B2_3_12 : Fin 7 → ℤ := ![2, -42, -4620, -15620, -25844, -164892, -21744]
private def QM_A1_1_1_8_B2_3_12 : List ℤ := [-1, -2, -3, -3, -2, -1]
private def RM_A1_1_1_8_B2_3_12 : List ℤ := [1, -2, 2, -1]
private def NH_A1_1_1_8_B2_3_12 : List ℤ := [1, 1, -1, -1, 4, -2]
private def c_A1_1_1_8_B2_3_12 : List ℤ := [1, 3, 4, 3, 4, 3, 4, 3, 1, 0]

theorem cert_A1_1_1_8_B2_3_12 :
    (triple_A1_1_1_8_B2_3_12.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_8_B2_3_12.modelComplexBasis triple_A1_1_1_8_B2_3_12.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_8_B2_3_12.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_8_B2_3_12 (cycProdZ [8]) (cycProdZ [3, 12])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_8_B2_3_12 12 := by
  have h := separator_cert_finite (m := 6) [8] [3, 12] 12
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_8_B2_3_12 RM_A1_1_1_8_B2_3_12 NH_A1_1_1_8_B2_3_12 c_A1_1_1_8_B2_3_12 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_8_B2_3_12 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_8_B2_3_12 d_A1_1_1_8_B2_3_12 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.8_B2.2.2.10` (`d = 7`, core `[8]` / `[10]`). -/
def triple_A1_1_1_8_B2_2_2_10 : HGM.Triple :=
  mkCycTriple [8] [10] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_8_B2_2_2_10 : Fin 7 → ℤ := ![2, 5, 12, 20, 29, 42, 61]
private def S_A1_1_1_8_B2_2_2_10 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -5, -1, -37, 7, -15, -18], ![0, 2, -50, 86, -29, 62, 43], ![0, 0, 21, -103, 43, -130, -26], ![0, 0, 0, 44, -41, 158, -26], ![0, 0, 0, 0, 15, -130, 70], ![0, 0, 0, 0, 0, 45, -72], ![0, 0, 0, 0, 0, 0, 27]]
private def d_A1_1_1_8_B2_2_2_10 : Fin 7 → ℤ := ![2, -42, -4620, -5940, -540, -4320, -864]
private def QP_A1_1_1_8_B2_2_2_10 : List ℤ := [1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 15, 15, 15, 15, 15, 13, 11, 9, 7, 5, 4, 3, 2, 1]
private def R_A1_1_1_8_B2_2_2_10 : List ℤ := [2, 4, 6, 8, 14, 20, 26, 32, 38, 48, 52, 56, 60, 64, 60, 56, 52, 48, 44, 32, 26, 20, 14, 8, 6, 4, 2, 0, -2]

theorem cert_A1_1_1_8_B2_2_2_10 :
    (triple_A1_1_1_8_B2_2_2_10.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_8_B2_2_2_10.modelComplexBasis triple_A1_1_1_8_B2_2_2_10.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_8_B2_2_2_10.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_8_B2_2_2_10 (cycProdZ [8]) (cycProdZ [10])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdInf triple_A1_1_1_8_B2_2_2_10 := by
  have h := separator_cert_infinite (m := 6) [8] [10] 10
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    QP_A1_1_1_8_B2_2_2_10 R_A1_1_1_8_B2_2_2_10 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_8_B2_2_2_10 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_8_B2_2_2_10 d_A1_1_1_8_B2_2_2_10 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.8_B2.9` (`d = 7`, core `[8]` / `[9]`). -/
def triple_A1_1_1_8_B2_9 : HGM.Triple :=
  mkCycTriple [8] [9] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_8_B2_9 : Fin 7 → ℤ := ![2, 4, 7, 9, 13, 19, 23]
private def S_A1_1_1_8_B2_9 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -2, -1, -8, 29, -205, -67], ![0, 1, -10, 11, -77, 521, 80], ![0, 0, 6, -22, 66, -610, 32], ![0, 0, 0, 14, -103, 599, -61], ![0, 0, 0, 0, 55, -595, 80], ![0, 0, 0, 0, 0, 260, -160], ![0, 0, 0, 0, 0, 0, 93]]
private def d_A1_1_1_8_B2_9 : Fin 7 → ℤ := ![2, -6, -210, -770, -8580, -72540, -4464]
private def QM_A1_1_1_8_B2_9 : List ℤ := [-1, -1, -1, -2, -2, -2, -2, -2, -2, -1, -1, -1]
private def RM_A1_1_1_8_B2_9 : List ℤ := [1, -1]
private def NH_A1_1_1_8_B2_9 : List ℤ := [1, -1, 1, 1, 2, -2]
private def c_A1_1_1_8_B2_9 : List ℤ := [1, 0, 1, 3, 4, 3, 4, 6, 4, 3, 4, 3, 1, 0, 1, 0]

theorem cert_A1_1_1_8_B2_9 :
    (triple_A1_1_1_8_B2_9.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_8_B2_9.modelComplexBasis triple_A1_1_1_8_B2_9.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_8_B2_9.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_8_B2_9 (cycProdZ [8]) (cycProdZ [9])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_8_B2_9 18 := by
  have h := separator_cert_finite (m := 6) [8] [9] 18
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_8_B2_9 RM_A1_1_1_8_B2_9 NH_A1_1_1_8_B2_9 c_A1_1_1_8_B2_9 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_8_B2_9 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_8_B2_9 d_A1_1_1_8_B2_9 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.4.6_B2.9` (`d = 7`, core `[4, 6]` / `[9]`). -/
def triple_A1_1_1_4_6_B2_9 : HGM.Triple :=
  mkCycTriple [4, 6] [9] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_4_6_B2_9 : Fin 7 → ℤ := ![2, 5, 13, 25, 40, 56, 71]
private def S_A1_1_1_4_6_B2_9 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -5, 1, -37, -7, -45, -33], ![0, 2, -55, 99, 6, 74, 16], ![0, 0, 21, -117, 18, -30, 48], ![0, 0, 0, 44, -34, 54, -15], ![0, 0, 0, 0, 15, -115, 16], ![0, 0, 0, 0, 0, 60, -96], ![0, 0, 0, 0, 0, 0, 63]]
private def d_A1_1_1_4_6_B2_9 : Fin 7 → ℤ := ![2, -42, -4620, -5940, -540, -3780, -3024]
private def QM_A1_1_1_4_6_B2_9 : List ℤ := [-1, -1, -1, -2, -2, -2, -2, -2, -2, -1, -1, -1]
private def RM_A1_1_1_4_6_B2_9 : List ℤ := [1, -1]
private def NH_A1_1_1_4_6_B2_9 : List ℤ := [1, 2, 4, 1, 2, -2]
private def c_A1_1_1_4_6_B2_9 : List ℤ := [1, 3, 7, 9, 13, 15, 16, 18, 16, 15, 13, 9, 7, 3, 1, 0]

theorem cert_A1_1_1_4_6_B2_9 :
    (triple_A1_1_1_4_6_B2_9.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_4_6_B2_9.modelComplexBasis triple_A1_1_1_4_6_B2_9.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_6_B2_9.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_4_6_B2_9 (cycProdZ [4, 6]) (cycProdZ [9])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_4_6_B2_9 18 := by
  have h := separator_cert_finite (m := 6) [4, 6] [9] 18
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_4_6_B2_9 RM_A1_1_1_4_6_B2_9 NH_A1_1_1_4_6_B2_9 c_A1_1_1_4_6_B2_9 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_4_6_B2_9 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_4_6_B2_9 d_A1_1_1_4_6_B2_9 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.3.6_B2.2.2.10` (`d = 7`, core `[3, 6]` / `[10]`). -/
def triple_A1_1_1_3_6_B2_2_2_10 : HGM.Triple :=
  mkCycTriple [3, 6] [10] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_3_6_B2_2_2_10 : Fin 7 → ℤ := ![2, 5, 13, 25, 41, 62, 89]
private def S_A1_1_1_3_6_B2_2_2_10 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -5, 1, -37, -19, -205, -26], ![0, 2, -55, 99, -63, 378, 53], ![0, 0, 21, -117, 261, -870, -30], ![0, 0, 0, 44, -343, 2058, -30], ![0, 0, 0, 0, 135, -2550, 114], ![0, 0, 0, 0, 0, 1015, -148], ![0, 0, 0, 0, 0, 0, 61]]
private def d_A1_1_1_3_6_B2_2_2_10 : Fin 7 → ℤ := ![2, -42, -4620, -5940, -54810, -2971920, -8784]
private def QP_A1_1_1_3_6_B2_2_2_10 : List ℤ := [1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 15, 15, 15, 15, 15, 13, 11, 9, 7, 5, 4, 3, 2, 1]
private def R_A1_1_1_3_6_B2_2_2_10 : List ℤ := [1, 4, 9, 12, 21, 28, 37, 48, 57, 72, 82, 88, 90, 96, 90, 88, 82, 72, 66, 48, 37, 28, 21, 12, 9, 4, 1, 0, -3]

theorem cert_A1_1_1_3_6_B2_2_2_10 :
    (triple_A1_1_1_3_6_B2_2_2_10.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_3_6_B2_2_2_10.modelComplexBasis triple_A1_1_1_3_6_B2_2_2_10.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_6_B2_2_2_10.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_3_6_B2_2_2_10 (cycProdZ [3, 6]) (cycProdZ [10])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdInf triple_A1_1_1_3_6_B2_2_2_10 := by
  have h := separator_cert_infinite (m := 6) [3, 6] [10] 10
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    QP_A1_1_1_3_6_B2_2_2_10 R_A1_1_1_3_6_B2_2_2_10 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_3_6_B2_2_2_10 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_3_6_B2_2_2_10 d_A1_1_1_3_6_B2_2_2_10 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.3.6_B2.9` (`d = 7`, core `[3, 6]` / `[9]`). -/
def triple_A1_1_1_3_6_B2_9 : HGM.Triple :=
  mkCycTriple [3, 6] [9] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_3_6_B2_9 : Fin 7 → ℤ := ![2, 4, 8, 13, 20, 28, 35]
private def S_A1_1_1_3_6_B2_9 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -2, 0, -1, 0, -4, -9], ![0, 1, -2, 2, -1, 8, 8], ![0, 0, 1, -4, 2, -7, 8], ![0, 0, 0, 2, -4, 8, -7], ![0, 0, 0, 0, 2, -12, 8], ![0, 0, 0, 0, 0, 6, -24], ![0, 0, 0, 0, 0, 0, 15]]
private def d_A1_1_1_3_6_B2_9 : Fin 7 → ℤ := ![2, -6, -6, -18, -18, -90, -360]
private def QM_A1_1_1_3_6_B2_9 : List ℤ := [-1, -1, -1, -2, -2, -2, -2, -2, -2, -1, -1, -1]
private def RM_A1_1_1_3_6_B2_9 : List ℤ := [1, -1]
private def NH_A1_1_1_3_6_B2_9 : List ℤ := [0, 0, 3, 0, 3, -3]
private def c_A1_1_1_3_6_B2_9 : List ℤ := [0, 0, 3, 3, 6, 6, 6, 9, 6, 6, 6, 3, 3, 0, 0, 0]

theorem cert_A1_1_1_3_6_B2_9 :
    (triple_A1_1_1_3_6_B2_9.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_3_6_B2_9.modelComplexBasis triple_A1_1_1_3_6_B2_9.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_6_B2_9.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_3_6_B2_9 (cycProdZ [3, 6]) (cycProdZ [9])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_3_6_B2_9 18 := by
  have h := separator_cert_finite (m := 6) [3, 6] [9] 18
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_3_6_B2_9 RM_A1_1_1_3_6_B2_9 NH_A1_1_1_3_6_B2_9 c_A1_1_1_3_6_B2_9 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_3_6_B2_9 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_3_6_B2_9 d_A1_1_1_3_6_B2_9 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.3.6_B2.4.8` (`d = 7`, core `[3, 6]` / `[4, 8]`). -/
def triple_A1_1_1_3_6_B2_4_8 : HGM.Triple :=
  mkCycTriple [3, 6] [4, 8] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_3_6_B2_4_8 : Fin 7 → ℤ := ![2, 4, 7, 8, 8, 8, 7]
private def S_A1_1_1_3_6_B2_4_8 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -2, -1, -52, 13, -58, -25], ![0, 1, -10, 75, -156, 101, 12], ![0, 0, 6, -108, 210, -168, 11], ![0, 0, 0, 70, -292, 186, -48], ![0, 0, 0, 0, 183, -194, 71], ![0, 0, 0, 0, 0, 119, -84], ![0, 0, 0, 0, 0, 0, 59]]
private def d_A1_1_1_3_6_B2_4_8 : Fin 7 → ℤ := ![2, -6, -210, -12810, -87108, -28084, -5664]
private def QM_A1_1_1_3_6_B2_4_8 : List ℤ := [-1, -1]
private def RM_A1_1_1_3_6_B2_4_8 : List ℤ := [1, -1, 1, -1]
private def NH_A1_1_1_3_6_B2_4_8 : List ℤ := [1, -1, 2, -2, 3, -3]
private def c_A1_1_1_3_6_B2_4_8 : List ℤ := [1, 0, 1, 0, 1, 0]

theorem cert_A1_1_1_3_6_B2_4_8 :
    (triple_A1_1_1_3_6_B2_4_8.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_3_6_B2_4_8.modelComplexBasis triple_A1_1_1_3_6_B2_4_8.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_6_B2_4_8.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_3_6_B2_4_8 (cycProdZ [3, 6]) (cycProdZ [4, 8])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_3_6_B2_4_8 8 := by
  have h := separator_cert_finite (m := 6) [3, 6] [4, 8] 8
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_3_6_B2_4_8 RM_A1_1_1_3_6_B2_4_8 NH_A1_1_1_3_6_B2_4_8 c_A1_1_1_3_6_B2_4_8 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_3_6_B2_4_8 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_3_6_B2_4_8 d_A1_1_1_3_6_B2_4_8 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.3.6_B2.7` (`d = 7`, core `[3, 6]` / `[7]`). -/
def triple_A1_1_1_3_6_B2_7 : HGM.Triple :=
  mkCycTriple [3, 6] [7] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_3_6_B2_7 : Fin 7 → ℤ := ![2, 5, 12, 20, 28, 36, 43]
private def S_A1_1_1_3_6_B2_7 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -5, -1, -37, 19, -155, -31], ![0, 2, -50, 86, -158, 422, 31], ![0, 0, 21, -103, 301, -685, 41], ![0, 0, 0, 44, -332, 828, -137], ![0, 0, 0, 0, 135, -735, 209], ![0, 0, 0, 0, 0, 290, -209], ![0, 0, 0, 0, 0, 0, 89]]
private def d_A1_1_1_3_6_B2_7 : Fin 7 → ℤ := ![2, -42, -4620, -5940, -54810, -180670, -14952]
private def QM_A1_1_1_3_6_B2_7 : List ℤ := [-1, -2, -2, -2, -2, -2, -2, -1]
private def RM_A1_1_1_3_6_B2_7 : List ℤ := [1, -1]
private def NH_A1_1_1_3_6_B2_7 : List ℤ := [4, -1, 5, -2, 6, -3]
private def c_A1_1_1_3_6_B2_7 : List ℤ := [4, 7, 11, 14, 18, 21, 18, 14, 11, 7, 4, 0]

theorem cert_A1_1_1_3_6_B2_7 :
    (triple_A1_1_1_3_6_B2_7.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_3_6_B2_7.modelComplexBasis triple_A1_1_1_3_6_B2_7.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_6_B2_7.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_3_6_B2_7 (cycProdZ [3, 6]) (cycProdZ [7])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_3_6_B2_7 14 := by
  have h := separator_cert_finite (m := 6) [3, 6] [7] 14
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_3_6_B2_7 RM_A1_1_1_3_6_B2_7 NH_A1_1_1_3_6_B2_7 c_A1_1_1_3_6_B2_7 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_3_6_B2_7 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_3_6_B2_7 d_A1_1_1_3_6_B2_7 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.5_B2.7` (`d = 7`, core `[5]` / `[7]`). -/
def triple_A1_1_1_5_B2_7 : HGM.Triple :=
  mkCycTriple [5] [7] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_5_B2_7 : Fin 7 → ℤ := ![2, 4, 7, 8, 8, 9, 12]
private def S_A1_1_1_5_B2_7 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -2, -1, -52, 13, -7, 9], ![0, 1, -10, 75, -156, 16, -17], ![0, 0, 6, -108, 210, -66, 17], ![0, 0, 0, 70, -292, 84, -33], ![0, 0, 0, 0, 183, -109, 33], ![0, 0, 0, 0, 0, 68, -41], ![0, 0, 0, 0, 0, 0, 25]]
private def d_A1_1_1_5_B2_7 : Fin 7 → ℤ := ![2, -6, -210, -12810, -87108, -11900, -1400]
private def QM_A1_1_1_5_B2_7 : List ℤ := [-1, -2, -2, -2, -2, -2, -2, -1]
private def RM_A1_1_1_5_B2_7 : List ℤ := [1, -1]
private def NH_A1_1_1_5_B2_7 : List ℤ := [2, -4, 6, -8, 10, -5]
private def c_A1_1_1_5_B2_7 : List ℤ := [2, 0, 2, 0, 2, 7, 2, 0, 2, 0, 2, 0]

theorem cert_A1_1_1_5_B2_7 :
    (triple_A1_1_1_5_B2_7.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_5_B2_7.modelComplexBasis triple_A1_1_1_5_B2_7.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_5_B2_7.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_5_B2_7 (cycProdZ [5]) (cycProdZ [7])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_5_B2_7 14 := by
  have h := separator_cert_finite (m := 6) [5] [7] 14
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_5_B2_7 RM_A1_1_1_5_B2_7 NH_A1_1_1_5_B2_7 c_A1_1_1_5_B2_7 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_5_B2_7 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_5_B2_7 d_A1_1_1_5_B2_7 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.5_B2.2.2.4.6` (`d = 7`, core `[5]` / `[4, 6]`). -/
def triple_A1_1_1_5_B2_2_2_4_6 : HGM.Triple :=
  mkCycTriple [5] [4, 6] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_5_B2_2_2_4_6 : Fin 7 → ℤ := ![2, 4, 7, 9, 13, 20, 28]
private def S_A1_1_1_5_B2_2_2_4_6 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -2, -1, -8, 29, -85, -1], ![0, 1, -10, 11, -77, 262, -4], ![0, 0, 6, -22, 66, -375, 17], ![0, 0, 0, 14, -103, 353, -25], ![0, 0, 0, 0, 55, -410, 24], ![0, 0, 0, 0, 0, 195, -29], ![0, 0, 0, 0, 0, 0, 14]]
private def d_A1_1_1_5_B2_2_2_4_6 : Fin 7 → ℤ := ![2, -6, -210, -770, -8580, -87360, -448]
private def QP_A1_1_1_5_B2_2_2_4_6 : List ℤ := [1, 2, 2, 3, 5, 6, 7, 9, 11, 13, 15, 17, 17, 17, 19, 19, 17, 17, 17, 15, 13, 11, 9, 7, 6, 5, 3, 2, 2, 1]
private def R_A1_1_1_5_B2_2_2_4_6 : List ℤ := [3, 0, 3, 8, 11, 16, 19, 24, 35, 40, 43, 56, 58, 72, 74, 72, 74, 72, 74, 72, 58, 56, 58, 40, 35, 24, 19, 16, 11, 8, 3, 0, 3, 0, -5]

theorem cert_A1_1_1_5_B2_2_2_4_6 :
    (triple_A1_1_1_5_B2_2_2_4_6.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_5_B2_2_2_4_6.modelComplexBasis triple_A1_1_1_5_B2_2_2_4_6.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_5_B2_2_2_4_6.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_5_B2_2_2_4_6 (cycProdZ [5]) (cycProdZ [4, 6])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdInf triple_A1_1_1_5_B2_2_2_4_6 := by
  have h := separator_cert_infinite (m := 6) [5] [4, 6] 12
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    QP_A1_1_1_5_B2_2_2_4_6 R_A1_1_1_5_B2_2_2_4_6 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_5_B2_2_2_4_6 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_5_B2_2_2_4_6 d_A1_1_1_5_B2_2_2_4_6 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.3.4_B2.7` (`d = 7`, core `[3, 4]` / `[7]`). -/
def triple_A1_1_1_3_4_B2_7 : HGM.Triple :=
  mkCycTriple [3, 4] [7] 7 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_3_4_B2_7 : Fin 7 → ℤ := ![2, 4, 8, 13, 19, 24, 28]
private def S_A1_1_1_3_4_B2_7 : Matrix (Fin 7) (Fin 7) ℤ := ![![1, -2, 0, -1, -4, -48, 9], ![0, 1, -2, 2, -1, 76, -57], ![0, 0, 1, -4, 14, -41, 73], ![0, 0, 0, 2, -34, 54, -41], ![0, 0, 0, 0, 18, -114, 57], ![0, 0, 0, 0, 0, 66, -105], ![0, 0, 0, 0, 0, 0, 57]]
private def d_A1_1_1_3_4_B2_7 : Fin 7 → ℤ := ![2, -6, -6, -18, -1386, -8778, -6384]
private def QM_A1_1_1_3_4_B2_7 : List ℤ := [-1, -2, -2, -2, -2, -2, -2, -1]
private def RM_A1_1_1_3_4_B2_7 : List ℤ := [1, -1]
private def NH_A1_1_1_3_4_B2_7 : List ℤ := [1, -2, 10, -11, 12, -6]
private def c_A1_1_1_3_4_B2_7 : List ℤ := [1, 0, 8, 7, 8, 14, 8, 7, 8, 0, 1, 0]

theorem cert_A1_1_1_3_4_B2_7 :
    (triple_A1_1_1_3_4_B2_7.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_3_4_B2_7.modelComplexBasis triple_A1_1_1_3_4_B2_7.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_4_B2_7.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_3_4_B2_7 (cycProdZ [3, 4]) (cycProdZ [7])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_3_4_B2_7 14 := by
  have h := separator_cert_finite (m := 6) [3, 4] [7] 14
    (by decide) ⟨3, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_3_4_B2_7 RM_A1_1_1_3_4_B2_7 NH_A1_1_1_3_4_B2_7 c_A1_1_1_3_4_B2_7 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_3_4_B2_7 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_3_4_B2_7 d_A1_1_1_3_4_B2_7 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.18_B2.30` (`d = 9`, core `[18]` / `[30]`). -/
def triple_A1_1_1_18_B2_30 : HGM.Triple :=
  mkCycTriple [18] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_18_B2_30 : Fin 9 → ℤ := ![2, 5, 12, 20, 28, 35, 39, 40, 40]
private def S_A1_1_1_18_B2_30 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -5, -1, -37, 19, -880, 373, -100, -457], ![0, 2, -50, 86, -158, 2307, -1620, 723, 1345], ![0, 0, 21, -103, 301, -3150, 2933, -2270, -1704], ![0, 0, 0, 44, -332, 3293, -3510, 3783, 1055], ![0, 0, 0, 0, 135, -2620, 3307, -4360, 97], ![0, 0, 0, 0, 0, 1015, -2280, 3957, -1225], ![0, 0, 0, 0, 0, 0, 758, -2630, 1824], ![0, 0, 0, 0, 0, 0, 0, 858, -1415], ![0, 0, 0, 0, 0, 0, 0, 0, 479]]
private def d_A1_1_1_18_B2_30 : Fin 9 → ℤ := ![2, -42, -4620, -5940, -54810, -769370, -325182, -410982, -11496]
private def QM_A1_1_1_18_B2_30 : List ℤ := [-1, -2, -3, -3, -3, -2, -1]
private def RM_A1_1_1_18_B2_30 : List ℤ := [1, -1]
private def NH_A1_1_1_18_B2_30 : List ℤ := [0, 1, -1, 1, 0, -1, 2, -1]
private def c_A1_1_1_18_B2_30 : List ℤ := [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0]

theorem cert_A1_1_1_18_B2_30 :
    (triple_A1_1_1_18_B2_30.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_18_B2_30.modelComplexBasis triple_A1_1_1_18_B2_30.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_18_B2_30.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_18_B2_30 (cycProdZ [18]) (cycProdZ [30])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_18_B2_30 15 := by
  have h := separator_cert_finite (m := 8) [18] [30] 15
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_18_B2_30 RM_A1_1_1_18_B2_30 NH_A1_1_1_18_B2_30 c_A1_1_1_18_B2_30 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_18_B2_30 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_18_B2_30 d_A1_1_1_18_B2_30 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.18_B2.24` (`d = 9`, core `[18]` / `[24]`). -/
def triple_A1_1_1_18_B2_24 : HGM.Triple :=
  mkCycTriple [18] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_18_B2_24 : Fin 9 → ℤ := ![2, 4, 7, 9, 13, 19, 24, 29, 35]
private def S_A1_1_1_18_B2_24 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -2, -1, -8, 29, -205, 59, -579, -457], ![0, 1, -10, 11, -77, 521, -355, 1603, 864], ![0, 0, 6, -22, 66, -610, 695, -2671, -744], ![0, 0, 0, 14, -103, 599, -793, 3783, 576], ![0, 0, 0, 0, 55, -595, 761, -3881, 97], ![0, 0, 0, 0, 0, 260, -685, 3077, -744], ![0, 0, 0, 0, 0, 0, 279, -2229, 864], ![0, 0, 0, 0, 0, 0, 0, 858, -936], ![0, 0, 0, 0, 0, 0, 0, 0, 479]]
private def d_A1_1_1_18_B2_24 : Fin 9 → ℤ := ![2, -6, -210, -770, -8580, -72540, -79794, -410982, -11496]
private def QM_A1_1_1_18_B2_24 : List ℤ := [-1, -1, -1, -1, -2, -2, -2, -2, -2, -2, -2, -2, -1, -1, -1, -1]
private def RM_A1_1_1_18_B2_24 : List ℤ := [1, -1]
private def NH_A1_1_1_18_B2_24 : List ℤ := [0, 0, 0, 1, 0, 0, 1, -1]
private def c_A1_1_1_18_B2_24 : List ℤ := [0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0, 0]

theorem cert_A1_1_1_18_B2_24 :
    (triple_A1_1_1_18_B2_24.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_18_B2_24.modelComplexBasis triple_A1_1_1_18_B2_24.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_18_B2_24.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_18_B2_24 (cycProdZ [18]) (cycProdZ [24])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_18_B2_24 24 := by
  have h := separator_cert_finite (m := 8) [18] [24] 24
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_18_B2_24 RM_A1_1_1_18_B2_24 NH_A1_1_1_18_B2_24 c_A1_1_1_18_B2_24 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_18_B2_24 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_18_B2_24 d_A1_1_1_18_B2_24 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.18_B2.20` (`d = 9`, core `[18]` / `[20]`). -/
def triple_A1_1_1_18_B2_20 : HGM.Triple :=
  mkCycTriple [18] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_18_B2_20 : Fin 9 → ℤ := ![2, 4, 8, 13, 19, 24, 29, 35, 40]
private def S_A1_1_1_18_B2_20 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -2, 0, -1, -4, -48, 261, -2821, -817], ![0, 1, -2, 2, -1, 76, -741, 8321, 1512], ![0, 0, 1, -4, 14, -41, 673, -10413, -383], ![0, 0, 0, 2, -34, 54, -410, 8330, -744], ![0, 0, 0, 0, 18, -114, 627, -8067, 119], ![0, 0, 0, 0, 0, 66, -879, 10299, 480], ![0, 0, 0, 0, 0, 0, 399, -8939, 649], ![0, 0, 0, 0, 0, 0, 0, 3220, -1680], ![0, 0, 0, 0, 0, 0, 0, 0, 863]]
private def d_A1_1_1_18_B2_20 : Fin 9 → ℤ := ![2, -6, -6, -18, -1386, -8778, -183540, -2778860, -20712]
private def QM_A1_1_1_18_B2_20 : List ℤ := [-1, -1, -2, -2, -2, -2, -2, -2, -2, -2, -1, -1]
private def RM_A1_1_1_18_B2_20 : List ℤ := [1, -1]
private def NH_A1_1_1_18_B2_20 : List ℤ := [0, 0, 1, 0, -1, 1, 1, -1]
private def c_A1_1_1_18_B2_20 : List ℤ := [0, 0, 1, 1, 1, 2, 2, 2, 3, 2, 2, 2, 1, 1, 1, 0, 0, 0]

theorem cert_A1_1_1_18_B2_20 :
    (triple_A1_1_1_18_B2_20.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_18_B2_20.modelComplexBasis triple_A1_1_1_18_B2_20.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_18_B2_20.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_18_B2_20 (cycProdZ [18]) (cycProdZ [20])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_18_B2_20 20 := by
  have h := separator_cert_finite (m := 8) [18] [20] 20
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_18_B2_20 RM_A1_1_1_18_B2_20 NH_A1_1_1_18_B2_20 c_A1_1_1_18_B2_20 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_18_B2_20 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_18_B2_20 d_A1_1_1_18_B2_20 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.14_B2.24` (`d = 9`, core `[14]` / `[24]`). -/
def triple_A1_1_1_14_B2_24 : HGM.Triple :=
  mkCycTriple [14] [24] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_14_B2_24 : Fin 9 → ℤ := ![2, 5, 12, 20, 29, 41, 56, 71, 83]
private def S_A1_1_1_14_B2_24 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -5, -1, -37, 7, -45, -9, -33, -729], ![0, 2, -50, 86, -29, 151, 12, 68, 1344], ![0, 0, 21, -103, 43, -245, 14, -76, -1120], ![0, 0, 0, 44, -41, 259, -49, 113, 896], ![0, 0, 0, 0, 15, -185, 68, -148, 113], ![0, 0, 0, 0, 0, 60, -58, 156, -1120], ![0, 0, 0, 0, 0, 0, 21, -135, 1344], ![0, 0, 0, 0, 0, 0, 0, 54, -1512], ![0, 0, 0, 0, 0, 0, 0, 0, 783]]
private def d_A1_1_1_14_B2_24 : Fin 9 → ℤ := ![2, -42, -4620, -5940, -540, -3780, -378, -1566, -43848]
private def QM_A1_1_1_14_B2_24 : List ℤ := [-1, -1, -1, -1, -2, -2, -2, -2, -2, -2, -2, -2, -1, -1, -1, -1]
private def RM_A1_1_1_14_B2_24 : List ℤ := [1, -1]
private def NH_A1_1_1_14_B2_24 : List ℤ := [0, 1, 0, 1, 1, 0, 1, -1]
private def c_A1_1_1_14_B2_24 : List ℤ := [0, 1, 1, 2, 3, 4, 5, 5, 6, 6, 7, 6, 6, 5, 5, 4, 3, 2, 1, 1, 0, 0]

theorem cert_A1_1_1_14_B2_24 :
    (triple_A1_1_1_14_B2_24.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_14_B2_24.modelComplexBasis triple_A1_1_1_14_B2_24.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_14_B2_24.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_14_B2_24 (cycProdZ [14]) (cycProdZ [24])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_14_B2_24 24 := by
  have h := separator_cert_finite (m := 8) [14] [24] 24
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_14_B2_24 RM_A1_1_1_14_B2_24 NH_A1_1_1_14_B2_24 c_A1_1_1_14_B2_24 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_14_B2_24 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_14_B2_24 d_A1_1_1_14_B2_24 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.14_B2.20` (`d = 9`, core `[14]` / `[20]`). -/
def triple_A1_1_1_14_B2_20 : HGM.Triple :=
  mkCycTriple [14] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_14_B2_20 : Fin 9 → ℤ := ![2, 5, 13, 25, 40, 56, 72, 87, 99]
private def S_A1_1_1_14_B2_20 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -5, 1, -37, -7, -45, 9, -33, -729], ![0, 2, -55, 99, 6, 74, -33, 97, 1344], ![0, 0, 21, -117, 18, -30, 34, -132, -335], ![0, 0, 0, 44, -34, 54, -15, 111, -672], ![0, 0, 0, 0, 15, -115, 30, -92, 111], ![0, 0, 0, 0, 0, 60, -47, 129, 448], ![0, 0, 0, 0, 0, 0, 21, -135, 561], ![0, 0, 0, 0, 0, 0, 0, 54, -1512], ![0, 0, 0, 0, 0, 0, 0, 0, 783]]
private def d_A1_1_1_14_B2_20 : Fin 9 → ℤ := ![2, -42, -4620, -5940, -540, -3780, -378, -1566, -43848]
private def QM_A1_1_1_14_B2_20 : List ℤ := [-1, -1, -2, -2, -2, -2, -2, -2, -2, -2, -1, -1]
private def RM_A1_1_1_14_B2_20 : List ℤ := [1, -1]
private def NH_A1_1_1_14_B2_20 : List ℤ := [0, 1, 1, 0, 0, 1, 1, -1]
private def c_A1_1_1_14_B2_20 : List ℤ := [0, 1, 2, 3, 4, 5, 6, 6, 7, 6, 6, 5, 4, 3, 2, 1, 0, 0]

theorem cert_A1_1_1_14_B2_20 :
    (triple_A1_1_1_14_B2_20.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_14_B2_20.modelComplexBasis triple_A1_1_1_14_B2_20.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_14_B2_20.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_14_B2_20 (cycProdZ [14]) (cycProdZ [20])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_14_B2_20 20 := by
  have h := separator_cert_finite (m := 8) [14] [20] 20
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_14_B2_20 RM_A1_1_1_14_B2_20 NH_A1_1_1_14_B2_20 c_A1_1_1_14_B2_20 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_14_B2_20 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_14_B2_20 d_A1_1_1_14_B2_20 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.14_B2.6.18` (`d = 9`, core `[14]` / `[6, 18]`). -/
def triple_A1_1_1_14_B2_6_18 : HGM.Triple :=
  mkCycTriple [14] [6, 18] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_14_B2_6_18 : Fin 9 → ℤ := ![2, 4, 7, 8, 8, 8, 8, 7, 4]
private def S_A1_1_1_14_B2_6_18 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -2, -1, -52, 13, -58, 19, -1624, -809], ![0, 1, -10, 75, -156, 101, -146, 2861, 647], ![0, 0, 6, -108, 210, -168, 230, -3800, -417], ![0, 0, 0, 70, -292, 186, -360, 4290, 143], ![0, 0, 0, 0, 183, -194, 385, -4420, 143], ![0, 0, 0, 0, 0, 119, -394, 4039, -417], ![0, 0, 0, 0, 0, 0, 236, -3236, 647], ![0, 0, 0, 0, 0, 0, 0, 1860, -809], ![0, 0, 0, 0, 0, 0, 0, 0, 871]]
private def d_A1_1_1_14_B2_6_18 : Fin 9 → ℤ := ![2, -6, -210, -12810, -87108, -28084, -109740, -1620060, -48776]
private def QM_A1_1_1_14_B2_6_18 : List ℤ := [-1]
private def RM_A1_1_1_14_B2_6_18 : List ℤ := [1, 0, 0, -1]
private def NH_A1_1_1_14_B2_6_18 : List ℤ := [0, 0, 0, 0, 0, 0, 0, -1]
private def c_A1_1_1_14_B2_6_18 : List ℤ := [0, 0, 0, 0, 0, 0, 0]

theorem cert_A1_1_1_14_B2_6_18 :
    (triple_A1_1_1_14_B2_6_18.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_14_B2_6_18.modelComplexBasis triple_A1_1_1_14_B2_6_18.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_14_B2_6_18.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_14_B2_6_18 (cycProdZ [14]) (cycProdZ [6, 18])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_14_B2_6_18 9 := by
  have h := separator_cert_finite (m := 8) [14] [6, 18] 9
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_14_B2_6_18 RM_A1_1_1_14_B2_6_18 NH_A1_1_1_14_B2_6_18 c_A1_1_1_14_B2_6_18 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_14_B2_6_18 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_14_B2_6_18 d_A1_1_1_14_B2_6_18 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.14_B2.16` (`d = 9`, core `[14]` / `[16]`). -/
def triple_A1_1_1_14_B2_16 : HGM.Triple :=
  mkCycTriple [14] [16] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_14_B2_16 : Fin 9 → ℤ := ![2, 5, 12, 20, 28, 36, 44, 51, 54]
private def S_A1_1_1_14_B2_16 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -5, -1, -37, 19, -155, 73, -3997, -1121], ![0, 2, -50, 86, -158, 422, -518, 10922, 1960], ![0, 0, 21, -103, 301, -685, 1115, -15935, -1288], ![0, 0, 0, 44, -332, 828, -1644, 18816, 448], ![0, 0, 0, 0, 135, -735, 1885, -19345, 448], ![0, 0, 0, 0, 0, 290, -1618, 17302, -1288], ![0, 0, 0, 0, 0, 0, 623, -12467, 1960], ![0, 0, 0, 0, 0, 0, 0, 4620, -2352], ![0, 0, 0, 0, 0, 0, 0, 0, 1231]]
private def d_A1_1_1_14_B2_16 : Fin 9 → ℤ := ![2, -42, -4620, -5940, -54810, -180670, -822360, -11374440, -137872]
private def QM_A1_1_1_14_B2_16 : List ℤ := [-1, -1, -1, -1, -1, -1, -1, -1]
private def RM_A1_1_1_14_B2_16 : List ℤ := [1, -1]
private def NH_A1_1_1_14_B2_16 : List ℤ := [1, 1, 1, 1, 1, 1, 1, -1]
private def c_A1_1_1_14_B2_16 : List ℤ := [1, 2, 3, 4, 5, 6, 7, 6, 5, 4, 3, 2, 1, 0]

theorem cert_A1_1_1_14_B2_16 :
    (triple_A1_1_1_14_B2_16.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_14_B2_16.modelComplexBasis triple_A1_1_1_14_B2_16.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_14_B2_16.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_14_B2_16 (cycProdZ [14]) (cycProdZ [16])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_14_B2_16 16 := by
  have h := separator_cert_finite (m := 8) [14] [16] 16
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_14_B2_16 RM_A1_1_1_14_B2_16 NH_A1_1_1_14_B2_16 c_A1_1_1_14_B2_16 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_14_B2_16 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_14_B2_16 d_A1_1_1_14_B2_16 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.14_B2.15` (`d = 9`, core `[14]` / `[15]`). -/
def triple_A1_1_1_14_B2_15 : HGM.Triple :=
  mkCycTriple [14] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_14_B2_15 : Fin 9 → ℤ := ![2, 4, 8, 13, 20, 29, 40, 51, 61]
private def S_A1_1_1_14_B2_15 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -2, 0, -1, 0, -8, -81, -6099, -2241], ![0, 1, -2, 2, -1, 16, -98, 10962, 1623], ![0, 0, 1, -4, 2, -17, 421, -7745, 1512], ![0, 0, 0, 2, -4, 22, -476, 9436, 337], ![0, 0, 0, 0, 2, -36, 643, -9447, 337], ![0, 0, 0, 0, 0, 18, -1134, 7854, -951], ![0, 0, 0, 0, 0, 0, 585, -11205, -840], ![0, 0, 0, 0, 0, 0, 0, 6216, -2241], ![0, 0, 0, 0, 0, 0, 0, 0, 2463]]
private def d_A1_1_1_14_B2_15 : Fin 9 → ℤ := ![2, -6, -6, -18, -18, -1170, -1212120, -5103336, -137928]
private def QM_A1_1_1_14_B2_15 : List ℤ := [-1, 0, -1, -1, -1, -2, -1, -2, -2, -2, -2, -2, -2, -2, -2, -1, -2, -1, -1, -1, 0, -1]
private def RM_A1_1_1_14_B2_15 : List ℤ := [1, -1]
private def NH_A1_1_1_14_B2_15 : List ℤ := [0, 0, 1, 1, 1, 1, 0, -1]
private def c_A1_1_1_14_B2_15 : List ℤ := [0, 0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 6, 7, 6, 6, 6, 5, 5, 4, 3, 3, 2, 1, 1, 0, 0, 0]

theorem cert_A1_1_1_14_B2_15 :
    (triple_A1_1_1_14_B2_15.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_14_B2_15.modelComplexBasis triple_A1_1_1_14_B2_15.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_14_B2_15.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_14_B2_15 (cycProdZ [14]) (cycProdZ [15])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_14_B2_15 30 := by
  have h := separator_cert_finite (m := 8) [14] [15] 30
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_14_B2_15 RM_A1_1_1_14_B2_15 NH_A1_1_1_14_B2_15 c_A1_1_1_14_B2_15 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_14_B2_15 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_14_B2_15 d_A1_1_1_14_B2_15 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.6.12_B2.20` (`d = 9`, core `[6, 12]` / `[20]`). -/
def triple_A1_1_1_6_12_B2_20 : HGM.Triple :=
  mkCycTriple [6, 12] [20] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_6_12_B2_20 : Fin 9 → ℤ := ![2, 5, 12, 19, 23, 24, 25, 29, 36]
private def S_A1_1_1_6_12_B2_20 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -5, -1, -103, 12, 62, 145, -355, -265], ![0, 2, -50, 240, -161, -119, -271, 995, 480], ![0, 0, 21, -257, 336, -266, 167, -1037, -95], ![0, 0, 0, 110, -343, 791, -437, 529, -264], ![0, 0, 0, 0, 142, -874, 937, -619, 23], ![0, 0, 0, 0, 0, 364, -1063, 1259, 192], ![0, 0, 0, 0, 0, 0, 453, -1301, 193], ![0, 0, 0, 0, 0, 0, 0, 506, -552], ![0, 0, 0, 0, 0, 0, 0, 0, 287]]
private def d_A1_1_1_6_12_B2_20 : Fin 9 → ℤ := ![2, -42, -4620, -15620, -25844, -164892, -229218, -145222, -6888]
private def QM_A1_1_1_6_12_B2_20 : List ℤ := [-1, -1, -2, -2, -2, -2, -2, -2, -2, -2, -1, -1]
private def RM_A1_1_1_6_12_B2_20 : List ℤ := [1, -1]
private def NH_A1_1_1_6_12_B2_20 : List ℤ := [0, 1, 0, -1, 0, 1, 1, -1]
private def c_A1_1_1_6_12_B2_20 : List ℤ := [0, 1, 1, 1, 1, 1, 2, 2, 3, 2, 2, 1, 1, 1, 1, 1, 0, 0]

theorem cert_A1_1_1_6_12_B2_20 :
    (triple_A1_1_1_6_12_B2_20.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_6_12_B2_20.modelComplexBasis triple_A1_1_1_6_12_B2_20.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_6_12_B2_20.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_6_12_B2_20 (cycProdZ [6, 12]) (cycProdZ [20])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_6_12_B2_20 20 := by
  have h := separator_cert_finite (m := 8) [6, 12] [20] 20
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_6_12_B2_20 RM_A1_1_1_6_12_B2_20 NH_A1_1_1_6_12_B2_20 c_A1_1_1_6_12_B2_20 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_6_12_B2_20 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_6_12_B2_20 d_A1_1_1_6_12_B2_20 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.6.12_B2.15` (`d = 9`, core `[6, 12]` / `[15]`). -/
def triple_A1_1_1_6_12_B2_15 : HGM.Triple :=
  mkCycTriple [6, 12] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_6_12_B2_15 : Fin 9 → ℤ := ![2, 4, 7, 8, 9, 13, 19, 23, 25]
private def S_A1_1_1_6_12_B2_15 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -2, -1, -52, 83, 47, -97, -1453, -385], ![0, 1, -10, 75, -264, 84, 273, 2477, 263], ![0, 0, 6, -108, 285, -475, 38, -1414, 288], ![0, 0, 0, 70, -344, 524, -850, 1666, 49], ![0, 0, 0, 0, 183, -693, 1050, -1782, 49], ![0, 0, 0, 0, 0, 380, -1429, 1603, -143], ![0, 0, 0, 0, 0, 0, 777, -2695, -168], ![0, 0, 0, 0, 0, 0, 0, 1564, -385], ![0, 0, 0, 0, 0, 0, 0, 0, 431]]
private def d_A1_1_1_6_12_B2_15 : Fin 9 → ℤ := ![2, -6, -210, -12810, -69540, -295260, -1215228, -674084, -10344]
private def QM_A1_1_1_6_12_B2_15 : List ℤ := [-1, 0, -1, -1, -1, -2, -1, -2, -2, -2, -2, -2, -2, -2, -2, -1, -2, -1, -1, -1, 0, -1]
private def RM_A1_1_1_6_12_B2_15 : List ℤ := [1, -1]
private def NH_A1_1_1_6_12_B2_15 : List ℤ := [0, 0, 0, 0, 1, 1, 0, -1]
private def c_A1_1_1_6_12_B2_15 : List ℤ := [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0]

theorem cert_A1_1_1_6_12_B2_15 :
    (triple_A1_1_1_6_12_B2_15.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_6_12_B2_15.modelComplexBasis triple_A1_1_1_6_12_B2_15.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_6_12_B2_15.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_6_12_B2_15 (cycProdZ [6, 12]) (cycProdZ [15])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_6_12_B2_15 30 := by
  have h := separator_cert_finite (m := 8) [6, 12] [15] 30
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_6_12_B2_15 RM_A1_1_1_6_12_B2_15 NH_A1_1_1_6_12_B2_15 c_A1_1_1_6_12_B2_15 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_6_12_B2_15 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_6_12_B2_15 d_A1_1_1_6_12_B2_15 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.4.12_B2.16` (`d = 9`, core `[4, 12]` / `[16]`). -/
def triple_A1_1_1_4_12_B2_16 : HGM.Triple :=
  mkCycTriple [4, 12] [16] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_4_12_B2_16 : Fin 9 → ℤ := ![2, 4, 7, 8, 8, 8, 9, 12, 14]
private def S_A1_1_1_4_12_B2_16 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -2, -1, -52, 13, -58, 69, -36, -81], ![0, 1, -10, 75, -156, 101, -170, 159, 144], ![0, 0, 6, -108, 210, -168, 208, -296, -96], ![0, 0, 0, 70, -292, 186, -264, 352, 32], ![0, 0, 0, 0, 183, -194, 243, -408, 32], ![0, 0, 0, 0, 0, 119, -226, 369, -96], ![0, 0, 0, 0, 0, 0, 118, -316, 144], ![0, 0, 0, 0, 0, 0, 0, 154, -176], ![0, 0, 0, 0, 0, 0, 0, 0, 95]]
private def d_A1_1_1_4_12_B2_16 : Fin 9 → ℤ := ![2, -6, -210, -12810, -87108, -28084, -18172, -29260, -3040]
private def QM_A1_1_1_4_12_B2_16 : List ℤ := [-1, -1, -1, -1, -1, -1, -1, -1]
private def RM_A1_1_1_4_12_B2_16 : List ℤ := [1, -1]
private def NH_A1_1_1_4_12_B2_16 : List ℤ := [0, 0, 0, 0, 0, 0, 2, -2]
private def c_A1_1_1_4_12_B2_16 : List ℤ := [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]

theorem cert_A1_1_1_4_12_B2_16 :
    (triple_A1_1_1_4_12_B2_16.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_4_12_B2_16.modelComplexBasis triple_A1_1_1_4_12_B2_16.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_12_B2_16.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_4_12_B2_16 (cycProdZ [4, 12]) (cycProdZ [16])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_4_12_B2_16 16 := by
  have h := separator_cert_finite (m := 8) [4, 12] [16] 16
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_4_12_B2_16 RM_A1_1_1_4_12_B2_16 NH_A1_1_1_4_12_B2_16 c_A1_1_1_4_12_B2_16 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_4_12_B2_16 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_4_12_B2_16 d_A1_1_1_4_12_B2_16 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.4.12_B2.2.2.14` (`d = 9`, core `[4, 12]` / `[14]`). -/
def triple_A1_1_1_4_12_B2_2_2_14 : HGM.Triple :=
  mkCycTriple [4, 12] [14] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_4_12_B2_2_2_14 : Fin 9 → ℤ := ![2, 5, 12, 20, 28, 36, 45, 58, 77]
private def S_A1_1_1_4_12_B2_2_2_14 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -5, -1, -37, 19, -155, 363, -301, -53], ![0, 2, -50, 86, -158, 422, -1253, 1758, 144], ![0, 0, 21, -103, 301, -685, 1943, -4226, -142], ![0, 0, 0, 44, -332, 828, -2329, 5950, 50], ![0, 0, 0, 0, 135, -735, 2307, -6722, 50], ![0, 0, 0, 0, 0, 290, -1773, 6334, -142], ![0, 0, 0, 0, 0, 0, 623, -4578, 210], ![0, 0, 0, 0, 0, 0, 0, 1547, -185], ![0, 0, 0, 0, 0, 0, 0, 0, 66]]
private def d_A1_1_1_4_12_B2_2_2_14 : Fin 9 → ℤ := ![2, -42, -4620, -5940, -54810, -180670, -550732, -3267264, -2112]
private def QP_A1_1_1_4_12_B2_2_2_14 : List ℤ := [1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17, 19, 21, 21, 21, 21, 21, 21, 21, 21, 19, 17, 15, 13, 11, 9, 7, 6, 5, 4, 3, 2, 1]
private def R_A1_1_1_4_12_B2_2_2_14 : List ℤ := [2, 4, 6, 8, 10, 12, 18, 24, 30, 36, 42, 48, 54, 64, 68, 72, 76, 80, 84, 88, 84, 80, 76, 72, 68, 64, 60, 48, 42, 36, 30, 24, 18, 12, 10, 8, 6, 4, 2, 0, -2]

theorem cert_A1_1_1_4_12_B2_2_2_14 :
    (triple_A1_1_1_4_12_B2_2_2_14.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_4_12_B2_2_2_14.modelComplexBasis triple_A1_1_1_4_12_B2_2_2_14.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_12_B2_2_2_14.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_4_12_B2_2_2_14 (cycProdZ [4, 12]) (cycProdZ [14])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdInf triple_A1_1_1_4_12_B2_2_2_14 := by
  have h := separator_cert_infinite (m := 8) [4, 12] [14] 14
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    QP_A1_1_1_4_12_B2_2_2_14 R_A1_1_1_4_12_B2_2_2_14 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_4_12_B2_2_2_14 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_4_12_B2_2_2_14 d_A1_1_1_4_12_B2_2_2_14 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.3.12_B2.2.2.18` (`d = 9`, core `[3, 12]` / `[18]`). -/
def triple_A1_1_1_3_12_B2_2_2_18 : HGM.Triple :=
  mkCycTriple [3, 12] [18] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_3_12_B2_2_2_18 : Fin 9 → ℤ := ![2, 5, 12, 20, 29, 41, 56, 72, 89]
private def S_A1_1_1_3_12_B2_2_2_18 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -5, -1, -37, 7, -45, -9, 15, 0], ![0, 2, -50, 86, -29, 151, 12, -53, 15], ![0, 0, 21, -103, 43, -245, 14, 64, -53], ![0, 0, 0, 44, -41, 259, -49, -17, 64], ![0, 0, 0, 0, 15, -185, 68, -53, -17], ![0, 0, 0, 0, 0, 60, -58, 96, -53], ![0, 0, 0, 0, 0, 0, 21, -81, 96], ![0, 0, 0, 0, 0, 0, 0, 27, -81], ![0, 0, 0, 0, 0, 0, 0, 0, 27]]
private def d_A1_1_1_3_12_B2_2_2_18 : Fin 9 → ℤ := ![2, -42, -4620, -5940, -540, -3780, -378, -432, -432]
private def QP_A1_1_1_3_12_B2_2_2_18 : List ℤ := [1, 3, 6, 9, 12, 15, 18, 21, 24, 28, 33, 39, 45, 51, 57, 63, 69, 75, 79, 81, 81, 81, 81, 81, 81, 81, 81, 79, 75, 69, 63, 57, 51, 45, 39, 33, 28, 24, 21, 18, 15, 12, 9, 6, 3, 1]
private def R_A1_1_1_3_12_B2_2_2_18 : List ℤ := [1, 4, 5, 8, 13, 16, 21, 24, 33, 40, 49, 56, 65, 76, 85, 96, 105, 120, 130, 136, 146, 152, 154, 160, 162, 168, 162, 160, 154, 152, 146, 136, 130, 120, 114, 96, 85, 76, 65, 56, 49, 40, 33, 24, 21, 16, 13, 8, 5, 4, 1, 0, -3]

theorem cert_A1_1_1_3_12_B2_2_2_18 :
    (triple_A1_1_1_3_12_B2_2_2_18.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_3_12_B2_2_2_18.modelComplexBasis triple_A1_1_1_3_12_B2_2_2_18.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_12_B2_2_2_18.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_3_12_B2_2_2_18 (cycProdZ [3, 12]) (cycProdZ [18])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdInf triple_A1_1_1_3_12_B2_2_2_18 := by
  have h := separator_cert_infinite (m := 8) [3, 12] [18] 18
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    QP_A1_1_1_3_12_B2_2_2_18 R_A1_1_1_3_12_B2_2_2_18 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_3_12_B2_2_2_18 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_3_12_B2_2_2_18 d_A1_1_1_3_12_B2_2_2_18 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.3.12_B2.2.2.14` (`d = 9`, core `[3, 12]` / `[14]`). -/
def triple_A1_1_1_3_12_B2_2_2_14 : HGM.Triple :=
  mkCycTriple [3, 12] [14] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_3_12_B2_2_2_14 : Fin 9 → ℤ := ![2, 4, 7, 9, 13, 19, 24, 30, 40]
private def S_A1_1_1_3_12_B2_2_2_14 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -2, -1, -8, 29, -205, 59, 129, -14], ![0, 1, -10, 11, -77, 521, -355, -226, 41], ![0, 0, 6, -22, 66, -610, 695, -194, -46], ![0, 0, 0, 14, -103, 599, -793, 702, 18], ![0, 0, 0, 0, 55, -595, 761, -898, 18], ![0, 0, 0, 0, 0, 260, -685, 1006, -46], ![0, 0, 0, 0, 0, 0, 279, -1026, 66], ![0, 0, 0, 0, 0, 0, 0, 429, -64], ![0, 0, 0, 0, 0, 0, 0, 0, 25]]
private def d_A1_1_1_3_12_B2_2_2_14 : Fin 9 → ℤ := ![2, -6, -210, -770, -8580, -72540, -79794, -171600, -400]
private def QP_A1_1_1_3_12_B2_2_2_14 : List ℤ := [1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17, 19, 21, 21, 21, 21, 21, 21, 21, 21, 19, 17, 15, 13, 11, 9, 7, 6, 5, 4, 3, 2, 1]
private def R_A1_1_1_3_12_B2_2_2_14 : List ℤ := [1, 0, 1, 4, 5, 4, 9, 12, 13, 16, 21, 24, 25, 32, 34, 40, 42, 40, 42, 48, 42, 40, 42, 40, 34, 32, 34, 24, 21, 16, 13, 12, 9, 4, 5, 4, 1, 0, 1, 0, -3]

theorem cert_A1_1_1_3_12_B2_2_2_14 :
    (triple_A1_1_1_3_12_B2_2_2_14.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_3_12_B2_2_2_14.modelComplexBasis triple_A1_1_1_3_12_B2_2_2_14.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_12_B2_2_2_14.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_3_12_B2_2_2_14 (cycProdZ [3, 12]) (cycProdZ [14])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdInf triple_A1_1_1_3_12_B2_2_2_14 := by
  have h := separator_cert_infinite (m := 8) [3, 12] [14] 14
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    QP_A1_1_1_3_12_B2_2_2_14 R_A1_1_1_3_12_B2_2_2_14 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_3_12_B2_2_2_14 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_3_12_B2_2_2_14 d_A1_1_1_3_12_B2_2_2_14 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.6.10_B2.15` (`d = 9`, core `[6, 10]` / `[15]`). -/
def triple_A1_1_1_6_10_B2_15 : HGM.Triple :=
  mkCycTriple [6, 10] [15] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_6_10_B2_15 : Fin 9 → ℤ := ![2, 5, 13, 25, 41, 61, 84, 108, 132]
private def S_A1_1_1_6_10_B2_15 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -5, 1, -37, -19, -155, -363, -5565, -1441], ![0, 2, -55, 99, -63, 353, 562, 8382, 839], ![0, 0, 21, -117, 261, -435, -34, -2618, 1320], ![0, 0, 0, 44, -343, 633, -390, 3146, 121], ![0, 0, 0, 0, 135, -715, 918, -3570, 121], ![0, 0, 0, 0, 0, 290, -1342, 4098, -359], ![0, 0, 0, 0, 0, 0, 623, -10087, -840], ![0, 0, 0, 0, 0, 0, 0, 6188, -1441], ![0, 0, 0, 0, 0, 0, 0, 0, 1679]]
private def d_A1_1_1_6_10_B2_15 : Fin 9 → ℤ := ![2, -42, -4620, -5940, -54810, -180670, -550732, -10389652, -201480]
private def QM_A1_1_1_6_10_B2_15 : List ℤ := [-1, 0, -1, -1, -1, -2, -1, -2, -2, -2, -2, -2, -2, -2, -2, -1, -2, -1, -1, -1, 0, -1]
private def RM_A1_1_1_6_10_B2_15 : List ℤ := [1, -1]
private def NH_A1_1_1_6_10_B2_15 : List ℤ := [0, 1, 2, 2, 2, 1, 0, -1]
private def c_A1_1_1_6_10_B2_15 : List ℤ := [0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14, 14, 15, 14, 14, 13, 12, 11, 9, 8, 6, 5, 3, 2, 1, 0, 0]

theorem cert_A1_1_1_6_10_B2_15 :
    (triple_A1_1_1_6_10_B2_15.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_6_10_B2_15.modelComplexBasis triple_A1_1_1_6_10_B2_15.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_6_10_B2_15.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_6_10_B2_15 (cycProdZ [6, 10]) (cycProdZ [15])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_6_10_B2_15 30 := by
  have h := separator_cert_finite (m := 8) [6, 10] [15] 30
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_6_10_B2_15 RM_A1_1_1_6_10_B2_15 NH_A1_1_1_6_10_B2_15 c_A1_1_1_6_10_B2_15 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_6_10_B2_15 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_6_10_B2_15 d_A1_1_1_6_10_B2_15 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.9_B2.2.2.14` (`d = 9`, core `[9]` / `[14]`). -/
def triple_A1_1_1_9_B2_2_2_14 : HGM.Triple :=
  mkCycTriple [9] [14] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_9_B2_2_2_14 : Fin 9 → ℤ := ![2, 5, 12, 19, 23, 24, 25, 30, 41]
private def S_A1_1_1_9_B2_2_2_14 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -5, -1, -103, 12, 62, 145, 49, -6], ![0, 2, -50, 240, -161, -119, -271, -34, 17], ![0, 0, 21, -257, 336, -266, 167, -50, -14], ![0, 0, 0, 110, -343, 791, -437, 46, 2], ![0, 0, 0, 0, 142, -874, 937, -226, 2], ![0, 0, 0, 0, 0, 364, -1063, 494, -14], ![0, 0, 0, 0, 0, 0, 453, -578, 34], ![0, 0, 0, 0, 0, 0, 0, 253, -40], ![0, 0, 0, 0, 0, 0, 0, 0, 17]]
private def d_A1_1_1_9_B2_2_2_14 : Fin 9 → ℤ := ![2, -42, -4620, -15620, -25844, -164892, -229218, -68816, -272]
private def QP_A1_1_1_9_B2_2_2_14 : List ℤ := [1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17, 19, 21, 21, 21, 21, 21, 21, 21, 21, 19, 17, 15, 13, 11, 9, 7, 6, 5, 4, 3, 2, 1]
private def R_A1_1_1_9_B2_2_2_14 : List ℤ := [1, 4, 5, 4, 5, 4, 9, 12, 17, 20, 21, 24, 25, 32, 34, 32, 34, 40, 42, 48, 42, 40, 34, 32, 34, 32, 34, 24, 21, 20, 17, 12, 9, 4, 5, 4, 5, 4, 1, 0, -3]

theorem cert_A1_1_1_9_B2_2_2_14 :
    (triple_A1_1_1_9_B2_2_2_14.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_9_B2_2_2_14.modelComplexBasis triple_A1_1_1_9_B2_2_2_14.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_9_B2_2_2_14.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_9_B2_2_2_14 (cycProdZ [9]) (cycProdZ [14])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdInf triple_A1_1_1_9_B2_2_2_14 := by
  have h := separator_cert_infinite (m := 8) [9] [14] 14
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    QP_A1_1_1_9_B2_2_2_14 R_A1_1_1_9_B2_2_2_14 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_9_B2_2_2_14 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_9_B2_2_2_14 d_A1_1_1_9_B2_2_2_14 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.9_B2.2.2.6.10` (`d = 9`, core `[9]` / `[6, 10]`). -/
def triple_A1_1_1_9_B2_2_2_6_10 : HGM.Triple :=
  mkCycTriple [9] [6, 10] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_9_B2_2_2_6_10 : Fin 9 → ℤ := ![2, 4, 7, 8, 8, 9, 13, 19, 23]
private def S_A1_1_1_9_B2_2_2_6_10 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -2, -1, -52, 13, -7, 131, -343, -26], ![0, 1, -10, 75, -156, 16, -228, 1095, 35], ![0, 0, 6, -108, 210, -66, 203, -1387, 5], ![0, 0, 0, 70, -292, 84, -297, 1386, -15], ![0, 0, 0, 0, 183, -109, 247, -1574, 22], ![0, 0, 0, 0, 0, 68, -294, 1425, -32], ![0, 0, 0, 0, 0, 0, 175, -1421, 35], ![0, 0, 0, 0, 0, 0, 0, 693, -63], ![0, 0, 0, 0, 0, 0, 0, 0, 37]]
private def d_A1_1_1_9_B2_2_2_6_10 : Fin 9 → ℤ := ![2, -6, -210, -12810, -87108, -11900, -34650, -410256, -592]
private def QP_A1_1_1_9_B2_2_2_6_10 : List ℤ := [1, 1, 1, 2, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 22, 23, 25, 27, 29, 31, 33, 35, 37, 37, 39, 41, 41, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 43, 43, 43, 41, 41, 39, 37, 37, 35, 33, 31, 29, 27, 25, 23, 22, 20, 18, 17, 15, 14, 13, 11, 10, 9, 8, 7, 6, 5, 4, 4, 3, 2, 2, 1, 1, 1]
private def R_A1_1_1_9_B2_2_2_6_10 : List ℤ := [1, 0, 1, 0, 1, 4, 5, 4, 5, 8, 9, 12, 13, 12, 17, 20, 21, 24, 25, 28, 33, 36, 37, 40, 45, 48, 53, 56, 57, 64, 66, 72, 74, 80, 82, 80, 82, 88, 90, 88, 90, 88, 90, 96, 90, 88, 90, 88, 90, 88, 82, 80, 82, 80, 74, 72, 66, 64, 66, 56, 53, 48, 45, 40, 37, 36, 33, 28, 25, 24, 21, 20, 17, 12, 13, 12, 9, 8, 5, 4, 5, 4, 1, 0, 1, 0, 1, 0, -3]

theorem cert_A1_1_1_9_B2_2_2_6_10 :
    (triple_A1_1_1_9_B2_2_2_6_10.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_9_B2_2_2_6_10.modelComplexBasis triple_A1_1_1_9_B2_2_2_6_10.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_9_B2_2_2_6_10.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_9_B2_2_2_6_10 (cycProdZ [9]) (cycProdZ [6, 10])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdInf triple_A1_1_1_9_B2_2_2_6_10 := by
  have h := separator_cert_infinite (m := 8) [9] [6, 10] 30
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    QP_A1_1_1_9_B2_2_2_6_10 R_A1_1_1_9_B2_2_2_6_10 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_9_B2_2_2_6_10 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_9_B2_2_2_6_10 d_A1_1_1_9_B2_2_2_6_10 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.4.8_B2.2.2.14` (`d = 9`, core `[4, 8]` / `[14]`). -/
def triple_A1_1_1_4_8_B2_2_2_14 : HGM.Triple :=
  mkCycTriple [4, 8] [14] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_4_8_B2_2_2_14 : Fin 9 → ℤ := ![2, 5, 13, 25, 41, 61, 85, 114, 149]
private def S_A1_1_1_4_8_B2_2_2_14 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -5, 1, -37, -19, -155, -73, 91, -17], ![0, 2, -55, 99, -63, 353, -153, -354, 44], ![0, 0, 21, -117, 261, -435, 599, -98, -46], ![0, 0, 0, 44, -343, 633, -825, 990, 18], ![0, 0, 0, 0, 135, -715, 1271, -1442, 18], ![0, 0, 0, 0, 0, 290, -1497, 2334, -46], ![0, 0, 0, 0, 0, 0, 623, -2786, 82], ![0, 0, 0, 0, 0, 0, 0, 1155, -93], ![0, 0, 0, 0, 0, 0, 0, 0, 38]]
private def d_A1_1_1_4_8_B2_2_2_14 : Fin 9 → ℤ := ![2, -42, -4620, -5940, -54810, -180670, -822360, -2808960, -2432]
private def QP_A1_1_1_4_8_B2_2_2_14 : List ℤ := [1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 17, 19, 21, 21, 21, 21, 21, 21, 21, 21, 19, 17, 15, 13, 11, 9, 7, 6, 5, 4, 3, 2, 1]
private def R_A1_1_1_4_8_B2_2_2_14 : List ℤ := [0, 4, 8, 12, 20, 24, 36, 44, 56, 68, 80, 96, 108, 128, 144, 152, 160, 168, 168, 176, 168, 168, 160, 152, 144, 128, 120, 96, 80, 68, 56, 44, 36, 24, 20, 12, 8, 4, 0, 0, -4]

theorem cert_A1_1_1_4_8_B2_2_2_14 :
    (triple_A1_1_1_4_8_B2_2_2_14.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_4_8_B2_2_2_14.modelComplexBasis triple_A1_1_1_4_8_B2_2_2_14.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_8_B2_2_2_14.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_4_8_B2_2_2_14 (cycProdZ [4, 8]) (cycProdZ [14])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdInf triple_A1_1_1_4_8_B2_2_2_14 := by
  have h := separator_cert_infinite (m := 8) [4, 8] [14] 14
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    QP_A1_1_1_4_8_B2_2_2_14 R_A1_1_1_4_8_B2_2_2_14 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_4_8_B2_2_2_14 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_4_8_B2_2_2_14 d_A1_1_1_4_8_B2_2_2_14 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.4.8_B2.2.2.6.10` (`d = 9`, core `[4, 8]` / `[6, 10]`). -/
def triple_A1_1_1_4_8_B2_2_2_6_10 : HGM.Triple :=
  mkCycTriple [4, 8] [6, 10] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_4_8_B2_2_2_6_10 : Fin 9 → ℤ := ![2, 4, 8, 13, 20, 29, 41, 56, 72]
private def S_A1_1_1_4_8_B2_2_2_6_10 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -2, 0, -1, 0, -8, 81, -543, -45], ![0, 1, -2, 2, -1, 16, -422, 1227, 51], ![0, 0, 1, -4, 2, -17, 619, -1291, 21], ![0, 0, 0, 2, -4, 22, -629, 1406, -28], ![0, 0, 0, 0, 2, -36, 787, -1410, 38], ![0, 0, 0, 0, 0, 18, -1206, 1437, -45], ![0, 0, 0, 0, 0, 0, 585, -1677, 51], ![0, 0, 0, 0, 0, 0, 0, 777, -111], ![0, 0, 0, 0, 0, 0, 0, 0, 66]]
private def d_A1_1_1_4_8_B2_2_2_6_10 : Fin 9 → ℤ := ![2, -6, -6, -18, -18, -1170, -1212120, -1094016, -4224]
private def QP_A1_1_1_4_8_B2_2_2_6_10 : List ℤ := [1, 1, 1, 2, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 22, 23, 25, 27, 29, 31, 33, 35, 37, 37, 39, 41, 41, 43, 43, 43, 45, 45, 45, 45, 45, 45, 45, 45, 43, 43, 43, 41, 41, 39, 37, 37, 35, 33, 31, 29, 27, 25, 23, 22, 20, 18, 17, 15, 14, 13, 11, 10, 9, 8, 7, 6, 5, 4, 4, 3, 2, 2, 1, 1, 1]
private def R_A1_1_1_4_8_B2_2_2_6_10 : List ℤ := [0, 0, 4, 4, 8, 12, 16, 20, 24, 32, 36, 44, 52, 56, 68, 76, 84, 96, 104, 116, 128, 140, 152, 164, 180, 192, 208, 224, 236, 256, 272, 288, 296, 312, 320, 328, 336, 344, 352, 352, 360, 360, 360, 368, 360, 360, 360, 352, 352, 344, 336, 328, 320, 312, 296, 288, 272, 256, 248, 224, 208, 192, 180, 164, 152, 140, 128, 116, 104, 96, 84, 76, 68, 56, 52, 44, 36, 32, 24, 20, 16, 12, 8, 4, 4, 0, 0, 0, -4]

theorem cert_A1_1_1_4_8_B2_2_2_6_10 :
    (triple_A1_1_1_4_8_B2_2_2_6_10.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_4_8_B2_2_2_6_10.modelComplexBasis triple_A1_1_1_4_8_B2_2_2_6_10.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_8_B2_2_2_6_10.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_4_8_B2_2_2_6_10 (cycProdZ [4, 8]) (cycProdZ [6, 10])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdInf triple_A1_1_1_4_8_B2_2_2_6_10 := by
  have h := separator_cert_infinite (m := 8) [4, 8] [6, 10] 30
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    QP_A1_1_1_4_8_B2_2_2_6_10 R_A1_1_1_4_8_B2_2_2_6_10 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_4_8_B2_2_2_6_10 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_4_8_B2_2_2_6_10 d_A1_1_1_4_8_B2_2_2_6_10 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.4.8_B2.5.10` (`d = 9`, core `[4, 8]` / `[5, 10]`). -/
def triple_A1_1_1_4_8_B2_5_10 : HGM.Triple :=
  mkCycTriple [4, 8] [5, 10] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_4_8_B2_5_10 : Fin 9 → ℤ := ![2, 4, 7, 8, 8, 8, 8, 8, 7]
private def S_A1_1_1_4_8_B2_5_10 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -2, -1, -52, 13, -58, 19, -136, -65], ![0, 1, -10, 75, -156, 101, -146, 257, 64], ![0, 0, 6, -108, 210, -168, 230, -452, -33], ![0, 0, 0, 70, -292, 186, -360, 570, -32], ![0, 0, 0, 0, 183, -194, 385, -700, 95], ![0, 0, 0, 0, 0, 119, -394, 691, -160], ![0, 0, 0, 0, 0, 0, 236, -632, 191], ![0, 0, 0, 0, 0, 0, 0, 372, -192], ![0, 0, 0, 0, 0, 0, 0, 0, 127]]
private def d_A1_1_1_4_8_B2_5_10 : Fin 9 → ℤ := ![2, -6, -210, -12810, -87108, -28084, -109740, -236220, -20320]
private def QM_A1_1_1_4_8_B2_5_10 : List ℤ := [-1, -1]
private def RM_A1_1_1_4_8_B2_5_10 : List ℤ := [1, 0, 0, 0, 0, -1]
private def NH_A1_1_1_4_8_B2_5_10 : List ℤ := [1, -1, 2, -2, 3, -3, 4, -4]
private def c_A1_1_1_4_8_B2_5_10 : List ℤ := [1, 0, 1, 0, 1, 0, 1, 0]

theorem cert_A1_1_1_4_8_B2_5_10 :
    (triple_A1_1_1_4_8_B2_5_10.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_4_8_B2_5_10.modelComplexBasis triple_A1_1_1_4_8_B2_5_10.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_8_B2_5_10.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_4_8_B2_5_10 (cycProdZ [4, 8]) (cycProdZ [5, 10])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_4_8_B2_5_10 10 := by
  have h := separator_cert_finite (m := 8) [4, 8] [5, 10] 10
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_4_8_B2_5_10 RM_A1_1_1_4_8_B2_5_10 NH_A1_1_1_4_8_B2_5_10 c_A1_1_1_4_8_B2_5_10 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_4_8_B2_5_10 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_4_8_B2_5_10 d_A1_1_1_4_8_B2_5_10 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.4.8_B2.3.9` (`d = 9`, core `[4, 8]` / `[3, 9]`). -/
def triple_A1_1_1_4_8_B2_3_9 : HGM.Triple :=
  mkCycTriple [4, 8] [3, 9] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_4_8_B2_3_9 : Fin 9 → ℤ := ![2, 5, 12, 20, 28, 36, 44, 52, 59]
private def S_A1_1_1_4_8_B2_3_9 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -5, -1, -37, 19, -155, 73, -1211, -283], ![0, 2, -50, 86, -158, 422, -518, 3506, 507], ![0, 0, 21, -103, 301, -685, 1115, -6225, -251], ![0, 0, 0, 44, -332, 828, -1644, 8708, -293], ![0, 0, 0, 0, 135, -735, 1885, -10295, 933], ![0, 0, 0, 0, 0, 290, -1618, 10326, -1477], ![0, 0, 0, 0, 0, 0, 623, -8141, 1733], ![0, 0, 0, 0, 0, 0, 0, 3080, -1509], ![0, 0, 0, 0, 0, 0, 0, 0, 613]]
private def d_A1_1_1_4_8_B2_3_9 : Fin 9 → ℤ := ![2, -42, -4620, -5940, -54810, -180670, -822360, -16992360, -529632]
private def QM_A1_1_1_4_8_B2_3_9 : List ℤ := [-1, -2, -2, -2, -2, -2, -2, -2, -2, -1]
private def RM_A1_1_1_4_8_B2_3_9 : List ℤ := [1, -2, 2, -1]
private def NH_A1_1_1_4_8_B2_3_9 : List ℤ := [5, -1, 6, -2, 7, -3, 8, -4]
private def c_A1_1_1_4_8_B2_3_9 : List ℤ := [5, 9, 14, 18, 23, 27, 32, 36, 32, 27, 23, 18, 14, 9, 5, 0]

theorem cert_A1_1_1_4_8_B2_3_9 :
    (triple_A1_1_1_4_8_B2_3_9.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_4_8_B2_3_9.modelComplexBasis triple_A1_1_1_4_8_B2_3_9.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_8_B2_3_9.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_4_8_B2_3_9 (cycProdZ [4, 8]) (cycProdZ [3, 9])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_4_8_B2_3_9 18 := by
  have h := separator_cert_finite (m := 8) [4, 8] [3, 9] 18
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_4_8_B2_3_9 RM_A1_1_1_4_8_B2_3_9 NH_A1_1_1_4_8_B2_3_9 c_A1_1_1_4_8_B2_3_9 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_4_8_B2_3_9 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_4_8_B2_3_9 d_A1_1_1_4_8_B2_3_9 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.3.8_B2.2.2.14` (`d = 9`, core `[3, 8]` / `[14]`). -/
def triple_A1_1_1_3_8_B2_2_2_14 : HGM.Triple :=
  mkCycTriple [3, 8] [14] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_3_8_B2_2_2_14_dual : Fin 9 → ℤ := ![2, 4, 8, 13, 19, 24, 29, 36, 45]
private def S_A1_1_1_3_8_B2_2_2_14_dual : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -2, 0, -1, -4, -48, 261, -7, -6], ![0, 1, -2, 2, -1, 76, -741, 542, 13], ![0, 0, 1, -4, 14, -41, 673, -1506, 10], ![0, 0, 0, 2, -34, 54, -410, 1365, -48], ![0, 0, 0, 0, 18, -114, 627, -839, 39], ![0, 0, 0, 0, 0, 66, -879, 1278, -19], ![0, 0, 0, 0, 0, 0, 399, -1778, 42], ![0, 0, 0, 0, 0, 0, 0, 805, -64], ![0, 0, 0, 0, 0, 0, 0, 0, 29]]
private def d_A1_1_1_3_8_B2_2_2_14_dual : Fin 9 → ℤ := ![2, -6, -6, -18, -1386, -8778, -183540, -747040, -928]
private def QP_A1_1_1_3_8_B2_2_2_14_dual : List ℤ := [1, 2, 3, 5, 6, 7, 9, 10, 12, 15, 17, 20, 23, 25, 28, 31, 34, 38, 42, 46, 50, 54, 58, 62, 64, 66, 68, 68, 70, 72, 72, 74, 74, 72, 72, 70, 68, 68, 66, 64, 62, 58, 54, 50, 46, 42, 38, 34, 31, 28, 25, 23, 20, 17, 15, 12, 10, 9, 7, 6, 5, 3, 2, 1]
private def R_A1_1_1_3_8_B2_2_2_14_dual : List ℤ := [1, 0, 9, 8, 9, 16, 17, 24, 33, 40, 49, 56, 65, 72, 81, 96, 105, 120, 137, 144, 161, 176, 185, 208, 222, 240, 238, 256, 270, 272, 286, 288, 286, 288, 286, 288, 286, 288, 286, 272, 270, 256, 238, 240, 222, 208, 206, 176, 161, 144, 137, 120, 105, 96, 81, 72, 65, 56, 49, 40, 33, 24, 17, 16, 9, 8, 9, 0, 1, 0, -7]

theorem cert_A1_1_1_3_8_B2_2_2_14 :
    (triple_A1_1_1_3_8_B2_2_2_14.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_3_8_B2_2_2_14.modelComplexBasis triple_A1_1_1_3_8_B2_2_2_14.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_8_B2_2_2_14.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_3_8_B2_2_2_14 (cycProdZ [3, 8]) (cycProdZ [14])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdInf triple_A1_1_1_3_8_B2_2_2_14 := by
  have hdual := separator_cert_infinite (m := 8) [7] [6, 8] 24
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    QP_A1_1_1_3_8_B2_2_2_14_dual R_A1_1_1_3_8_B2_2_2_14_dual (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
    q_A1_1_1_3_8_B2_2_2_14_dual (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_3_8_B2_2_2_14_dual d_A1_1_1_3_8_B2_2_2_14_dual (by decide +kernel)
  have htr := dual_transfer_cyc [3, 8] [14] [7] [6, 8] 9
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have hδ : 2 < |(mkCycTriple [7] [6, 8] 9 (by decide) (by decide) (by decide) (by decide) (by decide)).traceDifference| := by
    let T2 := mkCycTriple [7] [6, 8] 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hΔ := mkCycTriple_delta_eq_polyOfList [7] [6, 8] 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hN := mkCycTriple_negF_eq_polyOfList [7] [6, 8] 9 (by decide) (by decide) (by decide) (by decide) (by decide) ⟨4, rfl⟩ (by decide)
    have hΔv : (polyOfVec (vecOfList (mkDeltaList [6, 8] 9) 10)).map (Int.castRingHom ℝ) = T2.delta := by
      rw [polyOfVec_vecOfList (by decide)]; exact hΔ
    have hNv : (polyOfVec (vecOfList (mkNegFList [7] 9) 10)).map (Int.castRingHom ℝ) = -(T2.f.comp (-Polynomial.X)) := by
      rw [polyOfVec_vecOfList (by decide)]; exact hN
    have hq1 := orbit_moments_eq T2 ⟨4, rfl⟩ rfl _ _ q_A1_1_1_3_8_B2_2_2_14_dual hΔv hNv (by decide)
      (checkMomentRec_sound (by decide +kernel)) 1 (by decide)
    change 2 < |T2.traceDifference|
    rw [← HGM.Lorentzian.orthogonalForm_e_X_e T2 ⟨4, rfl⟩]
    have hq1' : T2.orthogonalForm T2.e (T2.system.X T2.e) = (q_A1_1_1_3_8_B2_2_2_14_dual ⟨1, by decide⟩ : ℝ) := by
      simpa using hq1
    rw [hq1']; norm_num [q_A1_1_1_3_8_B2_2_2_14_dual]
  have hfree := dual_transfer_cyc_free_infinite [3, 8] [14] [7] [6, 8] 9
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) ⟨hdual.2.2.1, hdual.2.2.2.1⟩
  exact ⟨⟨htr.1 hdual.1, htr.2.1 hδ, htr.2.2 hdual.2.2.2.2.2⟩, hfree⟩

/-- Canonical triple for `A1.1.1.7_B2.2.2.4.10` (`d = 9`, core `[7]` / `[4, 10]`). -/
def triple_A1_1_1_7_B2_2_2_4_10 : HGM.Triple :=
  mkCycTriple [7] [4, 10] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_7_B2_2_2_4_10 : Fin 9 → ℤ := ![2, 4, 7, 8, 9, 13, 19, 24, 29]
private def S_A1_1_1_7_B2_2_2_4_10 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -2, -1, -52, 83, 47, -97, -169, 3], ![0, 1, -10, 75, -264, 84, 273, 262, -14], ![0, 0, 6, -108, 285, -475, 38, -91, 17], ![0, 0, 0, 70, -344, 524, -850, 204, -8], ![0, 0, 0, 0, 183, -693, 1050, -436, 12], ![0, 0, 0, 0, 0, 380, -1429, 469, -23], ![0, 0, 0, 0, 0, 0, 777, -698, 26], ![0, 0, 0, 0, 0, 0, 0, 391, -37], ![0, 0, 0, 0, 0, 0, 0, 0, 20]]
private def d_A1_1_1_7_B2_2_2_4_10 : Fin 9 → ℤ := ![2, -6, -210, -12810, -69540, -295260, -1215228, -250240, -640]
private def QP_A1_1_1_7_B2_2_2_4_10 : List ℤ := [1, 2, 2, 2, 3, 5, 6, 6, 7, 9, 11, 12, 13, 15, 17, 19, 21, 23, 25, 27, 27, 27, 29, 31, 31, 29, 29, 31, 31, 29, 27, 27, 27, 25, 23, 21, 19, 17, 15, 13, 12, 11, 9, 7, 6, 6, 5, 3, 2, 2, 2, 1]
private def R_A1_1_1_7_B2_2_2_4_10 : List ℤ := [1, 0, 1, 0, 9, 8, 9, 16, 17, 24, 25, 32, 41, 40, 49, 56, 65, 72, 73, 88, 94, 104, 110, 120, 110, 120, 126, 120, 126, 120, 126, 120, 110, 120, 110, 104, 94, 88, 94, 72, 65, 56, 49, 40, 41, 32, 25, 24, 17, 16, 9, 8, 9, 0, 1, 0, 1, 0, -7]

theorem cert_A1_1_1_7_B2_2_2_4_10 :
    (triple_A1_1_1_7_B2_2_2_4_10.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_7_B2_2_2_4_10.modelComplexBasis triple_A1_1_1_7_B2_2_2_4_10.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_7_B2_2_2_4_10.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_7_B2_2_2_4_10 (cycProdZ [7]) (cycProdZ [4, 10])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdInf triple_A1_1_1_7_B2_2_2_4_10 := by
  have h := separator_cert_infinite (m := 8) [7] [4, 10] 20
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    QP_A1_1_1_7_B2_2_2_4_10 R_A1_1_1_7_B2_2_2_4_10 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_7_B2_2_2_4_10 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_7_B2_2_2_4_10 d_A1_1_1_7_B2_2_2_4_10 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- Canonical triple for `A1.1.1.7_B2.3.9` (`d = 9`, core `[7]` / `[3, 9]`). -/
def triple_A1_1_1_7_B2_3_9 : HGM.Triple :=
  mkCycTriple [7] [3, 9] 9 (by decide) (by decide) (by decide) (by decide) (by decide)

private def q_A1_1_1_7_B2_3_9 : Fin 9 → ℤ := ![2, 4, 7, 8, 8, 8, 8, 9, 12]
private def S_A1_1_1_7_B2_3_9 : Matrix (Fin 9) (Fin 9) ℤ := ![![1, -2, -1, -52, 13, -58, 19, 88, 53], ![0, 1, -10, 75, -156, 101, -146, -97, -69], ![0, 0, 6, -108, 210, -168, 230, -240, 61], ![0, 0, 0, 70, -292, 186, -360, 470, -125], ![0, 0, 0, 0, 183, -194, 385, -860, 141], ![0, 0, 0, 0, 0, 119, -394, 957, -205], ![0, 0, 0, 0, 0, 0, 236, -1028, 197], ![0, 0, 0, 0, 0, 0, 0, 620, -213], ![0, 0, 0, 0, 0, 0, 0, 0, 133]]
private def d_A1_1_1_7_B2_3_9 : Fin 9 → ℤ := ![2, -6, -210, -12810, -87108, -28084, -109740, -742140, -28728]
private def QM_A1_1_1_7_B2_3_9 : List ℤ := [-1, -2, -2, -2, -2, -2, -2, -2, -2, -1]
private def RM_A1_1_1_7_B2_3_9 : List ℤ := [1, -2, 2, -1]
private def NH_A1_1_1_7_B2_3_9 : List ℤ := [2, -4, 6, -8, 10, -12, 14, -7]
private def c_A1_1_1_7_B2_3_9 : List ℤ := [2, 0, 2, 0, 2, 0, 2, 9, 2, 0, 2, 0, 2, 0, 2, 0]

theorem cert_A1_1_1_7_B2_3_9 :
    (triple_A1_1_1_7_B2_3_9.Lorentzian ∧
    HGM.Zariski.linearClosure triple_A1_1_1_7_B2_3_9.modelComplexBasis triple_A1_1_1_7_B2_3_9.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_7_B2_3_9.complexQ ∧
    HGM.CompanionCoordinates.Thin triple_A1_1_1_7_B2_3_9 (cycProdZ [7]) (cycProdZ [3, 9])
      (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
    FreeProdFinite triple_A1_1_1_7_B2_3_9 18 := by
  have h := separator_cert_finite (m := 8) [7] [3, 9] 18
    (by decide) ⟨4, rfl⟩ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    QM_A1_1_1_7_B2_3_9 RM_A1_1_1_7_B2_3_9 NH_A1_1_1_7_B2_3_9 c_A1_1_1_7_B2_3_9 (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide)
    q_A1_1_1_7_B2_3_9 (by decide) (by decide +kernel) (by decide)
    S_A1_1_1_7_B2_3_9 d_A1_1_1_7_B2_3_9 (by decide +kernel)
  exact ⟨⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩

/-- **Corollary 4.7 (All 49 low-degree canonical light-cone separator classes)**:
Every one of the 45 primary low-degree separator classes plus the 4 graph-overlap classes
(`A1.1.1.10_B2.6.12`, `A1.1.1.18_B2.30`, `A1.1.1.18_B2.24`, `A1.1.1.18_B2.20`) is unconditionally Lorentzian, Zariski dense,
thin, and realizes a projective free product `ℤ/2ℤ * ℤ/Mℤ` or `ℤ/2ℤ * ℤ`. -/
theorem separator_49_thin :
    ((triple_A1_1_1_6_B2_12.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_6_B2_12.modelComplexBasis triple_A1_1_1_6_B2_12.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_6_B2_12.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_6_B2_12 (cycProdZ [6]) (cycProdZ [12])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_6_B2_12 12) ∧
    ((triple_A1_1_1_6_B2_10.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_6_B2_10.modelComplexBasis triple_A1_1_1_6_B2_10.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_6_B2_10.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_6_B2_10 (cycProdZ [6]) (cycProdZ [10])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_6_B2_10 5) ∧
    ((triple_A1_1_1_6_B2_8.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_6_B2_8.modelComplexBasis triple_A1_1_1_6_B2_8.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_6_B2_8.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_6_B2_8 (cycProdZ [6]) (cycProdZ [8])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_6_B2_8 8) ∧
    ((triple_A1_1_1_4_B2_8.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_4_B2_8.modelComplexBasis triple_A1_1_1_4_B2_8.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_B2_8.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_4_B2_8 (cycProdZ [4]) (cycProdZ [8])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_4_B2_8 8) ∧
    ((triple_A1_1_1_4_B2_3_6.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_4_B2_3_6.modelComplexBasis triple_A1_1_1_4_B2_3_6.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_B2_3_6.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_4_B2_3_6 (cycProdZ [4]) (cycProdZ [3, 6])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_4_B2_3_6 6) ∧
    ((triple_A1_1_1_4_B2_2_2_6.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_4_B2_2_2_6.modelComplexBasis triple_A1_1_1_4_B2_2_2_6.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_B2_2_2_6.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_4_B2_2_2_6 (cycProdZ [4]) (cycProdZ [6])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdInf triple_A1_1_1_4_B2_2_2_6) ∧
    ((triple_A1_1_1_4_B2_5.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_4_B2_5.modelComplexBasis triple_A1_1_1_4_B2_5.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_B2_5.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_4_B2_5 (cycProdZ [4]) (cycProdZ [5])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_4_B2_5 10) ∧
    ((triple_A1_1_1_3_B2_2_2_6.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_3_B2_2_2_6.modelComplexBasis triple_A1_1_1_3_B2_2_2_6.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_B2_2_2_6.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_3_B2_2_2_6 (cycProdZ [3]) (cycProdZ [6])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdInf triple_A1_1_1_3_B2_2_2_6) ∧
    ((triple_A1_1_1_3_B2_5.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_3_B2_5.modelComplexBasis triple_A1_1_1_3_B2_5.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_B2_5.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_3_B2_5 (cycProdZ [3]) (cycProdZ [5])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_3_B2_5 10) ∧
    ((triple_A1_1_1_10_B2_18.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_10_B2_18.modelComplexBasis triple_A1_1_1_10_B2_18.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_10_B2_18.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_10_B2_18 (cycProdZ [10]) (cycProdZ [18])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_10_B2_18 9) ∧
    ((triple_A1_1_1_10_B2_14.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_10_B2_14.modelComplexBasis triple_A1_1_1_10_B2_14.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_10_B2_14.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_10_B2_14 (cycProdZ [10]) (cycProdZ [14])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_10_B2_14 7) ∧
    ((triple_A1_1_1_10_B2_6_12.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_10_B2_6_12.modelComplexBasis triple_A1_1_1_10_B2_6_12.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_10_B2_6_12.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_10_B2_6_12 (cycProdZ [10]) (cycProdZ [6, 12])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_10_B2_6_12 12) ∧
    ((triple_A1_1_1_10_B2_4_12.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_10_B2_4_12.modelComplexBasis triple_A1_1_1_10_B2_4_12.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_10_B2_4_12.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_10_B2_4_12 (cycProdZ [10]) (cycProdZ [4, 12])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_10_B2_4_12 12) ∧
    ((triple_A1_1_1_8_B2_4_12.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_8_B2_4_12.modelComplexBasis triple_A1_1_1_8_B2_4_12.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_8_B2_4_12.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_8_B2_4_12 (cycProdZ [8]) (cycProdZ [4, 12])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_8_B2_4_12 12) ∧
    ((triple_A1_1_1_8_B2_3_12.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_8_B2_3_12.modelComplexBasis triple_A1_1_1_8_B2_3_12.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_8_B2_3_12.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_8_B2_3_12 (cycProdZ [8]) (cycProdZ [3, 12])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_8_B2_3_12 12) ∧
    ((triple_A1_1_1_8_B2_2_2_10.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_8_B2_2_2_10.modelComplexBasis triple_A1_1_1_8_B2_2_2_10.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_8_B2_2_2_10.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_8_B2_2_2_10 (cycProdZ [8]) (cycProdZ [10])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdInf triple_A1_1_1_8_B2_2_2_10) ∧
    ((triple_A1_1_1_8_B2_9.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_8_B2_9.modelComplexBasis triple_A1_1_1_8_B2_9.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_8_B2_9.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_8_B2_9 (cycProdZ [8]) (cycProdZ [9])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_8_B2_9 18) ∧
    ((triple_A1_1_1_4_6_B2_9.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_4_6_B2_9.modelComplexBasis triple_A1_1_1_4_6_B2_9.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_6_B2_9.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_4_6_B2_9 (cycProdZ [4, 6]) (cycProdZ [9])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_4_6_B2_9 18) ∧
    ((triple_A1_1_1_3_6_B2_2_2_10.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_3_6_B2_2_2_10.modelComplexBasis triple_A1_1_1_3_6_B2_2_2_10.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_6_B2_2_2_10.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_3_6_B2_2_2_10 (cycProdZ [3, 6]) (cycProdZ [10])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdInf triple_A1_1_1_3_6_B2_2_2_10) ∧
    ((triple_A1_1_1_3_6_B2_9.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_3_6_B2_9.modelComplexBasis triple_A1_1_1_3_6_B2_9.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_6_B2_9.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_3_6_B2_9 (cycProdZ [3, 6]) (cycProdZ [9])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_3_6_B2_9 18) ∧
    ((triple_A1_1_1_3_6_B2_4_8.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_3_6_B2_4_8.modelComplexBasis triple_A1_1_1_3_6_B2_4_8.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_6_B2_4_8.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_3_6_B2_4_8 (cycProdZ [3, 6]) (cycProdZ [4, 8])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_3_6_B2_4_8 8) ∧
    ((triple_A1_1_1_3_6_B2_7.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_3_6_B2_7.modelComplexBasis triple_A1_1_1_3_6_B2_7.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_6_B2_7.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_3_6_B2_7 (cycProdZ [3, 6]) (cycProdZ [7])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_3_6_B2_7 14) ∧
    ((triple_A1_1_1_5_B2_7.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_5_B2_7.modelComplexBasis triple_A1_1_1_5_B2_7.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_5_B2_7.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_5_B2_7 (cycProdZ [5]) (cycProdZ [7])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_5_B2_7 14) ∧
    ((triple_A1_1_1_5_B2_2_2_4_6.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_5_B2_2_2_4_6.modelComplexBasis triple_A1_1_1_5_B2_2_2_4_6.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_5_B2_2_2_4_6.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_5_B2_2_2_4_6 (cycProdZ [5]) (cycProdZ [4, 6])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdInf triple_A1_1_1_5_B2_2_2_4_6) ∧
    ((triple_A1_1_1_3_4_B2_7.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_3_4_B2_7.modelComplexBasis triple_A1_1_1_3_4_B2_7.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_4_B2_7.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_3_4_B2_7 (cycProdZ [3, 4]) (cycProdZ [7])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_3_4_B2_7 14) ∧
    ((triple_A1_1_1_18_B2_30.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_18_B2_30.modelComplexBasis triple_A1_1_1_18_B2_30.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_18_B2_30.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_18_B2_30 (cycProdZ [18]) (cycProdZ [30])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_18_B2_30 15) ∧
    ((triple_A1_1_1_18_B2_24.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_18_B2_24.modelComplexBasis triple_A1_1_1_18_B2_24.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_18_B2_24.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_18_B2_24 (cycProdZ [18]) (cycProdZ [24])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_18_B2_24 24) ∧
    ((triple_A1_1_1_18_B2_20.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_18_B2_20.modelComplexBasis triple_A1_1_1_18_B2_20.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_18_B2_20.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_18_B2_20 (cycProdZ [18]) (cycProdZ [20])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_18_B2_20 20) ∧
    ((triple_A1_1_1_14_B2_24.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_14_B2_24.modelComplexBasis triple_A1_1_1_14_B2_24.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_14_B2_24.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_14_B2_24 (cycProdZ [14]) (cycProdZ [24])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_14_B2_24 24) ∧
    ((triple_A1_1_1_14_B2_20.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_14_B2_20.modelComplexBasis triple_A1_1_1_14_B2_20.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_14_B2_20.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_14_B2_20 (cycProdZ [14]) (cycProdZ [20])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_14_B2_20 20) ∧
    ((triple_A1_1_1_14_B2_6_18.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_14_B2_6_18.modelComplexBasis triple_A1_1_1_14_B2_6_18.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_14_B2_6_18.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_14_B2_6_18 (cycProdZ [14]) (cycProdZ [6, 18])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_14_B2_6_18 9) ∧
    ((triple_A1_1_1_14_B2_16.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_14_B2_16.modelComplexBasis triple_A1_1_1_14_B2_16.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_14_B2_16.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_14_B2_16 (cycProdZ [14]) (cycProdZ [16])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_14_B2_16 16) ∧
    ((triple_A1_1_1_14_B2_15.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_14_B2_15.modelComplexBasis triple_A1_1_1_14_B2_15.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_14_B2_15.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_14_B2_15 (cycProdZ [14]) (cycProdZ [15])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_14_B2_15 30) ∧
    ((triple_A1_1_1_6_12_B2_20.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_6_12_B2_20.modelComplexBasis triple_A1_1_1_6_12_B2_20.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_6_12_B2_20.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_6_12_B2_20 (cycProdZ [6, 12]) (cycProdZ [20])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_6_12_B2_20 20) ∧
    ((triple_A1_1_1_6_12_B2_15.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_6_12_B2_15.modelComplexBasis triple_A1_1_1_6_12_B2_15.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_6_12_B2_15.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_6_12_B2_15 (cycProdZ [6, 12]) (cycProdZ [15])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_6_12_B2_15 30) ∧
    ((triple_A1_1_1_4_12_B2_16.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_4_12_B2_16.modelComplexBasis triple_A1_1_1_4_12_B2_16.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_12_B2_16.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_4_12_B2_16 (cycProdZ [4, 12]) (cycProdZ [16])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_4_12_B2_16 16) ∧
    ((triple_A1_1_1_4_12_B2_2_2_14.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_4_12_B2_2_2_14.modelComplexBasis triple_A1_1_1_4_12_B2_2_2_14.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_12_B2_2_2_14.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_4_12_B2_2_2_14 (cycProdZ [4, 12]) (cycProdZ [14])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdInf triple_A1_1_1_4_12_B2_2_2_14) ∧
    ((triple_A1_1_1_3_12_B2_2_2_18.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_3_12_B2_2_2_18.modelComplexBasis triple_A1_1_1_3_12_B2_2_2_18.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_12_B2_2_2_18.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_3_12_B2_2_2_18 (cycProdZ [3, 12]) (cycProdZ [18])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdInf triple_A1_1_1_3_12_B2_2_2_18) ∧
    ((triple_A1_1_1_3_12_B2_2_2_14.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_3_12_B2_2_2_14.modelComplexBasis triple_A1_1_1_3_12_B2_2_2_14.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_12_B2_2_2_14.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_3_12_B2_2_2_14 (cycProdZ [3, 12]) (cycProdZ [14])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdInf triple_A1_1_1_3_12_B2_2_2_14) ∧
    ((triple_A1_1_1_6_10_B2_15.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_6_10_B2_15.modelComplexBasis triple_A1_1_1_6_10_B2_15.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_6_10_B2_15.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_6_10_B2_15 (cycProdZ [6, 10]) (cycProdZ [15])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_6_10_B2_15 30) ∧
    ((triple_A1_1_1_9_B2_2_2_14.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_9_B2_2_2_14.modelComplexBasis triple_A1_1_1_9_B2_2_2_14.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_9_B2_2_2_14.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_9_B2_2_2_14 (cycProdZ [9]) (cycProdZ [14])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdInf triple_A1_1_1_9_B2_2_2_14) ∧
    ((triple_A1_1_1_9_B2_2_2_6_10.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_9_B2_2_2_6_10.modelComplexBasis triple_A1_1_1_9_B2_2_2_6_10.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_9_B2_2_2_6_10.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_9_B2_2_2_6_10 (cycProdZ [9]) (cycProdZ [6, 10])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdInf triple_A1_1_1_9_B2_2_2_6_10) ∧
    ((triple_A1_1_1_4_8_B2_2_2_14.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_4_8_B2_2_2_14.modelComplexBasis triple_A1_1_1_4_8_B2_2_2_14.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_8_B2_2_2_14.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_4_8_B2_2_2_14 (cycProdZ [4, 8]) (cycProdZ [14])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdInf triple_A1_1_1_4_8_B2_2_2_14) ∧
    ((triple_A1_1_1_4_8_B2_2_2_6_10.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_4_8_B2_2_2_6_10.modelComplexBasis triple_A1_1_1_4_8_B2_2_2_6_10.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_8_B2_2_2_6_10.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_4_8_B2_2_2_6_10 (cycProdZ [4, 8]) (cycProdZ [6, 10])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdInf triple_A1_1_1_4_8_B2_2_2_6_10) ∧
    ((triple_A1_1_1_4_8_B2_5_10.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_4_8_B2_5_10.modelComplexBasis triple_A1_1_1_4_8_B2_5_10.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_8_B2_5_10.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_4_8_B2_5_10 (cycProdZ [4, 8]) (cycProdZ [5, 10])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_4_8_B2_5_10 10) ∧
    ((triple_A1_1_1_4_8_B2_3_9.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_4_8_B2_3_9.modelComplexBasis triple_A1_1_1_4_8_B2_3_9.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_4_8_B2_3_9.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_4_8_B2_3_9 (cycProdZ [4, 8]) (cycProdZ [3, 9])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_4_8_B2_3_9 18) ∧
    ((triple_A1_1_1_3_8_B2_2_2_14.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_3_8_B2_2_2_14.modelComplexBasis triple_A1_1_1_3_8_B2_2_2_14.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_3_8_B2_2_2_14.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_3_8_B2_2_2_14 (cycProdZ [3, 8]) (cycProdZ [14])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdInf triple_A1_1_1_3_8_B2_2_2_14) ∧
    ((triple_A1_1_1_7_B2_2_2_4_10.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_7_B2_2_2_4_10.modelComplexBasis triple_A1_1_1_7_B2_2_2_4_10.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_7_B2_2_2_4_10.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_7_B2_2_2_4_10 (cycProdZ [7]) (cycProdZ [4, 10])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdInf triple_A1_1_1_7_B2_2_2_4_10) ∧
    ((triple_A1_1_1_7_B2_3_9.Lorentzian ∧
      HGM.Zariski.linearClosure triple_A1_1_1_7_B2_3_9.modelComplexBasis triple_A1_1_1_7_B2_3_9.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup triple_A1_1_1_7_B2_3_9.complexQ ∧
      HGM.CompanionCoordinates.Thin triple_A1_1_1_7_B2_3_9 (cycProdZ [7]) (cycProdZ [3, 9])
        (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _)) ∧
      FreeProdFinite triple_A1_1_1_7_B2_3_9 18) :=
  ⟨cert_A1_1_1_6_B2_12, cert_A1_1_1_6_B2_10, cert_A1_1_1_6_B2_8, cert_A1_1_1_4_B2_8, cert_A1_1_1_4_B2_3_6, cert_A1_1_1_4_B2_2_2_6, cert_A1_1_1_4_B2_5, cert_A1_1_1_3_B2_2_2_6, cert_A1_1_1_3_B2_5, cert_A1_1_1_10_B2_18, cert_A1_1_1_10_B2_14, cert_A1_1_1_10_B2_6_12, cert_A1_1_1_10_B2_4_12, cert_A1_1_1_8_B2_4_12, cert_A1_1_1_8_B2_3_12, cert_A1_1_1_8_B2_2_2_10, cert_A1_1_1_8_B2_9, cert_A1_1_1_4_6_B2_9, cert_A1_1_1_3_6_B2_2_2_10, cert_A1_1_1_3_6_B2_9, cert_A1_1_1_3_6_B2_4_8, cert_A1_1_1_3_6_B2_7, cert_A1_1_1_5_B2_7, cert_A1_1_1_5_B2_2_2_4_6, cert_A1_1_1_3_4_B2_7, cert_A1_1_1_18_B2_30, cert_A1_1_1_18_B2_24, cert_A1_1_1_18_B2_20, cert_A1_1_1_14_B2_24, cert_A1_1_1_14_B2_20, cert_A1_1_1_14_B2_6_18, cert_A1_1_1_14_B2_16, cert_A1_1_1_14_B2_15, cert_A1_1_1_6_12_B2_20, cert_A1_1_1_6_12_B2_15, cert_A1_1_1_4_12_B2_16, cert_A1_1_1_4_12_B2_2_2_14, cert_A1_1_1_3_12_B2_2_2_18, cert_A1_1_1_3_12_B2_2_2_14, cert_A1_1_1_6_10_B2_15, cert_A1_1_1_9_B2_2_2_14, cert_A1_1_1_9_B2_2_2_6_10, cert_A1_1_1_4_8_B2_2_2_14, cert_A1_1_1_4_8_B2_2_2_6_10, cert_A1_1_1_4_8_B2_5_10, cert_A1_1_1_4_8_B2_3_9, cert_A1_1_1_3_8_B2_2_2_14, cert_A1_1_1_7_B2_2_2_4_10, cert_A1_1_1_7_B2_3_9⟩

end HGM.Lorentzian.SeparatorCases
