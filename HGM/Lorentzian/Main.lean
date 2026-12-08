import HGM.Lorentzian.Classification.PolynomialModel
import HGM.Lorentzian.Classification.Families
import HGM.Lorentzian.IntrinsicADE.ModelCoxeterStar
import HGM.Lorentzian.RationalCore.SignedCycle
import HGM.Lorentzian.Separators.SeparatingHyperplanes
import HGM.Lorentzian.CuspData.LowRankWalls
import HGM.Lorentzian.CuspData.LowRankStars
import HGM.Lorentzian.Congruence.M2ThreeFive
import HGM.Lorentzian.Vertical.OrbitBridge
import HGM.Lorentzian.Classification.CyclotomicTable
import HGM.Lorentzian.Classification.Basic
import HGM.Lorentzian.UniversalADE.Basic
import HGM.Lorentzian.UniversalADE.Cases
import HGM.Lorentzian.Separators.SeparatorCert
import HGM.Lorentzian.Separators.SeparatorCases
import HGM.Lorentzian.CuspData.CuspReflection
import HGM.Lorentzian.CuspData.CuspReflectionData
import HGM.Lorentzian.Congruence.CongruenceBarrier
import HGM.Lorentzian.Polyhedral.Barrier
import HGM.Lorentzian.Poincare.Barrier
import HGM.Lorentzian.Classification.McKeeSmyth
import HGM.Lorentzian.Classification.Bridge
import HGM.Lorentzian.UniversalADE.UniformADEEngineData
import HGM.Lorentzian.UniversalADE.UniformGenericEngine
import HGM.Lorentzian.UniversalADE.UniformADEEngine
import HGM.Lorentzian.Classification.InventoryDispatch

/-!
# Part II Top-Level Facade: Theorem D (`theorem_D_universal`, `theorem_D_complete_lorentzian`) and Theorem E

This module is the top-level facade for Part II
(*Lorentzian Hypergeometric Monodromy Groups*, §§7–11, Appendix A):

- **Universal Theorem D (`theorem_D_universal`)**: universally quantified over every integral
  Lorentzian unit-circle hypergeometric triple `T : HGM.Triple` of dimension `T.d ≥ 5`,
  proving that `T` arises from an admissible finite-core McKee–Smyth origin (`ClassificationBridge`,
  discharging `McKeeSmythExhaustive` unconditionally via `HGM.Lorentzian.McKeeSmyth`), is Zariski
  dense in `O(Q)`, and is thin in `O(Q)(ℤ)`. Above the uniform escape threshold (`n ≥ 19`, or
  `n ≥ 11` for pure `A/D` cores) this is proved unconditionally by
  `UniformADEEngine.uniform_ade_universal`; below the threshold, every admissible origin in the
  382-origin residual box is dispatched via `InventoryDispatch.residual_origin_thin`
  (directly or by spectral duality with `|δ| ≥ 3`, with the specialized Poincaré polyhedron
  theorem proved in `HGM.Lorentzian.PoincarePolyhedron`, all 8 Theorem 11.7 degree-9
  polyhedral/DFA classes verified in `HGM.Lorentzian.PolyhedralCertificates`, and the
  `A1.1.1.3.5_B2.30` `D_2`-reduced Dirichlet polyhedron verified in
  `HGM.Lorentzian.PoincareCertificates`). Zero external literature hypotheses, zero external
  certificate hypotheses, and zero custom axioms.
- **Complete Classification Bundle (`theorem_D_complete_lorentzian`)**: bundles `theorem_D_universal`
  together with the supporting Part II classification results (387-class inventory, Proposition 7.6
  infinite seed-A family, uniform ADE escape & explicit stars, 49 canonical separator classes,
  cusp quotients & Cartan reflection paths, 4 congruence barriers, 8 degree-9 `U ⊕ A_7`
  polyhedral/automaton barriers, `A1.1.1.3.5_B2.30` Poincaré polyhedron proof, and all seven Table 1
  families).
- **Unconditional Seven-Family Theorem (`theorem_D_seven_families`)**: for every odd `n ≥ 5` and
  every admissible parameter `F : FMSParam` in the seven named families `M_1, M_2, M_3, N_1, N_2,
  N_3, N_4` of Table 1 (with no exceptions), the monodromy group `Γ_F` is Lorentzian, Zariski
  dense in `O(Q)`, and thin.
- **Unconditional Theorem E (`theorem_E_eight_families`)**: all 8 infinite free-product subfamilies
  of Table 2 realize projective free products `ℤ/2ℤ * ℤ` or `ℤ/2ℤ * ℤ/Mℤ` and are thin
  (re-exported from `HGM.Lorentzian.SeparatingHyperplanes`).
- **Low-rank seven-family exhaustion (`thin_low_rank`)** and **`M_2(3, 5)` obstruction lemma
  (`M2_3_5_thin_remark`)**.
-/

noncomputable section

open Polynomial HGM.PingPong

namespace HGM.Lorentzian

/-! ### 1. Exhaustion of the Seven Table 1 Families for Low Ranks `n ∈ {5, 7, 9}` -/

private lemma dvd_3 {k : ℕ} (hk1 : 1 ≤ k) (hk : k ∣ 3) : k = 1 ∨ k = 3 := by
  have := Nat.le_of_dvd (by decide) hk; interval_cases k <;> simp_all
private lemma dvd_4 {k : ℕ} (hk1 : 1 ≤ k) (hk : k ∣ 4) : k = 1 ∨ k = 2 ∨ k = 4 := by
  have := Nat.le_of_dvd (by decide) hk; interval_cases k <;> simp_all
private lemma dvd_5 {k : ℕ} (hk1 : 1 ≤ k) (hk : k ∣ 5) : k = 1 ∨ k = 5 := by
  have := Nat.le_of_dvd (by decide) hk; interval_cases k <;> simp_all
private lemma dvd_6 {k : ℕ} (hk1 : 1 ≤ k) (hk : k ∣ 6) : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6 := by
  have := Nat.le_of_dvd (by decide) hk; interval_cases k <;> simp_all
private lemma dvd_7 {k : ℕ} (hk1 : 1 ≤ k) (hk : k ∣ 7) : k = 1 ∨ k = 7 := by
  have := Nat.le_of_dvd (by decide) hk; interval_cases k <;> simp_all
private lemma dvd_8 {k : ℕ} (hk1 : 1 ≤ k) (hk : k ∣ 8) : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 := by
  have := Nat.le_of_dvd (by decide) hk; interval_cases k <;> simp_all
private lemma dvd_9 {k : ℕ} (hk1 : 1 ≤ k) (hk : k ∣ 9) : k = 1 ∨ k = 3 ∨ k = 9 := by
  have := Nat.le_of_dvd (by decide) hk; interval_cases k <;> simp_all

private theorem thin_low_rank_M1 {j n : ℕ} (h : (FMSParam.M1 j n).Admissible) (hn9 : n ≤ 9) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M1 j n).pInt (FMSParam.M1 j n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) :=
  corollary_5_3_low_rank_walls.1 h hn9

private theorem thin_low_rank_M2 {j n : ℕ} (h : (FMSParam.M2 j n).Admissible) (hn9 : n ≤ 9) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M2 j n).pInt (FMSParam.M2 j n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  by_cases h35 : j = 3 ∧ n = 5
  · rcases h35 with ⟨rfl, rfl⟩
    exact thin_M2_3_5 h
  · exact corollary_5_3_low_rank_walls.2.1 h hn9 h35

private theorem thin_low_rank_M3 {j n : ℕ} (h : (FMSParam.M3 j n).Admissible) (hn9 : n ≤ 9) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M3 j n).pInt (FMSParam.M3 j n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  by_cases hlt : j < n - 2
  · exact low_rank_separator_families.1 h hn9 hlt
  · have ⟨hn_odd, hn5, _, hj_le, _⟩ := h
    have hj_eq : j = n - 2 := by omega
    subst hj_eq
    obtain ⟨a, rfl⟩ := hn_odd
    have ha : a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases ha with rfl | rfl | rfl
    · exact low_rank_separator_families.2.1
    · exact proposition_5_6_low_rank_stars.1 h
    · exact proposition_5_6_low_rank_stars.2.1 h

private theorem thin_low_rank_N1 {j k n : ℕ} (h : (FMSParam.N1 j k n).Admissible) (hn9 : n ≤ 9) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N1 j k n).pInt (FMSParam.N1 j k n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  have ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
  obtain ⟨a, rfl⟩ := hn_odd
  have ha : a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases ha with rfl | rfl | rfl
  · -- `n = 5`: `k ∣ 5 → k ∈ {1, 5}`
    rcases dvd_5 hk1 hk_dvd with rfl | rfl
    · have hj : j = 1 := by omega
      subst hj; exact proposition_5_5_special_lattices.1 h
    · exact corollary_5_3_low_rank_walls.2.2.1 h hn9
  · -- `n = 7`: `k ∣ 7 → k ∈ {1, 7}`
    rcases dvd_7 hk1 hk_dvd with rfl | rfl
    · have hj : j = 1 := by omega
      subst hj; exact proposition_5_5_special_lattices.2.1 h
    · exact corollary_5_3_low_rank_walls.2.2.1 h hn9
  · -- `n = 9`: `k ∣ 9 → k ∈ {1, 3, 9}`
    rcases dvd_9 hk1 hk_dvd with rfl | rfl | rfl
    · have hj : j = 1 := by omega
      subst hj; exact proposition_5_5_special_lattices.2.2.1 h
    · have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj with rfl | rfl | rfl
      · have hM1 : (FMSParam.M1 3 9).Admissible := ⟨⟨4, rfl⟩, by decide, by decide, by decide, ⟨1, rfl⟩⟩
        obtain ⟨hp, hq⟩ := FMSParam.N1_1_3_9_eq_M1_3_9_dual
        exact (FMSParam.thin_iff_of_dual h hM1 rfl hp hq).mpr (thin_M1_3_9 hM1)
      · exfalso; exact absurd hcop (by decide)
      · obtain ⟨h', hp, hq⟩ := FMSParam.N1_symm h
        have hM1 : (FMSParam.M1 3 9).Admissible := ⟨⟨4, rfl⟩, by decide, by decide, by decide, ⟨1, rfl⟩⟩
        obtain ⟨hp2, hq2⟩ := FMSParam.N1_1_3_9_eq_M1_3_9_dual
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr
          ((FMSParam.thin_iff_of_dual h' hM1 rfl hp2 hq2).mpr (thin_M1_3_9 hM1))
    · exact corollary_5_3_low_rank_walls.2.2.1 h hn9

private theorem thin_N2_one_one {n : ℕ} (h : (FMSParam.N2 1 1 n).Admissible) (hn9 : n ≤ 9) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N2 1 1 n).pInt (FMSParam.N2 1 1 n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  have ⟨hn_odd, hn5, _, _, _, _, _⟩ := h
  have hN3 : (FMSParam.N3 1 1 n).Admissible := h
  have hℓ_ev : Even ((n - 1) / 1) := by
    rw [Nat.div_one]; obtain ⟨a, rfl⟩ := hn_odd; exact ⟨a, by omega⟩
  obtain ⟨hp_d, hq_d⟩ := FMSParam.N3_eq_N2_dual_of_even_ell h hℓ_ev
  have hM2_adm : (FMSParam.M2 ((n - 1) / 2) n).Admissible := by
    obtain ⟨a, rfl⟩ := hn_odd
    have ha : a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases ha with rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨hp_e, hq_e⟩ := FMSParam.N3_one_one_eq_M2_mid hn_odd hn5
  have hthin_M2 := thin_low_rank_M2 hM2_adm hn9
  have hthin_N3 := (FMSParam.thin_iff_of_eq hN3 hM2_adm rfl hp_e hq_e).mpr hthin_M2
  exact (FMSParam.thin_iff_of_dual hN3 h rfl hp_d hq_d).mp hthin_N3

private theorem thin_N2_half {n : ℕ} (h : (FMSParam.N2 1 ((n - 1) / 2) n).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N2 1 ((n - 1) / 2) n).pInt (FMSParam.N2 1 ((n - 1) / 2) n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  have ⟨hn_odd, hn5, _, _, _, _, _⟩ := h
  have hN3 : (FMSParam.N3 1 ((n - 1) / 2) n).Admissible := h
  have hℓ_ev : Even ((n - 1) / ((n - 1) / 2)) := by
    obtain ⟨a, rfl⟩ := hn_odd
    have h1 : (2 * a + 1 - 1) / ((2 * a + 1 - 1) / 2) = 2 := by
      have ha : 0 < a := by omega
      have h2a : 2 * a + 1 - 1 = 2 * a := by omega
      rw [h2a, Nat.mul_div_cancel_left a (by decide : 0 < 2), Nat.mul_div_cancel 2 ha]
    rw [h1]; exact ⟨1, rfl⟩
  obtain ⟨hp_d, hq_d⟩ := FMSParam.N3_eq_N2_dual_of_even_ell h hℓ_ev
  have hthin_N3 := (theorem_B_N3_half hn_odd hn5).2.2
  exact (FMSParam.thin_iff_of_dual hN3 h rfl hp_d hq_d).mp hthin_N3

private theorem thin_low_rank_N2 {j k n : ℕ} (h : (FMSParam.N2 j k n).Admissible) (hn9 : n ≤ 9) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N2 j k n).pInt (FMSParam.N2 j k n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  have ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
  obtain ⟨a, rfl⟩ := hn_odd
  have ha : a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases ha with rfl | rfl | rfl
  · -- `n = 5`, `n - 1 = 4`: `k ∈ {1, 2, 4}`
    rcases dvd_4 hk1 hk_dvd with rfl | rfl | rfl
    · have hj : j = 1 := by omega
      subst hj; exact thin_N2_one_one h hn9
    · have hj : j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl
      · exact thin_N2_half h
      · obtain ⟨h', hp, hq⟩ := FMSParam.N2_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N2_half h')
    · exact corollary_5_3_low_rank_walls.2.2.2 h hn9
  · -- `n = 7`, `n - 1 = 6`: `k ∈ {1, 2, 3, 6}`
    rcases dvd_6 hk1 hk_dvd with rfl | rfl | rfl | rfl
    · have hj : j = 1 := by omega
      subst hj; exact thin_N2_one_one h hn9
    · have hj : j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl
      · exact proposition_5_5_special_lattices.2.2.2 h
      · obtain ⟨h', hp, hq⟩ := FMSParam.N2_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr
          (proposition_5_5_special_lattices.2.2.2 h')
    · have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj with rfl | rfl | rfl
      · exact thin_N2_half h
      · exfalso; exact absurd hcop (by decide)
      · obtain ⟨h', hp, hq⟩ := FMSParam.N2_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N2_half h')
    · exact corollary_5_3_low_rank_walls.2.2.2 h hn9
  · -- `n = 9`, `n - 1 = 8`: `k ∈ {1, 2, 4, 8}`
    rcases dvd_8 hk1 hk_dvd with rfl | rfl | rfl | rfl
    · have hj : j = 1 := by omega
      subst hj; exact thin_N2_one_one h hn9
    · have hj : j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl
      · exact proposition_5_6_low_rank_stars.2.2.2.2 h
      · obtain ⟨h', hp, hq⟩ := FMSParam.N2_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr
          (proposition_5_6_low_rank_stars.2.2.2.2 h')
    · have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hj with rfl | rfl | rfl | rfl
      · exact thin_N2_half h
      · exact proposition_5_6_low_rank_stars.2.2.2.1 h
      · obtain ⟨h', hp, hq⟩ := FMSParam.N2_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr
          (proposition_5_6_low_rank_stars.2.2.2.1 h')
      · obtain ⟨h', hp, hq⟩ := FMSParam.N2_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N2_half h')
    · exact corollary_5_3_low_rank_walls.2.2.2 h hn9

private theorem thin_low_rank_N3 {j k n : ℕ} (h : (FMSParam.N3 j k n).Admissible) (hn9 : n ≤ 9) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N3 j k n).pInt (FMSParam.N3 j k n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  rcases Nat.even_or_odd ((n - 1) / k) with hℓ_ev | hℓ_odd
  · -- Whenever `ℓ = (n - 1) / k` is even, `N3(j, k, n) = N2(j, k, n)^∨`!
    have hN2 : (FMSParam.N2 j k n).Admissible := h
    obtain ⟨hp, hq⟩ := FMSParam.N3_eq_N2_dual_of_even_ell hN2 hℓ_ev
    exact (FMSParam.thin_iff_of_dual h hN2 rfl hp hq).mpr (thin_low_rank_N2 hN2 hn9)
  · -- Only `ℓ` odd remains!
    have ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, hcop⟩ := h
    obtain ⟨a, rfl⟩ := hn_odd
    have ha : a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases ha with rfl | rfl | rfl
    · -- `n = 5`, `n - 1 = 4`: `ℓ = 4 / k` odd forces `k = 4`
      have hk : k = 4 := by
        rcases dvd_4 hk1 hk_dvd with rfl | rfl | rfl
        · exfalso; norm_num [Nat.odd_iff] at hℓ_odd
        · exfalso; norm_num [Nat.odd_iff] at hℓ_odd
        · rfl
      subst hk
      have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hj with rfl | rfl | rfl | rfl
      · exact (theorem_B_N3_1 (n := 5) ⟨2, rfl⟩ (by decide)).2.2
      · exact (theorem_B_N3_2 (n := 5) ⟨2, rfl⟩ (by decide)).2.2
      · obtain ⟨h', hp, hq⟩ := FMSParam.N3_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr
          (theorem_B_N3_2 (n := 5) ⟨2, rfl⟩ (by decide)).2.2
      · obtain ⟨h', hp, hq⟩ := FMSParam.N3_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr
          (theorem_B_N3_1 (n := 5) ⟨2, rfl⟩ (by decide)).2.2
    · -- `n = 7`, `n - 1 = 6`: `ℓ = 6 / k` odd forces `k ∈ {2, 6}`
      have hk : k = 2 ∨ k = 6 := by
        rcases dvd_6 hk1 hk_dvd with rfl | rfl | rfl | rfl
        · exfalso; norm_num [Nat.odd_iff] at hℓ_odd
        · exact Or.inl rfl
        · exfalso; norm_num [Nat.odd_iff] at hℓ_odd
        · exact Or.inr rfl
      rcases hk with rfl | rfl
      · have hj : j = 1 ∨ j = 2 := by omega
        rcases hj with rfl | rfl
        · exact low_rank_separator_families.2.2.2.2
        · obtain ⟨h', hp, hq⟩ := FMSParam.N3_symm h
          exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr
            low_rank_separator_families.2.2.2.2
      · have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (theorem_B_N3_1 (n := 7) ⟨3, rfl⟩ (by decide)).2.2
        · exact (theorem_B_N3_2 (n := 7) ⟨3, rfl⟩ (by decide)).2.2
        · exact low_rank_separator_families.2.2.2.1
        · obtain ⟨h', hp, hq⟩ := FMSParam.N3_symm h
          exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr
            low_rank_separator_families.2.2.2.1
        · obtain ⟨h', hp, hq⟩ := FMSParam.N3_symm h
          exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr
            (theorem_B_N3_2 (n := 7) ⟨3, rfl⟩ (by decide)).2.2
        · obtain ⟨h', hp, hq⟩ := FMSParam.N3_symm h
          exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr
            (theorem_B_N3_1 (n := 7) ⟨3, rfl⟩ (by decide)).2.2
    · -- `n = 9`, `n - 1 = 8`: `ℓ = 8 / k` odd forces `k = 8`
      have hk : k = 8 := by
        rcases dvd_8 hk1 hk_dvd with rfl | rfl | rfl | rfl
        · exfalso; norm_num [Nat.odd_iff] at hℓ_odd
        · exfalso; norm_num [Nat.odd_iff] at hℓ_odd
        · exfalso; norm_num [Nat.odd_iff] at hℓ_odd
        · rfl
      subst hk
      have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (theorem_B_N3_1 (n := 9) ⟨4, rfl⟩ (by decide)).2.2
      · exact (theorem_B_N3_2 (n := 9) ⟨4, rfl⟩ (by decide)).2.2
      · exfalso; exact absurd hcop (by decide)
      · exact proposition_5_6_low_rank_stars.2.2.1 h
      · obtain ⟨h', hp, hq⟩ := FMSParam.N3_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr
          (proposition_5_6_low_rank_stars.2.2.1 h')
      · exfalso; exact absurd hcop (by decide)
      · obtain ⟨h', hp, hq⟩ := FMSParam.N3_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr
          (theorem_B_N3_2 (n := 9) ⟨4, rfl⟩ (by decide)).2.2
      · obtain ⟨h', hp, hq⟩ := FMSParam.N3_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr
          (theorem_B_N3_1 (n := 9) ⟨4, rfl⟩ (by decide)).2.2

private theorem thin_low_rank_N4 {j k n : ℕ} (h : (FMSParam.N4 j k n).Admissible) (hn9 : n ≤ 9) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N4 j k n).pInt (FMSParam.N4 j k n).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  have ⟨hn_odd, hn5, hk1, hk_dvd, hj1, hjk, _⟩ := h
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    have hj1' : j = 1 := by omega
    subst hj1'
    have hM3 : (FMSParam.M3 (n - 2) n).Admissible := by
      refine ⟨hn_odd, hn5, by omega, le_rfl, ?_⟩
      obtain ⟨r, rfl⟩ := hn_odd; exact ⟨r - 1, by omega⟩
    obtain ⟨hp, hq⟩ := FMSParam.N4_one_one_eq_M3_end hn_odd hn5
    exact (FMSParam.thin_iff_of_eq h hM3 rfl hp hq).mpr (thin_low_rank_M3 hM3 hn9)
  · -- Since `n - 2 ∈ {3, 5, 7}` is prime and `k ∣ (n - 2)` with `k ≠ 1`, `k = n - 2` (`L = n - 1 ≤ 8`)!
    have hk_eq : k = n - 2 := by
      obtain ⟨a, rfl⟩ := hn_odd
      have ha : a = 2 ∨ a = 3 ∨ a = 4 := by omega
      rcases ha with rfl | rfl | rfl
      · rcases dvd_3 hk1 hk_dvd with rfl | rfl
        · exact (hk_eq1 rfl).elim
        · rfl
      · rcases dvd_5 hk1 hk_dvd with rfl | rfl
        · exact (hk_eq1 rfl).elim
        · rfl
      · rcases dvd_7 hk1 hk_dvd with rfl | rfl
        · exact (hk_eq1 rfl).elim
        · rfl
    have hL8 : ((n - 2) / k) * (k + 1) ≤ 8 := by
      rw [hk_eq, Nat.div_self (by omega), one_mul]; omega
    exact low_rank_separator_families.2.2.1 h hL8

/-- **Low-Rank Seven-Family Exhaustion**: every admissible Table 1 (`FMSParam`) parameter in odd
degrees `n ∈ {5, 7, 9}` is unconditionally thin (including `M_2(3, 5)` via `thin_M2_3_5`). -/
theorem thin_low_rank {F : FMSParam} (h : F.Admissible) (hdim9 : F.dim ≤ 9) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h) F.pInt F.qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  cases F with
  | M1 j n => exact thin_low_rank_M1 h hdim9
  | M2 j n => exact thin_low_rank_M2 h hdim9
  | M3 j n => exact thin_low_rank_M3 h hdim9
  | N1 j k n => exact thin_low_rank_N1 h hdim9
  | N2 j k n => exact thin_low_rank_N2 h hdim9
  | N3 j k n => exact thin_low_rank_N3 h hdim9
  | N4 j k n => exact thin_low_rank_N4 h hdim9

/-! ### 2. Unconditional Seven-Family Theorem A (Table 1, `tab:seven-families`) -/

/-- **Unconditional Seven-Family Theorem (Part II, Table 1 `tab:seven-families`, exception-free)**:
For every odd integer `n ≥ 5` and every admissible parameter `F : FMSParam` in the seven
Fuchs–Meiri–Sarnak families `M_1, M_2, M_3, N_1, N_2, N_3, N_4` of Table 1:
1. the hypergeometric triple `F.toTriple h` is **Lorentzian** (signature `(1, n - 1)`),
2. the monodromy group `Γ_F` is **Zariski dense** in `O(Q)`, and
3. `Γ_F` is **thin** (infinite index in `O(Q)(ℤ)`), with **zero exceptions**.

Every part is proved unconditionally from Lean/Mathlib axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero external assumptions. -/
theorem theorem_D_seven_families {F : FMSParam} (h : F.Admissible) :
    (FMSParam.toTriple h).Lorentzian ∧
    HGM.Zariski.linearClosure (FMSParam.toTriple h).modelComplexBasis
      (FMSParam.toTriple h).complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup (FMSParam.toTriple h).complexQ ∧
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h) F.pInt F.qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  obtain ⟨⟨hLor, _, hdense⟩, hhigh⟩ := uniform_ade_high_rank h
  refine ⟨hLor, hdense, ?_⟩
  by_cases h11 : 11 ≤ F.dim
  · exact hhigh h11
  · have hodd := h.odd_dim
    have hle9 : F.dim ≤ 9 := by obtain ⟨r, hr⟩ := hodd; omega
    exact thin_low_rank h hle9

/-! ### 3. Supporting Obstructions for `M_2(3, 5)` (`L_0 ≅ ⟨16⟩ ⊕ (-D_4)` and order-6 torsion) -/

/-- Explicit unimodular change-of-basis matrix `B_col` (columns `v, a, b, c, d`) for `M_2(3, 5)`
(supporting Proposition 6.4 `prop:m2-three-five`), mapping `L_0` isometrically to `⟨16⟩ ⊕ (-D_4)`. -/
def m2_3_5_B_col : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![-5, -2, 1, 1, 1],
     ![ 8,  3, -2, -2, -1],
     ![ 0,  0,  0,  1, -1],
     ![ 0,  0,  0,  0,  1],
     ![ 3,  1,  0, -1, -1] ]

/-- Explicit integer inverse `B_col⁻¹` witnessing unimodularity of `m2_3_5_B_col`. -/
def m2_3_5_B_inv : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![ 2,  1,  1,  1,  1],
     ![-6, -3, -2, -1, -2],
     ![-1, -1,  0,  1,  1],
     ![ 0,  0,  1,  1,  0],
     ![ 0,  0,  0,  1,  0] ]

/-- Diagonal block Gram matrix `diag(16, -C_{D_4})` with central root at index `1` (`a`). -/
def m2_3_5_D4_gram : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![16,  0,  0,  0,  0],
     ![ 0, -2,  1,  1,  1],
     ![ 0,  1, -2,  0,  0],
     ![ 0,  1,  0, -2,  0],
     ![ 0,  1,  0,  0, -2] ]

/-- Scaled inverse `16 * G⁻¹` of the Toeplitz orbit Gram matrix `G_{ij} = 2 + |i - j|`. -/
def m2_3_5_G_adj16 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![-7,   8,   0,   0,  1],
     ![ 8, -16,   8,   0,  0],
     ![ 0,   8, -16,   8,  0],
     ![ 0,   0,   8, -16,  8],
     ![ 1,   0,   0,   8, -7] ]

/-- Explicit orbit-basis matrix of `T = A^2 B^2 = J X J X^3` for `M_2(3, 5)`
(supporting Proposition 6.4 `prop:m2-three-five`). -/
def m2_3_5_T_mat : Matrix (Fin 5) (Fin 5) ℤ :=
  ![ ![ 9, 14, 12, 10,  8],
     ![-5, -7, -5, -4, -3],
     ![ 0,  0, -1,  0,  0],
     ![ 0,  0,  0, -1,  0],
     ![ 1,  1,  1,  1,  0] ]

set_option maxHeartbeats 600000 in
/-- **Supporting Obstructions for `M_2(3, 5)` (`prop:m2-three-five`, legacy identifier `M2_3_5_thin_remark`)**:
For `M_2(3, 5)` (`f = (x - 1)^3 Φ_3`, `g = (x + 1) Φ_8`), on the cyclic `X`-orbit basis
`b_k = X^k e` (`k : Fin 5`):
1. The orbit Gram matrix on `T.integralOrthogonalForm` is `G_{ij} = 2 + |i - j|`.
2. The unimodular `ℤ`-basis `B_col` (`B_col * B_inv = I`, `B_inv * B_col = I`) realizes an exact
   `ℤ`-isometry `L_0 ≅ ⟨16⟩ ⊕ (-D_4)` with Gram matrix `diag(16, -C_{D_4})`.
3. In the orbit basis, `A^2 B^2` acts via `m2_3_5_T_mat`, satisfies `(A^2 B^2)^6 = 1`, has
   **exact projective order `6`** (`orderOf (projectiveAction (A^2 * B^2)) = 6`), and obstructs
   the projective free-product property: `¬ IsFreePair (projectiveAction U) (projectiveAction B)`. -/
theorem M2_3_5_thin_remark (h : (FMSParam.M2 3 5).Admissible) :
    let T := FMSParam.toTriple h
    let q_vec : Fin 5 → ℤ := ![2, 3, 4, 5, 6]
    (m2_3_5_B_col * m2_3_5_B_inv = 1 ∧ m2_3_5_B_inv * m2_3_5_B_col = 1) ∧
    (m2_3_5_B_col.transpose * orbGramMat q_vec * m2_3_5_B_col = m2_3_5_D4_gram) ∧
    (∀ i j : Fin 5,
      T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
        (orbGramMat q_vec i j : ℝ)) ∧
    (∀ i j : Fin 5,
      T.orthogonalForm
        (∑ k : Fin 5, (m2_3_5_B_col k i : ℝ) • (T.system.X ^ k.val) T.e)
        (∑ k : Fin 5, (m2_3_5_B_col k j : ℝ) • (T.system.X ^ k.val) T.e) =
        (m2_3_5_D4_gram i j : ℝ)) ∧
    (∀ j : Fin 5,
      (T.system.A ^ 2 * T.system.B ^ 2) ((T.system.X ^ j.val) T.e) =
        ∑ i : Fin 5, (m2_3_5_T_mat i j : ℝ) • (T.system.X ^ i.val) T.e) ∧
    ((T.system.A ^ 2 * T.system.B ^ 2) ^ 6 = 1) ∧
    (orderOf (projectiveAction (T.system.A ^ 2 * T.system.B ^ 2)) = 6) ∧
    (¬ IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B)) := by
  intro T q_vec
  let d_vec : Fin 6 → ℤ := ![1, -1, 0, 0, 1, -1]
  let n_vec : Fin 6 → ℤ := ![1, 2, 1, 1, 2, 1]
  have hodd : Odd T.d := h.odd_dim
  -- 1. Kernel matrix identities!
  have hunim1 : m2_3_5_B_col * m2_3_5_B_inv = 1 := by
    ext i j; exact (by decide +kernel : ∀ i j : Fin 5,
      (m2_3_5_B_col * m2_3_5_B_inv) i j = (1 : Matrix (Fin 5) (Fin 5) ℤ) i j) i j
  have hunim2 : m2_3_5_B_inv * m2_3_5_B_col = 1 := by
    ext i j; exact (by decide +kernel : ∀ i j : Fin 5,
      (m2_3_5_B_inv * m2_3_5_B_col) i j = (1 : Matrix (Fin 5) (Fin 5) ℤ) i j) i j
  have hD4_eq : m2_3_5_B_col.transpose * orbGramMat q_vec * m2_3_5_B_col = m2_3_5_D4_gram := by
    ext i j; exact (by decide +kernel : ∀ i j : Fin 5,
      (m2_3_5_B_col.transpose * orbGramMat q_vec * m2_3_5_B_col) i j = m2_3_5_D4_gram i j) i j
  have hGadj : m2_3_5_G_adj16 * orbGramMat q_vec = (16 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ) := by
    ext i j; exact (by decide +kernel : ∀ i j : Fin 5,
      (m2_3_5_G_adj16 * orbGramMat q_vec) i j = ((16 : ℤ) • (1 : Matrix (Fin 5) (Fin 5) ℤ)) i j) i j
  let Xm := orbXMat d_vec
  let Um := orbUMat q_vec
  let Bm := -Xm
  let Am := Um * Bm
  have hT_eq : Am * Am * (Bm * Bm) = m2_3_5_T_mat := by
    ext i j; exact (by decide +kernel : ∀ i j : Fin 5,
      (Am * Am * (Bm * Bm)) i j = m2_3_5_T_mat i j) i j
  have hT6 : m2_3_5_T_mat ^ 6 = 1 := by
    ext i j; exact (by decide +kernel : ∀ i j : Fin 5,
      (m2_3_5_T_mat ^ 6) i j = (1 : Matrix (Fin 5) (Fin 5) ℤ) i j) i j
  have hT2_10 : (m2_3_5_T_mat ^ 2) ⟨1, by decide⟩ ⟨0, by decide⟩ = -13 := by decide +kernel
  have hT3_10 : (m2_3_5_T_mat ^ 3) ⟨1, by decide⟩ ⟨0, by decide⟩ = -16 := by decide +kernel
  have hUm01 : Um ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ 0 := by decide +kernel
  have hBm10 : Bm ⟨1, by decide⟩ ⟨0, by decide⟩ ≠ 0 := by decide +kernel
  have hBm3_30 : (Bm ^ 3) ⟨3, by decide⟩ ⟨0, by decide⟩ ≠ 0 := by decide +kernel
  -- 2. Identify `T.delta = polyOfVec d_vec`, `-T.f(-X) = polyOfVec n_vec`, and `Q(e, X^k e) = q_vec k`!
  have hΔ : (polyOfVec d_vec).map (Int.castRingHom ℝ) = T.delta := by
    have hZ : (FMSParam.M2 3 5).gInt.comp (-X) = polyOfVec d_vec := by
      simp [FMSParam.gInt, FMSParam.qInt, FMSParam.kappa2, polyOfVec, d_vec,
        Fin.sum_univ_six, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp]
      ring
    rw [← hZ, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
      ← FMSParam.toTriple_g_eq_map h]; rfl
  have hN : (polyOfVec n_vec).map (Int.castRingHom ℝ) = -(T.f.comp (-X)) := by
    have hZ : -(FMSParam.M2 3 5).fInt.comp (-X) = polyOfVec n_vec := by
      simp [FMSParam.fInt, FMSParam.pInt, FMSParam.kappa1, geomSum, altSum, Nat.odd_iff,
        polyOfVec, n_vec, Fin.sum_univ_six, Finset.sum_range_succ, Polynomial.mul_comp,
        Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.one_comp]
      ring
    rw [← hZ, Polynomial.map_neg, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
      ← FMSParam.toTriple_f_eq_map h]
  have hdel_mul_1W : (T.delta : PowerSeries ℝ) * (1 + T.functionSeries) =
      ((T.delta + -(T.f.comp (-X)) : ℝ[X]) : PowerSeries ℝ) := by
    have hnu : T.nu = -1 := hodd.neg_one_pow
    have hdelW : (T.delta : PowerSeries ℝ) * T.functionSeries =
        ((-(T.f.comp (-X)) : ℝ[X]) : PowerSeries ℝ) := by
      rw [HGM.Triple.functionSeries, mul_left_comm,
        PowerSeries.mul_inv_cancel _ (by rw [T.delta_series_constantCoeff]; exact one_ne_zero),
        mul_one]
      congr 1; simp [hnu]
    rw [mul_add, mul_one, hdelW, Polynomial.coe_add]
  have hrec : ∀ k : Fin 5,
      (∑ j : Fin (k.val + 1), d_vec ⟨j.val, by omega⟩ * q_vec ⟨k.val - j.val, by omega⟩) =
        d_vec ⟨k.val, by omega⟩ + n_vec ⟨k.val, by omega⟩ := by decide +kernel
  have hq_val : ∀ k : ℕ, (hk : k < 5) →
      T.orthogonalForm T.e ((T.system.X ^ k) T.e) = (q_vec ⟨k, hk⟩ : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hcoeff_eq := congrArg (PowerSeries.coeff k) hdel_mul_1W
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (T.delta : PowerSeries ℝ) *
            PowerSeries.coeff j (1 + T.functionSeries)),
        Polynomial.coeff_coe, Polynomial.coeff_add] at hcoeff_eq
      have hTdel_coeff : ∀ (j : ℕ), (hj : j ≤ 5) → T.delta.coeff j = (d_vec ⟨j, by omega⟩ : ℝ) := by
        intro j hj; rw [← hΔ, Polynomial.coeff_map, coeff_polyOfVec, dif_pos hj]; simp
      have hTN_coeff : (-(T.f.comp (-X))).coeff k = (n_vec ⟨k, by omega⟩ : ℝ) := by
        rw [← hN, Polynomial.coeff_map, coeff_polyOfVec, dif_pos (by omega : k ≤ 5)]; simp
      have hsum_split :
          (∑ j ∈ Finset.range (k + 1),
            PowerSeries.coeff j (T.delta : PowerSeries ℝ) *
              PowerSeries.coeff (k - j) (1 + T.functionSeries)) =
          T.orthogonalForm T.e ((T.system.X ^ k) T.e) +
            ∑ j : Fin k, (d_vec ⟨j.val + 1, by omega⟩ : ℝ) * (q_vec ⟨k - (j.val + 1), by omega⟩ : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ]
        congr 1
        · rw [Fin.val_zero, Nat.sub_zero, Polynomial.coeff_coe, hTdel_coeff 0 (by omega),
            show d_vec ⟨0, by omega⟩ = 1 from rfl, Int.cast_one, one_mul,
            orthogonalForm_e_X_pow T hodd k]
        · apply Finset.sum_congr rfl; intro j _
          rw [Fin.val_succ, Polynomial.coeff_coe, hTdel_coeff (j.val + 1) (by omega),
            ← orthogonalForm_e_X_pow T hodd (k - (j.val + 1)),
            ih (k - (j.val + 1)) (by omega) (by omega)]
      have hrecR : (q_vec ⟨k, hk⟩ : ℝ) +
          ∑ j : Fin k, (d_vec ⟨j.val + 1, by omega⟩ : ℝ) * (q_vec ⟨k - (j.val + 1), by omega⟩ : ℝ) =
          (d_vec ⟨k, by omega⟩ : ℝ) + (n_vec ⟨k, by omega⟩ : ℝ) := by
        have hr := congrArg (Int.cast : ℤ → ℝ) (hrec ⟨k, hk⟩)
        push_cast at hr; rw [Fin.sum_univ_succ] at hr
        simpa only [Fin.val_zero, Nat.sub_zero, show d_vec ⟨0, by omega⟩ = 1 from rfl,
          Int.cast_one, one_mul, Fin.val_succ] using hr
      rw [hsum_split, hTdel_coeff k (by omega), hTN_coeff] at hcoeff_eq
      linarith
  -- 3. Orbit Gram matrix `G_{ij} = 2 + |i - j|` and transformed Gram matrix `diag(16, -C_{D_4})`!
  let orb : Fin 5 → T.ModelSpace := fun k => (T.system.X ^ k.val) T.e
  have hGram : ∀ i j : Fin 5, T.orthogonalForm (orb i) (orb j) = (orbGramMat q_vec i j : ℝ) := by
    intro i j
    rcases le_or_gt i.val j.val with hij | hji
    · have h1 : T.orthogonalForm (orb i) (orb j) = T.orthogonalForm T.e ((T.system.X ^ (j.val - i.val)) T.e) := by
        have hpow : orb j = (T.system.X ^ i.val) ((T.system.X ^ (j.val - i.val)) T.e) := by
          dsimp [orb]; rw [← LinearEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
        rw [hpow, orthogonalForm_X_pow]
      rw [h1, hq_val (j.val - i.val) (by omega)]
      change (q_vec ⟨j.val - i.val, _⟩ : ℝ) = (q_vec ⟨Int.natAbs ((i.val : ℤ) - (j.val : ℤ)), _⟩ : ℝ)
      congr 2; exact Fin.ext (by dsimp only; omega)
    · have h1 : T.orthogonalForm (orb i) (orb j) = T.orthogonalForm T.e ((T.system.X ^ (i.val - j.val)) T.e) := by
        rw [orthogonalForm_symm T hodd]
        have hpow : orb i = (T.system.X ^ j.val) ((T.system.X ^ (i.val - j.val)) T.e) := by
          dsimp [orb]; rw [← LinearEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hji.le]
        rw [hpow, orthogonalForm_X_pow]
      rw [h1, hq_val (i.val - j.val) (by omega)]
      change (q_vec ⟨i.val - j.val, _⟩ : ℝ) = (q_vec ⟨Int.natAbs ((i.val : ℤ) - (j.val : ℤ)), _⟩ : ℝ)
      congr 2; exact Fin.ext (by dsimp only; omega)
  have hGram_D4 : ∀ i j : Fin 5,
      T.orthogonalForm
        (∑ k : Fin 5, (m2_3_5_B_col k i : ℝ) • orb k)
        (∑ k : Fin 5, (m2_3_5_B_col k j : ℝ) • orb k) = (m2_3_5_D4_gram i j : ℝ) := by
    intro i j
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hGram]
    have hZ := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℤ => (M i j : ℝ)) hD4_eq
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul] at hZ
    rw [← hZ]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _; ring
  -- 4. Linear independence and spanning of `orb : Fin 5 → T.ModelSpace`!
  have horb_linIndep : LinearIndependent ℝ orb := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hpair : ∀ i : Fin 5, ∑ j : Fin 5, (orbGramMat q_vec i j : ℝ) * c j = 0 := by
      intro i
      have h0 : T.orthogonalForm (orb i) (∑ j : Fin 5, c j • orb j) = 0 := by rw [hc, map_zero]
      simp only [map_sum, map_smul, smul_eq_mul, hGram] at h0
      simpa only [mul_comm] using h0
    have hsum16 : (16 : ℝ) * c k = 0 := by
      calc (16 : ℝ) * c k
          = ∑ j : Fin 5, ((∑ i : Fin 5, (m2_3_5_G_adj16 k i : ℝ) * (orbGramMat q_vec i j : ℝ)) * c j) := by
            have hent : ∀ j : Fin 5,
                (∑ i : Fin 5, (m2_3_5_G_adj16 k i : ℝ) * (orbGramMat q_vec i j : ℝ)) =
                  if k = j then 16 else 0 := fun j => by
              have hZ := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℤ => (M k j : ℝ)) hGadj
              simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
                Int.cast_sum, Int.cast_mul, mul_ite, mul_one, mul_zero, Int.cast_ite,
                Int.cast_zero] at hZ
              simpa using hZ
            simp only [hent, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = ∑ i : Fin 5, (m2_3_5_G_adj16 k i : ℝ) * ∑ j : Fin 5, (orbGramMat q_vec i j : ℝ) * c j := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by simp_rw [hpair, mul_zero, Finset.sum_const_zero]
    linarith
  have horb_span : Submodule.span ℝ (Set.range orb) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card horb_linIndep, Fintype.card_fin]
    exact (T.model_finrank).symm
  -- 5. Orbit-basis matrix actions of `X`, `U`, `B`, `A`, and `A^2 * B^2`!
  have hX_orb : ∀ j : Fin 5, T.system.X (orb j) = ∑ i : Fin 5, (Xm i j : ℝ) • orb i := by
    intro j
    by_cases hj : j.val + 1 < 5
    · simp only [Xm, orbXMat, Matrix.of_apply, if_pos hj, Int.cast_ite, Int.cast_one, Int.cast_zero,
        ite_smul, one_smul, zero_smul]
      rw [Finset.sum_eq_single (⟨j.val + 1, hj⟩ : Fin 5)]
      · simp [orb, pow_succ', LinearEquiv.mul_apply]
      · intro i _ hne; have : i.val ≠ j.val + 1 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hj4 : j.val = 4 := by omega
      have hX5 : T.system.X (orb j) = (T.system.X ^ 5) T.e := by
        dsimp [orb]; rw [← LinearEquiv.mul_apply, ← pow_succ', hj4]
      rw [hX5]
      have hann := congrArg (fun f : T.ModelSpace →ₗ[ℝ] T.ModelSpace => f T.e) (aeval_delta_X_eq_zero T)
      dsimp only at hann
      rw [← hΔ, polyOfVec, Polynomial.map_sum, map_sum, LinearMap.sum_apply, LinearMap.zero_apply] at hann
      have hterm : ∀ i : Fin 6,
          (Polynomial.aeval T.system.X.toLinearMap
            ((C (d_vec i) * X ^ i.val).map (Int.castRingHom ℝ))) T.e =
          (d_vec i : ℝ) • ((T.system.X ^ i.val) T.e) := fun i => by
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
          Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
          linearEquiv_toLinearMap_pow_apply, Int.coe_castRingHom]
      simp_rw [hterm] at hann
      rw [Fin.sum_univ_castSucc] at hann
      have hlast : d_vec (Fin.last 5) = -1 := rfl
      simp only [Fin.val_last, hlast, Int.cast_neg, Int.cast_one, neg_one_smul] at hann
      have hsol : (T.system.X ^ 5) T.e = ∑ i : Fin 5, (d_vec ⟨i.val, by omega⟩ : ℝ) • orb i := by
        have h1 : (∑ i : Fin 5, (d_vec ⟨i.val, by omega⟩ : ℝ) • orb i) + -((T.system.X ^ 5) T.e) = 0 := hann
        exact (add_neg_eq_zero.mp h1).symm
      rw [hsol]; apply Finset.sum_congr rfl; intro i _; simp [Xm, orbXMat, if_neg hj]
  have hU_orb : ∀ j : Fin 5, T.system.U (orb j) = ∑ i : Fin 5, (Um i j : ℝ) • orb i := by
    intro j
    have hUapp : T.system.U (orb j) = orb j - (q_vec j : ℝ) • orb ⟨0, by decide⟩ := by
      have h1 := T.system.U_apply (orb j)
      have hφ : T.system.φ (orb j) = -T.system.μ (orb j) := rfl
      have hmu : T.system.μ (orb j) = T.orthogonalForm T.e (orb j) := (T.orthogonalForm_e_left (orb j)).symm
      rw [h1, hφ, hmu, T.system_e, neg_smul, ← sub_eq_add_neg, hq_val j.val j.isLt]; rfl
    rw [hUapp]
    simp only [Um, orbUMat, Matrix.of_apply, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
      sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin 5)]
    · simp
    · intro i _ hne; have : i.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hB_orb : ∀ j : Fin 5, T.system.B (orb j) = ∑ i : Fin 5, (Bm i j : ℝ) • orb i := by
    intro j
    rw [HGM.RankOneSystem.B_apply, hX_orb, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; simp [Bm]
  have hcomp_orb : ∀ (L₁ L₂ : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace) (M₁ M₂ : Matrix (Fin 5) (Fin 5) ℤ),
      (∀ j, L₁ (orb j) = ∑ i, (M₁ i j : ℝ) • orb i) →
      (∀ j, L₂ (orb j) = ∑ i, (M₂ i j : ℝ) • orb i) →
      ∀ j, (L₁ * L₂) (orb j) = ∑ i, ((M₁ * M₂) i j : ℝ) • orb i := by
    intro L₁ L₂ M₁ M₂ h1 h2 j
    rw [LinearEquiv.mul_apply, h2, map_sum]
    simp_rw [map_smul, h1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_smul]; congr 1
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  have hA_orb : ∀ j : Fin 5, T.system.A (orb j) = ∑ i : Fin 5, (Am i j : ℝ) • orb i := by
    rw [HGM.PingPong.A_eq_U_mul_B]; exact hcomp_orb _ _ _ _ hU_orb hB_orb
  have hT_orb : ∀ j : Fin 5, (T.system.A ^ 2 * T.system.B ^ 2) (orb j) =
      ∑ i : Fin 5, (m2_3_5_T_mat i j : ℝ) • orb i := by
    rw [sq, sq, ← hT_eq]
    exact hcomp_orb _ _ _ _ (hcomp_orb _ _ _ _ hA_orb hA_orb) (hcomp_orb _ _ _ _ hB_orb hB_orb)
  have hpow_orb : ∀ (k : ℕ) (L : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace) (M : Matrix (Fin 5) (Fin 5) ℤ),
      (∀ j, L (orb j) = ∑ i, (M i j : ℝ) • orb i) →
      ∀ j, (L ^ k) (orb j) = ∑ i, ((M ^ k) i j : ℝ) • orb i := by
    intro k L M hL
    induction k with
    | zero =>
      intro j; simp [Matrix.one_apply, ite_smul]
    | succ k ih =>
      intro j; rw [pow_succ', pow_succ']; exact hcomp_orb L (L ^ k) M (M ^ k) hL ih j
  -- 6. `(A^2 B^2)^6 = 1`!
  have hT_pow6 : (T.system.A ^ 2 * T.system.B ^ 2) ^ 6 = 1 := by
    apply LinearEquiv.ext
    have hagree : ∀ v ∈ Submodule.span ℝ (Set.range orb),
        ((T.system.A ^ 2 * T.system.B ^ 2) ^ 6) v = v := by
      intro v hv
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by rw [map_add, hx, hy])
        (fun c x _ hx => by rw [map_smul, hx]) hv
      rintro _ ⟨j, rfl⟩
      rw [hpow_orb 6 _ _ hT_orb j, hT6]
      simp [Matrix.one_apply, ite_smul]
    intro v; exact hagree v (horb_span ▸ Submodule.mem_top)
  -- Helper: if `M i₀ j₀ ≠ 0` (`i₀ ≠ j₀`) in the orbit basis, then `projectiveAction L ≠ 1`!
  have hproj_ne_one_of_offdiag : ∀ (L : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace) (M : Matrix (Fin 5) (Fin 5) ℤ),
      (∀ j, L (orb j) = ∑ i, (M i j : ℝ) • orb i) →
      ∀ (i₀ j₀ : Fin 5), i₀ ≠ j₀ → M i₀ j₀ ≠ 0 → projectiveAction L ≠ 1 := by
    intro L M hM i₀ j₀ hne hM_ne h1
    have hj_ne : orb j₀ ≠ 0 := horb_linIndep.ne_zero j₀
    have hmk : Projectivization.mk ℝ (L (orb j₀)) (by simp [hj_ne]) =
        Projectivization.mk ℝ (orb j₀) hj_ne := by
      have hact := Equiv.Perm.ext_iff.mp h1 (Projectivization.mk ℝ (orb j₀) hj_ne)
      simpa [projectiveAction, Projectivization.map_mk] using hact
    obtain ⟨c, hc⟩ := Projectivization.mk_eq_mk_iff ℝ _ _ _ _ |>.mp hmk
    have hzero : ∑ i : Fin 5, ((M i j₀ : ℝ) - (if i = j₀ then (c : ℝ) else 0)) • orb i = 0 := by
      have hsum_c : (c : ℝ) • orb j₀ = ∑ i : Fin 5, (if i = j₀ then (c : ℝ) else 0) • orb i := by
        simp [ite_smul]
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← hM j₀, ← hsum_c, ← hc, Units.smul_def, sub_self]
    have hci := (Fintype.linearIndependent_iff.mp horb_linIndep _ hzero) i₀
    simp only [hne, ↓reduceIte, sub_zero] at hci
    exact hM_ne (Int.cast_eq_zero.mp hci)
  -- 7. Exact projective order `orderOf (projectiveAction (A^2 * B^2)) = 6`!
  let gT := projectiveAction (T.system.A ^ 2 * T.system.B ^ 2)
  have hgT6 : gT ^ 6 = 1 := by
    dsimp [gT]; rw [← map_pow, hT_pow6, map_one]
  have hgT2_ne : gT ^ 2 ≠ 1 := by
    dsimp [gT]; rw [← map_pow]
    exact hproj_ne_one_of_offdiag _ (m2_3_5_T_mat ^ 2) (hpow_orb 2 _ _ hT_orb)
      ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by rw [hT2_10]; decide)
  have hgT3_ne : gT ^ 3 ≠ 1 := by
    dsimp [gT]; rw [← map_pow]
    exact hproj_ne_one_of_offdiag _ (m2_3_5_T_mat ^ 3) (hpow_orb 3 _ _ hT_orb)
      ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) (by rw [hT3_10]; decide)
  have hord6 : orderOf gT = 6 := by
    have hdvd : orderOf gT ∣ 6 := orderOf_dvd_of_pow_eq_one hgT6
    have hpos : 1 ≤ orderOf gT := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, hgT6⟩)
    have hcases := dvd_6 hpos hdvd
    rcases hcases with h1 | h2 | h3 | h6
    · exfalso; apply hgT2_ne
      have hg1 : gT = 1 := orderOf_eq_one_iff.mp h1
      rw [hg1, one_pow]
    · exfalso; exact hgT2_ne (by rw [← h2]; exact pow_orderOf_eq_one gT)
    · exfalso; exact hgT3_ne (by rw [← h3]; exact pow_orderOf_eq_one gT)
    · exact h6
  -- 8. Obstruction `¬ IsFreePair (projectiveAction U) (projectiveAction B)` via the 24-letter word `(u b u b^3)^6 = 1`!
  have hnot_free : ¬ IsFreePair (projectiveAction T.system.U) (projectiveAction T.system.B) := by
    intro hfree
    let u := projectiveAction T.system.U
    let b := projectiveAction T.system.B
    have hu_ne : u ≠ 1 :=
      hproj_ne_one_of_offdiag _ Um hU_orb ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) hUm01
    have hb_ne : b ≠ 1 :=
      hproj_ne_one_of_offdiag _ Bm hB_orb ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) hBm10
    have hb3_ne : b ^ 3 ≠ 1 := by
      dsimp [b]; rw [← map_pow]
      exact hproj_ne_one_of_offdiag _ (Bm ^ 3) (hpow_orb 3 _ _ hB_orb)
        ⟨3, by decide⟩ ⟨0, by decide⟩ (by decide) hBm3_30
    let uG : Factors (Subgroup.zpowers u) (Subgroup.zpowers b) false := ⟨u, Subgroup.mem_zpowers u⟩
    let b1G : Factors (Subgroup.zpowers u) (Subgroup.zpowers b) true := ⟨b, Subgroup.mem_zpowers b⟩
    let b3G : Factors (Subgroup.zpowers u) (Subgroup.zpowers b) true :=
      ⟨b ^ 3, pow_mem (Subgroup.mem_zpowers b) 3⟩
    have huG : uG ≠ 1 := fun h => hu_ne (congrArg Subtype.val h)
    have hb1G : b1G ≠ 1 := fun h => hb_ne (congrArg Subtype.val h)
    have hb3G : b3G ≠ 1 := fun h => hb3_ne (congrArg Subtype.val h)
    let w1 : Monoid.CoprodI.NeWord (Factors (Subgroup.zpowers u) (Subgroup.zpowers b)) false true :=
      .append (.singleton uG huG) (by decide) (.singleton b1G hb1G)
    let w2 : Monoid.CoprodI.NeWord (Factors (Subgroup.zpowers u) (Subgroup.zpowers b)) false true :=
      .append (.singleton uG huG) (by decide) (.singleton b3G hb3G)
    let w : Monoid.CoprodI.NeWord (Factors (Subgroup.zpowers u) (Subgroup.zpowers b)) false true :=
      .append w1 (by decide) w2
    let w6 : Monoid.CoprodI.NeWord (Factors (Subgroup.zpowers u) (Subgroup.zpowers b)) false true :=
      .append (.append (.append (.append (.append w (by decide) w) (by decide) w) (by decide) w)
        (by decide) w) (by decide) w
    have hw6_ne : w6.prod ≠ 1 := neWord_prod_ne_one w6
    have hw6_img : cyclicLift u b w6.prod = 1 := by
      have hw_img : cyclicLift u b w.prod = gT := by
        have hAB : T.system.A ^ 2 * T.system.B ^ 2 =
            T.system.U * T.system.B * T.system.U * T.system.B ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, HGM.PingPong.A_eq_U_mul_B, mul_assoc]
        have hu_sub : (Subgroup.zpowers u).subtype uG = u := rfl
        have hb1_sub : (Subgroup.zpowers b).subtype b1G = b := rfl
        have hb3_sub : (Subgroup.zpowers b).subtype b3G = b ^ 3 := rfl
        simp only [w, w1, w2, Monoid.CoprodI.NeWord.append_prod,
          Monoid.CoprodI.NeWord.prod_singleton, map_mul, cyclicLift,
          Monoid.CoprodI.lift_of, factorMaps]
        change (Subgroup.zpowers u).subtype uG * (Subgroup.zpowers b).subtype b1G *
            ((Subgroup.zpowers u).subtype uG * (Subgroup.zpowers b).subtype b3G) = gT
        rw [hu_sub, hb1_sub, hb3_sub]
        dsimp only [gT, u, b]
        rw [hAB, map_mul, map_mul, map_mul, map_pow]
        simp only [mul_assoc]
      simp only [w6, Monoid.CoprodI.NeWord.append_prod, map_mul, hw_img]
      calc gT * gT * gT * gT * gT * gT = gT ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = 1 := hgT6
    exact hw6_ne (hfree (hw6_img.trans (map_one (cyclicLift u b)).symm))
  exact ⟨⟨hunim1, hunim2⟩, hD4_eq, hGram, hGram_D4, hT_orb, hT_pow6, hord6, hnot_free⟩

/-! ### 4. Universal Part II Theorem D (`thm:complete-classification`, `∀ T`, odd `n ≥ 5`) -/

/-- **Universal Part II Theorem D (`thm:complete-classification`, `∀ T`, all odd `n ≥ 5`)**:
For **every** §2.1-normalized integral Lorentzian unit-circle hypergeometric triple
`T : HGM.Triple` of odd dimension `T.d ≥ 5` (with `P, Q ∈ ℤ[X]` lifting `T.p, T.q`).
`UniversalCompanionFacade` supplies the raw integral companion version, using the separately proved
endpoint/odd-degree reduction and genuine complex block-primitivity. `ScalarShiftRigidity` proves
the scalar-shift assertion. The conclusions at this normalized interface are:
1. `T` arises via dilation and endpoint surgery from an admissible finite-core McKee–Smyth origin
   (`∃ o : FiniteCoreOrigin, o.Admissible ∧ RealizesOrigin o T`, **Theorem 2.5(a)**);
2. the complex monodromy group is Zariski dense in the full orthogonal group `O(Q)`; and
3. the rational companion monodromy group `Γ_T` is **thin** (`[O(Q)(ℤ) : Γ_T] = ∞`).

Unconditional: zero external literature hypotheses and zero external certificate
hypotheses** (`McKeeSmythExhaustive` and `EpsteinPetronioPoincare` are proved unconditionally in
`HGM.Lorentzian.McKeeSmyth` and `HGM.Lorentzian.PoincarePolyhedron`, all 8 Theorem 6.7 degree-9
polyhedral/DFA barrier classes are proved unconditionally in pure Lean 4 kernel checking in
`HGM.Lorentzian.PolyhedralCertificates`, and the `A1.1.1.3.5_B2.30` `D_2`-reduced Dirichlet fundamental
polyhedron certificate is proved unconditionally in pure Lean 4 kernel checking in
`HGM.Lorentzian.PoincareCertificates`, with zero global `axiom`s). -/
theorem theorem_D_universal
    (T : HGM.Triple) (P Q : ℤ[X])
    (hLor : T.Lorentzian) (huc : T.UnitCircle) (hd5 : 5 ≤ T.d)
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) :
    (∃ o : Classification.FiniteCoreOrigin, o.Admissible ∧ Classification.RealizesOrigin o T) ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  have hadm : T.Admissible := hLor.1
  have hodd : Odd T.d := hLor.2.1
  obtain ⟨o, ho, hreal⟩ := ClassificationBridge.classify_lorentzian T P Q hLor huc hd5 hP hQ
  refine ⟨⟨o, ho, hreal⟩, ?_⟩
  by_cases hthr : 19 ≤ o.degree ∨ (o.isPureAD = true ∧ 11 ≤ o.degree)
  · exact (UniformADEEngine.uniform_ade_universal o ho hthr T hadm hodd hd5 huc P Q hreal hP hQ).2
  · exact (InventoryDispatch.residual_origin_thin
      (fun h => theorem_D_seven_families h) o ho hthr T hadm hodd P Q hreal hP hQ).2

/-- **Complete Part II Theorem D Bundle (`thm:complete-classification`, odd `n ≥ 5`)**:
Assembles the universal `∀ T` theorem (`theorem_D_universal`) together with all supporting Part II
classification and thinness results across every odd degree `n ≥ 5`, with zero external literature
hypotheses, zero external certificate hypotheses, and zero global `axiom`s. -/
theorem theorem_D_complete_lorentzian :
    -- (0) Universal `∀ T` classification, Zariski density, and thinness for every integral
    --     Lorentzian unit-circle triple of odd dimension `n ≥ 5`.
    (∀ (T : HGM.Triple) (P Q : ℤ[X])
      (_ : T.Lorentzian) (_ : T.UnitCircle) (_ : 5 ≤ T.d)
      (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
      (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly),
      (∃ o : Classification.FiniteCoreOrigin, o.Admissible ∧ Classification.RealizesOrigin o T) ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T P Q hP hQ) ∧
    -- (1) Classification (§2): 26 sporadic seeds / 52 signed variants, full Proposition 2.6
    --     infinite seed-A family (including non-membership in Table 1), and complete 387-class
    --     inventory (`5 ≤ n ≤ 17`, Table 3).
    Classification.allSporadicSeeds.all Classification.checkSporadicSignVariant = true ∧
    Classification.sporadicSeedCerts.all Classification.checkSeedModelCert = true ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ →
      (Classification.seedA_g ℓ).natDegree = 4 * ℓ + 1 ∧
      (Classification.seedA_f ℓ true ≠ Classification.seedA_f ℓ false ∧
        (Classification.seedA_g ℓ).comp (-X) ≠ -(Classification.seedA_g ℓ)) ∧
      ∀ (eps : Bool) (F : FMSParam), F.Admissible →
        let fg := (Classification.seedA_f ℓ eps, Classification.seedA_g ℓ)
        let fF := F.fInt
        let gF := F.gInt
        fg ≠ (fF, gF) ∧
        fg ≠ (gF, fF) ∧
        fg ≠ (-fF.comp (-X), -gF.comp (-X)) ∧
        fg ≠ (-gF.comp (-X), -fF.comp (-X))) ∧
    (Classification.inventory387.length = 387 ∧
      (Classification.inventory387.map Classification.InventoryClass.id).Nodup) ∧
    -- (2) Section 8: Uniform ADE escape (`n ≥ 19` and `A_m/D_m` `n ≥ 11`),
    --     20 doubled `E_6/E_7` minuscule stars, and 3 generic degree-9 stars.
    (∀ (N : ℕ) (RS : UniversalADE.RootSystemData N)
      (U : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)),
      (∀ u v, inner ℝ (U u) (U v) = inner ℝ u v) →
      (∀ α ∈ RS.roots, ∑ i : Fin N, |(U α).ofLp i| ≤ 2 * Real.sqrt 2) →
      ∀ (T : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (n : ℕ),
        19 ≤ n → Module.finrank ℝ T = n - 2 → ∃ y ∈ T, y ∈ RS.KStar ∧ 2 < inner ℝ y y) ∧
    (∀ (N : ℕ) (RS : UniversalADE.RootSystemData N),
      (∀ α ∈ RS.roots, ∑ i : Fin N, |α.ofLp i| ≤ 2) →
      ∀ (T : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (n : ℕ),
        11 ≤ n → Module.finrank ℝ T = n - 2 → ∃ y ∈ T, y ∈ RS.KStar ∧ 2 < inner ℝ y y) ∧
    AllCycTriplesThin doubledE6E7List ∧
    AllCycTriplesThin genericDeg9StarList ∧
    -- (3) Section 9: All 49 low-degree canonical separator classes (Corollary 9.7).
    AllCycTriplesThin separator49List ∧
    -- (4) Section 10: All 30 doubled-`E_8` degree-17 classes (Prop. 10.2), 6 degree-9 cusp-quotient
    --     classes, and 25 Cartan-path classes (Cor. 5.6).
    AllCycTriplesThin doubledE8List ∧
    AllCycTriplesThin deg9CuspQuotientList ∧
    AllCycTriplesThin cartanPath25List ∧
    -- (5) Section 11.1: Unconditional congruence barriers for `A1.1.1.4_B2.12`, `A1.1.1.3_B2.12`, `M_2(3,5)`, `A1.18_B2.3.12`.
    (CycTripleThin [4] [12] 5 (by decide) (by decide) (by decide) (by decide) (by decide) ∧
      CycTripleThin [3] [12] 5 (by decide) (by decide) (by decide) (by decide) (by decide) ∧
      CycTripleThin [3] [8] 5 (by decide) (by decide) (by decide) (by decide) (by decide) ∧
      CycTripleThin [18] [3, 12] 7 (by decide) (by decide) (by decide) (by decide) (by decide)) ∧
    -- (6) Sections 11.2–11.3: All 8 degree-9 `U ⊕ A_7` polyhedral/automaton barrier classes (Thm. 11.7),
    --     `A1.1.1.3.5_B2.30` (Thm. 6.10), and Minkowski mod-3 torsion-freeness.
    AllCycTriplesThin deg9PolyhedralEightList ∧
    CycTripleThin [3, 5] [30] 9 (by decide) (by decide) (by decide) (by decide) (by decide) ∧
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ),
      PoincareBarrier.MatDvd 3 (M - 1) → M ≠ 1 → ∀ q : ℕ, 0 < q → M ^ q ≠ 1) ∧
    -- (7) Unconditional exhaustion of all seven Table 1 families across every odd `n ≥ 5`.
    (∀ {F : FMSParam} (h : F.Admissible),
      (FMSParam.toTriple h).Lorentzian ∧
      HGM.Zariski.linearClosure (FMSParam.toTriple h).modelComplexBasis
        (FMSParam.toTriple h).complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup (FMSParam.toTriple h).complexQ ∧
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h) F.pInt F.qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) := by
  have hall := allProvedCycList_thin
  refine ⟨fun T P Q hLor huc hd5 hP hQ =>
      theorem_D_universal T P Q hLor huc hd5 hP hQ,
    Classification.sporadic_sign_variant_identities, Classification.sporadic_seeds_verified,
    fun ℓ hℓ => Classification.seed_A_family_classification hℓ,
    ⟨Classification.inventory387_audit.1, Classification.inventory387_audit.2.1⟩,
    fun N RS U hU hl1 T n hn hdim => UniversalADE.uniform_thin_rank_ge_19 RS U hU hl1 T n hn hdim,
    fun N RS hl1 T n hn hdim => UniversalADE.uniform_AD_thin_rank_ge_11 RS hl1 T n hn hdim,
    fun c hc => hall c (by simp only [allProvedCycList, List.mem_append]; tauto),
    fun c hc => hall c (by simp only [allProvedCycList, List.mem_append]; tauto),
    fun c hc => hall c (by simp only [allProvedCycList, List.mem_append]; tauto),
    fun c hc => hall c (by simp only [allProvedCycList, List.mem_append]; tauto),
    fun c hc => hall c (by simp only [allProvedCycList, List.mem_append]; tauto),
    fun c hc => hall c (by simp only [allProvedCycList, List.mem_append]; tauto),
    ⟨CongruenceBarrier.congruence_barrier_A1_1_1_4_B2_12, CongruenceBarrier.congruence_barrier_A1_1_1_3_B2_12,
     CongruenceBarrier.congruence_barrier_M2_3_5, CongruenceBarrier.congruence_barrier_A1_18_B2_3_12⟩,
    fun c hc => hall c (by simp only [allProvedCycList, List.mem_append]; tauto),
    PoincareBarrier.poincare_A1_1_1_3_5_B2_30_thin,
    fun _ M hM3 hMne q hq => PoincareBarrier.mod3_kernel_torsion_free M hM3 hMne q hq,
    fun h => theorem_D_seven_families h⟩

end HGM.Lorentzian
