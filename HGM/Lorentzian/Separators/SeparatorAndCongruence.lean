import HGM.Lorentzian.Main
import HGM.Lorentzian.RationalCore.RealizationAndEichler
import HGM.Lorentzian.Classification.GeneralObstructions
import HGM.Lorentzian.Normalization.IntegralCompanion
import HGM.Lorentzian.Classification.ScalarShiftRigidity
import HGM.Core.Model.FiniteOrder
import HGM.Core.Model.RepeatedRoots
import HGM.Core.Companion.Charpoly
import HGM.Core.Reversible.CoupledPolynomial

/-!
# Canonical Separator Certificates and Congruence Barriers: Lemma 11.1, Lemma 9.6, and Corollary 9.7

Establishes the full-generality canonical separator certificate theorem (Lemma 9.6), the exact
45-class primary partition (Corollary 9.7), and the complete congruence separating-hyperplane
barrier with rational isotropic Eichler escape (Lemma 11.1):

1. **Lemma 11.1 (`lem:congruence-separator`)**:
   - `congruence_separator_orbit_barrier`: word-length barrier induction proving
     `∀ g ∈ ⟨J, X⟩, B(g p, v) < 0` (i.e. `Q(g p, v) > 0` in signature `(1, n-1)`).
   - `exists_int_transverse_of_isotropic`: in ANY dimension `n ≥ 3` with Lorentzian form `G` of
     signature `(1, n-1)` (so `B = -G` has signature `(n-1, 1)`), any nonzero isotropic vector
     `y₀ ∈ ℤ^n` admits a transverse integral vector `u ∈ y₀^⊥ ∩ ℤ^n` with `G(u, u) < 0`
     (i.e. `B(u, u) > 0`).
   - `congruence_separator_null_escape`: Condition (7b) — rational isotropic escape via
     the integral Eichler transformation `RationalRealizationAndEichler.index_eq_zero_of_eichler_escape (-G)`,
     yielding `[O(ℤ^n, G) : ⟨J, X⟩] = ∞`.
   - `signed_companion_thin_transfer` & `congruence_separator_complete`: arbitrary odd
     degree `n ≥ 3`, arbitrary monic integral `(f, g)`, signed rational intertwiner `T ∈ GL_n(ℚ)`
     intertwining `(Comp(f), Comp(g))` with `(ε₁ J X, ε₂ (-X))` (`ε₁, ε₂ ∈ {±1}`), BOTH Zariski
     density routes (either `|δ| > 2` or spanning timelike reflections via
     `GeneralObstructions.zariski_dense_of_spanning_timelike_reflections`), and BOTH escape
     alternatives (7a) (hyperbolic two-reflection escape) and (7b) (rational null-vector escape).

2. **Lemma 9.6 (`lem:separator-cert`)**:
   - `lorentz_unit_spectrum_of_fixed_null`: for ANY finite-dimensional real Lorentzian `(1, n-1)`
     space `(V, Q)`, isometry `L`, and nonzero fixed null vector `u` (`L u = u`, `Q u u = 0`),
     every complex eigenvalue of `L` has unit modulus (`UnitCircleRoots L.toLinearMap.charpoly`).
   - `exists_fixed_null_of_cyclic_repeated_one` & `unitCircle_of_cyclic_repeated_one`: any cyclic
     `Q`-isometry `L` with `(X - 1)^2 ∣ charpoly L` has a nonzero fixed null vector and therefore
     `UnitCircleRoots L.toLinearMap.charpoly`.
   - `unitCircle_of_dvd_X_pow_sub_one` & `orderOf_X_eq_of_minimal_dvd`: minimal divisibility
     `F_X ∣ X^M - 1` (`M ≥ 1`) implies BOTH `UnitCircleRoots F_X` AND `orderOf T.system.X = M`,
     with ZERO `isTableOrder` restriction.
   - `coeff_eq_residue_interpolant` & `quad_nonneg_of_convex_check`: for ANY `H : PowerSeries ℝ`,
     `R : ℝ[X]`, `P ≥ 1` with `(1 - t^P)^3 H(t) = R(t)` and `deg R < 3P`, exact binomial/quadratic
     residue formula on every class `k P + r` agreeing with any quadratic interpolating `k = 0, 1, 2`.
   - `canonical_separator_certificate`: complete Lemma 9.6 on arbitrary monic integral
     `(f, g)` of odd degree `n ≥ 5`, allowing optional spectral dualization `(f, g) ↦ (-g(-x), -f(-x))`,
     deriving `UnitCircle` and exact order/infinity directly from Conditions (1)–(5) without any
     `isTableOrder` restriction.

3. **Corollary 9.7 (`cor:separator-45`)**:
   - `separator_45_thin`: exact conjunction of the 45 primary canonical-separator classes
     (`9` in degree 5, `15` in degree 7, `21` in degree 9; excluding the 4 overlaps `A1.1.1.10_B2.6.12`,
     `A1.1.1.18_B2.30`, `A1.1.1.18_B2.24`, `A1.1.1.18_B2.20`).
   - `separator_primary_partition`: exact cardinality and partition verification (`9 + 15 + 21 = 45`,
     `31` finite + `14` infinite, `8 + 11 + 11 = 30` matched to admissible `FMSParam` representatives
     modulo duality + `1 + 4 + 10 = 15` listed additional labels provably outside all admissible
     `FMSParam` in degrees `5, 7, 9`, pairwise distinct modulo duality).
-/

noncomputable section

namespace HGM.Lorentzian.SeparatorAndCongruence

open Polynomial HGM HGM.Lorentzian HGM.Lorentzian.OrbitBridge HGM.Lorentzian.RationalRealizationAndEichler
open HGM.Lorentzian.SeparatorCert HGM.Lorentzian.SeparatorCases HGM.Lorentzian.CyclotomicTable
open HGM.Lorentzian.InventoryDispatch HGM.Lorentzian.GeneralObstructions
open HGM.Core.HoroballCusp HGM.Core.CollarThinness HGM.PingPong
open scoped BigOperators

/-! ### 1. Lemma 11.1 (`lem:congruence-separator`): Both Escape Routes & Signed Companion Transfer -/

private theorem matBilin_rat_castVec_eq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n → ℤ) :
    matBilin ℚ G (castVec ℚ u) (castVec ℚ v) = (matBilin ℤ G u v : ℚ) := by
  simp only [matBilin, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, castVec]
  push_cast
  rfl

private theorem matBilin_real_castVec_eq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (u v : Fin n → ℤ) :
    matBilin ℝ G (castVec ℝ u) (castVec ℝ v) = (matBilin ℤ G u v : ℝ) := by
  simp only [matBilin, Matrix.toBilin'_apply', dotProduct, Matrix.mulVec, castVec]
  push_cast
  rfl

private theorem matBilin_neg_eq {R : Type*} [CommRing R] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → R) :
    matBilin R (-G) x y = -matBilin R G x y := by
  have hmap : (-G).map (Int.castRingHom R) = -(G.map (Int.castRingHom R)) := by
    ext i j; simp
  simp only [matBilin, Matrix.toBilin'_apply', hmap, Matrix.neg_mulVec, dotProduct_neg]

private theorem rat_den_mul_eq_num (q : ℚ) : (q.den : ℚ) * q = (q.num : ℚ) := by
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
  conv_lhs => arg 2; rw [← Rat.num_div_den q]
  exact mul_div_cancel₀ _ hden

/-- Canonical group isomorphism `IntOrthGroup G ≃* IntOrthGroup (-G)` (preserving the underlying
rational linear equivalence). -/
def intOrthGroupNegEquiv {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) :
    IntOrthGroup G ≃* IntOrthGroup (-G) where
  toFun g := ⟨g.val, fun x y => by rw [matBilin_neg_eq, matBilin_neg_eq, g.property.1], g.property.2⟩
  invFun g := ⟨g.val, fun x y => by
    have h := g.property.1 x y
    rw [matBilin_neg_eq, matBilin_neg_eq] at h
    exact neg_inj.mp h, g.property.2⟩
  left_inv g := Subtype.ext rfl
  right_inv g := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- **Lemma 11.1 (Step 1 — Congruence Orbit Barrier)**:
Under Conditions (4)–(6) of Lemma 11.1 (written in signature `(1, n-1)` with `Q = matBilin ℚ G = -B`),
every `g ∈ ⟨J, X⟩ ≤ IntOrthGroup G` satisfies `0 < matBilin ℚ G (g.val (castVec ℚ p)) (castVec ℚ v)`
(equivalently `B(g p, v) < 0`). -/
theorem congruence_separator_orbit_barrier {n : ℕ} {Q_fin : Type*}
    (G : Matrix (Fin n) (Fin n) ℤ)
    (X_mat Xinv_mat J_mat : Matrix (Fin n) (Fin n) ℤ)
    (X J : IntOrthGroup G)
    (hX : ∀ x, X.val x = (X_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hXinv : ∀ x, X⁻¹.val x = (Xinv_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hJ : ∀ x, J.val x = (J_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hJ2 : J * J = 1)
    (L_root : Set (Fin n → ℤ))
    (hL_X : ∀ r ∈ L_root, X_mat.mulVec r ∈ L_root)
    (hL_Xinv : ∀ r ∈ L_root, Xinv_mat.mulVec r ∈ L_root)
    (hL_J : ∀ r ∈ L_root, J_mat.mulVec r ∈ L_root)
    (p v : Fin n → ℤ) (hvL : v ∈ L_root)
    (N : ℤ)
    (hXp : X_mat.mulVec p = p)
    (hvv : matBilin ℤ G v v = -N)
    (hpv : 0 < matBilin ℤ G p v)
    (π : (Fin n → ℤ) → Q_fin) (O : Set Q_fin)
    (hvO : π v ∈ O)
    (hO_X : ∀ r ∈ L_root, π r ∈ O → π (X_mat.mulVec r) ∈ O)
    (hO_Xinv : ∀ r ∈ L_root, π r ∈ O → π (Xinv_mat.mulVec r) ∈ O)
    (hO_J : ∀ r ∈ L_root, π r ∈ O → π (J_mat.mulVec r) ∈ O)
    (hcross : ∀ r ∈ L_root, matBilin ℤ G r r = -N → 0 < matBilin ℤ G p r →
      matBilin ℤ G (J_mat.mulVec p) r ≤ 0 → π r ∉ O) :
    ∀ g ∈ Subgroup.closure ({J, X} : Set (IntOrthGroup G)),
      0 < matBilin ℚ G (g.val (castVec ℚ p)) (castVec ℚ v) := by
  let Γ : Subgroup (IntOrthGroup G) := Subgroup.closure ({J, X} : Set (IntOrthGroup G))
  have hcast_mul : ∀ {M : Matrix (Fin n) (Fin n) ℤ} {g : IntOrthGroup G},
      (∀ x, g.val x = (M.map (Int.castRingHom ℚ)).mulVec x) →
      ∀ z : Fin n → ℤ, g.val (castVec ℚ z) = castVec ℚ (M.mulVec z) := by
    intro M g hg z; rw [hg]; ext i
    simp [Matrix.mulVec, dotProduct, castVec]
  have hJ_inv : J⁻¹ = J := inv_eq_of_mul_eq_one_left hJ2
  have hX_p_Q : X.val (castVec ℚ p) = castVec ℚ p := by rw [hcast_mul hX p, hXp]
  have hXinv_p_Q : X⁻¹.val (castVec ℚ p) = castVec ℚ p := by
    apply X.val.injective
    rw [hX_p_Q]; change (X * X⁻¹).val (castVec ℚ p) = castVec ℚ p; rw [mul_inv_cancel]; rfl
  let InvPred (g : IntOrthGroup G) : Prop :=
    ∀ r ∈ L_root, matBilin ℤ G r r = -N → π r ∈ O → 0 < matBilin ℤ G p r →
      (∃ r' ∈ L_root, g.val (castVec ℚ r) = castVec ℚ r' ∧
        matBilin ℤ G r' r' = -N ∧ π r' ∈ O ∧ 0 < matBilin ℤ G p r') ∧
      (∃ r'' ∈ L_root, g⁻¹.val (castVec ℚ r) = castVec ℚ r'' ∧
        matBilin ℤ G r'' r'' = -N ∧ π r'' ∈ O ∧ 0 < matBilin ℤ G p r'')
  have hStepJ : InvPred J := by
    intro r hrL hrr hrO hpr
    have hJr_norm : matBilin ℤ G (J_mat.mulVec r) (J_mat.mulVec r) = -N := by
      apply Int.cast_injective (α := ℚ)
      rw [← matBilin_rat_castVec_eq, ← hcast_mul hJ r, J.property.1, matBilin_rat_castVec_eq, hrr]
    have hJr_pos : 0 < matBilin ℤ G p (J_mat.mulVec r) := by
      by_contra hle; push_neg at hle
      have heq : matBilin ℤ G (J_mat.mulVec p) r = matBilin ℤ G p (J_mat.mulVec r) := by
        apply Int.cast_injective (α := ℚ)
        rw [← matBilin_rat_castVec_eq, ← matBilin_rat_castVec_eq,
          ← hcast_mul hJ p, ← hcast_mul hJ r]
        have h1 := J.property.1 (castVec ℚ p) (J.val (castVec ℚ r))
        have hJJ : J.val (J.val (castVec ℚ r)) = castVec ℚ r := by
          change (J * J).val (castVec ℚ r) = castVec ℚ r; rw [hJ2]; rfl
        rw [hJJ] at h1; exact h1
      rw [← heq] at hle
      exact hcross r hrL hrr hpr hle hrO
    have hw : ∃ r' ∈ L_root, J.val (castVec ℚ r) = castVec ℚ r' ∧
        matBilin ℤ G r' r' = -N ∧ π r' ∈ O ∧ 0 < matBilin ℤ G p r' :=
      ⟨J_mat.mulVec r, hL_J r hrL, hcast_mul hJ r, hJr_norm, hO_J r hrL hrO, hJr_pos⟩
    exact ⟨hw, hJ_inv ▸ hw⟩
  have hStepX : InvPred X := by
    intro r hrL hrr hrO hpr
    have hXr_norm : matBilin ℤ G (X_mat.mulVec r) (X_mat.mulVec r) = -N := by
      apply Int.cast_injective (α := ℚ)
      rw [← matBilin_rat_castVec_eq, ← hcast_mul hX r, X.property.1, matBilin_rat_castVec_eq, hrr]
    have hXr_pos : 0 < matBilin ℤ G p (X_mat.mulVec r) := by
      have heq : matBilin ℤ G p (X_mat.mulVec r) = matBilin ℤ G p r := by
        apply Int.cast_injective (α := ℚ)
        rw [← matBilin_rat_castVec_eq, ← matBilin_rat_castVec_eq, ← hcast_mul hX r]
        conv_lhs => rw [← hX_p_Q]
        exact X.property.1 (castVec ℚ p) (castVec ℚ r)
      omega
    have hXinvr_norm : matBilin ℤ G (Xinv_mat.mulVec r) (Xinv_mat.mulVec r) = -N := by
      apply Int.cast_injective (α := ℚ)
      rw [← matBilin_rat_castVec_eq, ← hcast_mul hXinv r, X⁻¹.property.1,
        matBilin_rat_castVec_eq, hrr]
    have hXinvr_pos : 0 < matBilin ℤ G p (Xinv_mat.mulVec r) := by
      have heq : matBilin ℤ G p (Xinv_mat.mulVec r) = matBilin ℤ G p r := by
        apply Int.cast_injective (α := ℚ)
        rw [← matBilin_rat_castVec_eq, ← matBilin_rat_castVec_eq, ← hcast_mul hXinv r]
        conv_lhs => rw [← hXinv_p_Q]
        exact X⁻¹.property.1 (castVec ℚ p) (castVec ℚ r)
      omega
    exact ⟨⟨X_mat.mulVec r, hL_X r hrL, hcast_mul hX r, hXr_norm, hO_X r hrL hrO, hXr_pos⟩,
      ⟨Xinv_mat.mulVec r, hL_Xinv r hrL, hcast_mul hXinv r, hXinvr_norm,
        hO_Xinv r hrL hrO, hXinvr_pos⟩⟩
  have hInvAll : ∀ g ∈ Γ, InvPred g := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hStepJ
      · rcases Set.mem_singleton_iff.mp hx with rfl; exact hStepX
    | one =>
      intro r hrL hrr hrO hpr
      exact ⟨⟨r, hrL, rfl, hrr, hrO, hpr⟩, ⟨r, hrL, rfl, hrr, hrO, hpr⟩⟩
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      intro r hrL hrr hrO hpr
      constructor
      · obtain ⟨r₂, hr₂L, h2eq, h2n, h2O, h2p⟩ := (ih₂ r hrL hrr hrO hpr).1
        obtain ⟨r₁, hr₁L, h1eq, h1n, h1O, h1p⟩ := (ih₁ r₂ hr₂L h2n h2O h2p).1
        refine ⟨r₁, hr₁L, ?_, h1n, h1O, h1p⟩
        change g₁.val (g₂.val (castVec ℚ r)) = castVec ℚ r₁; rw [h2eq, h1eq]
      · obtain ⟨r₁, hr₁L, h1eq, h1n, h1O, h1p⟩ := (ih₁ r hrL hrr hrO hpr).2
        obtain ⟨r₂, hr₂L, h2eq, h2n, h2O, h2p⟩ := (ih₂ r₁ hr₁L h1n h1O h1p).2
        refine ⟨r₂, hr₂L, ?_, h2n, h2O, h2p⟩
        rw [_root_.mul_inv_rev]
        change g₂⁻¹.val (g₁⁻¹.val (castVec ℚ r)) = castVec ℚ r₂; rw [h1eq, h2eq]
    | inv g _ ih =>
      intro r hrL hrr hrO hpr
      have h := ih r hrL hrr hrO hpr
      exact ⟨h.2, by simpa only [inv_inv] using h.1⟩
  intro g hg
  obtain ⟨r'', _, hreq, _, _, hpos⟩ := (hInvAll g hg v hvL hvv hvO hpv).2
  have hpair : matBilin ℚ G (g.val (castVec ℚ p)) (castVec ℚ v) =
      matBilin ℚ G (castVec ℚ p) (castVec ℚ r'') := by
    rw [← hreq]
    have h1 := g⁻¹.property.1 (g.val (castVec ℚ p)) (castVec ℚ v)
    have h2 : g⁻¹.val (g.val (castVec ℚ p)) = castVec ℚ p := by
      change (g⁻¹ * g).val (castVec ℚ p) = castVec ℚ p; rw [inv_mul_cancel]; rfl
    rw [h2] at h1; exact h1.symm
  rw [hpair, matBilin_rat_castVec_eq]
  exact_mod_cast hpos

/-- **Existence of an integral transverse spacelike vector `u ∈ y₀^⊥` (`n ≥ 3`)**:
For any symmetric matrix `G : Matrix (Fin n) (Fin n) ℤ` (`n ≥ 3`) of Lorentzian signature
`(1, n-1)` (so `B = -G` has signature `(n-1, 1)`) and any nonzero isotropic vector `y₀ : Fin n → ℤ`
(`matBilin ℤ G y₀ y₀ = 0`), there exists `u : Fin n → ℤ` with `matBilin ℤ G y₀ u = 0` and
`matBilin ℤ G u u < 0` (i.e. `matBilin ℤ (-G) u u > 0`). -/
theorem exists_int_transverse_of_isotropic {n : ℕ} (hn : 3 ≤ n)
    (G : Matrix (Fin n) (Fin n) ℤ)
    (C : (Fin n → ℝ) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (hC : ∀ x y, matBilin ℝ G x y = HGM.Lorentz.pairing (C x) (C y))
    (y₀ : Fin n → ℤ) (hy₀_ne : y₀ ≠ 0) (hy₀_null : matBilin ℤ G y₀ y₀ = 0) :
    ∃ u : Fin n → ℤ, matBilin ℤ G y₀ u = 0 ∧ matBilin ℤ G u u < 0 := by
  -- Step 1: `finrank ℚ (ker (matBilin ℚ G (castVec ℚ y₀))) ≥ n - 1 ≥ 2 > 1 ≥ finrank ℚ (span {y₀})`.
  let φ : (Fin n → ℚ) →ₗ[ℚ] ℚ := matBilin ℚ G (castVec ℚ y₀)
  have hker_dim : n - 1 ≤ Module.finrank ℚ (LinearMap.ker φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hdom : Module.finrank ℚ (Fin n → ℚ) = n := by simp
    have hrng : Module.finrank ℚ (LinearMap.range φ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range φ)
    omega
  let L_y : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ {castVec ℚ y₀}
  have hLy_dim : Module.finrank ℚ L_y ≤ 1 := by
    simpa using finrank_span_le_card (R := ℚ) ({castVec ℚ y₀} : Set (Fin n → ℚ))
  have hnot_le : ¬ (LinearMap.ker φ ≤ L_y) := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨w, hw_ker, hw_not⟩ := SetLike.not_le_iff_exists.mp hnot_le
  -- Step 2: Clear denominators of `w` to get `u : Fin n → ℤ`.
  let d : ℕ := ∏ i : Fin n, (w i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (w i).pos
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hdiv_int : ∀ i : Fin n, ∃ z : ℤ, (z : ℚ) = (d : ℚ) * w i := fun i => by
    have hdvd : (w i).den ∣ d := Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(k : ℤ) * (w i).num, ?_⟩
    rw [hk, Nat.cast_mul, mul_comm ((w i).den : ℚ), mul_assoc, rat_den_mul_eq_num]
    push_cast; rfl
  choose u hu using hdiv_int
  have hu_eq : castVec ℚ u = (d : ℚ) • w := by
    ext i; simp only [castVec, Pi.smul_apply, smul_eq_mul]; exact hu i
  have hyu : matBilin ℤ G y₀ u = 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [← matBilin_rat_castVec_eq, hu_eq, map_smul, show matBilin ℚ G (castVec ℚ y₀) w = 0 from hw_ker,
      smul_zero, Int.cast_zero]
  -- Step 3: `castVec ℝ u` is not a real scalar multiple of `castVec ℝ y₀`!
  have hu_not_prop : ∀ c : ℝ, castVec ℝ u ≠ c • castVec ℝ y₀ := by
    intro c hc
    have hex : ∃ i : Fin n, y₀ i ≠ 0 := by
      by_contra! hall; exact hy₀_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hi₀R : (y₀ i₀ : ℝ) ≠ 0 := by exact_mod_cast hi₀
    have hc_eq : c = (((u i₀ : ℚ) / (y₀ i₀ : ℚ) : ℚ) : ℝ) := by
      have h1 := congrFun hc i₀
      simp only [castVec, Pi.smul_apply, smul_eq_mul] at h1
      push_cast; exact eq_div_of_mul_eq hi₀R h1.symm
    have hu_Q : castVec ℚ u = ((u i₀ : ℚ) / (y₀ i₀ : ℚ)) • castVec ℚ y₀ := by
      ext j
      have h1 := congrFun hc j
      simp only [castVec, Pi.smul_apply, smul_eq_mul, hc_eq] at h1
      have h2 : ((u j : ℚ) : ℝ) = (((u i₀ : ℚ) / (y₀ i₀ : ℚ) * (y₀ j : ℚ) : ℚ) : ℝ) := by
        simpa using h1
      exact Rat.cast_injective h2
    have hw_mem : w ∈ L_y := by
      rw [Submodule.mem_span_singleton]
      refine ⟨(d : ℚ)⁻¹ * ((u i₀ : ℚ) / (y₀ i₀ : ℚ)), ?_⟩
      rw [mul_smul, ← hu_Q, hu_eq, smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
    exact hw_not hw_mem
  -- Step 4: Apply `CollarThinness.quadratic_nonpos_of_pairing_null_zero` to `±C(castVec ℝ y₀)`!
  have hy_R_ne : castVec ℝ y₀ ≠ 0 := fun h => hy₀_ne (funext fun i => by
    have := congrFun h i; simp [castVec] at this; exact this)
  have hCy_ne : C (castVec ℝ y₀) ≠ 0 := fun h => hy_R_ne (C.injective (by rwa [map_zero]))
  have hCy_null : HGM.Lorentz.quadratic (C (castVec ℝ y₀)) = 0 := by
    change HGM.Lorentz.pairing (C (castVec ℝ y₀)) (C (castVec ℝ y₀)) = 0
    rw [← hC, matBilin_real_castVec_eq, hy₀_null, Int.cast_zero]
  have hCyu : HGM.Lorentz.pairing (C (castVec ℝ y₀)) (C (castVec ℝ u)) = 0 := by
    rw [← hC, matBilin_real_castVec_eq, hyu, Int.cast_zero]
  have hCu_lt : HGM.Lorentz.quadratic (C (castVec ℝ u)) < 0 := by
    rcases (HGM.Lorentz.quadratic_nonneg_iff (C (castVec ℝ y₀))).mp hCy_null.ge with hfut | hneg
    · obtain ⟨hle, heq0⟩ := quadratic_nonpos_of_pairing_null_zero hfut hCy_ne hCy_null hCyu
      apply lt_of_le_of_ne hle; intro h0
      obtain ⟨c, hc⟩ := heq0 h0
      exact hu_not_prop c (C.injective (by rw [map_smul]; exact hc))
    · have hpair' : HGM.Lorentz.pairing (-C (castVec ℝ y₀)) (C (castVec ℝ u)) = 0 := by
        rw [HGM.Lorentz.pairing_neg_left, hCyu, neg_zero]
      have hnull' : HGM.Lorentz.quadratic (-C (castVec ℝ y₀)) = 0 := by
        rw [HGM.Lorentz.quadratic_neg, hCy_null]
      obtain ⟨hle, heq0⟩ := quadratic_nonpos_of_pairing_null_zero hneg (neg_ne_zero.mpr hCy_ne) hnull' hpair'
      apply lt_of_le_of_ne hle; intro h0
      obtain ⟨c, hc⟩ := heq0 h0
      exact hu_not_prop (-c) (C.injective (by rw [map_smul, neg_smul, ← smul_neg]; exact hc))
  refine ⟨u, hyu, ?_⟩
  have hR : (matBilin ℤ G u u : ℝ) < 0 := by
    rw [← matBilin_real_castVec_eq, hC]; exact hCu_lt
  exact_mod_cast hR

/-- **Lemma 11.1 (Condition (7b) — Rational Null-Vector Escape)**:
Under Conditions (4)–(6) of Lemma 11.1 in any dimension `n ≥ 3` (working in `G = -B` of signature
`(1, n-1)`), if there exists a nonzero isotropic vector `y₀ : Fin n → ℤ` with
`matBilin ℤ G y₀ y₀ = 0`, `matBilin ℤ G y₀ p > 0` (i.e. `B(y₀, p) < 0`), and
`matBilin ℤ G y₀ v < 0` (i.e. `B(y₀, v) > 0`), then `[IntOrthGroup G : ⟨J, X⟩] = ∞` (`index = 0`). -/
theorem congruence_separator_null_escape {n : ℕ} {Q_fin : Type*} (hn : 3 ≤ n)
    (G : Matrix (Fin n) (Fin n) ℤ) (hG : G.transpose = G)
    (C : (Fin n → ℝ) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (hC : ∀ x y, matBilin ℝ G x y = HGM.Lorentz.pairing (C x) (C y))
    (X_mat Xinv_mat J_mat : Matrix (Fin n) (Fin n) ℤ)
    (X J : IntOrthGroup G)
    (hX : ∀ x, X.val x = (X_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hXinv : ∀ x, X⁻¹.val x = (Xinv_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hJ : ∀ x, J.val x = (J_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hJ2 : J * J = 1)
    (L_root : Set (Fin n → ℤ))
    (hL_X : ∀ r ∈ L_root, X_mat.mulVec r ∈ L_root)
    (hL_Xinv : ∀ r ∈ L_root, Xinv_mat.mulVec r ∈ L_root)
    (hL_J : ∀ r ∈ L_root, J_mat.mulVec r ∈ L_root)
    (p v : Fin n → ℤ) (hvL : v ∈ L_root)
    (N : ℤ)
    (hXp : X_mat.mulVec p = p)
    (hvv : matBilin ℤ G v v = -N)
    (hpv : 0 < matBilin ℤ G p v)
    (π : (Fin n → ℤ) → Q_fin) (O : Set Q_fin)
    (hvO : π v ∈ O)
    (hO_X : ∀ r ∈ L_root, π r ∈ O → π (X_mat.mulVec r) ∈ O)
    (hO_Xinv : ∀ r ∈ L_root, π r ∈ O → π (Xinv_mat.mulVec r) ∈ O)
    (hO_J : ∀ r ∈ L_root, π r ∈ O → π (J_mat.mulVec r) ∈ O)
    (hcross : ∀ r ∈ L_root, matBilin ℤ G r r = -N → 0 < matBilin ℤ G p r →
      matBilin ℤ G (J_mat.mulVec p) r ≤ 0 → π r ∉ O)
    (y₀ : Fin n → ℤ) (hy₀_ne : y₀ ≠ 0) (hy₀_null : matBilin ℤ G y₀ y₀ = 0)
    (hy₀_p : 0 < matBilin ℤ G y₀ p) (hy₀_v : matBilin ℤ G y₀ v < 0) :
    (Subgroup.closure ({J, X} : Set (IntOrthGroup G))).index = 0 := by
  have hbar := congruence_separator_orbit_barrier G X_mat Xinv_mat J_mat X J hX hXinv hJ hJ2
    L_root hL_X hL_Xinv hL_J p v hvL N hXp hvv hpv π O hvO hO_X hO_Xinv hO_J hcross
  obtain ⟨u, hyu, huu⟩ := exists_int_transverse_of_isotropic hn G C hC y₀ hy₀_ne hy₀_null
  -- Pass to `B = -G` (signature `(n-1, 1)`) via `intOrthGroupNegEquiv G`:
  let e := intOrthGroupNegEquiv G
  let Γ := Subgroup.closure ({J, X} : Set (IntOrthGroup G))
  have hneg_symm : (-G).transpose = -G := by rw [Matrix.transpose_neg, hG]
  have hy₀_B : matBilin ℤ (-G) y₀ y₀ = 0 := by rw [matBilin_neg_eq, hy₀_null, neg_zero]
  have hyu_B : matBilin ℤ (-G) y₀ u = 0 := by rw [matBilin_neg_eq, hyu, neg_zero]
  have huu_B : 0 < matBilin ℤ (-G) u u := by rw [matBilin_neg_eq]; omega
  have hpy₀_B : matBilin ℤ (-G) p y₀ < 0 := by
    rw [matBilin_neg_eq, (matBilin_isSymm ℤ hG).eq p y₀]; omega
  have hy₀v_B : 0 < matBilin ℤ (-G) y₀ v := by rw [matBilin_neg_eq]; omega
  have hlead : 0 < -2 * matBilin ℤ (-G) u u * matBilin ℤ (-G) p y₀ * matBilin ℤ (-G) y₀ v := by
    have h1 : 0 < (-2 * matBilin ℤ (-G) u u) * matBilin ℤ (-G) p y₀ :=
      mul_pos_of_neg_of_neg (by omega) hpy₀_B
    exact mul_pos h1 hy₀v_B
  have hbar_B : ∀ g ∈ Γ.map e.toMonoidHom,
      matBilin ℚ (-G) (g.val (castVec ℚ p)) (castVec ℚ v) ≤ 0 := by
    rintro _ ⟨g, hg, rfl⟩
    change matBilin ℚ (-G) (g.val (castVec ℚ p)) (castVec ℚ v) ≤ 0
    rw [matBilin_neg_eq]
    exact neg_nonpos.mpr (hbar g hg).le
  have hidx_map := index_eq_zero_of_eichler_escape (-G) hneg_symm (Γ.map e.toMonoidHom)
    y₀ u p v hy₀_B hyu_B hlead hbar_B
  rw [← Subgroup.index_map_equiv Γ e]
  exact hidx_map

set_option maxHeartbeats 800000 in
/-- **Signed Rational Companion Transfer (`11.1·07`, `11.1·01`)**:
Let `G : Matrix (Fin n) (Fin n) ℤ` be symmetric and nondegenerate, let `X, J ∈ IntOrthGroup G`
satisfy `[IntOrthGroup G : ⟨J, X⟩] = ∞` (`index = 0`), and let `T : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)`
be ANY rational linear equivalence conjugating integral linear equivalences `A, B₀ : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)`
preserving `stdIntLattice n` to `ε₁ • (J * X)` and `ε₂ • (-X)` for arbitrary independent signs
`ε₁, ε₂ ∈ {1, -1}` (with pulled-back rational form `R(x, y) = matBilin ℚ G (T x) (T y)`).
Then `Γ₀ := ⟨A, B₀⟩` has infinite index (`index = 0`) in the full integral orthogonal group
`O(R)(ℤ^n)`! -/
theorem signed_companion_thin_transfer {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℤ)
    (X J : IntOrthGroup G)
    (hidx : (Subgroup.closure ({J, X} : Set (IntOrthGroup G))).index = 0)
    (T : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
    (A B₀ : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
    (hA_lat : ∀ x, A x ∈ stdIntLattice n ↔ x ∈ stdIntLattice n)
    (hB_lat : ∀ x, B₀ x ∈ stdIntLattice n ↔ x ∈ stdIntLattice n)
    (sA sB : Bool)
    (hTA : ∀ x, T (A x) = (if sA then (1 : ℚ) else -1) • (J * X).val (T x))
    (hTB : ∀ x, T (B₀ x) = (if sB then (1 : ℚ) else -1) • (-(X.val (T x)))) :
    let R : LinearMap.BilinForm ℚ (Fin n → ℚ) :=
      (matBilin ℚ G).comp T.toLinearMap T.toLinearMap
    let O_Z : Subgroup ((Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) :=
      { carrier := {g | (∀ x y, R (g x) (g y) = R x y) ∧
          (∀ x, g x ∈ stdIntLattice n ↔ x ∈ stdIntLattice n)}
        one_mem' := ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩
        mul_mem' := fun hg hh => ⟨fun x y => (hg.1 _ _).trans (hh.1 _ _),
          fun x => (hg.2 _).trans (hh.2 _)⟩
        inv_mem' := fun {g} hg => ⟨fun x y => by
            have := hg.1 (g⁻¹ x) (g⁻¹ y); simpa using this.symm,
          fun x => by have := hg.2 (g⁻¹ x); simpa using this.symm⟩ }
    let Γ₀ : Subgroup ((Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) := Subgroup.closure {A, B₀}
    Γ₀ ≤ O_Z ∧ Γ₀.relIndex O_Z = 0 := by
  intro R O_Z Γ₀
  -- Step 1: Every `g ∈ Γ₀` maps under conjugation by `T` into `O(G)` and lies in `⟨J, X, -I⟩`!
  let sgnElem (b : Bool) : IntOrthGroup G := if b then 1 else negIntOrth G
  have hsgn_app : ∀ (b : Bool) (y : Fin n → ℚ),
      (sgnElem b).val y = (if b then (1 : ℚ) else -1) • y := fun b y => by
    cases b <;> simp [sgnElem, negIntOrth]
  let A_G : IntOrthGroup G := sgnElem sA * (J * X)
  let B_G : IntOrthGroup G := sgnElem sB * (negIntOrth G * X)
  have hTA' : ∀ x, T (A x) = A_G.val (T x) := fun x => by
    rw [hTA x]; change _ = (sgnElem sA).val ((J * X).val (T x)); rw [hsgn_app]
  have hTB' : ∀ x, T (B₀ x) = B_G.val (T x) := fun x => by
    rw [hTB x]; change _ = (sgnElem sB).val (-(X.val (T x))); rw [hsgn_app]
  have hA_O : A ∈ O_Z := ⟨fun x y => by
    change matBilin ℚ G (T (A x)) (T (A y)) = matBilin ℚ G (T x) (T y)
    rw [hTA', hTA']; exact A_G.property.1 (T x) (T y), hA_lat⟩
  have hB_O : B₀ ∈ O_Z := ⟨fun x y => by
    change matBilin ℚ G (T (B₀ x)) (T (B₀ y)) = matBilin ℚ G (T x) (T y)
    rw [hTB', hTB']; exact B_G.property.1 (T x) (T y), hB_lat⟩
  have hΓ_le : Γ₀ ≤ O_Z := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact hA_O
    · exact hB_O
  refine ⟨hΓ_le, ?_⟩
  -- Step 2: `⟨J, X, -I⟩` still has index `0` in `IntOrthGroup G`, and `⟨A_G, B_G⟩ ≤ ⟨J, X, -I⟩`!
  let Δ_pm : Subgroup (IntOrthGroup G) :=
    Subgroup.closure ({negIntOrth G, J, X} : Set (IntOrthGroup G))
  have hΔ_idx : Δ_pm.index = 0 := by
    let Δ₀ := Subgroup.closure ({J, X} : Set (IntOrthGroup G))
    have hle : Δ₀ ≤ Δ_pm := Subgroup.closure_mono (by intro x hx; simp_all)
    have hni_inv : (negIntOrth G)⁻¹ = negIntOrth G := inv_eq_of_mul_eq_one_left (negIntOrth_sq G)
    -- `[Δ_pm : Δ₀] ≤ 2` since `negIntOrth G` is central of order `2`!
    have hrel_ne : Δ₀.relIndex Δ_pm ≠ 0 := by
      have hcard : ∀ g ∈ Δ_pm, g ∈ Δ₀ ∨ negIntOrth G * g ∈ Δ₀ := by
        intro g hg
        induction hg using Subgroup.closure_induction with
        | mem x hx =>
          rcases hx with rfl | rfl | rfl
          · right; rw [negIntOrth_sq]; exact Δ₀.one_mem
          · left; exact Subgroup.subset_closure (by simp)
          · left; exact Subgroup.subset_closure (by simp)
        | one => left; exact Δ₀.one_mem
        | mul a b _ _ iha ihb =>
          rcases iha with ha | ha <;> rcases ihb with hb | hb
          · left; exact Δ₀.mul_mem ha hb
          · right
            have : negIntOrth G * (a * b) = a * (negIntOrth G * b) := by
              rw [← mul_assoc, negIntOrth_mul_comm, mul_assoc]
            rw [this]; exact Δ₀.mul_mem ha hb
          · right; rw [← mul_assoc]; exact Δ₀.mul_mem ha hb
          · left
            have : a * b = (negIntOrth G * a) * (negIntOrth G * b) := by
              calc a * b = a * (1 * b) := by rw [one_mul]
                _ = a * ((negIntOrth G * negIntOrth G) * b) := by rw [negIntOrth_sq]
                _ = (a * negIntOrth G) * (negIntOrth G * b) := by simp only [mul_assoc]
                _ = (negIntOrth G * a) * (negIntOrth G * b) := by rw [← negIntOrth_mul_comm]
            rw [this]; exact Δ₀.mul_mem ha hb
        | inv a _ iha =>
          rcases iha with ha | ha
          · left; exact Δ₀.inv_mem ha
          · right
            have hinv : (negIntOrth G * a)⁻¹ = negIntOrth G * a⁻¹ := by
              rw [mul_inv_rev, hni_inv, ← negIntOrth_mul_comm]
            rw [← hinv]; exact Δ₀.inv_mem ha
      have hfin : Finite (Δ_pm ⧸ Δ₀.subgroupOf Δ_pm) := by
        have hsurj : Function.Surjective (fun b : Bool =>
            QuotientGroup.mk (s := Δ₀.subgroupOf Δ_pm)
              ⟨if b then 1 else negIntOrth G,
                by cases b; exact Subgroup.subset_closure (by simp); exact Δ_pm.one_mem⟩) := by
          rintro ⟨⟨g, hg⟩⟩
          rcases hcard g hg with h | h
          · refine ⟨true, QuotientGroup.eq.mpr ?_⟩
            change (1 : IntOrthGroup G)⁻¹ * g ∈ Δ₀; simpa using h
          · refine ⟨false, QuotientGroup.eq.mpr ?_⟩
            change (negIntOrth G)⁻¹ * g ∈ Δ₀
            rwa [hni_inv]
        exact Finite.of_surjective _ hsurj
      have hpos : 0 < Δ₀.relIndex Δ_pm := by
        rw [Subgroup.relIndex, Subgroup.index_eq_card]; exact Nat.card_pos
      exact hpos.ne'
    have hmul := Subgroup.relIndex_mul_index hle
    rw [hidx] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hrel_ne
  -- Step 3: Commensurability — find `N_c = d₁ * d₂ > 0` such that `g ∈ IntOrthGroup G` with
  -- `g ≡ I (mod N_c)` satisfies `T⁻¹ ∘ g ∘ T ∈ O_Z`!
  let M_T := LinearMap.toMatrix' T.toLinearMap
  let M_Ti := LinearMap.toMatrix' T.symm.toLinearMap
  let d₁ : ℕ := ∏ i : Fin n, ∏ j : Fin n, (M_T i j).den
  let d₂ : ℕ := ∏ i : Fin n, ∏ j : Fin n, (M_Ti i j).den
  have hd₁ : 0 < d₁ := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (M_T i j).pos
  have hd₂ : 0 < d₂ := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (M_Ti i j).pos
  let N_c : ℕ := d₁ * d₂
  have hNc : 0 < N_c := Nat.mul_pos hd₁ hd₂
  have hT_int : ∀ x ∈ stdIntLattice n, (d₁ : ℚ) • T x ∈ stdIntLattice n := by
    intro x hx i
    have hmul : T x i = ∑ j : Fin n, M_T i j * x j := by
      have := congrFun (LinearMap.toMatrix'_mulVec T.toLinearMap x) i
      simpa [M_T, Matrix.mulVec, dotProduct] using this.symm
    simp only [Pi.smul_apply, smul_eq_mul, hmul, Finset.mul_sum]
    have hterm : ∀ j : Fin n, ∃ z : ℤ, (z : ℚ) = (d₁ : ℚ) * (M_T i j * x j) := fun j => by
      obtain ⟨xj, hxj⟩ := hx j
      have hdvd : (M_T i j).den ∣ d₁ :=
        dvd_trans (Finset.dvd_prod_of_mem (fun j' => (M_T i j').den) (Finset.mem_univ j))
          (Finset.dvd_prod_of_mem (fun i' => ∏ j' : Fin n, (M_T i' j').den) (Finset.mem_univ i))
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨(k : ℤ) * (M_T i j).num * xj, ?_⟩
      rw [← hxj, hk, Nat.cast_mul, mul_comm ((M_T i j).den : ℚ), ← mul_assoc, mul_assoc (k : ℚ),
        rat_den_mul_eq_num]; push_cast; ring
    choose z hz using hterm
    refine ⟨∑ j : Fin n, z j, ?_⟩; push_cast; exact Finset.sum_congr rfl fun j _ => hz j
  have hTi_int : ∀ x ∈ stdIntLattice n, (d₂ : ℚ) • T.symm x ∈ stdIntLattice n := by
    intro x hx i
    have hmul : T.symm x i = ∑ j : Fin n, M_Ti i j * x j := by
      have := congrFun (LinearMap.toMatrix'_mulVec T.symm.toLinearMap x) i
      simpa [M_Ti, Matrix.mulVec, dotProduct] using this.symm
    simp only [Pi.smul_apply, smul_eq_mul, hmul, Finset.mul_sum]
    have hterm : ∀ j : Fin n, ∃ z : ℤ, (z : ℚ) = (d₂ : ℚ) * (M_Ti i j * x j) := fun j => by
      obtain ⟨xj, hxj⟩ := hx j
      have hdvd : (M_Ti i j).den ∣ d₂ :=
        dvd_trans (Finset.dvd_prod_of_mem (fun j' => (M_Ti i j').den) (Finset.mem_univ j))
          (Finset.dvd_prod_of_mem (fun i' => ∏ j' : Fin n, (M_Ti i' j').den) (Finset.mem_univ i))
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨(k : ℤ) * (M_Ti i j).num * xj, ?_⟩
      rw [← hxj, hk, Nat.cast_mul, mul_comm ((M_Ti i j).den : ℚ), ← mul_assoc, mul_assoc (k : ℚ),
        rat_den_mul_eq_num]; push_cast; ring
    choose z hz using hterm
    refine ⟨∑ j : Fin n, z j, ?_⟩; push_cast; exact Finset.sum_congr rfl fun j _ => hz j
  have hsingle_lat : ∀ j : Fin n, (Pi.single j (1 : ℚ) : Fin n → ℚ) ∈ stdIntLattice n := fun j k => by
    by_cases h : k = j
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Pi.single_eq_of_ne h]⟩
  let intMat (g : IntOrthGroup G) : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => Classical.choose ((g.property.2 (Pi.single j 1)).mpr (hsingle_lat j) i)
  have hintMat_spec : ∀ (g : IntOrthGroup G) (i j : Fin n),
      (intMat g i j : ℚ) = g.val (Pi.single j 1) i := fun g i j =>
    Classical.choose_spec ((g.property.2 (Pi.single j 1)).mpr (hsingle_lat j) i)
  have hintMat_mul : ∀ (g h : IntOrthGroup G), intMat (g * h) = intMat g * intMat h := by
    intro g h; ext i j
    apply Int.cast_injective (α := ℚ)
    rw [hintMat_spec, Matrix.mul_apply, Int.cast_sum]
    have hvec : ∀ v : Fin n → ℚ, v = ∑ k : Fin n, v k • Pi.single k (1 : ℚ) := fun v => by
      ext m; simp [Pi.single_apply]
    change g.val (h.val (Pi.single j 1)) i = _
    conv_lhs => rw [hvec (h.val (Pi.single j 1)), map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, hintMat_spec]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hintMat_one : intMat (1 : IntOrthGroup G) = 1 := by
    ext i j; apply Int.cast_injective (α := ℚ)
    rw [hintMat_spec]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  let redHom : IntOrthGroup G →* (Matrix (Fin n) (Fin n) (ZMod N_c))ˣ :=
    MonoidHom.toHomUnits
      { toFun := fun g => (intMat g).map (Int.castRingHom (ZMod N_c))
        map_one' := by
          rw [hintMat_one]; ext i j
          by_cases h : i = j <;> simp [Matrix.one_apply, h]
        map_mul' := fun g h => by
          rw [hintMat_mul]; ext i j; simp [Matrix.mul_apply] }
  let K_c : Subgroup (IntOrthGroup G) := redHom.ker
  haveI : NeZero N_c := ⟨hNc.ne'⟩
  have hKc_fin : Finite (IntOrthGroup G ⧸ K_c) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective redHom)
  have hKc_idx_ne : K_c.index ≠ 0 := by
    rw [Subgroup.index_eq_card]; exact Nat.card_pos.ne'
  -- Every `g ∈ K_c` conjugates via `T ≪≫ₗ g ≪≫ₗ T.symm` (i.e. `x ↦ T.symm (g (T x))`) into `O_Z`!
  have hKc_to_OZ : ∀ g ∈ K_c, T.trans (g.val.trans T.symm) ∈ O_Z := by
    intro g hg
    have hstep_lat : ∀ (h : IntOrthGroup G), h ∈ K_c →
        ∀ x ∈ stdIntLattice n, (T.symm (h.val (T x))) ∈ stdIntLattice n := by
      intro h hh x hx
      have hdiff_mem : ∀ y ∈ stdIntLattice n, (1 / (N_c : ℚ)) • (h.val y - y) ∈ stdIntLattice n := by
        intro y hy
        choose yz hyz using hy
        have hcong_h : ∀ i j : Fin n, (N_c : ℤ) ∣ (intMat h i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j) := by
          intro i j
          have h1 : (intMat h i j : ZMod N_c) = ((1 : Matrix (Fin n) (Fin n) ℤ) i j : ZMod N_c) := by
            have hval := congrArg Units.val (show redHom h = 1 from hh)
            have hij := congrFun (congrFun hval i) j
            by_cases h' : i = j <;> simpa [redHom, Matrix.one_apply, h'] using hij
          rw [← sub_eq_zero] at h1
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using h1)
        choose qm hqm using hcong_h
        intro i
        refine ⟨∑ j : Fin n, qm i j * yz j, ?_⟩
        have hvec : y = ∑ j : Fin n, y j • Pi.single j (1 : ℚ) := by ext k; simp [Pi.single_apply]
        have hy_eval : h.val y i - y i =
            ∑ j : Fin n, ((intMat h i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ℚ) * y j := by
          conv_lhs => rw [hvec, map_sum]
          simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hintMat_spec h i j]
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]; ring
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hy_eval, one_div]
        have hNcQ : (N_c : ℚ) ≠ 0 := by exact_mod_cast hNc.ne'
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Int.cast_sub, hqm i j, ← hyz j]; push_cast; field_simp [hNcQ]
      have hy : (d₁ : ℚ) • T x ∈ stdIntLattice n := hT_int x hx
      have hd_diff := hdiff_mem ((d₁ : ℚ) • T x) hy
      have hTi_diff := hTi_int _ hd_diff
      have hkey : (d₂ : ℚ) • T.symm ((1 / (N_c : ℚ)) • (h.val ((d₁ : ℚ) • T x) - (d₁ : ℚ) • T x)) =
          T.symm (h.val (T x)) - x := by
        rw [map_smul, map_sub, map_smul, map_smul, map_smul, T.symm_apply_apply,
          ← smul_sub, smul_smul, smul_smul]
        have hd1Q : (d₁ : ℚ) ≠ 0 := by exact_mod_cast hd₁.ne'
        have hd2Q : (d₂ : ℚ) ≠ 0 := by exact_mod_cast hd₂.ne'
        have hcoeff : (d₂ : ℚ) * (1 / (N_c : ℚ)) * (d₁ : ℚ) = 1 := by
          dsimp only [N_c]; push_cast; field_simp [hd1Q, hd2Q]
        rw [hcoeff, one_smul]
      rw [hkey] at hTi_diff
      intro i
      obtain ⟨a, ha⟩ := hTi_diff i
      obtain ⟨b, hb⟩ := hx i
      refine ⟨a + b, ?_⟩
      simp only [Pi.sub_apply] at ha
      push_cast; linarith
    refine ⟨fun x y => ?_, fun x => ⟨fun hx => ?_, fun hx => hstep_lat g hg x hx⟩⟩
    · change matBilin ℚ G (T (T.symm (g.val (T x)))) (T (T.symm (g.val (T y)))) =
        matBilin ℚ G (T x) (T y)
      rw [T.apply_symm_apply, T.apply_symm_apply]; exact g.property.1 (T x) (T y)
    · have hinv := hstep_lat g⁻¹ (K_c.inv_mem hg) (T.symm (g.val (T x))) hx
      have hgg : g⁻¹.val (g.val (T x)) = T x := by
        change (g⁻¹ * g).val (T x) = T x; rw [inv_mul_cancel]; rfl
      rw [T.apply_symm_apply, hgg, T.symm_apply_apply] at hinv
      exact hinv
  -- Step 4: If `Γ₀.relIndex O_Z ≠ 0`, then `O_Z ⧸ Γ₀.subgroupOf O_Z` is finite, forcing
  -- `K_c ⧸ (Δ_pm ⊓ K_c).subgroupOf K_c` finite, contradicting `Δ_pm.index = 0`!
  by_contra hrel0
  have hfin_OZ : Finite (O_Z ⧸ Γ₀.subgroupOf O_Z) := by
    have hpos : 0 < Nat.card (O_Z ⧸ Γ₀.subgroupOf O_Z) := by
      rw [← Subgroup.index_eq_card]; exact Nat.pos_of_ne_zero hrel0
    exact Nat.finite_of_card_ne_zero hpos.ne'
  let conjHom : K_c →* O_Z :=
    { toFun := fun g => ⟨T.trans (g.val.val.trans T.symm), hKc_to_OZ g.val g.property⟩
      map_one' := Subtype.ext (LinearEquiv.ext fun x => by simp)
      map_mul' := fun g h => Subtype.ext (LinearEquiv.ext fun x => by simp) }
  let Φ : K_c → (O_Z ⧸ Γ₀.subgroupOf O_Z) := fun g => QuotientGroup.mk (conjHom g)
  have hΓ_in_Δ : ∀ γ ∈ Γ₀, ∃ h ∈ Δ_pm, ∀ x, T (γ x) = h.val (T x) := by
    intro γ hγ
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · refine ⟨A_G, ?_, hTA'⟩
        have hs : sgnElem sA ∈ Δ_pm := by
          cases sA
          · exact Subgroup.subset_closure (by simp [sgnElem])
          · exact Δ_pm.one_mem
        exact Δ_pm.mul_mem hs (Δ_pm.mul_mem (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp)))
      · refine ⟨B_G, ?_, hTB'⟩
        have hs : sgnElem sB ∈ Δ_pm := by
          cases sB
          · exact Subgroup.subset_closure (by simp [sgnElem])
          · exact Δ_pm.one_mem
        exact Δ_pm.mul_mem hs (Δ_pm.mul_mem (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp)))
    | one => exact ⟨1, Δ_pm.one_mem, fun _ => rfl⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨ha, haΔ, hTa⟩ := iha
      obtain ⟨hb, hbΔ, hTb⟩ := ihb
      exact ⟨ha * hb, Δ_pm.mul_mem haΔ hbΔ, fun x => by
        change T (a (b x)) = ha.val (hb.val (T x)); rw [hTa, hTb]⟩
    | inv a _ iha =>
      obtain ⟨ha, haΔ, hTa⟩ := iha
      exact ⟨ha⁻¹, Δ_pm.inv_mem haΔ, fun x => by
        apply ha.val.injective
        have h1 : ha.val (ha⁻¹.val (T x)) = T x := by
          change (ha * ha⁻¹).val (T x) = T x; rw [mul_inv_cancel]; rfl
        have haa : a (a⁻¹ x) = x := by
          change (a * a⁻¹) x = x; rw [mul_inv_cancel]; rfl
        rw [h1, ← hTa (a⁻¹ x), haa]⟩
  have hdesc : ∀ a b : K_c, Φ a = Φ b → a.val⁻¹ * b.val ∈ Δ_pm := by
    intro a b hab
    have hmem : (conjHom a)⁻¹ * conjHom b ∈ Γ₀.subgroupOf O_Z := QuotientGroup.eq.mp hab
    have hγ : ((conjHom a)⁻¹ * conjHom b).val ∈ Γ₀ := hmem
    obtain ⟨h, hΔ, hTh⟩ := hΓ_in_Δ _ hγ
    have heq : a.val⁻¹ * b.val = h := by
      apply Subtype.ext; apply LinearEquiv.ext; intro y
      have h1 := hTh (T.symm y)
      rw [T.apply_symm_apply] at h1
      rw [← h1]
      have hinv_a : (conjHom a)⁻¹.val = T.trans (a.val⁻¹.val.trans T.symm) := by
        apply LinearEquiv.ext; intro x
        have hmul := congrArg (fun e : O_Z => e.val x) (mul_inv_cancel (conjHom a))
        change T.symm (a.val.val (T ((conjHom a)⁻¹.val x))) = x at hmul
        change (conjHom a)⁻¹.val x = T.symm (a.val⁻¹.val (T x))
        apply T.injective; rw [T.apply_symm_apply]
        apply a.val.val.injective
        have h2 : a.val.val (a.val⁻¹.val (T x)) = T x := by
          change (a.val * a.val⁻¹).val (T x) = T x; rw [mul_inv_cancel]; rfl
        rw [h2]; exact (T.symm.injective (by rw [T.symm_apply_apply]; exact hmul))
      change (a.val⁻¹ * b.val).val y = T (((conjHom a)⁻¹.val ((conjHom b).val (T.symm y))))
      rw [hinv_a]
      simp [conjHom]
    rwa [heq]
  have hfin_Kc : Finite (K_c ⧸ Δ_pm.subgroupOf K_c) := by
    let H : Subgroup K_c := (Γ₀.subgroupOf O_Z).comap conjHom
    have hH_le : H ≤ Δ_pm.subgroupOf K_c := by
      intro g hg
      have h1 : Φ 1 = Φ g := QuotientGroup.eq.mpr (by
        change (conjHom 1)⁻¹ * conjHom g ∈ Γ₀.subgroupOf O_Z
        rw [conjHom.map_one, inv_one, one_mul]; exact hg)
      have h2 := hdesc 1 g h1
      change g.val ∈ Δ_pm
      simpa only [OneMemClass.coe_one, inv_one, one_mul] using h2
    have hH_fin : Finite (K_c ⧸ H) := by
      let qmap : (K_c ⧸ H) → (O_Z ⧸ Γ₀.subgroupOf O_Z) :=
        Quotient.lift Φ fun a b hab => by
          have h1 : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
          have h2 : (conjHom a)⁻¹ * conjHom b ∈ Γ₀.subgroupOf O_Z := by
            have h3 : conjHom (a⁻¹ * b) ∈ Γ₀.subgroupOf O_Z := h1
            rwa [conjHom.map_mul, conjHom.map_inv] at h3
          exact QuotientGroup.eq.mpr h2
      have hq_inj : Function.Injective qmap := by
        rintro ⟨a⟩ ⟨b⟩ hab
        apply QuotientGroup.eq.mpr
        change conjHom (a⁻¹ * b) ∈ Γ₀.subgroupOf O_Z
        rw [conjHom.map_mul, conjHom.map_inv]
        exact QuotientGroup.eq.mp hab
      exact Finite.of_injective qmap hq_inj
    let surjMap : (K_c ⧸ H) → (K_c ⧸ Δ_pm.subgroupOf K_c) :=
      Quotient.lift (fun a : K_c => (a : K_c ⧸ Δ_pm.subgroupOf K_c)) fun a b hab =>
        QuotientGroup.eq.mpr (hH_le (QuotientGroup.leftRel_apply.mp hab))
    have hsurj : Function.Surjective surjMap := by
      rintro ⟨a⟩; exact ⟨QuotientGroup.mk a, rfl⟩
    exact Finite.of_surjective surjMap hsurj
  -- Finally: `[IntOrthGroup G : Δ_pm ⊓ K_c] = [K_c : Δ_pm ⊓ K_c] * [IntOrthGroup G : K_c] ≠ 0`,
  -- contradicting `Δ_pm.index = 0`!
  have hrel_Kc : (Δ_pm ⊓ K_c).relIndex K_c ≠ 0 := by
    have hpos : 0 < Nat.card (K_c ⧸ Δ_pm.subgroupOf K_c) := Nat.card_pos
    have heq : (Δ_pm ⊓ K_c).subgroupOf K_c = Δ_pm.subgroupOf K_c := by
      ext g; simp
    rw [Subgroup.relIndex, heq, Subgroup.index_eq_card]
    exact hpos.ne'
  have hinf_idx_ne : (Δ_pm ⊓ K_c).index ≠ 0 := by
    rw [← Subgroup.relIndex_mul_index (inf_le_right : Δ_pm ⊓ K_c ≤ K_c)]
    exact mul_ne_zero hrel_Kc hKc_idx_ne
  have hmul_Δ := Subgroup.relIndex_mul_index (inf_le_left : Δ_pm ⊓ K_c ≤ Δ_pm)
  rw [hΔ_idx, mul_zero] at hmul_Δ
  exact hinf_idx_ne hmul_Δ.symm

/-- **Complete Lemma 11.1 (`lem:congruence-separator`)**:
Unified infinite-index criterion for arbitrary odd `n ≥ 3` and arbitrary monic integral `(f, g)`
of degree `n`, supporting BOTH Condition (7a) (hyperbolic two-reflection escape) AND Condition (7b)
(rational null-vector escape) together with a signed rational intertwiner `T ∈ GL_n(ℚ)`
(`ε₁, ε₂ ∈ {±1}`). -/
theorem congruence_separator_complete {n : ℕ} {Q_fin : Type*} (hn : 3 ≤ n)
    (G : Matrix (Fin n) (Fin n) ℤ) (hG : G.transpose = G)
    (C : (Fin n → ℝ) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (hC : ∀ x y, matBilin ℝ G x y = HGM.Lorentz.pairing (C x) (C y))
    (X_mat Xinv_mat J_mat : Matrix (Fin n) (Fin n) ℤ)
    (X J : IntOrthGroup G)
    (hX : ∀ x, X.val x = (X_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hXinv : ∀ x, X⁻¹.val x = (Xinv_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hJ : ∀ x, J.val x = (J_mat.map (Int.castRingHom ℚ)).mulVec x)
    (hJ2 : J * J = 1)
    (L_root : Set (Fin n → ℤ))
    (hL_X : ∀ r ∈ L_root, X_mat.mulVec r ∈ L_root)
    (hL_Xinv : ∀ r ∈ L_root, Xinv_mat.mulVec r ∈ L_root)
    (hL_J : ∀ r ∈ L_root, J_mat.mulVec r ∈ L_root)
    (p v : Fin n → ℤ) (hvL : v ∈ L_root)
    (N : ℤ) (hN : 0 < N)
    (hXp : X_mat.mulVec p = p)
    (hvv : matBilin ℤ G v v = -N)
    (hpv : 0 < matBilin ℤ G p v)
    (π : (Fin n → ℤ) → Q_fin) (O : Set Q_fin)
    (hvO : π v ∈ O)
    (hO_X : ∀ r ∈ L_root, π r ∈ O → π (X_mat.mulVec r) ∈ O)
    (hO_Xinv : ∀ r ∈ L_root, π r ∈ O → π (Xinv_mat.mulVec r) ∈ O)
    (hO_J : ∀ r ∈ L_root, π r ∈ O → π (J_mat.mulVec r) ∈ O)
    (hcross : ∀ r ∈ L_root, matBilin ℤ G r r = -N → 0 < matBilin ℤ G p r →
      matBilin ℤ G (J_mat.mulVec p) r ≤ 0 → π r ∉ O)
    -- Condition (7): EITHER (7a) hyperbolic two-reflection escape OR (7b) rational null-vector escape
    (hescape :
      (∃ (w : Fin n → ℤ) (M₀ : ℤ) (s_v s_w : IntOrthGroup G),
        N < M₀ ∧ matBilin ℤ G w w = -N ∧ 0 < matBilin ℤ G p w ∧ matBilin ℤ G v w = M₀ ∧
        (∀ x, s_v.val x = x + ((2 * matBilin ℚ G (castVec ℚ v) x / (N : ℚ)) • castVec ℚ v)) ∧
        (∀ x, s_w.val x = x + ((2 * matBilin ℚ G (castVec ℚ w) x / (N : ℚ)) • castVec ℚ w))) ∨
      (∃ y₀ : Fin n → ℤ, y₀ ≠ 0 ∧ matBilin ℤ G y₀ y₀ = 0 ∧
        0 < matBilin ℤ G y₀ p ∧ matBilin ℤ G y₀ v < 0))
    -- Condition (4): signed rational intertwiner `T` to integral companion pair `(A, B₀)`
    (T : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
    (A B₀ : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
    (hA_lat : ∀ x, A x ∈ stdIntLattice n ↔ x ∈ stdIntLattice n)
    (hB_lat : ∀ x, B₀ x ∈ stdIntLattice n ↔ x ∈ stdIntLattice n)
    (sA sB : Bool)
    (hTA : ∀ x, T (A x) = (if sA then (1 : ℚ) else -1) • (J * X).val (T x))
    (hTB : ∀ x, T (B₀ x) = (if sB then (1 : ℚ) else -1) • (-(X.val (T x)))) :
    let R : LinearMap.BilinForm ℚ (Fin n → ℚ) :=
      (matBilin ℚ G).comp T.toLinearMap T.toLinearMap
    let O_Z : Subgroup ((Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)) :=
      { carrier := {g | (∀ x y, R (g x) (g y) = R x y) ∧
          (∀ x, g x ∈ stdIntLattice n ↔ x ∈ stdIntLattice n)}
        one_mem' := ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩
        mul_mem' := fun hg hh => ⟨fun x y => (hg.1 _ _).trans (hh.1 _ _),
          fun x => (hg.2 _).trans (hh.2 _)⟩
        inv_mem' := fun {g} hg => ⟨fun x y => by
            have := hg.1 (g⁻¹ x) (g⁻¹ y); simpa using this.symm,
          fun x => by have := hg.2 (g⁻¹ x); simpa using this.symm⟩ }
    (Subgroup.closure ({J, X} : Set (IntOrthGroup G))).index = 0 ∧
    Subgroup.closure ({A, B₀} : Set ((Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))) ≤ O_Z ∧
    (Subgroup.closure ({A, B₀} : Set ((Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ)))).relIndex O_Z = 0 := by
  have hidx : (Subgroup.closure ({J, X} : Set (IntOrthGroup G))).index = 0 := by
    rcases hescape with ⟨w, M₀, s_v, s_w, hM₀, hww, hpw, hvw, hsv, hsw⟩ |
      ⟨y₀, hy₀_ne, hy₀_null, hy₀_p, hy₀_v⟩
    · exact HGM.Lorentzian.CongruenceBarrier.congruence_separator_two_reflections G hG
        X_mat Xinv_mat J_mat X J hX hXinv hJ hJ2 L_root hL_X hL_Xinv hL_J p v w hvL N M₀ hN hM₀
        hXp hvv hww hpv hpw hvw π O hvO hO_X hO_Xinv hO_J hcross s_v s_w hsv hsw
    · exact congruence_separator_null_escape hn G hG C hC
        X_mat Xinv_mat J_mat X J hX hXinv hJ hJ2 L_root hL_X hL_Xinv hL_J p v hvL N
        hXp hvv hpv π O hvO hO_X hO_Xinv hO_J hcross y₀ hy₀_ne hy₀_null hy₀_p hy₀_v
  obtain ⟨hle, hrel⟩ := signed_companion_thin_transfer G X J hidx T A B₀ hA_lat hB_lat sA sB hTA hTB
  exact ⟨hidx, hle, hrel⟩

/-! ### 2. Lemma 9.6 (`lem:separator-cert`): Unit-Circle Spectrum, Minimal Order & General Certificate -/

/-- **Lorentzian Fixed-Null Spectral Theorem (`X9-1630·01`)**:
For ANY finite-dimensional real Lorentzian space `(V, Q)` of signature `(1, n-1)` (`n ≥ 2`), any
`Q`-isometry `L : V ≃ₗ[ℝ] V`, and any nonzero fixed null vector `u : V` (`u ≠ 0`, `L u = u`,
`Q u u = 0`), every complex root of `charpoly L` lies on the unit circle. -/
theorem lorentz_unit_spectrum_of_fixed_null {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (hdim : Module.finrank ℝ V = n)
    (Q : LinearMap.BilinForm ℝ V)
    (F : V ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (hF : ∀ x y, Q x y = HGM.Lorentz.pairing (F x) (F y))
    (L : V ≃ₗ[ℝ] V) (hL : ∀ x y, Q (L x) (L y) = Q x y)
    (u : V) (hu_ne : u ≠ 0) (hLu : L u = u) (hu_null : Q u u = 0) :
    HGM.UnitCircle.UnitCircleRoots L.toLinearMap.charpoly := by
  have hQ_symm : Q.IsSymm := ⟨fun x y => by
    rw [hF, hF]; dsimp [HGM.Lorentz.pairing]; rw [mul_comm (F x).1, real_inner_comm]⟩
  let B : Module.Basis (Fin n) ℝ V := Module.finBasisOfFinrankEq ℝ V hdim
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix B B L.toLinearMap
  intro z hz
  by_cases hz1 : z = 1
  · subst hz1; simp
  -- Step 1: `z` is an eigenvalue of `M.map Complex.ofReal`, yielding nonzero `w : Fin n → ℂ`.
  have hdet0 : (Matrix.scalar (Fin n) z - M.map Complex.ofReal).det = 0 := by
    have hch : L.toLinearMap.charpoly = M.charpoly := (LinearMap.charpoly_toMatrix L.toLinearMap B).symm
    rw [hch] at hz
    have h1 : Polynomial.eval z (M.map Complex.ofReal).charpoly = 0 := by
      have hmap : (M.map Complex.ofReal).charpoly = M.charpoly.map (algebraMap ℝ ℂ) := by
        simpa using Matrix.charpoly_map M (algebraMap ℝ ℂ)
      rw [hmap, Polynomial.eval_map]; exact hz
    have heval : Polynomial.eval z (M.map Complex.ofReal).charpoly =
        (Matrix.scalar (Fin n) z - M.map Complex.ofReal).det := by
      rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1; ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix, Matrix.scalar_apply]
      · simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
    rw [← heval]; exact h1
  obtain ⟨w, hw_ne, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hMw' : (M.map Complex.ofReal).mulVec w = z • w := by
    have h1 : ∀ i, z * w i - ((M.map Complex.ofReal).mulVec w) i = 0 := fun i => by
      have := congrFun hMw i
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal] using this
    ext i; simp only [Pi.smul_apply, smul_eq_mul]; exact (sub_eq_zero.mp (h1 i)).symm
  -- Step 2: Split `w` into real vectors `a, b ∈ V` with `L a = x•a - y•b`, `L b = y•a + x•b`.
  let a : V := ∑ i : Fin n, (w i).re • B i
  let b : V := ∑ i : Fin n, (w i).im • B i
  have ha_repr : ∀ i : Fin n, B.repr a i = (w i).re := fun i => by
    simp [a, map_sum, map_smul, Finsupp.single_apply]
  have hb_repr : ∀ i : Fin n, B.repr b i = (w i).im := fun i => by
    simp [b, map_sum, map_smul, Finsupp.single_apply]
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0; push_neg at h0
    apply hw_ne; ext i
    have ha0 : (w i).re = 0 := by rw [← ha_repr i, h0.1, map_zero]; rfl
    have hb0 : (w i).im = 0 := by rw [← hb_repr i, h0.2, map_zero]; rfl
    exact Complex.ext ha0 hb0
  have hLa : L a = z.re • a - z.im • b := by
    apply B.repr.injective; ext i
    have hre := congrArg Complex.re (congrFun hMw' i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Pi.smul_apply, smul_eq_mul] at hre
    have hL_repr : B.repr (L a) i = ∑ j : Fin n, M i j * (w j).re := by
      dsimp only [a]; rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      congr 1
      exact (LinearMap.toMatrix_apply B B L.toLinearMap i j).symm
    rw [hL_repr, hre, map_sub, map_smul, map_smul, Finsupp.coe_sub, Finsupp.coe_smul,
      Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ha_repr, hb_repr]
  have hLb : L b = z.im • a + z.re • b := by
    apply B.repr.injective; ext i
    have him := congrArg Complex.im (congrFun hMw' i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul] at him
    have hL_repr : B.repr (L b) i = ∑ j : Fin n, M i j * (w j).im := by
      dsimp only [b]; rw [map_sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      congr 1
      exact (LinearMap.toMatrix_apply B B L.toLinearMap i j).symm
    rw [hL_repr, him, map_add, map_smul, map_smul, Finsupp.coe_add, Finsupp.coe_smul,
      Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ha_repr, hb_repr]; ring
  -- Step 3: `L u = u` and `z ≠ 1` force `Q u a = 0` and `Q u b = 0`!
  have hQua : Q u a = z.re * Q u a - z.im * Q u b := by
    have := hL u a; rw [hLu, hLa, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    exact this.symm
  have hQub : Q u b = z.im * Q u a + z.re * Q u b := by
    have := hL u b; rw [hLu, hLb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    exact this.symm
  have hQu0 : Q u a = 0 ∧ Q u b = 0 := by
    let ζ : ℂ := ⟨Q u a, Q u b⟩
    have hmul0 : (z - 1) * ζ = 0 := by
      apply Complex.ext <;> simp [ζ] <;> linarith
    have hζ0 : ζ = 0 := (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hz1)
    exact ⟨congrArg Complex.re hζ0, congrArg Complex.im hζ0⟩
  -- Step 4: On `u^⊥`, `Q ≤ 0` with radical `ℝ · u`, forcing `Q a a + Q b b < 0`!
  have hFu_ne : F u ≠ 0 := fun h => hu_ne (F.injective (by rwa [map_zero]))
  have hFu_null : HGM.Lorentz.quadratic (F u) = 0 := by
    change HGM.Lorentz.pairing (F u) (F u) = 0; rw [← hF, hu_null]
  have horth_neg : ∀ x : V, Q u x = 0 → Q x x ≤ 0 ∧ (Q x x = 0 → ∃ c : ℝ, x = c • u) := fun x hux => by
    have hFx : HGM.Lorentz.pairing (F u) (F x) = 0 := by rw [← hF, hux]
    rcases (HGM.Lorentz.quadratic_nonneg_iff (F u)).mp hFu_null.ge with hfut | hneg
    · obtain ⟨hle, h0⟩ := quadratic_nonpos_of_pairing_null_zero hfut hFu_ne hFu_null hFx
      exact ⟨by rw [hF]; exact hle, fun hq => by
        obtain ⟨c, hc⟩ := h0 (by change HGM.Lorentz.pairing (F x) (F x) = 0; rw [← hF, hq])
        exact ⟨c, F.injective (by rw [map_smul]; exact hc)⟩⟩
    · have hFx' : HGM.Lorentz.pairing (-F u) (F x) = 0 := by
        rw [HGM.Lorentz.pairing_neg_left, hFx, neg_zero]
      have hnull' : HGM.Lorentz.quadratic (-F u) = 0 := by rw [HGM.Lorentz.quadratic_neg, hFu_null]
      obtain ⟨hle, h0⟩ := quadratic_nonpos_of_pairing_null_zero hneg (neg_ne_zero.mpr hFu_ne) hnull' hFx'
      exact ⟨by rw [hF]; exact hle, fun hq => by
        obtain ⟨c, hc⟩ := h0 (by change HGM.Lorentz.pairing (F x) (F x) = 0; rw [← hF, hq])
        exact ⟨-c, F.injective (by rw [map_smul, neg_smul, ← smul_neg]; exact hc)⟩⟩
  obtain ⟨hQaa, ha0⟩ := horth_neg a hQu0.1
  obtain ⟨hQbb, hb0⟩ := horth_neg b hQu0.2
  have hsum_neg : Q a a + Q b b < 0 := by
    apply lt_of_le_of_ne (by linarith)
    intro hsum0
    obtain ⟨c₁, hc₁⟩ := ha0 (by linarith)
    obtain ⟨c₂, hc₂⟩ := hb0 (by linarith)
    have h1 : (z.re - 1) * c₁ - z.im * c₂ = 0 := by
      have hL1 : L a = a := by rw [hc₁, map_smul, hLu]
      rw [hLa, hc₁, hc₂, smul_smul, smul_smul, ← sub_smul] at hL1
      have hdiff : ((z.re * c₁ - z.im * c₂) - c₁) • u = 0 := by
        rw [sub_smul, hL1, sub_self]
      have := (smul_eq_zero.mp hdiff).resolve_right hu_ne
      linarith
    have h2 : z.im * c₁ + (z.re - 1) * c₂ = 0 := by
      have hL2 : L b = b := by rw [hc₂, map_smul, hLu]
      rw [hLb, hc₁, hc₂, smul_smul, smul_smul, ← add_smul] at hL2
      have hdiff : ((z.im * c₁ + z.re * c₂) - c₂) • u = 0 := by
        rw [sub_smul, hL2, sub_self]
      have := (smul_eq_zero.mp hdiff).resolve_right hu_ne
      linarith
    let γ : ℂ := ⟨c₁, c₂⟩
    have hγ_ne : γ ≠ 0 := by
      intro h0
      have hc1 : c₁ = 0 := congrArg Complex.re h0
      have hc2 : c₂ = 0 := congrArg Complex.im h0
      rcases hab_ne with ha | hb
      · exact ha (by simp [hc₁, hc1])
      · exact hb (by simp [hc₂, hc2])
    have hmul0 : (z - 1) * γ = 0 := by apply Complex.ext <;> simp [γ] <;> linarith
    exact hz1 (sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hγ_ne))
  -- Step 5: `Q(La, La) + Q(Lb, Lb) = (|z|²) (Q(a, a) + Q(b, b))` forces `‖z‖ = 1`!
  have hisom : Q (L a) (L a) + Q (L b) (L b) = Q a a + Q b b := by rw [hL, hL]
  have hexp : Q (L a) (L a) + Q (L b) (L b) = (z.re ^ 2 + z.im ^ 2) * (Q a a + Q b b) := by
    rw [hLa, hLb]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hQ_symm.eq b a]
    ring
  have hnsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have : (z.re ^ 2 + z.im ^ 2 - 1) * (Q a a + Q b b) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hsum_neg.ne
    linarith
  rw [Complex.norm_def, Complex.normSq_apply]
  have : z.re * z.re + z.im * z.im = 1 := by nlinarith
  rw [this, Real.sqrt_one]

/-- Any cyclic `Q`-isometry `L : V ≃ₗ[ℝ] V` whose characteristic polynomial is divisible by
`(X - 1)^2` admits a nonzero fixed null vector `u` (`L u = u`, `Q u u = 0`). -/
theorem exists_fixed_null_of_cyclic_repeated_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : LinearMap.BilinForm ℝ V)
    (L : V ≃ₗ[ℝ] V) (hL : ∀ x y, Q (L x) (L y) = Q x y)
    (v₀ : V) (hcyc : HGM.Companion.Cyclic L.toLinearMap v₀)
    (hdvd : (X - 1 : ℝ[X]) ^ 2 ∣ L.toLinearMap.charpoly) :
    ∃ u : V, u ≠ 0 ∧ L u = u ∧ Q u u = 0 := by
  obtain ⟨R, hR⟩ := hdvd
  let w : V := Polynomial.aeval L.toLinearMap R v₀
  let u : V := L w - w
  have hu_eq : u = Polynomial.aeval L.toLinearMap ((X - 1) * R) v₀ := by
    simp [u, w, map_mul, map_sub, Polynomial.aeval_X, map_one, Module.End.mul_apply]
  have hLu : L u = u := by
    have h0 : L u - u = 0 := by
      have h1 : L u - u = Polynomial.aeval L.toLinearMap ((X - 1) ^ 2 * R) v₀ := by
        rw [hu_eq, sq, mul_assoc]
        simp [map_mul, map_sub, Polynomial.aeval_X, map_one, Module.End.mul_apply]
      rw [h1, ← hR, LinearMap.aeval_self_charpoly]; rfl
    exact sub_eq_zero.mp h0
  have hu_ne : u ≠ 0 := by
    intro h0
    have hmin_eq : minpoly ℝ L.toLinearMap = L.toLinearMap.charpoly :=
      HGM.Companion.minpoly_eq_charpoly_of_cyclic L.toLinearMap v₀ hcyc
    have hker : Polynomial.aeval L.toLinearMap ((X - 1) * R) = 0 := by
      apply LinearMap.ext; intro v
      simp only [LinearMap.zero_apply]
      have hv : v ∈ HGM.Companion.cyclicSpan L.toLinearMap v₀ := by
        rw [show HGM.Companion.cyclicSpan L.toLinearMap v₀ = ⊤ from hcyc]; trivial
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        have hcomm : Polynomial.aeval L.toLinearMap ((X - 1) * R) ((L.toLinearMap ^ k) v₀) =
            (L.toLinearMap ^ k) (Polynomial.aeval L.toLinearMap ((X - 1) * R) v₀) := by
          have : Polynomial.aeval L.toLinearMap ((X - 1) * R) * (L.toLinearMap ^ k) =
              (L.toLinearMap ^ k) * Polynomial.aeval L.toLinearMap ((X - 1) * R) := by
            have hk : L.toLinearMap ^ k = Polynomial.aeval L.toLinearMap ((X : ℝ[X]) ^ k) := by simp
            rw [hk, ← map_mul, ← map_mul, mul_comm]
          exact congrArg (fun f : Module.End ℝ V => f v₀) this
        rw [hcomm, ← hu_eq, h0, map_zero]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [map_smul, hx, smul_zero]
    have hdvd' : L.toLinearMap.charpoly ∣ (X - 1) * R := by
      rw [← hmin_eq]; exact minpoly.dvd ℝ L.toLinearMap hker
    have hR_ne : R ≠ 0 := by
      intro hR0; rw [hR0, mul_zero] at hR
      exact L.toLinearMap.charpoly_monic.ne_zero hR
    have hX1 : (X - 1 : ℝ[X]) = X - Polynomial.C 1 := by simp
    have hmul_ne : (X - 1 : ℝ[X]) * R ≠ 0 :=
      mul_ne_zero (by rw [hX1]; exact Polynomial.X_sub_C_ne_zero 1) hR_ne
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd' hmul_ne
    have hdeg_ch : L.toLinearMap.charpoly.natDegree = 2 + R.natDegree := by
      rw [hR, hX1, ((Polynomial.monic_X_sub_C (1 : ℝ)).pow 2).natDegree_mul' hR_ne,
        (Polynomial.monic_X_sub_C (1 : ℝ)).natDegree_pow, Polynomial.natDegree_X_sub_C]
    have hdeg_1 : ((X - 1 : ℝ[X]) * R).natDegree = 1 + R.natDegree := by
      rw [hX1, (Polynomial.monic_X_sub_C (1 : ℝ)).natDegree_mul' hR_ne, Polynomial.natDegree_X_sub_C]
    omega
  have hu_null : Q u u = 0 := by
    have hsub : Q (L w - w) u = Q (L w) u - Q w u :=
      LinearMap.sub_apply (Q (L w)) (Q w) u ▸ congrArg (fun f => f u) (Q.map_sub (L w) w)
    change Q (L w - w) u = 0
    rw [hsub]
    have h1 : Q (L w) u = Q w u := by
      conv_lhs => rw [← hLu]
      exact hL w u
    rw [h1, sub_self]
  exact ⟨u, hu_ne, hLu, hu_null⟩

/-- Combining `exists_fixed_null_of_cyclic_repeated_one` and `lorentz_unit_spectrum_of_fixed_null`:
any cyclic Lorentzian isometry with `(X - 1)^2 ∣ charpoly L` has all eigenvalues on the unit circle. -/
theorem unitCircle_of_cyclic_repeated_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (hdim : Module.finrank ℝ V = n)
    (Q : LinearMap.BilinForm ℝ V)
    (F : V ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    (hF : ∀ x y, Q x y = HGM.Lorentz.pairing (F x) (F y))
    (L : V ≃ₗ[ℝ] V) (hL : ∀ x y, Q (L x) (L y) = Q x y)
    (v₀ : V) (hcyc : HGM.Companion.Cyclic L.toLinearMap v₀)
    (hdvd : (X - 1 : ℝ[X]) ^ 2 ∣ L.toLinearMap.charpoly) :
    HGM.UnitCircle.UnitCircleRoots L.toLinearMap.charpoly := by
  obtain ⟨u, hu_ne, hLu, hu_null⟩ := exists_fixed_null_of_cyclic_repeated_one Q L hL v₀ hcyc hdvd
  exact lorentz_unit_spectrum_of_fixed_null hdim Q F hF L hL u hu_ne hLu hu_null

/-- Any divisor of `X^M - 1` (`M ≥ 1`) has all complex roots on the unit circle. -/
theorem unitCircle_of_dvd_X_pow_sub_one {F : ℝ[X]} {M : ℕ} (hM : 1 ≤ M)
    (hdvd : F ∣ (X ^ M - 1 : ℝ[X])) : HGM.UnitCircle.UnitCircleRoots F := by
  intro z hz
  obtain ⟨R, hR⟩ := hdvd
  have h1 : z ^ M = 1 := by
    have := congrArg (Polynomial.aeval z) hR
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, map_mul, hz, zero_mul] at this
    exact sub_eq_zero.mp this
  have hnorm : ‖z‖ ^ M = 1 := by rw [← norm_pow, h1, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖z‖ ^ M < 1 := by
      calc ‖z‖ ^ M < 1 ^ M := pow_lt_pow_left₀ hlt (norm_nonneg z) (by omega)
        _ = 1 := one_pow M
    linarith
  · have : 1 < ‖z‖ ^ M := by
      calc (1 : ℝ) = 1 ^ M := (one_pow M).symm
        _ < ‖z‖ ^ M := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
    linarith

/-- **Minimal-divisibility order theorem (`9.6·10`) — ZERO `isTableOrder` restriction**:
For ANY odd triple `T` and ANY `M ≥ 1`, if `T.shiftPolynomial ∣ X^M - 1` and
`∀ 0 < k < M, ¬ T.shiftPolynomial ∣ X^k - 1`, then `orderOf T.system.X = M`. -/
theorem orderOf_X_eq_of_minimal_dvd (T : HGM.Triple) (M : ℕ) (hM : 1 ≤ M)
    (hdvd : T.shiftPolynomial ∣ (X ^ M - 1 : ℝ[X]))
    (hmin : ∀ k : ℕ, 0 < k → k < M → ¬ (T.shiftPolynomial ∣ (X ^ k - 1 : ℝ[X]))) :
    orderOf T.system.X = M := by
  have hpowM : T.system.X ^ M = 1 := by
    rw [HGM.FiniteSpectrum.pow_eq_one_iff_minpoly_dvd, T.model_X_minpoly]; exact hdvd
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) hpowM
  intro p hp hdiv hpow
  have hlt : M / p < M := Nat.div_lt_self (by omega) hp.one_lt
  have hpos : 0 < M / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hp.pos
  rw [HGM.FiniteSpectrum.pow_eq_one_iff_minpoly_dvd, T.model_X_minpoly] at hpow
  exact hmin (M / p) hpos hlt hpow

/-- Helper: exact coefficient formula for `((1 - X^P)⁻¹)^3` in `PowerSeries ℝ`. -/
theorem coeff_inv_one_sub_X_pow_cube_gen (P : ℕ) (hP : 0 < P) (m : ℕ) :
    PowerSeries.coeff m (((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3) =
      if P ∣ m then (((m / P + 1) * (m / P + 2) : ℕ) : ℝ) / 2 else 0 := by
  let S : PowerSeries ℝ := PowerSeries.mk fun n =>
    if P ∣ n then (((n / P + 1) * (n / P + 2) : ℕ) : ℝ) / 2 else 0
  have hunit : IsUnit ((1 - PowerSeries.X ^ P : PowerSeries ℝ) ^ 3) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_pow, map_sub, map_one, map_pow,
      PowerSeries.constantCoeff_X, zero_pow hP.ne', sub_zero, one_pow]
    exact isUnit_one
  have hinv_eq : ((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3 = S := by
    apply hunit.mul_left_cancel
    rw [← mul_pow, PowerSeries.mul_inv_cancel _ (by
      rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow hP.ne', sub_zero]
      exact one_ne_zero), one_pow]
    ext n
    have hexp : (1 - PowerSeries.X ^ P : PowerSeries ℝ) ^ 3 =
        1 - PowerSeries.C 3 * PowerSeries.X ^ P +
          PowerSeries.C 3 * PowerSeries.X ^ (2 * P) - PowerSeries.X ^ (3 * P) := by
      rw [map_ofNat]; ring
    rw [hexp, sub_mul, add_mul, sub_mul, one_mul, map_sub, map_add, map_sub,
      mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    simp only [S, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hdvd : P ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      have hk_div : ∀ a, (P * a) / P = a := fun a => Nat.mul_div_cancel_left a hP
      have h0 : P ∣ P * k := dvd_mul_right P k
      rcases k with _ | _ | _ | k
      · simp [hP.ne']
      · simp only [Nat.zero_add]
        rw [if_neg (Nat.mul_ne_zero hP.ne' one_ne_zero), if_pos h0,
          if_pos (by omega : P ≤ P * 1), if_neg (by omega : ¬ 2 * P ≤ P * 1),
          if_neg (by omega : ¬ 3 * P ≤ P * 1),
          show P * 1 - P = 0 by omega, if_pos (dvd_zero P), hk_div 1]; norm_num
      · simp only [Nat.zero_add, show (1 : ℕ) + 1 = 2 from rfl]
        rw [if_neg (Nat.mul_ne_zero hP.ne' (by decide)), if_pos h0,
          if_pos (by omega : P ≤ P * 2), if_pos (by omega : 2 * P ≤ P * 2),
          if_neg (by omega : ¬ 3 * P ≤ P * 2),
          show P * 2 - P = P * 1 by omega, show P * 2 - 2 * P = 0 by omega,
          if_pos (dvd_mul_right P 1), if_pos (dvd_zero P), hk_div 2, hk_div 1]; norm_num
      · rw [if_neg (Nat.mul_ne_zero hP.ne' (by omega)), if_pos h0,
          if_pos (show P ≤ P * (k + 3) by nlinarith),
          if_pos (show 2 * P ≤ P * (k + 3) by nlinarith),
          if_pos (show 3 * P ≤ P * (k + 3) by nlinarith),
          show P * (k + 3) - P = P * (k + 2) by
            have : P * (k + 3) = P * (k + 2) + P := by ring
            omega,
          show P * (k + 3) - 2 * P = P * (k + 1) by
            have : P * (k + 3) = P * (k + 1) + 2 * P := by ring
            omega,
          show P * (k + 3) - 3 * P = P * k by
            have : P * (k + 3) = P * k + 3 * P := by ring
            omega,
          if_pos (dvd_mul_right P _), if_pos (dvd_mul_right P _), if_pos (dvd_mul_right P _),
          hk_div, hk_div, hk_div, hk_div]
        push_cast; ring
    · have hn0 : n ≠ 0 := fun h => hdvd (h ▸ dvd_zero P)
      have hnd : ∀ c : ℕ, c * P ≤ n → ¬ P ∣ (n - c * P) := fun c hle h => hdvd (by
        obtain ⟨a, ha⟩ := h; exact ⟨a + c, by zify [hle] at ha ⊢; linarith⟩)
      have h1 : (if P ≤ n then if P ∣ n - P then ((((n - P) / P + 1) * ((n - P) / P + 2) : ℕ) : ℝ) / 2 else 0 else 0) = 0 := by
        split_ifs with hle h2
        · exact (hnd 1 (by simpa using hle) (by simpa using h2)).elim
        · rfl
        · rfl
      have h2 : (if 2 * P ≤ n then if P ∣ n - 2 * P then ((((n - 2 * P) / P + 1) * ((n - 2 * P) / P + 2) : ℕ) : ℝ) / 2 else 0 else 0) = 0 := by
        split_ifs with hle h2'
        · exact (hnd 2 hle h2').elim
        · rfl
        · rfl
      have h3 : (if 3 * P ≤ n then if P ∣ n - 3 * P then ((((n - 3 * P) / P + 1) * ((n - 3 * P) / P + 2) : ℕ) : ℝ) / 2 else 0 else 0) = 0 := by
        split_ifs with hle h2'
        · exact (hnd 3 hle h2').elim
        · rfl
        · rfl
      rw [if_neg hn0, if_neg hdvd, h1, h2, h3]; ring
  rw [hinv_eq]; simp [S]

/-- **General Residue-Class Quadratic Interpolation (`9.6·14`)**:
For ANY formal power series `H : PowerSeries ℝ`, polynomial `R : ℝ[X]`, and period `P ≥ 1` with
`(1 - t^P)^3 * H = R` and `R.coeff j = 0` for all `j ≥ 3 * P`, on every residue class `m = k * P + r`
(`0 ≤ r < P`, `k ∈ ℕ`):
1. `coeff (k * P + r) H` equals the exact binomial quadratic
   `R_r (k+1)(k+2)/2 + R_{P+r} k(k+1)/2 + R_{2P+r} (k-1)k/2`;
2. ANY quadratic `q(x) = a x^2 + b x + c` agreeing with `coeff (k * P + r) H` at `k = 0, 1, 2`
   equals `coeff (k * P + r) H` for ALL `k : ℕ`! -/
theorem coeff_eq_residue_interpolant (H : PowerSeries ℝ) (R : ℝ[X]) (P : ℕ) (hP : 0 < P)
    (hR : (1 - PowerSeries.X ^ P : PowerSeries ℝ) ^ 3 * H = (R : PowerSeries ℝ))
    (hdeg : ∀ j : ℕ, 3 * P ≤ j → R.coeff j = 0)
    (r : ℕ) (hr : r < P) :
    (∀ k : ℕ, PowerSeries.coeff (k * P + r) H =
      R.coeff r * (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) +
      R.coeff (P + r) * ((k : ℝ) * ((k : ℝ) + 1) / 2) +
      R.coeff (2 * P + r) * (((k : ℝ) - 1) * (k : ℝ) / 2)) ∧
    (∀ a b c : ℝ,
      PowerSeries.coeff (0 * P + r) H = a * 0 ^ 2 + b * 0 + c →
      PowerSeries.coeff (1 * P + r) H = a * 1 ^ 2 + b * 1 + c →
      PowerSeries.coeff (2 * P + r) H = a * 2 ^ 2 + b * 2 + c →
      ∀ k : ℕ, PowerSeries.coeff (k * P + r) H = a * (k : ℝ) ^ 2 + b * (k : ℝ) + c) := by
  have hH_eq : H = (((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3) * (R : PowerSeries ℝ) := by
    have hinv : (((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3) *
        (1 - PowerSeries.X ^ P : PowerSeries ℝ) ^ 3 = 1 := by
      rw [← mul_pow, PowerSeries.inv_mul_cancel _ (by
        rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow hP.ne', sub_zero]
        exact one_ne_zero), one_pow]
    calc H = 1 * H := (one_mul H).symm
      _ = ((((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3) *
            (1 - PowerSeries.X ^ P : PowerSeries ℝ) ^ 3) * H := by rw [hinv]
      _ = (((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3) * (R : PowerSeries ℝ) := by
            rw [mul_assoc, hR]
  have hbinom : ∀ k : ℕ, PowerSeries.coeff (k * P + r) H =
      R.coeff r * (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) +
      R.coeff (P + r) * ((k : ℝ) * ((k : ℝ) + 1) / 2) +
      R.coeff (2 * P + r) * (((k : ℝ) - 1) * (k : ℝ) / 2) := by
    intro k
    rw [hH_eq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (((1 - PowerSeries.X ^ P : PowerSeries ℝ)⁻¹) ^ 3) *
          PowerSeries.coeff j (R : PowerSeries ℝ))]
    simp_rw [coeff_inv_one_sub_X_pow_cube_gen P hP, Polynomial.coeff_coe]
    -- Split by `k = 0`, `k = 1`, `k ≥ 2`:
    have hterm_zero : ∀ i ∈ Finset.range (k * P + r + 1),
        i ≠ k * P → i ≠ (k - 1) * P → i ≠ (k - 2) * P →
        (if P ∣ i then (((i / P + 1) * (i / P + 2) : ℕ) : ℝ) / 2 else 0) *
          R.coeff (k * P + r - i) = 0 := by
      intro i hi h0 h1 h2
      rw [Finset.mem_range] at hi
      by_cases hdvd : P ∣ i
      · obtain ⟨t, rfl⟩ := hdvd
        have ht_le : t ≤ k := by nlinarith
        have ht_ne0 : t ≠ k := fun h => h0 (by rw [h, mul_comm])
        have ht_ne1 : t ≠ k - 1 := fun h => h1 (by rw [h, mul_comm])
        have ht_ne2 : t ≠ k - 2 := fun h => h2 (by rw [h, mul_comm])
        have ht_ge3 : 3 * P ≤ k * P + r - P * t := by
          have h1 : t + 3 ≤ k := by omega
          have h2 : P * t + 3 * P ≤ k * P + r := by nlinarith
          omega
        rw [hdeg _ ht_ge3, mul_zero]
      · rw [if_neg hdvd, zero_mul]
    rcases k with _ | _ | k
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro i hi hi0; exact hterm_zero i hi (by simpa using hi0) (by simpa using hi0) (by simpa using hi0)
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    · have hpair : ({P, 0} : Finset ℕ) ⊆ Finset.range (1 * P + r + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]; rcases hx with rfl | rfl <;> omega
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair hP.ne']
        have hd1 : P / P = 1 := Nat.div_self hP
        simp only [Nat.zero_add, one_mul]
        rw [if_pos (dvd_refl P), if_pos (dvd_zero P), hd1, Nat.zero_div,
          show P + r - P = r by omega, Nat.sub_zero]
        norm_num; ring
      · intro i hi hni
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
        exact hterm_zero i hi (by simpa using hni.1) (by simpa using hni.2) (by simpa using hni.2)
    · let S3 : Finset ℕ := {(k + 2) * P, (k + 1) * P, k * P}
      have hsub : S3 ⊆ Finset.range ((k + 2) * P + r + 1) := by
        intro x hx; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]; rcases hx with rfl | rfl | rfl <;> nlinarith
      rw [← Finset.sum_subset hsub]
      · have hne1 : (k + 2) * P ∉ ({(k + 1) * P, k * P} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor <;> nlinarith
        have hne2 : (k + 1) * P ≠ k * P := by nlinarith
        rw [Finset.sum_insert hne1, Finset.sum_pair hne2]
        have hdiv : ∀ a, (a * P) / P = a := fun a => Nat.mul_div_cancel a hP
        have hdvd : ∀ a, P ∣ a * P := fun a => dvd_mul_left P a
        have hs1 : (k + 2) * P + r - (k + 1) * P = P + r := by
          have : (k + 2) * P + r = (k + 1) * P + (P + r) := by ring
          omega
        have hs2 : (k + 2) * P + r - k * P = 2 * P + r := by
          have : (k + 2) * P + r = k * P + (2 * P + r) := by ring
          omega
        rw [if_pos (hdvd _), if_pos (hdvd _), if_pos (hdvd _), hdiv, hdiv, hdiv,
          show (k + 2) * P + r - (k + 2) * P = r by omega, hs1, hs2]
        push_cast; ring
      · intro i hi hni
        simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hni
        exact hterm_zero i hi hni.1 (by simpa using hni.2.1) (by simpa using hni.2.2)
  refine ⟨hbinom, fun a b c h0 h1 h2 k => ?_⟩
  have h0' := (hbinom 0).symm.trans h0
  have h1' := (hbinom 1).symm.trans h1
  have h2' := (hbinom 2).symm.trans h2
  rw [hbinom k]
  -- Solve linear system for `R.coeff r, R.coeff (P+r), R.coeff (2P+r)` in terms of `a, b, c`:
  have hR0 : R.coeff r = c := by norm_num at h0'; linarith
  have hR1 : R.coeff (P + r) = a + b - 2 * c := by norm_num at h0' h1'; linarith
  have hR2 : R.coeff (2 * P + r) = a - b + c := by norm_num at h0' h1' h2'; linarith
  rw [hR0, hR1, hR2]; ring

/-- Convexity nonnegativity check for a real quadratic `a k^2 + b k + c` on all `k : ℕ`:
matches the exact proof of Lemma 9.6 (`a > 0` or `a = 0, b ≥ 0`, checking `k = 0` and integer
neighbors of `-b / (2a)` when `a > 0, b < 0`). -/
theorem quad_nonneg_of_convex_check (a b c : ℝ)
    (ha_nn : 0 ≤ a) (hc_nn : 0 ≤ c)
    (hbranch : (a = 0 ∧ 0 ≤ b) ∨
      (0 < a ∧ (0 ≤ b ∨
        (0 ≤ a * (⌊-b / (2 * a)⌋₊ : ℝ) ^ 2 + b * (⌊-b / (2 * a)⌋₊ : ℝ) + c ∧
         0 ≤ a * ((⌊-b / (2 * a)⌋₊ : ℝ) + 1) ^ 2 + b * ((⌊-b / (2 * a)⌋₊ : ℝ) + 1) + c)))) :
    ∀ k : ℕ, 0 ≤ a * (k : ℝ) ^ 2 + b * (k : ℝ) + c := by
  intro k
  rcases hbranch with ⟨rfl, hb⟩ | ⟨ha, hb | ⟨hk0, hk1⟩⟩
  · nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · by_cases hb_nn : 0 ≤ b
    · nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · push_neg at hb_nn
      set k0 : ℕ := ⌊-b / (2 * a)⌋₊
      have hpos_v : 0 ≤ -b / (2 * a) := div_nonneg (by linarith) (by linarith)
      have hlo : (k0 : ℝ) ≤ -b / (2 * a) := Nat.floor_le hpos_v
      have hhi : -b / (2 * a) < (k0 : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlo' : 2 * a * (k0 : ℝ) ≤ -b := by linarith [(le_div_iff₀ (by linarith)).mp hlo]
      have hhi' : -b < 2 * a * ((k0 : ℝ) + 1) := by linarith [(div_lt_iff₀ (by linarith)).mp hhi]
      rcases le_or_gt k k0 with hle | hgt
      · have hleR : (k : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hle
        have hdiff : (a * (k : ℝ) ^ 2 + b * (k : ℝ) + c) - (a * (k0 : ℝ) ^ 2 + b * (k0 : ℝ) + c) =
            ((k0 : ℝ) - (k : ℝ)) * (-b - a * ((k : ℝ) + (k0 : ℝ))) := by ring
        have hprod : 0 ≤ ((k0 : ℝ) - (k : ℝ)) * (-b - a * ((k : ℝ) + (k0 : ℝ))) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith
      · have hgeR : (k0 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
        have hdiff : (a * (k : ℝ) ^ 2 + b * (k : ℝ) + c) -
              (a * ((k0 : ℝ) + 1) ^ 2 + b * ((k0 : ℝ) + 1) + c) =
            ((k : ℝ) - ((k0 : ℝ) + 1)) * (a * ((k : ℝ) + ((k0 : ℝ) + 1)) + b) := by ring
        have hprod : 0 ≤ ((k : ℝ) - ((k0 : ℝ) + 1)) * (a * ((k : ℝ) + ((k0 : ℝ) + 1)) + b) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith

/-- **Complete Lemma 9.6 (`lem:separator-cert`)**:
For ANY monic integral polynomials `(f, g)` of odd degree `n ≥ 5`, with NO `isTableOrder`
restriction and NO pre-assumed `UnitCircle` hypothesis, satisfying Conditions (1)–(5) of Lemma 9.6
(after possibly replacing `(f, g)` by its spectral dual `(-g(-x), -f(-x))`):
1. Derives `UnitCircle` automatically (via `unitCircle_of_cyclic_repeated_one` for `f` and for `g`
   when `κ₂ = 3`, and via `unitCircle_of_dvd_X_pow_sub_one` for `g` when `κ₂ = 1`);
2. Produces the normalized integral Lorentzian triple `T` with `T.Lorentzian`, `T.UnitCircle`,
   exact Zariski density in `O(Q)`, unconditional companion thinness `Thin`, and the projective
   free-product isomorphism `PΓ ≅ ℤ/2ℤ * ℤ` (when `κ₂ = 3`) or `PΓ ≅ ℤ/2ℤ * ℤ/Mℤ` (when `κ₂ = 1`). -/
theorem canonical_separator_certificate {m : ℕ} (hm4 : 4 ≤ m) (hodd : Odd (m + 1))
    (F G : ℤ[X])
    -- Optional spectral dual flag `dualFlag`: conditions (1)–(5) hold on `(F', G')` where
    -- `(F', G') = (F, G)` if `dualFlag = false`, or `(-G(-X), -F(-X))` if `dualFlag = true`.
    (dualFlag : Bool)
    (p q : ℤ[X]) (κ₂ : ℕ) (hκ₂ : κ₂ = 1 ∨ κ₂ = 3)
    -- Condition (1) on oriented `(F', G')`:
    (hF'_eq : (if dualFlag then -(G.comp (-X)) else F) = (X - 1) ^ 3 * p)
    (hG'_eq : (if dualFlag then -(F.comp (-X)) else G) = (X + 1) ^ κ₂ * q)
    (hFm : (if dualFlag then -(G.comp (-X)) else F).Monic)
    (hGm : (if dualFlag then -(F.comp (-X)) else G).Monic)
    (hFd : (if dualFlag then -(G.comp (-X)) else F).natDegree = m + 1)
    (hGd : (if dualFlag then -(F.comp (-X)) else G).natDegree = m + 1)
    (hcop : IsCoprime ((if dualFlag then -(G.comp (-X)) else F).map (Int.castRingHom ℝ))
                      ((if dualFlag then -(F.comp (-X)) else G).map (Int.castRingHom ℝ)))
    (hp_ne1 : p.eval 1 ≠ 0) (hp_nem1 : p.eval (-1) ≠ 0)
    (hq_ne1 : q.eval 1 ≠ 0) (hq_nem1 : q.eval (-1) ≠ 0)
    -- Condition (2): invariant symmetric nondegenerate Lorentzian form `R` on companion coordinates
    (R : LinearMap.BilinForm ℝ (HGM.CompanionCoordinates.Coordinates m))
    (hRs : R.IsSymm) (hRn : R.Nondegenerate)
    (hA_inv : ∀ v w,
      R (HGM.CompanionCoordinates.companion
          (HGM.CompanionCoordinates.coefficients
            ((if dualFlag then -(G.comp (-X)) else F).map (Int.castRingHom ℝ)) m) v)
        (HGM.CompanionCoordinates.companion
          (HGM.CompanionCoordinates.coefficients
            ((if dualFlag then -(G.comp (-X)) else F).map (Int.castRingHom ℝ)) m) w) = R v w)
    (hB_inv : ∀ v w,
      R (HGM.CompanionCoordinates.companion
          (HGM.CompanionCoordinates.coefficients
            ((if dualFlag then -(F.comp (-X)) else G).map (Int.castRingHom ℝ)) m) v)
        (HGM.CompanionCoordinates.companion
          (HGM.CompanionCoordinates.coefficients
            ((if dualFlag then -(F.comp (-X)) else G).map (Int.castRingHom ℝ)) m) w) = R v w)
    (Φ_L : HGM.CompanionCoordinates.Coordinates m ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin m)))
    (s : ℝ) (hs : s ≠ 0)
    (hC : ∀ v w, R v w = s * HGM.Lorentz.pairing (Φ_L v) (Φ_L w))
    -- Condition (4): finite-order OR infinite-order separator certificate (NO `isTableOrder`!)
    (hcert :
      (κ₂ = 1 ∧ ∃ M : ℕ, 3 ≤ M ∧
        (-((if dualFlag then -(F.comp (-X)) else G).map (Int.castRingHom ℝ)).comp (-X) ∣
          (X ^ M - 1 : ℝ[X])) ∧
        (∀ k : ℕ, 0 < k → k < M →
          ¬ (-((if dualFlag then -(F.comp (-X)) else G).map (Int.castRingHom ℝ)).comp (-X) ∣
            (X ^ k - 1 : ℝ[X]))) ∧
        (∀ (T' : HGM.Triple),
          T'.f = (if dualFlag then -(G.comp (-X)) else F).map (Int.castRingHom ℝ) →
          T'.g = (if dualFlag then -(F.comp (-X)) else G).map (Int.castRingHom ℝ) →
          ∀ k : ℕ, k ≤ M - 3 → 0 ≤ PowerSeries.coeff k (separatingSeries T'))) ∨
      (κ₂ = 3 ∧ ∃ (P : ℕ) (R_poly : ℝ[X]), 0 < P ∧ (∀ j ≥ 3 * P, R_poly.coeff j = 0) ∧
        ∀ (T' : HGM.Triple),
          T'.f = (if dualFlag then -(G.comp (-X)) else F).map (Int.castRingHom ℝ) →
          T'.g = (if dualFlag then -(F.comp (-X)) else G).map (Int.castRingHom ℝ) →
          ((1 - PowerSeries.X ^ P : PowerSeries ℝ) ^ 3 * separatingSeries T' = (R_poly : PowerSeries ℝ) ∧
            ∀ r : ℕ, r < P →
              ∃ a b c : ℝ,
                PowerSeries.coeff (0 * P + r) (separatingSeries T') = a * 0 ^ 2 + b * 0 + c ∧
                PowerSeries.coeff (1 * P + r) (separatingSeries T') = a * 1 ^ 2 + b * 1 + c ∧
                PowerSeries.coeff (2 * P + r) (separatingSeries T') = a * 2 ^ 2 + b * 2 + c ∧
                0 ≤ a ∧ 0 ≤ c ∧
                ((a = 0 ∧ 0 ≤ b) ∨
                  (0 < a ∧ (0 ≤ b ∨
                    (0 ≤ a * (⌊-b / (2 * a)⌋₊ : ℝ) ^ 2 + b * (⌊-b / (2 * a)⌋₊ : ℝ) + c ∧
                     0 ≤ a * ((⌊-b / (2 * a)⌋₊ : ℝ) + 1) ^ 2 + b * ((⌊-b / (2 * a)⌋₊ : ℝ) + 1) + c))))))) :
    ∃ (T : HGM.Triple) (P_orig Q_orig : ℤ[X])
      (hP_orig : P_orig.map (Int.castRingHom ℝ) = T.p.poly)
      (hQ_orig : Q_orig.map (Int.castRingHom ℝ) = T.q.poly),
      T.d = m + 1 ∧ T.f = F.map (Int.castRingHom ℝ) ∧ T.g = G.map (Int.castRingHom ℝ) ∧
      T.Lorentzian ∧ T.UnitCircle ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      HGM.CompanionCoordinates.Thin T P_orig Q_orig hP_orig hQ_orig ∧
      ((κ₂ = 1 ∧ ∃ M : ℕ, 3 ≤ M ∧
          Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod M))) ≃*
            ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
              Subgroup.zpowers (projectiveAction T.system.B)))) ∨
       (κ₂ = 3 ∧
          Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
            ↥(Subgroup.zpowers (projectiveAction T.system.U) ⊔
              Subgroup.zpowers (projectiveAction T.system.B))))) := by
  set F' : ℤ[X] := if dualFlag then -(G.comp (-X)) else F
  set G' : ℤ[X] := if dualFlag then -(F.comp (-X)) else G
  let fR : ℝ[X] := F'.map (Int.castRingHom ℝ)
  let gR : ℝ[X] := G'.map (Int.castRingHom ℝ)
  have hfR_mon : fR.Monic := hFm.map _
  have hgR_mon : gR.Monic := hGm.map _
  have hfR_deg : fR.natDegree = m + 1 := (hFm.natDegree_map _).trans hFd
  have hgR_deg : gR.natDegree = m + 1 := (hGm.natDegree_map _).trans hGd
  -- Step 1: Build the normalized Lorentzian form `Q₁ = s⁻¹ • R` and companion isometries `A_c, B_c`.
  let Q₁ : LinearMap.BilinForm ℝ (HGM.CompanionCoordinates.Coordinates m) := s⁻¹ • R
  have hQ₁ : ∀ v w, Q₁ v w = HGM.Lorentz.pairing (Φ_L v) (Φ_L w) := fun v w => by
    change s⁻¹ * R v w = _; rw [hC, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  have hQ₁_nd : ∀ v, (∀ w, Q₁ v w = 0) → v = 0 := by
    intro v hv; apply Φ_L.injective; rw [map_zero]
    have h0 : ∀ w, HGM.Lorentz.pairing (Φ_L v) w = 0 := fun w => by
      have := hv (Φ_L.symm w); rwa [hQ₁, Φ_L.apply_symm_apply] at this
    have h1 := h0 (1, 0); simp [HGM.Lorentz.pairing] at h1
    have h2 : (Φ_L v).2 = 0 := by
      have := h0 (0, (Φ_L v).2)
      simp [HGM.Lorentz.pairing] at this; exact this
    exact Prod.ext h1 h2
  let a_c := HGM.CompanionCoordinates.coefficients fR m
  let b_c := HGM.CompanionCoordinates.coefficients gR m
  let A_lin := HGM.CompanionCoordinates.companion a_c
  let B_lin := HGM.CompanionCoordinates.companion b_c
  have hA_Q₁ : ∀ v w, Q₁ (A_lin v) (A_lin w) = Q₁ v w := fun v w => by
    change s⁻¹ * R (A_lin v) (A_lin w) = s⁻¹ * R v w; rw [hA_inv]
  have hB_Q₁ : ∀ v w, Q₁ (B_lin v) (B_lin w) = Q₁ v w := fun v w => by
    change s⁻¹ * R (B_lin v) (B_lin w) = s⁻¹ * R v w; rw [hB_inv]
  have hA_inj : Function.Injective A_lin := by
    rw [injective_iff_map_eq_zero]; intro v hv
    apply hQ₁_nd v; intro w; rw [← hA_Q₁ v w, hv, map_zero, LinearMap.zero_apply]
  have hB_inj : Function.Injective B_lin := by
    rw [injective_iff_map_eq_zero]; intro v hv
    apply hQ₁_nd v; intro w; rw [← hB_Q₁ v w, hv, map_zero, LinearMap.zero_apply]
  let A_eq : HGM.CompanionCoordinates.Coordinates m ≃ₗ[ℝ] HGM.CompanionCoordinates.Coordinates m :=
    LinearEquiv.ofInjectiveEndo A_lin hA_inj
  let B_eq : HGM.CompanionCoordinates.Coordinates m ≃ₗ[ℝ] HGM.CompanionCoordinates.Coordinates m :=
    LinearEquiv.ofInjectiveEndo B_lin hB_inj
  have hA_char : A_eq.toLinearMap.charpoly = fR := by
    change A_lin.charpoly = fR
    exact HGM.CompanionCoordinates.companion_charpoly fR hfR_mon hfR_deg
  have hB_char : B_eq.toLinearMap.charpoly = gR := by
    change B_lin.charpoly = gR
    exact HGM.CompanionCoordinates.companion_charpoly gR hgR_mon hgR_deg
  have hdim_c : Module.finrank ℝ (HGM.CompanionCoordinates.Coordinates m) = m + 1 := by
    simp [HGM.CompanionCoordinates.Coordinates]
  have hcomp_cyc : ∀ c : HGM.CompanionCoordinates.Coordinates m,
      HGM.Companion.Cyclic (HGM.CompanionCoordinates.companion c)
        (HGM.CompanionCoordinates.epsilon 0) := by
    intro c
    apply top_unique; intro v _
    have hspan_eps : v = ∑ i : Fin (m + 1), v i • HGM.CompanionCoordinates.epsilon i := by
      ext j; simp [HGM.CompanionCoordinates.epsilon_apply]
    rw [hspan_eps]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [← HGM.CompanionCoordinates.companion_pow_epsilon_zero c i.val i.isLt]
    exact Submodule.subset_span ⟨i.val, rfl⟩
  -- Step 2: Derive `UnitCircleRoots fR` automatically via `unitCircle_of_cyclic_repeated_one`!
  have hfR_uc : HGM.UnitCircle.UnitCircleRoots fR := by
    rw [← hA_char]
    apply unitCircle_of_cyclic_repeated_one hdim_c Q₁ Φ_L hQ₁ A_eq hA_Q₁
      (HGM.CompanionCoordinates.epsilon 0) (hcomp_cyc a_c)
    rw [hA_char]
    refine ⟨(X - 1) * p.map (Int.castRingHom ℝ), ?_⟩
    have h1 := congrArg (Polynomial.map (Int.castRingHom ℝ)) hF'_eq
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one] at h1
    change fR = _ at h1; rw [h1]; ring
  -- Step 3: Derive `UnitCircleRoots gR` automatically!
  have hgR_uc : HGM.UnitCircle.UnitCircleRoots gR := by
    rcases hcert with ⟨_, M, hM3, hdvdM, _, _⟩ | ⟨hk3, _, _, _, _, _⟩
    · have huc_FX : HGM.UnitCircle.UnitCircleRoots (-(gR.comp (-X))) :=
        unitCircle_of_dvd_X_pow_sub_one (by omega) hdvdM
      intro z hz
      have hz' : Polynomial.aeval (-z) (-(gR.comp (-X))) = 0 := by
        simp [Polynomial.aeval_comp, hz]
      simpa using huc_FX (-z) hz'
    · -- `κ₂ = 3`, so `X_eq := -B_eq` is a cyclic `Q₁`-isometry with `(X - 1)^2 ∣ charpoly X_eq`!
      let X_eq : HGM.CompanionCoordinates.Coordinates m ≃ₗ[ℝ]
          HGM.CompanionCoordinates.Coordinates m :=
        LinearEquiv.ofLinear (-B_eq.toLinearMap) (-B_eq.symm.toLinearMap)
          (LinearMap.ext fun v => by
            change -(B_eq (-(B_eq.symm v))) = v
            rw [map_neg, neg_neg, B_eq.apply_symm_apply])
          (LinearMap.ext fun v => by
            change -(B_eq.symm (-(B_eq v))) = v
            rw [map_neg, neg_neg, B_eq.symm_apply_apply])
      have hX_Q₁ : ∀ v w, Q₁ (X_eq v) (X_eq w) = Q₁ v w := fun v w => by
        change Q₁ (-B_eq v) (-B_eq w) = Q₁ v w
        have hneg1 : Q₁ (-B_eq v) (-B_eq w) = -(Q₁ (-B_eq v) (B_eq w)) := map_neg (Q₁ (-B_eq v)) (B_eq w)
        have hneg2 : Q₁ (-B_eq v) (B_eq w) = -(Q₁ (B_eq v) (B_eq w)) :=
          congrArg (fun f => f (B_eq w)) (Q₁.map_neg (B_eq v))
        rw [hneg1, hneg2, neg_neg]
        exact hB_Q₁ v w
      have hX_char : X_eq.toLinearMap.charpoly = -(gR.comp (-X)) := by
        have hBm : B_eq.toLinearMap.charpoly = gR := hB_char
        let Bs := Pi.basisFun ℝ (Fin (m + 1))
        let Mb := LinearMap.toMatrix Bs Bs B_eq.toLinearMap
        have hMx : LinearMap.toMatrix Bs Bs X_eq.toLinearMap = -Mb := by
          ext i j; simp [X_eq, Mb, LinearMap.toMatrix_apply]
        rw [← LinearMap.charpoly_toMatrix X_eq.toLinearMap Bs, hMx, ← hBm,
          ← LinearMap.charpoly_toMatrix B_eq.toLinearMap Bs]
        -- `(-Mb).charpoly = (-1)^(m+1) * Mb.charpoly.comp (-X) = -(Mb.charpoly.comp (-X))`!
        have hcomp_det : ((-Mb).charpoly) = -(Mb.charpoly.comp (-X)) := by
          rw [Matrix.charpoly, Matrix.charpoly]
          have hsub : Matrix.charmatrix (-Mb) =
              -(Matrix.charmatrix Mb).map (Polynomial.compRingHom (-X)) := by
            apply Matrix.ext; intro i j; by_cases hij : i = j
            · subst hij
              simp only [Matrix.neg_apply, Matrix.map_apply, Matrix.charmatrix_apply_eq,
                Polynomial.compRingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub,
                Polynomial.eval₂_X, Polynomial.eval₂_C, map_neg]
              ring
            · simp only [Matrix.neg_apply, Matrix.map_apply, Matrix.charmatrix_apply_ne _ _ _ hij,
                Polynomial.compRingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_neg,
                Polynomial.eval₂_C, map_neg]
          rw [hsub, Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow, neg_one_mul]
          congr 1
          exact (RingHom.map_det (Polynomial.compRingHom (-X)) (Matrix.charmatrix Mb)).symm
        exact hcomp_det
      have hX_cyc : HGM.Companion.Cyclic X_eq.toLinearMap (HGM.CompanionCoordinates.epsilon 0) := by
        apply top_unique; intro v hvt
        clear hvt
        have hBspan := hcomp_cyc b_c
        have hv : v ∈ HGM.Companion.cyclicSpan B_eq.toLinearMap (HGM.CompanionCoordinates.epsilon 0) := by
          change v ∈ HGM.Companion.cyclicSpan B_lin (HGM.CompanionCoordinates.epsilon 0)
          rw [hBspan]; trivial
        induction hv using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨k, rfl⟩ := hx
          have hpow : (B_eq.toLinearMap ^ k) (HGM.CompanionCoordinates.epsilon 0) =
              ((-1 : ℝ) ^ k) • (X_eq.toLinearMap ^ k) (HGM.CompanionCoordinates.epsilon 0) := by
            induction k with
            | zero => simp
            | succ k ih =>
              conv_lhs => rw [pow_succ', Module.End.mul_apply, ih, map_smul]
              conv_rhs => arg 2; rw [pow_succ', Module.End.mul_apply]
              conv_rhs => arg 1; rw [pow_succ']
              rw [mul_smul, smul_comm]
              congr 1
              change B_eq _ = (-1 : ℝ) • (-B_eq _)
              simp
          dsimp only; rw [hpow]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
        | zero => exact Submodule.zero_mem _
        | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
        | smul c x _ hx => exact Submodule.smul_mem _ _ hx
      have huc_X : HGM.UnitCircle.UnitCircleRoots X_eq.toLinearMap.charpoly := by
        apply unitCircle_of_cyclic_repeated_one hdim_c Q₁ Φ_L hQ₁ X_eq hX_Q₁
          (HGM.CompanionCoordinates.epsilon 0) hX_cyc
        rw [hX_char]
        have h1 : gR = (X + 1 : ℝ[X]) ^ 3 * q.map (Int.castRingHom ℝ) := by
          have h' := congrArg (Polynomial.map (Int.castRingHom ℝ)) hG'_eq
          simpa only [hk3, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
            Polynomial.map_X, Polynomial.map_one] using h'
        refine ⟨(X - 1) * (q.map (Int.castRingHom ℝ)).comp (-X), ?_⟩
        rw [h1, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
          Polynomial.one_comp]
        ring
      rw [hX_char] at huc_X
      intro z hz
      have hz' : Polynomial.aeval (-z) (-(gR.comp (-X))) = 0 := by
        simp [Polynomial.aeval_comp, hz]
      simpa using huc_X (-z) hz'
  -- Step 4: Normalize `(F', G')` to `T' : HGM.Triple` via `exists_integral_lorentzian_triple_of_literal_companions`!
  obtain ⟨_, T', P', Q', hP', hQ', hLor', huc', hd', hspec'⟩ :=
    exists_integral_lorentzian_triple_of_literal_companions F' G' hFm hGm hFd hGd (by omega) hcop
      hfR_uc hgR_uc R hRs hRn hA_inv hB_inv Φ_L s hs hC
  have hTf' : T'.f = fR ∧ T'.g = gR := by
    rcases hspec' with h | ⟨hTf, hTg⟩
    · exact h
    · exfalso
      have hf1 : T'.f.eval 1 = 0 := by
        change ((X - 1 : ℝ[X]) ^ T'.kappa1 * T'.p.poly).eval 1 = 0
        have hk : 1 ≤ T'.kappa1 := by have := T'.kappa1_pos; omega
        simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow (by omega : T'.kappa1 ≠ 0)]
      rw [hTf] at hf1
      have h1 := congrArg (fun P : ℤ[X] => (P.map (Int.castRingHom ℝ)).eval 1) hG'_eq
      dsimp only at h1
      change gR.eval 1 = _ at h1
      rw [hf1, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one] at h1
      have hq1R : (q.map (Int.castRingHom ℝ)).eval 1 ≠ 0 := by
        rw [Polynomial.eval_map, ← map_one (Int.castRingHom ℝ), Polynomial.eval₂_at_apply]
        simpa using hq_ne1
      have h2k : ((1 + 1 : ℝ) ^ κ₂) ≠ 0 := pow_ne_zero κ₂ (by norm_num)
      exact mul_ne_zero h2k hq1R h1.symm
  -- Identify `T'.kappa1 = 3` and `T'.kappa2 = κ₂`:
  have hroot_order : ∀ (u : ℝ) (k₁ k₂ : ℕ) (r₁ r₂ : ℝ[X]),
      (X - C u) ^ k₁ * r₁ = (X - C u) ^ k₂ * r₂ → r₁.eval u ≠ 0 → r₂.eval u ≠ 0 → k₁ = k₂ := by
    intro u k₁ k₂ r₁ r₂ heq hr₁ hr₂
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂ r₁ r₂
    · exact this k₂ k₁ r₂ r₁ heq.symm hr₂ hr₁ (Ne.symm hne) (by omega)
    have hsplit : (X - C u) ^ k₂ = (X - C u) ^ k₁ * (X - C u) ^ (k₂ - k₁) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [hsplit, mul_assoc] at heq
    have hcanc := mul_left_cancel₀ (pow_ne_zero k₁ (Polynomial.X_sub_C_ne_zero u)) heq
    have hev := congrArg (Polynomial.eval u) hcanc
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow (by omega : k₂ - k₁ ≠ 0), zero_mul] at hev
    exact hr₁ hev
  have hk1' : T'.kappa1 = 3 := by
    have h1 := congrArg (Polynomial.map (Int.castRingHom ℝ)) hF'_eq
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one] at h1
    have h2 : (X - C (1 : ℝ)) ^ T'.kappa1 * T'.p.poly =
        (X - C (1 : ℝ)) ^ 3 * p.map (Int.castRingHom ℝ) := by
      simpa [HGM.Triple.f] using hTf'.1.trans h1
    have hp1R : (p.map (Int.castRingHom ℝ)).eval 1 ≠ 0 := by
      rw [Polynomial.eval_map, ← map_one (Int.castRingHom ℝ), Polynomial.eval₂_at_apply]
      simpa using hp_ne1
    exact hroot_order 1 T'.kappa1 3 T'.p.poly (p.map (Int.castRingHom ℝ)) h2 T'.p.at_one_ne_zero hp1R
  have hk2' : T'.kappa2 = κ₂ := by
    have h1 := congrArg (Polynomial.map (Int.castRingHom ℝ)) hG'_eq
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one] at h1
    have h2 : (X - C (-1 : ℝ)) ^ T'.kappa2 * T'.q.poly =
        (X - C (-1 : ℝ)) ^ κ₂ * q.map (Int.castRingHom ℝ) := by
      simpa [HGM.Triple.g, sub_neg_eq_add] using hTf'.2.trans h1
    have hqm1R : (q.map (Int.castRingHom ℝ)).eval (-1) ≠ 0 := by
      rw [Polynomial.eval_map, show (-1 : ℝ) = (Int.castRingHom ℝ) (-1) by simp,
        Polynomial.eval₂_at_apply]
      simpa using hq_nem1
    exact hroot_order (-1) T'.kappa2 κ₂ T'.q.poly (q.map (Int.castRingHom ℝ)) h2
      T'.q.at_neg_one_ne_zero hqm1R
  have hodd' : Odd T'.d := hd'.symm ▸ hodd
  have hδ' : 2 < |T'.traceDifference| :=
    lt_of_lt_of_le (HGM.Lorentzian.lorentzian_traceDifference_gt_two T' hLor' huc' (by omega))
      (le_abs_self _)
  -- Step 5: Apply `separating_series_criterion_finite` or `separating_series_criterion_infinite` on `T'`!
  have hfree_and_pres' :
      IsFreePair (projectiveAction T'.system.U) (projectiveAction T'.system.B) ∧
      ((κ₂ = 1 ∧ ∃ M : ℕ, 3 ≤ M ∧
          Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod M))) ≃*
            ↥(Subgroup.zpowers (projectiveAction T'.system.U) ⊔
              Subgroup.zpowers (projectiveAction T'.system.B)))) ∨
       (κ₂ = 3 ∧
          Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative ℤ)) ≃*
            ↥(Subgroup.zpowers (projectiveAction T'.system.U) ⊔
              Subgroup.zpowers (projectiveAction T'.system.B))))) := by
    rcases hcert with ⟨hk1, M, hM3, hdvdM, hminM, hHnn⟩ | ⟨hk3, P, R_poly, hP, hdegR, hR_all⟩
    · have hsh : T'.shiftPolynomial = -(gR.comp (-X)) := by
        rw [HGM.Triple.shiftPolynomial, HGM.Triple.nu, hodd'.neg_one_pow, map_neg, map_one,
          neg_one_mul, HGM.Triple.delta, hTf'.2]
      have hord : orderOf T'.system.X = M :=
        orderOf_X_eq_of_minimal_dvd T' M (by omega) (hsh.symm ▸ hdvdM)
          (fun k hk0 hkm => hsh.symm ▸ hminM k hk0 hkm)
      obtain ⟨hfree, hcop'⟩ := (separating_series_criterion_finite T' hLor' huc' (by omega) hk1' M (by omega) hord).2
        (hHnn T' hTf'.1 hTf'.2)
      exact ⟨hfree, Or.inl ⟨hk1, M, hM3, hcop'⟩⟩
    · obtain ⟨hR_eq, hquads⟩ := hR_all T' hTf'.1 hTf'.2
      have hHnn : ∀ k : ℕ, 0 ≤ PowerSeries.coeff k (separatingSeries T') := by
        intro k
        let qk := k / P
        let rk := k % P
        have hk_split : qk * P + rk = k := by
          dsimp only [qk, rk]; rw [mul_comm]; exact Nat.div_add_mod k P
        rw [← hk_split]
        obtain ⟨a, b, c, h0, h1, h2, ha_nn, hc_nn, hbr⟩ := hquads rk (Nat.mod_lt k hP)
        have hint := (coeff_eq_residue_interpolant (separatingSeries T') R_poly P hP hR_eq hdegR
          rk (Nat.mod_lt k hP)).2 a b c h0 h1 h2 qk
        rw [hint]
        exact quad_nonneg_of_convex_check a b c ha_nn hc_nn hbr qk
      obtain ⟨hfree, hcop'⟩ :=
        (separating_series_criterion_infinite T' hLor' huc' (by omega) hk1' (by omega)).2 hHnn
      exact ⟨hfree, Or.inr ⟨hk3, hcop'⟩⟩
  obtain ⟨hdense', hthin'⟩ := thin_of_projective_free_product T' hodd' (by omega) P' Q' hP' hQ' hδ'
    hfree_and_pres'.1
  -- Step 6: Return `T'` directly if `dualFlag = false`, or `T'.dual` if `dualFlag = true`!
  cases dualFlag
  · refine ⟨T', P', Q', hP', hQ', hd', hTf'.1, hTf'.2, hLor', huc', hdense', hthin',
      hfree_and_pres'.2⟩
  · let hadm' : T'.Admissible := hLor'.1
    let T := T'.dual hadm'
    have hTd : T.d = m + 1 := hd'
    have hT_p_map : (Q'.comp (-X)).map (Int.castRingHom ℝ) = T.p.poly := T'.dual_p_map_int hadm' Q' hQ'
    have hT_q_map : (P'.comp (-X)).map (Int.castRingHom ℝ) = T.q.poly := T'.dual_q_map_int hadm' P' hP'
    have hT_f : T.f = F.map (Int.castRingHom ℝ) := by
      have h1 : T.f = -(T'.g.comp (-X)) := by
        rw [HGM.Triple.dual_f, HGM.Triple.nu, hodd'.neg_one_pow, map_neg, map_one, neg_one_mul]
      rw [h1, hTf'.2]
      dsimp only [gR, G']
      simp only [↓reduceIte, Polynomial.map_neg, Polynomial.map_comp, Polynomial.map_X,
        Polynomial.neg_comp, neg_neg, Polynomial.comp_assoc, Polynomial.X_comp, Polynomial.comp_X]
    have hT_g : T.g = G.map (Int.castRingHom ℝ) := by
      have h1 : T.g = -(T'.f.comp (-X)) := by
        rw [HGM.Triple.dual_g, HGM.Triple.nu, hodd'.neg_one_pow, map_neg, map_one, neg_one_mul]
      rw [h1, hTf'.1]
      dsimp only [fR, F']
      simp only [↓reduceIte, Polynomial.map_neg, Polynomial.map_comp, Polynomial.map_X,
        Polynomial.neg_comp, neg_neg, Polynomial.comp_assoc, Polynomial.X_comp, Polynomial.comp_X]
    have hLor : T.Lorentzian := (HGM.Lorentzian.dual_lorentzian_iff T' hadm' hodd').mpr hLor'
    have huc : T.UnitCircle := HGM.Lorentzian.dual_unitCircle T' hadm' huc'
    have hthin : HGM.CompanionCoordinates.Thin T (Q'.comp (-X)) (P'.comp (-X)) hT_p_map hT_q_map :=
      (T'.dual_thin_iff hadm' P' Q' hP' hQ').mp hthin'
    have hdense : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ :=
      HGM.Lorentzian.zariski_dense_of_abs_delta_gt_two T hodd'
        (lt_of_lt_of_le (HGM.Lorentzian.lorentzian_traceDifference_gt_two T hLor huc (by omega))
          (le_abs_self _))
    let eqP := dual_projective_group_equiv T' hadm' hodd'
    refine ⟨T, Q'.comp (-X), P'.comp (-X), hT_p_map, hT_q_map, hTd, hT_f, hT_g,
      hLor, huc, hdense, hthin, ?_⟩
    rcases hfree_and_pres'.2 with ⟨hk1, M, hM3, ⟨e⟩⟩ | ⟨hk3, ⟨e⟩⟩
    · exact Or.inl ⟨hk1, M, hM3, ⟨e.trans eqP⟩⟩
    · exact Or.inr ⟨hk3, ⟨e.trans eqP⟩⟩

/-! ### 3. Corollary 9.7 (`cor:separator-45`): Exact 45 Primary Classes & 30 + 15 Partition -/

/-- Helper abbreviation for a finite-order canonical-separator certification in Corollary 9.7. -/
abbrev SepThinFin (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) (M : ℕ) : Prop :=
  (T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ) ∧
  FreeProdFinite T M

/-- Helper abbreviation for an infinite-order canonical-separator certification in Corollary 9.7. -/
abbrev SepThinInf (T : HGM.Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly) : Prop :=
  (T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ) ∧
  FreeProdInf T

/-- **Corollary 9.7 (`cor:separator-45`, Exact 45 Primary Classes)**:
Exact conjunction of the `45 = 9 + 15 + 21` primary canonical-separator classes in degrees
`n ∈ {5, 7, 9}` (excluding the 4 graph-overlap classes `A1.1.1.10_B2.6.12`, `A1.1.1.18_B2.30`, `A1.1.1.18_B2.24`, `A1.1.1.18_B2.20`), each proved
Lorentzian, Zariski dense, thin, and realizing its exact projective free product `ℤ/2ℤ * ℤ/Mℤ` or
`ℤ/2ℤ * ℤ`. -/
theorem separator_45_thin :
    -- Degree 5 (9 primary classes)
    (SepThinFin triple_A1_1_1_6_B2_12 (cycProdZ [6]) (cycProdZ [12]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 12 ∧
     SepThinFin triple_A1_1_1_6_B2_10 (cycProdZ [6]) (cycProdZ [10]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 5 ∧
     SepThinFin triple_A1_1_1_6_B2_8 (cycProdZ [6]) (cycProdZ [8]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 8 ∧
     SepThinFin triple_A1_1_1_4_B2_8 (cycProdZ [4]) (cycProdZ [8]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 8 ∧
     SepThinFin triple_A1_1_1_4_B2_3_6 (cycProdZ [4]) (cycProdZ [3, 6]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 6 ∧
     SepThinInf triple_A1_1_1_4_B2_2_2_6 (cycProdZ [4]) (cycProdZ [6]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) ∧
     SepThinFin triple_A1_1_1_4_B2_5 (cycProdZ [4]) (cycProdZ [5]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 10 ∧
     SepThinInf triple_A1_1_1_3_B2_2_2_6 (cycProdZ [3]) (cycProdZ [6]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) ∧
     SepThinFin triple_A1_1_1_3_B2_5 (cycProdZ [3]) (cycProdZ [5]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 10) ∧
    -- Degree 7 (15 primary classes; excludes overlap `A1.1.1.10_B2.6.12`)
    (SepThinFin triple_A1_1_1_10_B2_18 (cycProdZ [10]) (cycProdZ [18]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 9 ∧
     SepThinFin triple_A1_1_1_10_B2_14 (cycProdZ [10]) (cycProdZ [14]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 7 ∧
     SepThinFin triple_A1_1_1_10_B2_4_12 (cycProdZ [10]) (cycProdZ [4, 12]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 12 ∧
     SepThinFin triple_A1_1_1_8_B2_4_12 (cycProdZ [8]) (cycProdZ [4, 12]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 12 ∧
     SepThinFin triple_A1_1_1_8_B2_3_12 (cycProdZ [8]) (cycProdZ [3, 12]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 12 ∧
     SepThinInf triple_A1_1_1_8_B2_2_2_10 (cycProdZ [8]) (cycProdZ [10]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) ∧
     SepThinFin triple_A1_1_1_8_B2_9 (cycProdZ [8]) (cycProdZ [9]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 18 ∧
     SepThinFin triple_A1_1_1_4_6_B2_9 (cycProdZ [4, 6]) (cycProdZ [9]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 18 ∧
     SepThinInf triple_A1_1_1_3_6_B2_2_2_10 (cycProdZ [3, 6]) (cycProdZ [10]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) ∧
     SepThinFin triple_A1_1_1_3_6_B2_9 (cycProdZ [3, 6]) (cycProdZ [9]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 18 ∧
     SepThinFin triple_A1_1_1_3_6_B2_4_8 (cycProdZ [3, 6]) (cycProdZ [4, 8]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 8 ∧
     SepThinFin triple_A1_1_1_3_6_B2_7 (cycProdZ [3, 6]) (cycProdZ [7]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 14 ∧
     SepThinFin triple_A1_1_1_5_B2_7 (cycProdZ [5]) (cycProdZ [7]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 14 ∧
     SepThinInf triple_A1_1_1_5_B2_2_2_4_6 (cycProdZ [5]) (cycProdZ [4, 6]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) ∧
     SepThinFin triple_A1_1_1_3_4_B2_7 (cycProdZ [3, 4]) (cycProdZ [7]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 14) ∧
    -- Degree 9 (21 primary classes; excludes overlaps `A1.1.1.18_B2.30`, `A1.1.1.18_B2.24`, `A1.1.1.18_B2.20`)
    (SepThinFin triple_A1_1_1_14_B2_24 (cycProdZ [14]) (cycProdZ [24]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 24 ∧
     SepThinFin triple_A1_1_1_14_B2_20 (cycProdZ [14]) (cycProdZ [20]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 20 ∧
     SepThinFin triple_A1_1_1_14_B2_6_18 (cycProdZ [14]) (cycProdZ [6, 18]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 9 ∧
     SepThinFin triple_A1_1_1_14_B2_16 (cycProdZ [14]) (cycProdZ [16]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 16 ∧
     SepThinFin triple_A1_1_1_14_B2_15 (cycProdZ [14]) (cycProdZ [15]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 30 ∧
     SepThinFin triple_A1_1_1_6_12_B2_20 (cycProdZ [6, 12]) (cycProdZ [20]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 20 ∧
     SepThinFin triple_A1_1_1_6_12_B2_15 (cycProdZ [6, 12]) (cycProdZ [15]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 30 ∧
     SepThinFin triple_A1_1_1_4_12_B2_16 (cycProdZ [4, 12]) (cycProdZ [16]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 16 ∧
     SepThinInf triple_A1_1_1_4_12_B2_2_2_14 (cycProdZ [4, 12]) (cycProdZ [14]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) ∧
     SepThinInf triple_A1_1_1_3_12_B2_2_2_18 (cycProdZ [3, 12]) (cycProdZ [18]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) ∧
     SepThinInf triple_A1_1_1_3_12_B2_2_2_14 (cycProdZ [3, 12]) (cycProdZ [14]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) ∧
     SepThinFin triple_A1_1_1_6_10_B2_15 (cycProdZ [6, 10]) (cycProdZ [15]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 30 ∧
     SepThinInf triple_A1_1_1_9_B2_2_2_14 (cycProdZ [9]) (cycProdZ [14]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) ∧
     SepThinInf triple_A1_1_1_9_B2_2_2_6_10 (cycProdZ [9]) (cycProdZ [6, 10]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) ∧
     SepThinInf triple_A1_1_1_4_8_B2_2_2_14 (cycProdZ [4, 8]) (cycProdZ [14]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) ∧
     SepThinInf triple_A1_1_1_4_8_B2_2_2_6_10 (cycProdZ [4, 8]) (cycProdZ [6, 10]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) ∧
     SepThinFin triple_A1_1_1_4_8_B2_5_10 (cycProdZ [4, 8]) (cycProdZ [5, 10]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 10 ∧
     SepThinFin triple_A1_1_1_4_8_B2_3_9 (cycProdZ [4, 8]) (cycProdZ [3, 9]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 18 ∧
     SepThinInf triple_A1_1_1_3_8_B2_2_2_14 (cycProdZ [3, 8]) (cycProdZ [14]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) ∧
     SepThinInf triple_A1_1_1_7_B2_2_2_4_10 (cycProdZ [7]) (cycProdZ [4, 10]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) ∧
     SepThinFin triple_A1_1_1_7_B2_3_9 (cycProdZ [7]) (cycProdZ [3, 9]) (mkCycTriple_p_map _ _ _ _ _ _ _ _) (mkCycTriple_q_map _ _ _ _ _ _ _ _) 18) :=
  ⟨⟨cert_A1_1_1_6_B2_12, cert_A1_1_1_6_B2_10, cert_A1_1_1_6_B2_8, cert_A1_1_1_4_B2_8, cert_A1_1_1_4_B2_3_6, cert_A1_1_1_4_B2_2_2_6,
    cert_A1_1_1_4_B2_5, cert_A1_1_1_3_B2_2_2_6, cert_A1_1_1_3_B2_5⟩,
   ⟨cert_A1_1_1_10_B2_18, cert_A1_1_1_10_B2_14, cert_A1_1_1_10_B2_4_12, cert_A1_1_1_8_B2_4_12, cert_A1_1_1_8_B2_3_12, cert_A1_1_1_8_B2_2_2_10,
    cert_A1_1_1_8_B2_9, cert_A1_1_1_4_6_B2_9, cert_A1_1_1_3_6_B2_2_2_10, cert_A1_1_1_3_6_B2_9, cert_A1_1_1_3_6_B2_4_8, cert_A1_1_1_3_6_B2_7,
    cert_A1_1_1_5_B2_7, cert_A1_1_1_5_B2_2_2_4_6, cert_A1_1_1_3_4_B2_7⟩,
   ⟨cert_A1_1_1_14_B2_24, cert_A1_1_1_14_B2_20, cert_A1_1_1_14_B2_6_18, cert_A1_1_1_14_B2_16, cert_A1_1_1_14_B2_15, cert_A1_1_1_6_12_B2_20,
    cert_A1_1_1_6_12_B2_15, cert_A1_1_1_4_12_B2_16, cert_A1_1_1_4_12_B2_2_2_14, cert_A1_1_1_3_12_B2_2_2_18, cert_A1_1_1_3_12_B2_2_2_14, cert_A1_1_1_6_10_B2_15,
    cert_A1_1_1_9_B2_2_2_14, cert_A1_1_1_9_B2_2_2_6_10, cert_A1_1_1_4_8_B2_2_2_14, cert_A1_1_1_4_8_B2_2_2_6_10, cert_A1_1_1_4_8_B2_5_10, cert_A1_1_1_4_8_B2_3_9,
    cert_A1_1_1_3_8_B2_2_2_14, cert_A1_1_1_7_B2_2_2_4_10, cert_A1_1_1_7_B2_3_9⟩⟩

/-- Record of each of the 45 primary canonical-separator classes for the `30 + 15` partition. -/
structure PrimarySepRecord where
  label : String
  deg : ℕ
  mp : List ℕ
  mq : List ℕ
  isFinite : Bool
  familyRep : Option (FMSParam × Bool) -- `(F, isDual)` when in Table 1 (`FMSParam`)
  deriving DecidableEq, Repr

/-- Exact ledger of all 45 primary canonical-separator classes in Corollary 9.7. -/
def primary45Records : List PrimarySepRecord := [
  -- Degree 5 (9 classes: 8 seven-family + 1 additional `A1.1.1.6_B2.12`)
  ⟨"A1.1.1.6_B2.12", 5, [6], [12], true, none⟩,
  ⟨"A1.1.1.6_B2.10", 5, [6], [10], true, some (.N2 2 4 5, true)⟩,
  ⟨"A1.1.1.6_B2.8", 5, [6], [8], true, some (.M2 1 5, false)⟩,
  ⟨"A1.1.1.4_B2.8", 5, [4], [8], true, some (.M2 2 5, false)⟩,
  ⟨"A1.1.1.4_B2.3.6", 5, [4], [3, 6], true, some (.N3 1 2 5, false)⟩,
  ⟨"A1.1.1.4_B2.2.2.6", 5, [4], [6], false, some (.M3 1 5, false)⟩,
  ⟨"A1.1.1.4_B2.5", 5, [4], [5], true, some (.N3 1 4 5, false)⟩,
  ⟨"A1.1.1.3_B2.2.2.6", 5, [3], [6], false, some (.M3 3 5, false)⟩,
  ⟨"A1.1.1.3_B2.5", 5, [3], [5], true, some (.N3 2 4 5, false)⟩,
  -- Degree 7 (15 classes: 11 seven-family + 4 additional `A1.1.1.10_B2.18, A1.1.1.8_B2.3.12, A1.1.1.8_B2.9, A1.1.1.4.6_B2.9`)
  ⟨"A1.1.1.10_B2.18", 7, [10], [18], true, none⟩,
  ⟨"A1.1.1.10_B2.14", 7, [10], [14], true, some (.N2 2 6 7, true)⟩,
  ⟨"A1.1.1.10_B2.4.12", 7, [10], [4, 12], true, some (.M2 1 7, false)⟩,
  ⟨"A1.1.1.8_B2.4.12", 7, [8], [4, 12], true, some (.M2 2 7, false)⟩,
  ⟨"A1.1.1.8_B2.3.12", 7, [8], [3, 12], true, none⟩,
  ⟨"A1.1.1.8_B2.2.2.10", 7, [8], [10], false, some (.M3 1 7, false)⟩,
  ⟨"A1.1.1.8_B2.9", 7, [8], [9], true, none⟩,
  ⟨"A1.1.1.4.6_B2.9", 7, [4, 6], [9], true, none⟩,
  ⟨"A1.1.1.3.6_B2.2.2.10", 7, [3, 6], [10], false, some (.N4 1 5 7, true)⟩,
  ⟨"A1.1.1.3.6_B2.9", 7, [3, 6], [9], true, some (.N3 1 2 7, false)⟩,
  ⟨"A1.1.1.3.6_B2.4.8", 7, [3, 6], [4, 8], true, some (.N3 1 3 7, false)⟩,
  ⟨"A1.1.1.3.6_B2.7", 7, [3, 6], [7], true, some (.N3 1 6 7, false)⟩,
  ⟨"A1.1.1.5_B2.7", 7, [5], [7], true, some (.N3 2 6 7, false)⟩,
  ⟨"A1.1.1.5_B2.2.2.4.6", 7, [5], [4, 6], false, some (.M3 3 7, true)⟩,
  ⟨"A1.1.1.3.4_B2.7", 7, [3, 4], [7], true, some (.N3 3 6 7, false)⟩,
  -- Degree 9 (21 classes: 11 seven-family + 10 additional)
  ⟨"A1.1.1.14_B2.24", 9, [14], [24], true, none⟩,
  ⟨"A1.1.1.14_B2.20", 9, [14], [20], true, none⟩,
  ⟨"A1.1.1.14_B2.6.18", 9, [14], [6, 18], true, some (.N2 2 8 9, true)⟩,
  ⟨"A1.1.1.14_B2.16", 9, [14], [16], true, some (.M2 1 9, false)⟩,
  ⟨"A1.1.1.14_B2.15", 9, [14], [15], true, none⟩,
  ⟨"A1.1.1.6.12_B2.20", 9, [6, 12], [20], true, none⟩,
  ⟨"A1.1.1.6.12_B2.15", 9, [6, 12], [15], true, none⟩,
  ⟨"A1.1.1.4.12_B2.16", 9, [4, 12], [16], true, some (.M2 2 9, false)⟩,
  ⟨"A1.1.1.4.12_B2.2.2.14", 9, [4, 12], [14], false, some (.M3 1 9, false)⟩,
  ⟨"A1.1.1.3.12_B2.2.2.18", 9, [3, 12], [18], false, none⟩,
  ⟨"A1.1.1.3.12_B2.2.2.14", 9, [3, 12], [14], false, none⟩,
  ⟨"A1.1.1.6.10_B2.15", 9, [6, 10], [15], true, none⟩,
  ⟨"A1.1.1.9_B2.2.2.14", 9, [9], [14], false, none⟩,
  ⟨"A1.1.1.9_B2.2.2.6.10", 9, [9], [6, 10], false, none⟩,
  ⟨"A1.1.1.4.8_B2.2.2.14", 9, [4, 8], [14], false, some (.N4 1 7 9, true)⟩,
  ⟨"A1.1.1.4.8_B2.2.2.6.10", 9, [4, 8], [6, 10], false, some (.N4 3 7 9, true)⟩,
  ⟨"A1.1.1.4.8_B2.5.10", 9, [4, 8], [5, 10], true, some (.N3 1 4 9, false)⟩,
  ⟨"A1.1.1.4.8_B2.3.9", 9, [4, 8], [3, 9], true, some (.N3 1 8 9, false)⟩,
  ⟨"A1.1.1.3.8_B2.2.2.14", 9, [3, 8], [14], false, some (.M3 3 9, false)⟩,
  ⟨"A1.1.1.7_B2.2.2.4.10", 9, [7], [4, 10], false, some (.M3 5 9, true)⟩,
  ⟨"A1.1.1.7_B2.3.9", 9, [7], [3, 9], true, some (.N3 2 8 9, false)⟩
]

/-- Fast structural totient lookup for the small cyclotomic orders appearing in `primary45Records`. -/
private def fastTotient : ℕ → ℕ
  | 3 => 2 | 4 => 2 | 5 => 4 | 6 => 2 | 7 => 6 | 8 => 4 | 9 => 6 | 10 => 4
  | 12 => 4 | 14 => 6 | 15 => 8 | 16 => 8 | 18 => 6 | 20 => 8 | 24 => 8
  | m => Nat.totient m

private theorem fastTotient_eq : ∀ m ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24] : List ℕ),
    fastTotient m = Nat.totient m := by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Purely structural `cycFGList` avoiding `Nat.totient` / `Finset.filter` in kernel reduction. -/
private def cycFGListFast (mp mq : List ℕ) (d : ℕ) : List ℤ × List ℤ :=
  let k1 := d - (mp.map fastTotient).sum
  let k2 := d - (mq.map fastTotient).sum
  (listMul (listPow [-1, 1] k1) (listProd (mp.map cycList)),
   listMul (listPow [1, 1] k2) (listProd (mq.map cycList)))

private theorem cycFGListFast_eq {mp mq : List ℕ} {d : ℕ}
    (hp : ∀ m ∈ mp, m ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24] : List ℕ))
    (hq : ∀ m ∈ mq, m ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24] : List ℕ)) :
    cycFGListFast mp mq d = cycFGList mp mq d := by
  have h1 : mp.map fastTotient = mp.map Nat.totient :=
    List.map_congr_left fun m hm => fastTotient_eq m (hp m hm)
  have h2 : mq.map fastTotient = mq.map Nat.totient :=
    List.map_congr_left fun m hm => fastTotient_eq m (hq m hm)
  simp only [cycFGListFast, cycFGList, h1, h2]

/-- Purely structural bounded Euclidean gcd for small numbers (`b ≤ 12`), avoiding `WellFounded.fix`. -/
private def fastGcdAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | fuel + 1, a, b => if b = 0 then a else fastGcdAux fuel b (a % b)

private def fastGcd (a b : ℕ) : ℕ := fastGcdAux 16 a b

private theorem fastGcd_eq_gcd : ∀ a ∈ List.range 12, ∀ b ∈ List.range 12,
    fastGcd a b = Nat.gcd a b := by
  decide

/-- Purely structural `checkFMSAdmissible` for small parameters (`n ≤ 9`). -/
private def checkFMSAdmissibleFast : FMSParam → Bool
  | .M1 j n => (n % 2 == 1) && (5 ≤ n) && (1 ≤ j) && (j < n) && (j % 2 == 1)
  | .M2 j n => (n % 2 == 1) && (5 ≤ n) && (1 ≤ j) && (j < n - 1) && ((j / fastGcd j (n - 1)) % 2 == 1)
  | .M3 j n => (n % 2 == 1) && (5 ≤ n) && (1 ≤ j) && (j ≤ n - 2) && (j % 2 == 1)
  | .N1 j k n => (n % 2 == 1) && (5 ≤ n) && (1 ≤ k) && (n % k == 0) && (1 ≤ j) && (j ≤ k) && (fastGcd j (k + 1) == 1)
  | .N2 j k n => (n % 2 == 1) && (5 ≤ n) && (1 ≤ k) && ((n - 1) % k == 0) && (1 ≤ j) && (j ≤ k) && (fastGcd j (k + 1) == 1)
  | .N3 j k n => (n % 2 == 1) && (5 ≤ n) && (1 ≤ k) && ((n - 1) % k == 0) && (1 ≤ j) && (j ≤ k) && (fastGcd j (k + 1) == 1)
  | .N4 j k n => (n % 2 == 1) && (5 ≤ n) && (1 ≤ k) && ((n - 2) % k == 0) && (1 ≤ j) && (j ≤ k) && (fastGcd j (k + 1) == 1)

private theorem checkFMSAdmissibleFast_eq {F : FMSParam} (hdim : F.dim ≤ 9) (h : F.Admissible) :
    checkFMSAdmissibleFast F = true := by
  have hg : ∀ a b, a < 12 → b < 12 → fastGcd a b = Nat.gcd a b := fun a b ha hb =>
    fastGcd_eq_gcd a (List.mem_range.mpr ha) b (List.mem_range.mpr hb)
  cases F with
  | M1 j n =>
    rcases h with ⟨h1, h2, h3, h4, h5⟩; dsimp [FMSParam.dim] at hdim
    simp [checkFMSAdmissibleFast, Nat.odd_iff.mp h1, Nat.odd_iff.mp h5]; omega
  | M2 j n =>
    rcases h with ⟨h1, h2, h3, h4, h5⟩; dsimp [FMSParam.dim] at hdim
    simp [checkFMSAdmissibleFast, Nat.odd_iff.mp h1, Nat.odd_iff.mp h5, hg j (n - 1) (by omega) (by omega)]; omega
  | M3 j n =>
    rcases h with ⟨h1, h2, h3, h4, h5⟩; dsimp [FMSParam.dim] at hdim
    simp [checkFMSAdmissibleFast, Nat.odd_iff.mp h1, Nat.odd_iff.mp h5]; omega
  | N1 j k n =>
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩; dsimp [FMSParam.dim] at hdim
    have hkn : k ≤ n := Nat.le_of_dvd (by omega) h4
    simp [checkFMSAdmissibleFast, Nat.odd_iff.mp h1, Nat.dvd_iff_mod_eq_zero.mp h4,
      hg j (k + 1) (by omega) (by omega), h7]; omega
  | N2 j k n =>
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩; dsimp [FMSParam.dim] at hdim
    have hkn : k ≤ n - 1 := Nat.le_of_dvd (by omega) h4
    simp [checkFMSAdmissibleFast, Nat.odd_iff.mp h1, Nat.dvd_iff_mod_eq_zero.mp h4,
      hg j (k + 1) (by omega) (by omega), h7]; omega
  | N3 j k n =>
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩; dsimp [FMSParam.dim] at hdim
    have hkn : k ≤ n - 1 := Nat.le_of_dvd (by omega) h4
    simp [checkFMSAdmissibleFast, Nat.odd_iff.mp h1, Nat.dvd_iff_mod_eq_zero.mp h4,
      hg j (k + 1) (by omega) (by omega), h7]; omega
  | N4 j k n =>
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩; dsimp [FMSParam.dim] at hdim
    have hkn : k ≤ n - 2 := Nat.le_of_dvd (by omega) h4
    simp [checkFMSAdmissibleFast, Nat.odd_iff.mp h1, Nat.dvd_iff_mod_eq_zero.mp h4,
      hg j (k + 1) (by omega) (by omega), h7]; omega

private theorem fmsAdmissible_of_checkFast {F : FMSParam} (hdim : F.dim ≤ 9)
    (h : checkFMSAdmissibleFast F = true) : F.Admissible := by
  have hg : ∀ a b, a < 12 → b < 12 → fastGcd a b = Nat.gcd a b := fun a b ha hb =>
    fastGcd_eq_gcd a (List.mem_range.mpr ha) b (List.mem_range.mpr hb)
  have hodd : ∀ m : ℕ, m % 2 = 1 → Odd m := fun m hm => ⟨m / 2, by omega⟩
  cases F with
  | M1 j n =>
    dsimp [FMSParam.dim] at hdim
    simp only [checkFMSAdmissibleFast, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨hodd n h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, hodd j h.2⟩
  | M2 j n =>
    dsimp [FMSParam.dim] at hdim
    simp only [checkFMSAdmissibleFast, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hge := hg j (n - 1) (by omega) (by omega)
    rw [hge] at h
    exact ⟨hodd n h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, hodd _ h.2⟩
  | M3 j n =>
    dsimp [FMSParam.dim] at hdim
    simp only [checkFMSAdmissibleFast, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨hodd n h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, hodd j h.2⟩
  | N1 j k n =>
    dsimp [FMSParam.dim] at hdim
    simp only [checkFMSAdmissibleFast, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hdvd : k ∣ n := Nat.dvd_of_mod_eq_zero h.1.1.1.2
    have hkn : k ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hge := hg j (k + 1) (by omega) (by omega)
    rw [hge] at h
    exact ⟨hodd n h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, hdvd, h.1.1.2, h.1.2, h.2⟩
  | N2 j k n =>
    dsimp [FMSParam.dim] at hdim
    simp only [checkFMSAdmissibleFast, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hdvd : k ∣ n - 1 := Nat.dvd_of_mod_eq_zero h.1.1.1.2
    have hkn : k ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
    have hge := hg j (k + 1) (by omega) (by omega)
    rw [hge] at h
    exact ⟨hodd n h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, hdvd, h.1.1.2, h.1.2, h.2⟩
  | N3 j k n =>
    dsimp [FMSParam.dim] at hdim
    simp only [checkFMSAdmissibleFast, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hdvd : k ∣ n - 1 := Nat.dvd_of_mod_eq_zero h.1.1.1.2
    have hkn : k ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
    have hge := hg j (k + 1) (by omega) (by omega)
    rw [hge] at h
    exact ⟨hodd n h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, hdvd, h.1.1.2, h.1.2, h.2⟩
  | N4 j k n =>
    dsimp [FMSParam.dim] at hdim
    simp only [checkFMSAdmissibleFast, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hdvd : k ∣ n - 2 := Nat.dvd_of_mod_eq_zero h.1.1.1.2
    have hkn : k ≤ n - 2 := Nat.le_of_dvd (by omega) hdvd
    have hge := hg j (k + 1) (by omega) (by omega)
    rw [hge] at h
    exact ⟨hodd n h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, hdvd, h.1.1.2, h.1.2, h.2⟩

/-- Complete list of all admissible `FMSParam` candidates in a given odd degree `n ≤ 9`. -/
def allFMSOfDeg (n : ℕ) : List FMSParam :=
  let ms := (List.range n).flatMap fun j => [.M1 j n, .M2 j n, .M3 j n]
  let ns := (List.range (n + 1)).flatMap fun k =>
    (List.range (k + 1)).flatMap fun j => [.N1 j k n, .N2 j k n, .N3 j k n, .N4 j k n]
  (ms ++ ns).filter checkFMSAdmissibleFast

private theorem mem_allFMSOfDeg {F : FMSParam} (hdim : F.dim ≤ 9) (h : F.Admissible) :
    F ∈ allFMSOfDeg F.dim := by
  have hchk : checkFMSAdmissibleFast F = true := checkFMSAdmissibleFast_eq hdim h
  simp only [allFMSOfDeg, List.mem_filter, hchk, and_true, List.mem_append, List.mem_flatMap,
    List.mem_range]
  cases F with
  | M1 j n =>
    rcases h with ⟨_, _, _, hlt, _⟩
    left; exact ⟨j, by simpa [FMSParam.dim] using hlt, by simp [FMSParam.dim]⟩
  | M2 j n =>
    rcases h with ⟨_, _, _, hlt, _⟩
    left; exact ⟨j, by dsimp [FMSParam.dim]; omega, by simp [FMSParam.dim]⟩
  | M3 j n =>
    rcases h with ⟨_, _, _, hlt, _⟩
    left; exact ⟨j, by dsimp [FMSParam.dim]; omega, by simp [FMSParam.dim]⟩
  | N1 j k n =>
    rcases h with ⟨_, h5, _, hdvd, _, hjk, _⟩
    right; refine ⟨k, ?_, j, by omega, by simp [FMSParam.dim]⟩
    have := Nat.le_of_dvd (by omega) hdvd; dsimp [FMSParam.dim]; omega
  | N2 j k n =>
    rcases h with ⟨_, h5, _, hdvd, _, hjk, _⟩
    right; refine ⟨k, ?_, j, by omega, by simp [FMSParam.dim]⟩
    have := Nat.le_of_dvd (by omega) hdvd; dsimp [FMSParam.dim]; omega
  | N3 j k n =>
    rcases h with ⟨_, h5, _, hdvd, _, hjk, _⟩
    right; refine ⟨k, ?_, j, by omega, by simp [FMSParam.dim]⟩
    have := Nat.le_of_dvd (by omega) hdvd; dsimp [FMSParam.dim]; omega
  | N4 j k n =>
    rcases h with ⟨_, h5, _, hdvd, _, hjk, _⟩
    right; refine ⟨k, ?_, j, by omega, by simp [FMSParam.dim]⟩
    have := Nat.le_of_dvd (by omega) hdvd; dsimp [FMSParam.dim]; omega

private theorem listIsZero_of_polyOfList_eq_zero :
    ∀ as : List ℤ, polyOfList as = 0 → listIsZero as = true
  | [], _ => rfl
  | a :: as, h => by
    have ha : a = 0 := by
      have h0 := congrArg (fun p : ℤ[X] => p.coeff 0) h
      simpa [polyOfList] using h0
    have has : polyOfList as = 0 := by
      ext k
      have hk := congrArg (fun p : ℤ[X] => p.coeff (k + 1)) h
      simpa [polyOfList, ha] using hk
    have hrec := listIsZero_of_polyOfList_eq_zero as has
    simp only [listIsZero, List.all_cons, ha, beq_self_eq_true, Bool.true_and]
    exact hrec

private theorem listEq_of_polyOfList_eq {as bs : List ℤ} (h : polyOfList as = polyOfList bs) :
    listEq as bs = true := by
  apply listIsZero_of_polyOfList_eq_zero
  rw [listSub, polyOfList_listAdd, polyOfList_listNeg, h, add_neg_cancel]

/-- Check whether two `(f, g)` integer coefficient-list pairs agree up to spectral duality
`(f, g) ↦ (-g(-x), -f(-x))`. -/
def fgPairEquiv (a b : List ℤ × List ℤ) : Bool :=
  (listEq a.1 b.1 && listEq a.2 b.2) ||
  (listEq a.1 (listNeg (listCompNeg b.2)) && listEq a.2 (listNeg (listCompNeg b.1)))

/-- Precomputed `(f, g)` list pairs for all admissible `FMSParam` of degrees `5, 7, 9`. -/
private def fmsPairsOfDeg (d : ℕ) : List (List ℤ × List ℤ) :=
  (allFMSOfDeg d).map fmsFGList

/-- Check every record in `primary45Records` using purely structural fast arithmetic:
- if `familyRep = some (F, isDual)`, `F` is admissible of degree `r.deg` and matches `cycFGListFast`;
- if `familyRep = none`, NO admissible `FMSParam` of degree `r.deg` matches `cycFGListFast`
  (even up to duality). -/
def checkPrimary45Record (r : PrimarySepRecord) : Bool :=
  let fg := cycFGListFast r.mp r.mq r.deg
  match r.familyRep with
  | some (F, isDual) =>
      checkFMSAdmissibleFast F && (F.dim == r.deg) &&
      let ffg := fmsFGList F
      if isDual then
        listEq fg.1 (listNeg (listCompNeg ffg.2)) && listEq fg.2 (listNeg (listCompNeg ffg.1))
      else
        listEq fg.1 ffg.1 && listEq fg.2 ffg.2
  | none =>
      (fmsPairsOfDeg r.deg).all fun ffg => !fgPairEquiv fg ffg

/-- Fast precomputed check of all 45 records (computes `fmsPairsOfDeg 5/7/9` only ONCE each!). -/
private def checkAllPrimary45RecordsFast : Bool :=
  let fms5 := fmsPairsOfDeg 5
  let fms7 := fmsPairsOfDeg 7
  let fms9 := fmsPairsOfDeg 9
  primary45Records.all fun r =>
    let fg := cycFGListFast r.mp r.mq r.deg
    match r.familyRep with
    | some (F, isDual) =>
        checkFMSAdmissibleFast F && (F.dim == r.deg) &&
        let ffg := fmsFGList F
        if isDual then
          listEq fg.1 (listNeg (listCompNeg ffg.2)) && listEq fg.2 (listNeg (listCompNeg ffg.1))
        else
          listEq fg.1 ffg.1 && listEq fg.2 ffg.2
    | none =>
        let pool := if r.deg == 5 then fms5 else if r.deg == 7 then fms7 else fms9
        pool.all fun ffg => !fgPairEquiv fg ffg

/-- Check pairwise distinctness of all 45 primary classes modulo spectral duality (precomputing each
`(deg, fg, dual_fg)` ONCE instead of `45²` times!). -/
def checkPrimary45PairwiseDistinct : Bool :=
  let pre := (primary45Records.map fun r =>
    let fg := cycFGListFast r.mp r.mq r.deg
    (r.deg, fg, (listNeg (listCompNeg fg.2), listNeg (listCompNeg fg.1)))).zipIdx
  pre.all fun ((_, fg₁, _), i₁) =>
    pre.all fun ((_, fg₂, dfg₂), i₂) =>
      (i₁ == i₂) ||
      !((listEq fg₁.1 fg₂.1 && listEq fg₁.2 fg₂.2) ||
        (listEq fg₁.1 dfg₂.1 && listEq fg₁.2 dfg₂.2))

/-- **Corollary 9.7 (`cor:separator-45`, Exact `9 + 15 + 21 = 45` & `30 + 15` Partition)**:
Certifies by kernel evaluation:
1. Exact counts: `45 = 9 + 15 + 21` primary classes (`31` finite + `14` infinite);
2. Exact seven-family partition: `30 = 8 + 11 + 11` classes have admissible `FMSParam`
   representatives matching `(f, g)` (or its spectral dual `(-g(-x), -f(-x))`);
3. Exact 15 additional classes (`1 + 4 + 10`) have the exact catalog labels listed in
   Corollary 9.7 (`A1.1.1.6_B2.12`, `A1.1.1.10_B2.18`, `A1.1.1.8_B2.3.12`, `A1.1.1.8_B2.9`, `A1.1.1.4.6_B2.9`, `A1.1.1.14_B2.24`, `A1.1.1.14_B2.20`,
   `A1.1.1.14_B2.15`–`A1.1.1.6.12_B2.15`, `A1.1.1.3.12_B2.2.2.18`–`A1.1.1.6.10_B2.15`, `A1.1.1.9_B2.2.2.14`, `A1.1.1.9_B2.2.2.6.10`), and NONE of them matches
   ANY admissible `FMSParam` in its degree (even up to spectral duality);
4. All 45 primary classes are pairwise distinct modulo spectral duality. -/
theorem separator_primary_partition :
    primary45Records.length = 45 ∧
    (primary45Records.filter (·.deg == 5)).length = 9 ∧
    (primary45Records.filter (·.deg == 7)).length = 15 ∧
    (primary45Records.filter (·.deg == 9)).length = 21 ∧
    (primary45Records.filter (·.isFinite)).length = 31 ∧
    (primary45Records.filter (fun r => !r.isFinite)).length = 14 ∧
    (primary45Records.filter (fun r => r.familyRep.isSome)).length = 30 ∧
    (primary45Records.filter (fun r => r.deg == 5 && r.familyRep.isSome)).length = 8 ∧
    (primary45Records.filter (fun r => r.deg == 7 && r.familyRep.isSome)).length = 11 ∧
    (primary45Records.filter (fun r => r.deg == 9 && r.familyRep.isSome)).length = 11 ∧
    (primary45Records.filter (fun r => r.familyRep.isNone)).map (·.label) =
      ["A1.1.1.6_B2.12", "A1.1.1.10_B2.18", "A1.1.1.8_B2.3.12", "A1.1.1.8_B2.9", "A1.1.1.4.6_B2.9",
       "A1.1.1.14_B2.24", "A1.1.1.14_B2.20", "A1.1.1.14_B2.15", "A1.1.1.6.12_B2.20", "A1.1.1.6.12_B2.15",
       "A1.1.1.3.12_B2.2.2.18", "A1.1.1.3.12_B2.2.2.14", "A1.1.1.6.10_B2.15", "A1.1.1.9_B2.2.2.14", "A1.1.1.9_B2.2.2.6.10"] ∧
    (∀ r ∈ primary45Records,
      match r.familyRep with
      | some (F, isDual) =>
          F.Admissible ∧ F.dim = r.deg ∧
          let fg := cycFGList r.mp r.mq r.deg
          if isDual then
            polyOfList fg.1 = -(F.gInt.comp (-X)) ∧ polyOfList fg.2 = -(F.fInt.comp (-X))
          else
            polyOfList fg.1 = F.fInt ∧ polyOfList fg.2 = F.gInt
      | none =>
          ∀ F : FMSParam, F.Admissible → F.dim = r.deg →
            let fg := cycFGList r.mp r.mq r.deg
            ¬ (polyOfList fg.1 = F.fInt ∧ polyOfList fg.2 = F.gInt) ∧
            ¬ (polyOfList fg.1 = -(F.gInt.comp (-X)) ∧ polyOfList fg.2 = -(F.fInt.comp (-X)))) ∧
    (∀ (i j : Fin primary45Records.length), i ≠ j →
      let r₁ := primary45Records[i]
      let r₂ := primary45Records[j]
      let fg₁ := cycFGList r₁.mp r₁.mq r₁.deg
      let fg₂ := cycFGList r₂.mp r₂.mq r₂.deg
      ¬ (polyOfList fg₁.1 = polyOfList fg₂.1 ∧ polyOfList fg₁.2 = polyOfList fg₂.2) ∧
      ¬ (polyOfList fg₁.1 = -((polyOfList fg₂.2).comp (-X)) ∧
         polyOfList fg₁.2 = -((polyOfList fg₂.1).comp (-X)))) := by
  have hcounts :
      primary45Records.length = 45 ∧
      (primary45Records.filter (·.deg == 5)).length = 9 ∧
      (primary45Records.filter (·.deg == 7)).length = 15 ∧
      (primary45Records.filter (·.deg == 9)).length = 21 ∧
      (primary45Records.filter (·.isFinite)).length = 31 ∧
      (primary45Records.filter (fun r => !r.isFinite)).length = 14 ∧
      (primary45Records.filter (fun r => r.familyRep.isSome)).length = 30 ∧
      (primary45Records.filter (fun r => r.deg == 5 && r.familyRep.isSome)).length = 8 ∧
      (primary45Records.filter (fun r => r.deg == 7 && r.familyRep.isSome)).length = 11 ∧
      (primary45Records.filter (fun r => r.deg == 9 && r.familyRep.isSome)).length = 11 ∧
      (primary45Records.filter (fun r => r.familyRep.isNone)).map (·.label) =
        ["A1.1.1.6_B2.12", "A1.1.1.10_B2.18", "A1.1.1.8_B2.3.12", "A1.1.1.8_B2.9", "A1.1.1.4.6_B2.9",
         "A1.1.1.14_B2.24", "A1.1.1.14_B2.20", "A1.1.1.14_B2.15", "A1.1.1.6.12_B2.20", "A1.1.1.6.12_B2.15",
         "A1.1.1.3.12_B2.2.2.18", "A1.1.1.3.12_B2.2.2.14", "A1.1.1.6.10_B2.15", "A1.1.1.9_B2.2.2.14", "A1.1.1.9_B2.2.2.6.10"] := by
    decide
  have horders : ∀ r ∈ primary45Records,
      (r.deg = 5 ∨ r.deg = 7 ∨ r.deg = 9) ∧
      (∀ m ∈ r.mp, m ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24] : List ℕ)) ∧
      (∀ m ∈ r.mq, m ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24] : List ℕ)) := by
    decide
  have hrec_all : checkAllPrimary45RecordsFast = true := by decide +kernel
  have hdist : checkPrimary45PairwiseDistinct = true := by decide +kernel
  have hneg_comp : ∀ L : List ℤ, polyOfList (listNeg (listCompNeg L)) = -((polyOfList L).comp (-X)) := by
    intro L; rw [polyOfList_listNeg, polyOfList_listCompNeg]
  refine ⟨hcounts.1, hcounts.2.1, hcounts.2.2.1, hcounts.2.2.2.1, hcounts.2.2.2.2.1,
    hcounts.2.2.2.2.2.1, hcounts.2.2.2.2.2.2.1, hcounts.2.2.2.2.2.2.2.1,
    hcounts.2.2.2.2.2.2.2.2.1, hcounts.2.2.2.2.2.2.2.2.2.1, hcounts.2.2.2.2.2.2.2.2.2.2, ?_, ?_⟩
  · intro r hr
    obtain ⟨hrdeg, hrmp, hrmq⟩ := horders r hr
    have hfg_eq : cycFGListFast r.mp r.mq r.deg = cycFGList r.mp r.mq r.deg :=
      cycFGListFast_eq hrmp hrmq
    have hrdeg_le9 : r.deg ≤ 9 := by rcases hrdeg with h | h | h <;> omega
    have hchk := List.all_eq_true.mp hrec_all r hr
    dsimp only at hchk
    rw [hfg_eq] at hchk
    cases hrep : r.familyRep with
    | some p =>
      rcases p with ⟨F, isDual⟩
      rw [hrep] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      have hFdim : F.dim = r.deg := hchk.1.2
      have hFadm : F.Admissible := fmsAdmissible_of_checkFast (hFdim.symm ▸ hrdeg_le9) hchk.1.1
      obtain ⟨hf, hg⟩ := polyOfList_fmsFGList hFadm
      refine ⟨hFadm, hFdim, ?_⟩
      cases isDual
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk ⊢
        exact ⟨(polyOfList_eq_of_listEq hchk.2.1).trans hf,
          (polyOfList_eq_of_listEq hchk.2.2).trans hg⟩
      · simp only [↓reduceIte, Bool.and_eq_true] at hchk ⊢
        exact ⟨(polyOfList_eq_of_listEq hchk.2.1).trans ((hneg_comp _).trans (by rw [hg])),
          (polyOfList_eq_of_listEq hchk.2.2).trans ((hneg_comp _).trans (by rw [hf]))⟩
    | none =>
      rw [hrep] at hchk
      have hpool : (if r.deg == 5 then fmsPairsOfDeg 5 else if r.deg == 7 then fmsPairsOfDeg 7 else fmsPairsOfDeg 9) =
          fmsPairsOfDeg r.deg := by
        rcases hrdeg with h | h | h <;> rw [h] <;> rfl
      rw [hpool] at hchk
      intro F hFadm hFdim
      have hmem : F ∈ allFMSOfDeg r.deg := hFdim ▸ mem_allFMSOfDeg (hFdim.symm ▸ hrdeg_le9) hFadm
      have hmem_pair : fmsFGList F ∈ fmsPairsOfDeg r.deg := List.mem_map.mpr ⟨F, hmem, rfl⟩
      have hne_b := List.all_eq_true.mp hchk (fmsFGList F) hmem_pair
      simp only [Bool.not_eq_true', fgPairEquiv, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hne_b
      obtain ⟨hf, hg⟩ := polyOfList_fmsFGList hFadm
      constructor
      · rintro ⟨h1, h2⟩
        have he1 : listEq (cycFGList r.mp r.mq r.deg).1 (fmsFGList F).1 = true :=
          listEq_of_polyOfList_eq (h1.trans hf.symm)
        have he2 : listEq (cycFGList r.mp r.mq r.deg).2 (fmsFGList F).2 = true :=
          listEq_of_polyOfList_eq (h2.trans hg.symm)
        rcases hne_b.1 with h | h <;> simp [he1, he2] at h
      · rintro ⟨h1, h2⟩
        have he1 : listEq (cycFGList r.mp r.mq r.deg).1 (listNeg (listCompNeg (fmsFGList F).2)) = true :=
          listEq_of_polyOfList_eq (h1.trans (by rw [hneg_comp, hg]))
        have he2 : listEq (cycFGList r.mp r.mq r.deg).2 (listNeg (listCompNeg (fmsFGList F).1)) = true :=
          listEq_of_polyOfList_eq (h2.trans (by rw [hneg_comp, hf]))
        rcases hne_b.2 with h | h <;> simp [he1, he2] at h
  · intro i j hij
    dsimp only
    let fMap := fun r : PrimarySepRecord =>
      let fg := cycFGListFast r.mp r.mq r.deg
      (r.deg, fg, (listNeg (listCompNeg fg.2), listNeg (listCompNeg fg.1)))
    have hmem_zip : ∀ k : Fin primary45Records.length,
        (fMap primary45Records[k], k.val) ∈ (primary45Records.map fMap).zipIdx := by
      intro k
      have hget : ((primary45Records.map fMap).zipIdx)[k.val]'(by simp) =
          (fMap primary45Records[k], k.val) := by
        simp [List.getElem_zipIdx]
      rw [← hget]
      exact List.getElem_mem _
    have hpair := List.all_eq_true.mp (List.all_eq_true.mp hdist _ (hmem_zip i)) _ (hmem_zip j)
    have hne_val : (i.val == j.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
    simp only [fMap, hne_val, Bool.false_or, Bool.not_eq_true', Bool.or_eq_false_iff,
      Bool.and_eq_false_iff] at hpair
    have hi_ord := horders primary45Records[i] (List.getElem_mem _)
    have hj_ord := horders primary45Records[j] (List.getElem_mem _)
    have hfg1 : cycFGListFast primary45Records[i].mp primary45Records[i].mq primary45Records[i].deg =
        cycFGList primary45Records[i].mp primary45Records[i].mq primary45Records[i].deg :=
      cycFGListFast_eq hi_ord.2.1 hi_ord.2.2
    have hfg2 : cycFGListFast primary45Records[j].mp primary45Records[j].mq primary45Records[j].deg =
        cycFGList primary45Records[j].mp primary45Records[j].mq primary45Records[j].deg :=
      cycFGListFast_eq hj_ord.2.1 hj_ord.2.2
    rw [hfg1, hfg2] at hpair
    constructor
    · rintro ⟨h1, h2⟩
      have he1 := listEq_of_polyOfList_eq h1
      have he2 := listEq_of_polyOfList_eq h2
      rcases hpair.1 with h | h
      · exact Bool.noConfusion (he1.symm.trans h)
      · exact Bool.noConfusion (he2.symm.trans h)
    · rintro ⟨h1, h2⟩
      have he1 := listEq_of_polyOfList_eq (h1.trans (hneg_comp _).symm)
      have he2 := listEq_of_polyOfList_eq (h2.trans (hneg_comp _).symm)
      rcases hpair.2 with h | h
      · exact Bool.noConfusion (he1.symm.trans h)
      · exact Bool.noConfusion (he2.symm.trans h)

end HGM.Lorentzian.SeparatorAndCongruence
