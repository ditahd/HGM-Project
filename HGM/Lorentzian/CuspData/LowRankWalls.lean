import HGM.Core.Hyperbolic.HoroballCusp
import HGM.Lorentzian.CuspData.LowRankCuspData
import HGM.Lorentzian.Classification.PolynomialModel
import HGM.Lorentzian.Classification.Families
import HGM.Lorentzian.RationalCore.SignedCycle
import HGM.Lorentzian.Separators.SeparatingHyperplanes

/-!
# Part II, §10.2: Reflection Quotients, Cartan-Path Walls, and All 33 Unconditional Low-Rank Lattices

This module formalizes the unconditional reflection-quotient Cartan-path walls and all 33
unconditional low-rank named-family lattices of Part II (*Lorentzian hypergeometric monodromy
groups in dimension at least five are thin*, Lemma 5.3 `lem:cartan-path` and Proposition 5.4
`prop:named-nonreflective`), with **zero external Nikulin assumptions** (every lattice's
non-reflectivity `|O(L) / R_{-2}(L)| = ∞` is certified unconditionally by `HGM.Core.HoroballCusp`
and the 33 kernel-verified `ReflPathCert` records in `HGM.Lorentzian.LowRankCuspData`):

- **Reflection-quotient criterion (`thin_of_refl_quotient_infinite_index`, supporting Lemma 5.3)**:
  reflection-quotient infinite-index criterion for both `⟨U, X⟩` and `⟨U, -X⟩`, plus Cartan-root
  reflection conjugation along pairing-3 edges.
- **Unified full-spectrum reflection-path identities**: cleared-denominator Laurent/polynomial
  identities for `R_a`, `Ψ_a`, `P_a`, `D_a`, length-1 and length-2 Cartan-root paths, and the
  non-two-elementarity arithmetic of `v_fix / c_1`.
- **Universal kernel orbit-basis bridge (`thin_of_reflPathCert`, `fms_thin_of_reflPathCert_dual`)**:
  connects any `ReflPathCert n` directly to `HGM.CompanionCoordinates.Thin` via
  `PolynomialModel.thin_of_rational_isometry_index_eq_zero` using pure kernel `decide +kernel`.
- **Proposition 5.4 (`prop:named-nonreflective`, exported via `corollary_5_3_low_rank_walls` and
  `proposition_5_5_special_lattices`)**: thinness of all 33 named low-rank (`n ∈ {5, 7, 9}`)
  nonreflective lattices across `M1(j, n)`, `M2(j, n) \ {M2(3, 5)}`, `N1(j, n, n)`,
  `N2(j, n - 1, n)`, `N1(1, 1, n)`, and `N2(1, 2, 7)` (30 primary classes + 3 `N2` overlaps).
-/

noncomputable section

open Polynomial
open HGM.Core.HoroballCusp
open HGM.Lorentzian.LowRankCuspData

namespace HGM.Lorentzian

/-! ### 1. Reflection-quotient criterion (supporting Lemma 5.3 `lem:cartan-path`) -/

/-- The central involution `-I` as an element of `IntOrthGroup G`. -/
def negIntOrth {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : IntOrthGroup G :=
  ⟨LinearEquiv.neg ℚ,
   fun u v => by simp,
   fun x => by
     constructor
     · intro hx i
       obtain ⟨z, hz⟩ := hx i
       refine ⟨-z, ?_⟩
       change (-(z : ℚ)) = x i
       have h1 : (z : ℚ) = -x i := hz
       linarith
     · intro hx i
       obtain ⟨z, hz⟩ := hx i
       exact ⟨-z, by change (-(z : ℚ)) = -x i; linarith⟩⟩

theorem negIntOrth_apply {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℚ) :
    (negIntOrth G).val x = -x := rfl

theorem negIntOrth_mul_comm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (g : IntOrthGroup G) :
    negIntOrth G * g = g * negIntOrth G := by
  apply Subtype.ext; apply LinearEquiv.ext; intro x
  change -(g.val x) = g.val (-x)
  rw [map_neg]

theorem negIntOrth_sq {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) :
    negIntOrth G * negIntOrth G = 1 := by
  apply Subtype.ext; apply LinearEquiv.ext; intro x
  change -(-x) = x
  simp

/-- Sign-flip index bridge: if `⟨U, X⟩` has infinite index (`index = 0`) in `IntOrthGroup G`,
then `⟨U, -X⟩` also has infinite index in `IntOrthGroup G` (via the central index-≤2 extension
`⟨U, X, -I⟩`). -/
theorem index_closure_neg_eq_zero {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    {U X : IntOrthGroup G}
    (hidx : (Subgroup.closure ({U, X} : Set (IntOrthGroup G))).index = 0) :
    (Subgroup.closure ({U, negIntOrth G * X} : Set (IntOrthGroup G))).index = 0 := by
  let H₁ : Subgroup (IntOrthGroup G) := Subgroup.closure ({U, X} : Set (IntOrthGroup G))
  let H₂ : Subgroup (IntOrthGroup G) :=
    Subgroup.closure ({U, negIntOrth G * X} : Set (IntOrthGroup G))
  let K : Subgroup (IntOrthGroup G) :=
    Subgroup.closure ({U, X, negIntOrth G} : Set (IntOrthGroup G))
  have hH₁K : H₁ ≤ K := Subgroup.closure_mono (by intro g hg; rcases hg with rfl | rfl <;> simp)
  have hH₂K : H₂ ≤ K := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact K.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
  -- Every element of `K` lies in `H₁` or `(negIntOrth G) * H₁`.
  have hK_cov : ∀ g ∈ K, g ∈ H₁ ∨ negIntOrth G * g ∈ H₁ := by
    let M : Subgroup (IntOrthGroup G) :=
      { carrier := {g | g ∈ H₁ ∨ negIntOrth G * g ∈ H₁}
        one_mem' := Or.inl H₁.one_mem
        mul_mem' := by
          rintro a b (ha | ha) (hb | hb)
          · exact Or.inl (H₁.mul_mem ha hb)
          · refine Or.inr ?_
            rw [← mul_assoc, negIntOrth_mul_comm, mul_assoc]
            exact H₁.mul_mem ha hb
          · refine Or.inr ?_
            rw [← mul_assoc]
            exact H₁.mul_mem ha hb
          · refine Or.inl ?_
            have h1 := H₁.mul_mem ha hb
            rw [mul_assoc, ← mul_assoc a (negIntOrth G) b, ← negIntOrth_mul_comm G a,
              ← mul_assoc, ← mul_assoc, negIntOrth_sq, one_mul] at h1
            exact h1
        inv_mem' := by
          rintro a (ha | ha)
          · exact Or.inl (H₁.inv_mem ha)
          · refine Or.inr ?_
            have h1 := H₁.inv_mem ha
            rw [mul_inv_rev, show (negIntOrth G)⁻¹ = negIntOrth G from
              inv_eq_of_mul_eq_one_left (negIntOrth_sq G), ← negIntOrth_mul_comm] at h1
            exact h1 }
    have hle : K ≤ M := by
      rw [Subgroup.closure_le]
      rintro g (rfl | rfl | rfl)
      · exact Or.inl (Subgroup.subset_closure (by simp))
      · exact Or.inl (Subgroup.subset_closure (by simp))
      · exact Or.inr (by rw [negIntOrth_sq]; exact H₁.one_mem)
    exact fun g hg => hle hg
  -- `K ⧸ H₁.subgroupOf K` is covered by `Bool` (size ≤ 2), so `H₁.relIndex K ≠ 0`.
  have hneg_mem : negIntOrth G ∈ K := Subgroup.subset_closure (by simp)
  have hsurj : Function.Surjective (fun b : Bool =>
      (QuotientGroup.mk (if b then (⟨negIntOrth G, hneg_mem⟩ : K) else 1) :
        K ⧸ H₁.subgroupOf K)) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rcases hK_cov g.val g.property with hg | hng
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [QuotientGroup.eq]
      simpa [Subgroup.mem_subgroupOf] using hg
    · refine ⟨true, ?_⟩
      simp only [↓reduceIte]
      rw [QuotientGroup.eq]
      change (negIntOrth G)⁻¹ * g.val ∈ H₁
      rwa [show (negIntOrth G)⁻¹ = negIntOrth G from inv_eq_of_mul_eq_one_left (negIntOrth_sq G)]
  haveI : Finite (K ⧸ H₁.subgroupOf K) := Finite.of_surjective _ hsurj
  have hrel_ne : H₁.relIndex K ≠ 0 := by
    change (H₁.subgroupOf K).index ≠ 0
    exact (Subgroup.index_ne_zero_iff_finite).mpr inferInstance
  have hK_idx : K.index = 0 := by
    have hmul := Subgroup.relIndex_mul_index hH₁K
    rw [hidx] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hrel_ne
  have hmul₂ := Subgroup.relIndex_mul_index hH₂K
  rw [hK_idx, mul_zero] at hmul₂
  exact hmul₂.symm

/-- **Reflection-quotient criterion (supporting Lemma 5.3 `lem:cartan-path`)**:
If `X, U ∈ O(ℤ^n, G)` satisfy `X^ord = 1` (`ord > 0`), `U^2 = 1`, `s U s⁻¹ = X U X⁻¹` for some
`s ∈ R_{-2}(ℤ^n, G)`, and `|O(ℤ^n, G) / R_{-2}(ℤ^n, G)| = ∞`, then both `⟨U, X⟩` and `⟨U, -X⟩`
have infinite index in `O(ℤ^n, G)`. Moreover, any pair of Cartan roots `e, v` with `Q(e, v) = 3`
gives a `(-2)`-root `r = e - v` whose reflection satisfies `s_r(e) = v`. -/
theorem cusp_reflection_quotient {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : G.transpose = G)
    (X U : IntOrthGroup G) (ord : ℕ) (hord : 0 < ord)
    (hXord : X ^ ord = 1) (hU2 : U ^ 2 = 1)
    (s : IntOrthGroup G) (hs : s ∈ reflSubgroup hG)
    (hconj : s * U * s⁻¹ = X * U * X⁻¹)
    (hnonrefl : (reflSubgroup hG).index = 0) :
    (Subgroup.closure ({U, X} : Set (IntOrthGroup G))).index = 0 ∧
    (Subgroup.closure ({U, negIntOrth G * X} : Set (IntOrthGroup G))).index = 0 := by
  have h1 := reflection_quotient_index_eq_zero hG X U ord hord hXord hU2 s hs hconj hnonrefl
  exact ⟨h1, index_closure_neg_eq_zero h1⟩

/-- Cartan-root pairing-3 edge (`prop:reflection-quotient`, "In particular"):
if `Q(u, u) = Q(v, v) = 2` and `Q(u, v) = 3`, then `r = u - v` has `Q(r, r) = -2` and
`s_r(u) = u + Q(u, r) • r = v`. -/
theorem cartan_root_edge {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (Q : LinearMap.BilinForm R V) (hQ : Q.IsSymm) {u v : V}
    (hu : Q u u = 2) (hv : Q v v = 2) (huv : Q u v = 3) :
    Q (u - v) (u - v) = -2 ∧ u + Q u (u - v) • (u - v) = v := by
  have hvu : Q v u = 3 := by rw [hQ.eq]; exact huv
  have hnorm : Q (u - v) (u - v) = -2 := by
    simp only [map_sub, LinearMap.sub_apply, hu, hv, huv, hvu]; ring
  have hpair : Q u (u - v) = -1 := by
    simp only [map_sub, hu, huv]; ring
  refine ⟨hnorm, ?_⟩
  rw [hpair, neg_one_smul]; abel

/-! ### 2. Unified full-spectrum reflection-path identities (supporting Proposition 5.4) -/

/-- Odd-index polynomial `D_a(X) = X + X^3 + ... + X^{a-2}` of Eq. (5.6). -/
def Da (a : ℕ) : ℤ[X] := ∑ i ∈ Finset.range (a / 2), X ^ (2 * i + 1)

/-- Shifted Laurent polynomial `X^{a-1} P_a(X) = (1 + X)(X^a - 1) S_{a-1}(X)` of Eq. (5.4). -/
def PaShifted (a : ℕ) : ℤ[X] := (1 + X) * (X ^ a - 1) * geomSum (a - 1)

/-- Eq. (5.6): for odd `a ≥ 1`, `(X + 1)(X - 1) D_a(X) = X (X^{a-1} - 1)`. -/
theorem odd_Ra_cleared_identity {a : ℕ} (ha : Odd a) :
    (X + 1) * (X - 1) * Da a = X * (X ^ (a - 1) - 1) := by
  obtain ⟨m, rfl⟩ := ha
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [Da, hdiv, hsub]
  have hsum : ∑ i ∈ Finset.range m, (X : ℤ[X]) ^ (2 * i + 1) = X * evenGeomSum m := by
    unfold evenGeomSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [pow_succ']
  rw [hsum]
  calc (X + 1) * (X - 1) * (X * evenGeomSum m)
      = X * ((X ^ 2 - 1) * evenGeomSum m) := by ring
    _ = X * (X ^ (2 * m) - 1) := by rw [X_sq_sub_one_mul_evenGeomSum]

/-- Eq. (5.4) cleared of denominators: `Ψ_a(z) R_a(z) = P_a(z)`. -/
theorem Psi_mul_Ra_cleared_identity (a : ℕ) :
    (X + 1) ^ 2 * (1 - X ^ a) * (X ^ a - 1) * (X * (1 - X ^ (a - 1))) =
      (1 - X) ^ 2 * ((X + 1) * geomSum a) * (X * PaShifted a) := by
  have hSa : (1 - X : ℤ[X]) * geomSum a = 1 - X ^ a := by
    linear_combination -X_sub_one_mul_geomSum a
  have hSa1 : (1 - X : ℤ[X]) * geomSum (a - 1) = 1 - X ^ (a - 1) := by
    linear_combination -X_sub_one_mul_geomSum (a - 1)
  unfold PaShifted
  calc (X + 1) ^ 2 * (1 - X ^ a) * (X ^ a - 1) * (X * (1 - X ^ (a - 1)))
      = (X + 1) ^ 2 * ((1 - X) * geomSum a) * (X ^ a - 1) * (X * ((1 - X) * geomSum (a - 1))) := by
        rw [hSa, hSa1]
    _ = (1 - X) ^ 2 * ((X + 1) * geomSum a) * (X * ((1 + X) * (X ^ a - 1) * geomSum (a - 1))) := by
        ring

/-- Eq. (5.5) cleared of denominators: `Ψ_a(z) R_a(z) R_a(z⁻¹) = z^{a-1} - 2 + z^{1-a}`. -/
theorem Psi_mul_Ra_Ra_inv_cleared_identity (a : ℕ) :
    (X + 1) ^ 2 * (1 - X ^ a) * (X ^ a - 1) * (1 - X ^ (a - 1)) * (X ^ (a - 1) - 1) =
      (1 - X) ^ 2 * ((X + 1) * geomSum a) ^ 2 * (X ^ (2 * (a - 1)) - 2 * X ^ (a - 1) + 1) := by
  have hSa : (1 - X : ℤ[X]) * geomSum a = 1 - X ^ a := by
    linear_combination -X_sub_one_mul_geomSum a
  have hpow : (X : ℤ[X]) ^ (2 * (a - 1)) = (X ^ (a - 1)) ^ 2 := by
    rw [mul_comm, pow_mul]
  rw [hpow]
  calc (X + 1) ^ 2 * (1 - X ^ a) * (X ^ a - 1) * (1 - X ^ (a - 1)) * (X ^ (a - 1) - 1)
      = (X + 1) ^ 2 * ((1 - X) * geomSum a) * (-((1 - X) * geomSum a)) *
          (1 - X ^ (a - 1)) * (X ^ (a - 1) - 1) := by rw [hSa]; ring
    _ = (1 - X) ^ 2 * ((X + 1) * geomSum a) ^ 2 * ((X ^ (a - 1)) ^ 2 - 2 * X ^ (a - 1) + 1) := by
        ring

/-- **Unified wall identity (a) (length-2 Cartan-root path)**:
given `Q(e, e) = Q(Xe, Xe) = 2`, `Q(e, Xe) = 4`, and a `(-2)`-root `r` with `Q(e, r) = -1` and
`Q(Xe, r) = 1`, the vector `w = e - r` satisfies `Q(w, w) = 2`, `Q(e, w) = Q(w, Xe) = 3`,
and the composite of the two `(-2)`-root reflections `s_{w - Xe} ∘ s_{e - w}` sends `e ↦ w ↦ Xe`. -/
theorem proposition_5_2_length_two_path {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (Q : LinearMap.BilinForm R V) (hQ : Q.IsSymm) {e Xe r : V}
    (hee : Q e e = 2) (hXX : Q Xe Xe = 2) (heX : Q e Xe = 4)
    (hrr : Q r r = -2) (her : Q e r = -1) (hXr : Q Xe r = 1) :
    let w := e - r
    Q w w = 2 ∧ Q e w = 3 ∧ Q w Xe = 3 ∧
      Q (e - w) (e - w) = -2 ∧ Q (w - Xe) (w - Xe) = -2 ∧
      (e + Q e (e - w) • (e - w)) = w ∧
      (w + Q w (w - Xe) • (w - Xe)) = Xe := by
  intro w
  have hre : Q r e = -1 := by rw [hQ.eq]; exact her
  have hrX : Q r Xe = 1 := by rw [hQ.eq]; exact hXr
  have hww : Q w w = 2 := by
    dsimp only [w]; simp only [map_sub, LinearMap.sub_apply, hee, hrr, her, hre]; ring
  have hew : Q e w = 3 := by
    dsimp only [w]; simp only [map_sub, hee, her]; ring
  have hwX : Q w Xe = 3 := by
    dsimp only [w]; simp only [map_sub, LinearMap.sub_apply, heX, hrX]; ring
  obtain ⟨hr1, hs1⟩ := cartan_root_edge Q hQ hee hww hew
  obtain ⟨hr2, hs2⟩ := cartan_root_edge Q hQ hww hXX hwX
  exact ⟨hww, hew, hwX, hr1, hr2, hs1, hs2⟩

/-- **Unified wall identity (c) (non-two-elementarity arithmetic)**:
for `σ = -1` (`c_1 = 4 a`, `a ≥ 1`), `4 / c_1 = 1 / a ∉ 2ℤ`; for `σ = +1` (`c_1 = 4 a b / N`,
`a + b = N`, `gcd(a, N) = 1`, `a * b > 1`), `4 / c_1 = N / (a * b) ∉ ℤ`. -/
theorem proposition_5_2_non_two_elementary :
    (∀ a : ℕ, 1 ≤ a → ¬ ∃ k : ℤ, (4 : ℚ) / (4 * (a : ℚ)) = 2 * (k : ℚ)) ∧
    (∀ a b N : ℕ, a + b = N → Nat.Coprime a N → 1 < a * b →
      ¬ ∃ k : ℤ, (N : ℚ) / ((a : ℚ) * (b : ℚ)) = (k : ℚ)) := by
  constructor
  · intro a ha ⟨k, hk⟩
    have haQ : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (1 : ℚ) = (a : ℚ) * (2 * (k : ℚ)) := by
      have : (4 : ℚ) / (4 * (a : ℚ)) = 1 / (a : ℚ) := by field_simp [haQ]
      rw [this] at hk
      have h2 := (div_eq_iff haQ).mp hk
      linarith
    have hZ : (1 : ℤ) = (a : ℤ) * (2 * k) := by exact_mod_cast h1
    have h2 : (2 : ℤ) ∣ 1 := ⟨(a : ℤ) * k, by linarith⟩
    omega
  · intro a b N hab hcop hab1 ⟨k, hk⟩
    have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hab1
    have hb0 : b ≠ 0 := by intro h0; subst h0; simp at hab1
    have habQ : (a : ℚ) * (b : ℚ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hb0)
    have h1 : (N : ℚ) = (k : ℚ) * ((a : ℚ) * (b : ℚ)) := (div_eq_iff habQ).mp hk
    have hZ : (N : ℤ) = k * ((a : ℤ) * (b : ℤ)) := by exact_mod_cast h1
    have hk_nonneg : 0 ≤ k := by nlinarith
    lift k to ℕ using hk_nonneg
    have hN : N = k * (a * b) := by exact_mod_cast hZ
    have hcop_b : Nat.Coprime b N := Nat.coprime_of_dvd fun p hp hpb hpN => by
      have hpa : p ∣ a := (Nat.dvd_add_left hpb).mp (hab ▸ hpN)
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpN)
    have hcop_ab : Nat.Coprime (a * b) N := hcop.mul_left hcop_b
    have hdvd : a * b ∣ N := ⟨k, by rw [hN, mul_comm]⟩
    have hg : Nat.gcd (a * b) N = a * b := Nat.gcd_eq_left hdvd
    rw [hcop_ab.gcd_eq_one] at hg
    omega

/-! ### 3. Universal Kernel Orbit-Basis Bridge (`thin_of_reflPathCert` & dual) -/

/-- Build an integer polynomial `∑_{i=0}^n v_i X^i` from a coefficient vector `Fin (n + 1) → ℤ`. -/
def polyOfVec {n : ℕ} (v : Fin (n + 1) → ℤ) : ℤ[X] :=
  ∑ i : Fin (n + 1), C (v i) * X ^ i.val

theorem coeff_polyOfVec {n : ℕ} (v : Fin (n + 1) → ℤ) (k : ℕ) :
    (polyOfVec v).coeff k = if h : k ≤ n then v ⟨k, by omega⟩ else 0 := by
  unfold polyOfVec
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (n + 1))]
    · simp
    · intro b _ hne
      have : k ≠ b.val := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero; intro b _
    have : k ≠ b.val := by omega
    simp [this]

/-- Toeplitz orbit Gram matrix `(G_orb)_{i,j} = q_{|i - j|}` on the cyclic basis `(e, Xe, ..., X^{n-1}e)`. -/
def orbGramMat {n : ℕ} (q : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => q ⟨Int.natAbs ((i.val : ℤ) - (j.val : ℤ)), by omega⟩

/-- Companion matrix of `X` in the cyclic orbit basis `(e, Xe, ..., X^{n-1}e)` when
`T.delta = ∑_{i < n} d_i X^i - X^n` (`d_n = -1`). -/
def orbXMat {n : ℕ} (d : Fin (n + 1) → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if j.val + 1 < n then (if i.val = j.val + 1 then 1 else 0)
    else d ⟨i.val, by omega⟩

/-- Matrix of `U(v) = v - Q(e, v) e` in the cyclic orbit basis `(e, Xe, ..., X^{n-1}e)`. -/
def orbUMat {n : ℕ} (q : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i.val = 0 then q j else 0)

/-- Nondegeneracy of `matBilin ℚ C.G` derived directly from `HoroballCert.lorentzEquiv_pairing`. -/
theorem horoballCert_matBilin_nondegenerate {n : ℕ} (C : HoroballCert n) :
    (matBilin ℚ C.G).Nondegenerate := by
  have hleft : ∀ x : Fin n → ℚ, (∀ y : Fin n → ℚ, matBilin ℚ C.G x y = 0) → x = 0 := by
    intro x hx
    let xR : Fin n → ℝ := fun i => (x i : ℝ)
    have hxR : ∀ yR : Fin n → ℝ, matBilin ℝ C.G xR yR = 0 := by
      intro yR
      have hbasis : ∀ j : Fin n, matBilin ℝ C.G xR (Pi.single j 1) = 0 := by
        intro j
        have hq := hx (Pi.single j 1)
        have hcast : matBilin ℝ C.G xR (Pi.single j 1) = (matBilin ℚ C.G x (Pi.single j 1) : ℝ) := by
          simp only [matBilin_apply, xR, Pi.single_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro k _
          split_ifs <;> simp
        rw [hcast, hq, Rat.cast_zero]
      have hy : yR = ∑ j : Fin n, yR j • Pi.single j 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      simp only [map_sum, map_smul, hbasis, smul_zero, Finset.sum_const_zero]
    have hL0 : C.lorentzEquiv xR = 0 := by
      let z := C.lorentzEquiv xR
      have hz : ∀ w, HGM.Lorentz.pairing z w = 0 := fun w => by
        have := hxR (C.lorentzEquiv.symm w)
        rw [← C.lorentzEquiv_pairing, C.lorentzEquiv.apply_symm_apply] at this
        exact this
      have hz1 : z.1 = 0 := by
        have := hz (1, 0)
        simpa [HGM.Lorentz.pairing] using this
      have hz2 : z.2 = 0 := by
        have := hz (0, z.2)
        simp only [HGM.Lorentz.pairing, mul_zero, zero_sub, neg_eq_zero] at this
        exact inner_self_eq_zero.mp this
      exact Prod.ext hz1 hz2
    have hxR0 : xR = 0 := C.lorentzEquiv.injective (by simpa using hL0)
    ext i
    exact Rat.cast_injective (α := ℝ) (show (x i : ℝ) = ((0 : Fin n → ℚ) i : ℝ) by
      simpa [xR] using congrFun hxR0 i)
  refine ⟨hleft, fun y hy => hleft y fun x => ?_⟩
  rw [(matBilin_isSymm ℚ C.G_symm).eq]; exact hy x

set_option maxHeartbeats 400000 in
/-- **Universal Kernel Orbit-Basis Bridge**:
Connects any odd-degree (`n ≥ 5`) Zariski-dense integral triple `(T, P, Q)` directly to a
kernel-verified `ReflPathCert n` (`cert`) via the cyclic `X`-orbit basis and basis-change matrix
`(B_den, B_col)` with scaling factor `scale > 0`, concluding `HGM.CompanionCoordinates.Thin` with
**zero Nikulin assumptions** and **zero determinants**. -/
theorem thin_of_reflPathCert {n : ℕ}
    (T : HGM.Triple) (hodd : Odd T.d) (hd : T.d = n)
    (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (hdense : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ)
    (cert : ReflPathCert n)
    (B_den scale : ℕ) (hB_den : 0 < B_den) (hscale : 0 < scale)
    (B_col : Matrix (Fin n) (Fin n) ℤ)
    (delta_vec negF_vec : Fin (n + 1) → ℤ)
    (q_vec : Fin n → ℤ)
    (hΔ : (polyOfVec delta_vec).map (Int.castRingHom ℝ) = T.delta)
    (hN : (polyOfVec negF_vec).map (Int.castRingHom ℝ) = -(T.f.comp (-X)))
    (hd0 : delta_vec ⟨0, by omega⟩ = 1)
    (hdn : delta_vec ⟨n, by omega⟩ = -1)
    (hrec : ∀ k : Fin n,
      (∑ j : Fin (k.val + 1), delta_vec ⟨j.val, by omega⟩ * q_vec ⟨k.val - j.val, by omega⟩) =
        delta_vec ⟨k.val, by omega⟩ + negF_vec ⟨k.val, by omega⟩)
    (hG_eq : ∀ i j : Fin n,
      intMatMul (intMatMul B_col.transpose (orbGramMat q_vec)) B_col i j =
        ((scale * B_den * B_den : ℕ) : ℤ) * cert.cusp.G i j)
    (hX_eq : ∀ i j : Fin n,
      intMatMul (orbXMat delta_vec) B_col i j = intMatMul B_col cert.X_mat i j)
    (hU_eq : ∀ i j : Fin n,
      intMatMul (orbUMat q_vec) B_col i j = intMatMul B_col cert.U_mat i j) :
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  have hn3 : 3 ≤ n := cert.cusp.hn
  let Pq := P.map (Int.castRingHom ℚ)
  let Qq := Q.map (Int.castRingHom ℚ)
  have hPq : Pq.map (Rat.castHom ℝ) = T.p.poly := (HGM.Triple.intPolynomial_map_rat_real P).trans hP
  have hQq : Qq.map (Rat.castHom ℝ) = T.q.poly := (HGM.Triple.intPolynomial_map_rat_real Q).trans hQ
  -- Step 1: Identify `Q(e, X^k e) = (q_vec k : ℝ)` for all `k : Fin n` from the power-series recurrence!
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
  have hq_val : ∀ k : ℕ, (hk : k < n) →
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
      have hTdel_coeff : ∀ (j : ℕ), (hj : j ≤ n) →
          T.delta.coeff j = (delta_vec ⟨j, by omega⟩ : ℝ) := by
        intro j hj
        rw [← hΔ, Polynomial.coeff_map, coeff_polyOfVec, dif_pos hj]; simp
      have hTN_coeff : (-(T.f.comp (-X))).coeff k = (negF_vec ⟨k, by omega⟩ : ℝ) := by
        rw [← hN, Polynomial.coeff_map, coeff_polyOfVec, dif_pos (by omega : k ≤ n)]; simp
      have hsum_split :
          (∑ j ∈ Finset.range (k + 1),
            PowerSeries.coeff j (T.delta : PowerSeries ℝ) *
              PowerSeries.coeff (k - j) (1 + T.functionSeries)) =
          T.orthogonalForm T.e ((T.system.X ^ k) T.e) +
            ∑ j : Fin k,
              (delta_vec ⟨j.val + 1, by omega⟩ : ℝ) * (q_vec ⟨k - (j.val + 1), by omega⟩ : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ]
        congr 1
        · rw [Fin.val_zero, Nat.sub_zero, Polynomial.coeff_coe, hTdel_coeff 0 (by omega), hd0,
            Int.cast_one, one_mul, orthogonalForm_e_X_pow T hodd k]
        · apply Finset.sum_congr rfl; intro j _
          rw [Fin.val_succ, Polynomial.coeff_coe, hTdel_coeff (j.val + 1) (by omega),
            ← orthogonalForm_e_X_pow T hodd (k - (j.val + 1)),
            ih (k - (j.val + 1)) (by omega) (by omega)]
      have hrecR : (q_vec ⟨k, hk⟩ : ℝ) +
          ∑ j : Fin k,
            (delta_vec ⟨j.val + 1, by omega⟩ : ℝ) * (q_vec ⟨k - (j.val + 1), by omega⟩ : ℝ) =
          (delta_vec ⟨k, by omega⟩ : ℝ) + (negF_vec ⟨k, by omega⟩ : ℝ) := by
        have hr := congrArg (Int.cast : ℤ → ℝ) (hrec ⟨k, hk⟩)
        push_cast at hr
        rw [Fin.sum_univ_succ] at hr
        simpa only [Fin.val_zero, Nat.sub_zero, hd0, Int.cast_one, one_mul, Fin.val_succ] using hr
      rw [hsum_split, hTdel_coeff k (by omega), hTN_coeff] at hcoeff_eq
      linarith
  -- Step 2: Construct the cyclic orbit vectors `b_k = (X^k) e ∈ T.rationalStates` (`k : Fin n`)!
  have hB_mem : T.system.B ∈ T.modelGeneratedGroup := Subgroup.subset_closure (by simp)
  have hA_mem : T.system.A ∈ T.modelGeneratedGroup := Subgroup.subset_closure (by simp)
  have hU_mem : T.system.U ∈ T.modelGeneratedGroup := by
    have hUeq : T.system.U = T.system.A * T.system.B⁻¹ := by
      rw [HGM.PingPong.A_eq_U_mul_B]; group
    rw [hUeq]; exact T.modelGeneratedGroup.mul_mem hA_mem (T.modelGeneratedGroup.inv_mem hB_mem)
  have hb_rat : ∀ k : ℕ, T.RationalSequence ((T.system.X ^ k) T.e) := by
    intro k
    have hpow : (T.system.X ^ k) T.e = (((-1 : ℚ) ^ k : ℚ) : ℝ) • ((T.system.B ^ k) T.e) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ' T.system.X, pow_succ' T.system.B, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
          ih, map_smul, HGM.RankOneSystem.B_apply, smul_neg, ← neg_smul]
        congr 1; push_cast; ring
    have hBk : T.RationalSequence ((T.system.B ^ k) T.e) :=
      T.modelGroup_preserves_rational Pq Qq hPq hQq _ (T.modelGeneratedGroup.pow_mem hB_mem k)
        (T.e_rational Pq Qq hPq hQq)
    rw [hpow]
    exact T.rationalStates.smul_mem ((-1 : ℚ) ^ k) hBk
  let b : Fin n → T.rationalStates := fun k => ⟨(T.system.X ^ k.val) T.e, hb_rat k.val⟩
  have hGram_b : ∀ i j : Fin n,
      T.integralOrthogonalForm P Q hP hQ (b i) (b j) = (orbGramMat q_vec i j : ℚ) := by
    intro i j
    apply Rat.cast_injective (α := ℝ)
    rw [T.integralOrthogonalForm_cast P Q hP hQ (b i) (b j)]
    change T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
      ((q_vec ⟨Int.natAbs ((i.val : ℤ) - (j.val : ℤ)), by omega⟩ : ℤ) : ℝ)
    rcases le_or_gt i.val j.val with hij | hji
    · have h1 : T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
          T.orthogonalForm T.e ((T.system.X ^ (j.val - i.val)) T.e) := by
        have hpow : (T.system.X ^ j.val) T.e = (T.system.X ^ i.val) ((T.system.X ^ (j.val - i.val)) T.e) := by
          rw [← LinearEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
        rw [hpow, orthogonalForm_X_pow]
      rw [h1, hq_val (j.val - i.val) (by omega)]
      congr 2; exact Fin.ext (by dsimp only; omega)
    · have h1 : T.orthogonalForm ((T.system.X ^ i.val) T.e) ((T.system.X ^ j.val) T.e) =
          T.orthogonalForm T.e ((T.system.X ^ (i.val - j.val)) T.e) := by
        rw [orthogonalForm_symm T hodd]
        have hpow : (T.system.X ^ i.val) T.e = (T.system.X ^ j.val) ((T.system.X ^ (i.val - j.val)) T.e) := by
          rw [← LinearEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le hji.le]
        rw [hpow, orthogonalForm_X_pow]
      rw [h1, hq_val (i.val - j.val) (by omega)]
      congr 2; exact Fin.ext (by dsimp only; omega)
  -- Action of `X` and `U` on `b j` (in `T.ModelSpace`):
  have hX_b : ∀ j : Fin n, T.system.X (b j).val =
      ∑ i : Fin n, ((orbXMat delta_vec i j : ℤ) : ℝ) • (b i).val := by
    intro j
    by_cases hj : j.val + 1 < n
    · simp only [orbXMat, Matrix.of_apply, if_pos hj, Int.cast_ite, Int.cast_one, Int.cast_zero,
        ite_smul, one_smul, zero_smul]
      rw [Finset.sum_eq_single (⟨j.val + 1, hj⟩ : Fin n)]
      · simp [b, pow_succ', LinearEquiv.mul_apply]
      · intro i _ hne
        have : i.val ≠ j.val + 1 := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hj_eq : j.val = n - 1 := by omega
      have hXd : T.system.X (b j).val = (T.system.X ^ n) T.e := by
        change T.system.X ((T.system.X ^ j.val) T.e) = (T.system.X ^ n) T.e
        rw [← LinearEquiv.mul_apply, ← pow_succ', hj_eq, Nat.sub_add_cancel (by omega)]
      rw [hXd]
      have hann := congrArg (fun f : T.ModelSpace →ₗ[ℝ] T.ModelSpace => f T.e) (aeval_delta_X_eq_zero T)
      dsimp only at hann
      rw [← hΔ, polyOfVec, Polynomial.map_sum, map_sum, LinearMap.sum_apply, LinearMap.zero_apply] at hann
      have hterm : ∀ i : Fin (n + 1),
          (Polynomial.aeval T.system.X.toLinearMap
            ((C (delta_vec i) * X ^ i.val).map (Int.castRingHom ℝ))) T.e =
          (delta_vec i : ℝ) • ((T.system.X ^ i.val) T.e) := fun i => by
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
          Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
          linearEquiv_toLinearMap_pow_apply, Int.coe_castRingHom]
      simp_rw [hterm] at hann
      rw [Fin.sum_univ_castSucc] at hann
      have hlast : delta_vec (Fin.last n) = -1 := hdn
      simp only [Fin.val_last, hlast, Int.cast_neg, Int.cast_one, neg_one_smul] at hann
      have hsol : (T.system.X ^ n) T.e =
          ∑ i : Fin n, (delta_vec ⟨i.val, by omega⟩ : ℝ) • ((T.system.X ^ i.val) T.e) := by
        have h1 : (∑ i : Fin n, (delta_vec ⟨i.val, by omega⟩ : ℝ) • ((T.system.X ^ i.val) T.e)) +
            -((T.system.X ^ n) T.e) = 0 := hann
        exact (add_neg_eq_zero.mp h1).symm
      rw [hsol]
      apply Finset.sum_congr rfl; intro i _
      simp [orbXMat, if_neg hj, b]
  have hU_b : ∀ j : Fin n, T.system.U (b j).val =
      ∑ i : Fin n, ((orbUMat q_vec i j : ℤ) : ℝ) • (b i).val := by
    intro j
    have hUapp : T.system.U (b j).val = (b j).val - (q_vec j : ℝ) • (b ⟨0, by omega⟩).val := by
      have h1 := T.system.U_apply (b j).val
      have hφ : T.system.φ (b j).val = -T.system.μ (b j).val := rfl
      have hmu : T.system.μ (b j).val = T.orthogonalForm T.e (b j).val :=
        (T.orthogonalForm_e_left (b j).val).symm
      rw [h1, hφ, hmu, T.system_e, neg_smul, ← sub_eq_add_neg]
      have hq : T.orthogonalForm T.e (b j).val = (q_vec j : ℝ) := hq_val j.val j.isLt
      rw [hq]; rfl
    rw [hUapp]
    simp only [orbUMat, Matrix.of_apply, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
      sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
    · simp
    · intro i _ hne
      have : i.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Step 3: Build `Φ_inv : (Fin n → ℚ) →ₗ[ℚ] T.rationalStates` from `(B_den, B_col)`!
  let B_Q : Matrix (Fin n) (Fin n) ℚ := ((B_den : ℚ)⁻¹) • B_col.map (Int.castRingHom ℚ)
  let Φ_inv : (Fin n → ℚ) →ₗ[ℚ] T.rationalStates :=
    { toFun := fun x => ∑ i : Fin n, (B_Q.mulVec x i) • b i
      map_add' := fun x y => by
        simp only [Matrix.mulVec_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.smul_sum, smul_smul] }
  let Q_Q : LinearMap.BilinForm ℚ (Fin n → ℚ) := (scale : ℚ) • matBilin ℚ cert.cusp.G
  have hG_mat_Q : B_Q.transpose * (orbGramMat q_vec).map (Int.castRingHom ℚ) * B_Q =
      (scale : ℚ) • cert.cusp.G.map (Int.castRingHom ℚ) := by
    have hB_denQ : (B_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hZ : B_col.transpose * orbGramMat q_vec * B_col =
        ((scale * B_den * B_den : ℕ) : ℤ) • cert.cusp.G := by
      ext i j
      have h := hG_eq i j
      simpa only [intMatMul_eq_mul, Matrix.smul_apply, smul_eq_mul] using h
    ext i j
    have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => ((M i j : ℤ) : ℚ)) hZ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h1
    simp only [B_Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply,
      eq_intCast, smul_eq_mul]
    have hfactor :
        (∑ x : Fin n, (∑ k : Fin n, (B_den : ℚ)⁻¹ * (B_col k i : ℚ) * (orbGramMat q_vec k x : ℚ)) *
          ((B_den : ℚ)⁻¹ * (B_col x j : ℚ))) =
        ((B_den : ℚ)⁻¹ * (B_den : ℚ)⁻¹) *
          (∑ x : Fin n, (∑ k : Fin n, (B_col k i : ℚ) * (orbGramMat q_vec k x : ℚ)) * (B_col x j : ℚ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hfactor, h1]
    field_simp [hB_denQ]
  have hΦ_inv_isom : ∀ x y : Fin n → ℚ,
      T.integralOrthogonalForm P Q hP hQ (Φ_inv x) (Φ_inv y) = Q_Q x y := by
    intro x y
    simp only [Φ_inv, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, hGram_b]
    have h1 : (∑ j : Fin n, B_Q.mulVec y j * ∑ i : Fin n, B_Q.mulVec x i * (orbGramMat q_vec i j : ℚ)) =
        (B_Q.mulVec x) ⬝ᵥ ((orbGramMat q_vec).map (Int.castRingHom ℚ)).mulVec (B_Q.mulVec y) := by
      generalize B_Q.mulVec x = vx
      generalize B_Q.mulVec y = vy
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, eq_intCast, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h1]
    calc (B_Q.mulVec x) ⬝ᵥ ((orbGramMat q_vec).map (Int.castRingHom ℚ)).mulVec (B_Q.mulVec y)
        = (Matrix.vecMul x B_Q.transpose) ⬝ᵥ
            (((orbGramMat q_vec).map (Int.castRingHom ℚ) * B_Q).mulVec y) := by
          rw [← Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ ((B_Q.transpose * (orbGramMat q_vec).map (Int.castRingHom ℚ) * B_Q).mulVec y) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.mul_assoc]
      _ = x ⬝ᵥ (((scale : ℚ) • cert.cusp.G.map (Int.castRingHom ℚ)).mulVec y) := by rw [hG_mat_Q]
      _ = Q_Q x y := by
          simp only [Q_Q, LinearMap.smul_apply, smul_eq_mul, matBilin, Matrix.toBilin'_apply',
            Matrix.smul_mulVec, dotProduct_smul]
  have hΦ_inv_inj : Function.Injective Φ_inv := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply (horoballCert_matBilin_nondegenerate cert.cusp).1 x
    intro y
    have h0 := hΦ_inv_isom x y
    rw [hx, map_zero, LinearMap.zero_apply] at h0
    have hscaleQ : (scale : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp h0.symm).resolve_left hscaleQ
  have hΦ_inv_top : LinearMap.range Φ_inv = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hΦ_inv_inj, Module.finrank_pi, Fintype.card_fin,
      T.rationalStates_finrank Qq hQq, hd]
  let Φ : T.rationalStates ≃ₗ[ℚ] (Fin n → ℚ) :=
    ((LinearEquiv.ofInjective Φ_inv hΦ_inv_inj).trans (LinearEquiv.ofTop _ hΦ_inv_top)).symm
  have hΦ_symm : ∀ x : Fin n → ℚ, Φ.symm x = Φ_inv x := fun _ => rfl
  have hΦ_isom : ∀ u v : T.rationalStates,
      Q_Q (Φ u) (Φ v) = T.integralOrthogonalForm P Q hP hQ u v := fun u v => by
    have := hΦ_inv_isom (Φ u) (Φ v)
    rw [← hΦ_symm, ← hΦ_symm, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at this
    exact this.symm
  -- Step 4: Verify intertwining of `U` and `B = -X` with `cert.U_elem` and `negIntOrth * cert.X_elem`!
  have hX_mat_Q : (orbXMat delta_vec).map (Int.castRingHom ℚ) * B_Q =
      B_Q * cert.X_mat.map (Int.castRingHom ℚ) := by
    have hZ : orbXMat delta_vec * B_col = B_col * cert.X_mat := by
      ext i j; have h := hX_eq i j; rwa [intMatMul_eq_mul, intMatMul_eq_mul] at h
    have hQ1 : (orbXMat delta_vec).map (Int.castRingHom ℚ) * B_col.map (Int.castRingHom ℚ) =
        B_col.map (Int.castRingHom ℚ) * cert.X_mat.map (Int.castRingHom ℚ) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hZ]
    simp only [B_Q, Matrix.mul_smul, Matrix.smul_mul, hQ1]
  have hU_mat_Q : (orbUMat q_vec).map (Int.castRingHom ℚ) * B_Q =
      B_Q * cert.U_mat.map (Int.castRingHom ℚ) := by
    have hZ : orbUMat q_vec * B_col = B_col * cert.U_mat := by
      ext i j; have h := hU_eq i j; rwa [intMatMul_eq_mul, intMatMul_eq_mul] at h
    have hQ1 : (orbUMat q_vec).map (Int.castRingHom ℚ) * B_col.map (Int.castRingHom ℚ) =
        B_col.map (Int.castRingHom ℚ) * cert.U_mat.map (Int.castRingHom ℚ) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hZ]
    simp only [B_Q, Matrix.mul_smul, Matrix.smul_mul, hQ1]
  have hΦ_val : ∀ y : Fin n → ℚ, (Φ_inv y : T.ModelSpace) =
      ∑ i : Fin n, (B_Q.mulVec y i : ℝ) • (b i).val := fun y => by
    change (↑(∑ i : Fin n, B_Q.mulVec y i • b i) : T.ModelSpace) = _
    rw [Submodule.coe_sum]; rfl
  have hU_intertwine : ∀ x : Fin n → ℚ,
      (T.rationalModelHom Pq Qq hPq hQq ⟨T.system.U, hU_mem⟩) (Φ_inv x) =
        Φ_inv (cert.U_elem.val x) := by
    intro x
    apply Subtype.ext
    have hLHS : (((T.rationalModelHom Pq Qq hPq hQq ⟨T.system.U, hU_mem⟩) (Φ_inv x)) : T.ModelSpace) =
        T.system.U (Φ_inv x : T.ModelSpace) := rfl
    rw [hLHS, hΦ_val, hΦ_val]
    rw [map_sum]
    simp_rw [map_smul, hU_b, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_smul]
    congr 1
    have hUval : cert.U_elem.val x = (cert.U_mat.map (Int.castRingHom ℚ)).mulVec x := by
      unfold ReflPathCert.U_elem; exact matToIntOrth_apply _ _ _ _ _ x
    rw [hUval, Matrix.mulVec_mulVec, ← hU_mat_Q, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_intCast]
    apply Finset.sum_congr rfl; intro j _; ring
  have hB_intertwine : ∀ x : Fin n → ℚ,
      (T.rationalModelHom Pq Qq hPq hQq ⟨T.system.B, hB_mem⟩) (Φ_inv x) =
        Φ_inv ((negIntOrth cert.cusp.G * cert.X_elem).val x) := by
    intro x
    apply Subtype.ext
    have hLHS : (((T.rationalModelHom Pq Qq hPq hQq ⟨T.system.B, hB_mem⟩) (Φ_inv x)) : T.ModelSpace) =
        T.system.B (Φ_inv x : T.ModelSpace) := rfl
    have hnegX : (negIntOrth cert.cusp.G * cert.X_elem).val x = -(cert.X_elem.val x) := rfl
    rw [hLHS, hnegX, hΦ_val, hΦ_val]
    rw [HGM.RankOneSystem.B_apply, map_sum, ← Finset.sum_neg_distrib]
    simp_rw [map_smul, hX_b, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib, ← neg_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_smul]
    congr 1
    have hXval : cert.X_elem.val x = (cert.X_mat.map (Int.castRingHom ℚ)).mulVec x := by
      unfold ReflPathCert.X_elem; exact matToIntOrth_apply _ _ _ _ _ x
    rw [hXval, Matrix.mulVec_neg, Pi.neg_apply, Rat.cast_neg, Matrix.mulVec_mulVec,
      ← hX_mat_Q, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_intCast, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  -- Step 5: Identify `HGM.integralFormGroup Q_Q (stdIntLattice n) = IntOrthGroup cert.cusp.G`
  -- and apply `PolynomialModel.thin_of_rational_isometry_index_eq_zero`!
  have hgrp_scale : HGM.integralFormGroup Q_Q (stdIntLattice n) = IntOrthGroup cert.cusp.G := by
    have hscaleQ : (scale : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    ext g
    change ((∀ u v, (scale : ℚ) * matBilin ℚ cert.cusp.G (g u) (g v) =
        (scale : ℚ) * matBilin ℚ cert.cusp.G u v) ∧ _) ↔
      ((∀ u v, matBilin ℚ cert.cusp.G (g u) (g v) = matBilin ℚ cert.cusp.G u v) ∧ _)
    simp only [mul_eq_mul_left_iff, hscaleQ, or_false]
  let E := HGM.linearAutConj Φ
  have hE_U : E (T.rationalModelHom Pq Qq hPq hQq ⟨T.system.U, hU_mem⟩) = cert.U_elem.val := by
    apply LinearEquiv.ext; intro x
    change Φ ((T.rationalModelHom Pq Qq hPq hQq ⟨T.system.U, hU_mem⟩) (Φ_inv x)) = cert.U_elem.val x
    rw [hU_intertwine, ← hΦ_symm, LinearEquiv.apply_symm_apply]
  have hE_B : E (T.rationalModelHom Pq Qq hPq hQq ⟨T.system.B, hB_mem⟩) =
      (negIntOrth cert.cusp.G * cert.X_elem).val := by
    apply LinearEquiv.ext; intro x
    change Φ ((T.rationalModelHom Pq Qq hPq hQq ⟨T.system.B, hB_mem⟩) (Φ_inv x)) = _
    rw [hB_intertwine, ← hΦ_symm, LinearEquiv.apply_symm_apply]
  have hE_A : E (T.rationalModelHom Pq Qq hPq hQq ⟨T.system.A, hA_mem⟩) =
      (cert.U_elem * (negIntOrth cert.cusp.G * cert.X_elem)).val := by
    have hAeq : (⟨T.system.A, hA_mem⟩ : T.modelGeneratedGroup) =
        ⟨T.system.U, hU_mem⟩ * ⟨T.system.B, hB_mem⟩ :=
      Subtype.ext (HGM.PingPong.A_eq_U_mul_B T.system)
    rw [hAeq, map_mul, map_mul, hE_U, hE_B]; rfl
  let Γ_cert : Subgroup (IntOrthGroup cert.cusp.G) :=
    Subgroup.closure ({cert.U_elem, negIntOrth cert.cusp.G * cert.X_elem} : Set (IntOrthGroup cert.cusp.G))
  have hstab_cert : ∀ g : T.modelGeneratedGroup,
      ∃ h : IntOrthGroup cert.cusp.G, h ∈ Γ_cert ∧
        E (T.rationalModelHom Pq Qq hPq hQq g) = h.val := by
    rintro ⟨g, hg⟩
    induction hg using Subgroup.closure_induction with
    | mem f hf =>
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · exact ⟨cert.U_elem * (negIntOrth cert.cusp.G * cert.X_elem),
          Γ_cert.mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)), hE_A⟩
      · rcases Set.mem_singleton_iff.mp hf with rfl
        exact ⟨negIntOrth cert.cusp.G * cert.X_elem, Subgroup.subset_closure (by simp), hE_B⟩
    | one =>
      exact ⟨1, Γ_cert.one_mem, by
        change E (T.rationalModelHom Pq Qq hPq hQq 1) = 1
        simp⟩
    | mul a b ha hb iha ihb =>
      obtain ⟨h₁, hh₁, heq₁⟩ := iha
      obtain ⟨h₂, hh₂, heq₂⟩ := ihb
      refine ⟨h₁ * h₂, Γ_cert.mul_mem hh₁ hh₂, ?_⟩
      change E (T.rationalModelHom Pq Qq hPq hQq (⟨a, ha⟩ * ⟨b, hb⟩)) = (h₁ * h₂).val
      rw [map_mul, map_mul, heq₁, heq₂]; rfl
    | inv a ha iha =>
      obtain ⟨h₁, hh₁, heq₁⟩ := iha
      refine ⟨h₁⁻¹, Γ_cert.inv_mem hh₁, ?_⟩
      change E (T.rationalModelHom Pq Qq hPq hQq (⟨a, ha⟩⁻¹)) = (h₁⁻¹).val
      rw [map_inv, map_inv, heq₁]; rfl
  have hstab : ∀ g : T.modelGeneratedGroup,
      E (T.rationalModelHom Pq Qq hPq hQq g) ∈ HGM.integralFormGroup Q_Q (stdIntLattice n) := by
    intro g; rw [hgrp_scale]
    obtain ⟨h, _, heq⟩ := hstab_cert g
    rw [heq]; exact h.property
  let eScale : ↥(HGM.integralFormGroup Q_Q (stdIntLattice n)) ≃* ↥(IntOrthGroup cert.cusp.G) :=
    { toFun := fun g => ⟨g.val, (SetLike.ext_iff.mp hgrp_scale g.val).mp g.property⟩
      invFun := fun g => ⟨g.val, (SetLike.ext_iff.mp hgrp_scale g.val).mpr g.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let φ : T.modelGeneratedGroup →* ↥(HGM.integralFormGroup Q_Q (stdIntLattice n)) :=
    { toFun := fun g => ⟨E (T.rationalModelHom Pq Qq hPq hQq g), hstab g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g h => Subtype.ext (by simp) }
  have hrange_le : φ.range.map eScale.toMonoidHom ≤ Γ_cert := by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    obtain ⟨h, hh, heq⟩ := hstab_cert g
    have : eScale.toMonoidHom (φ g) = h := Subtype.ext heq
    rwa [this]
  have hΓ_idx : Γ_cert.index = 0 := index_closure_neg_eq_zero cert.infinite_index
  have hφ_idx : φ.range.index = 0 := by
    rw [← Subgroup.index_map_equiv φ.range eScale]
    have hmul := Subgroup.relIndex_mul_index hrange_le
    rw [hΓ_idx, mul_zero] at hmul
    exact hmul.symm
  have hlat_eq : stdIntLattice n = HGM.integerCoordinateLattice (Fin n) := rfl
  exact thin_of_rational_isometry_index_eq_zero T P Q hP hQ hdense Q_Q Φ hΦ_isom
    (stdIntLattice n) (hlat_eq ▸ HGM.integerCoordinateLattice_fg (Fin n))
    (hlat_eq ▸ HGM.integerCoordinateLattice_span (Fin n)) hstab hφ_idx

/-- Helper: for any admissible odd-dimensional triple `T`, `(T.dual ha).delta = -T.f` and
`-(T.dual ha).f.comp (-X) = T.g`. -/
theorem dual_delta_and_negF (T : HGM.Triple) (ha : T.Admissible) (hodd : Odd T.d) :
    (T.dual ha).delta = -T.f ∧ -((T.dual ha).f.comp (-X)) = T.g := by
  have hnu : T.nu = -1 := hodd.neg_one_pow
  constructor
  · change (T.dual ha).g.comp (-X) = -T.f
    rw [T.dual_g ha, hnu, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc,
      Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X, map_neg, map_one,
      neg_one_mul]
  · rw [T.dual_f ha, hnu, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc,
      Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X, map_neg, map_one,
      neg_one_mul, neg_neg]

/-- **FMS Original-Orientation Convenience Wrapper**: applies `thin_of_reflPathCert` directly to
an admissible `F : FMSParam` given only integer polynomial checks `F.gInt(-X) = Δ_Z` and
`-F.fInt(-X) = N_Z` plus kernel-decidable matrix/recurrence identities. -/
theorem fms_thin_of_reflPathCert {n : ℕ} (F : FMSParam) (h : F.Admissible) (hdim : F.dim = n)
    (cert : ReflPathCert n) (B_den scale : ℕ) (hB_den : 0 < B_den) (hscale : 0 < scale)
    (B_col : Matrix (Fin n) (Fin n) ℤ)
    (delta_vec negF_vec : Fin (n + 1) → ℤ) (q_vec : Fin n → ℤ)
    (hg_int : F.gInt.comp (-X) = polyOfVec delta_vec)
    (hf_int : -F.fInt.comp (-X) = polyOfVec negF_vec)
    (hd0 : delta_vec ⟨0, by omega⟩ = 1)
    (hdn : delta_vec ⟨n, by omega⟩ = -1)
    (hrec : ∀ k : Fin n,
      (∑ j : Fin (k.val + 1), delta_vec ⟨j.val, by omega⟩ * q_vec ⟨k.val - j.val, by omega⟩) =
        delta_vec ⟨k.val, by omega⟩ + negF_vec ⟨k.val, by omega⟩)
    (hG_eq : ∀ i j : Fin n,
      intMatMul (intMatMul B_col.transpose (orbGramMat q_vec)) B_col i j =
        ((scale * B_den * B_den : ℕ) : ℤ) * cert.cusp.G i j)
    (hX_eq : ∀ i j : Fin n,
      intMatMul (orbXMat delta_vec) B_col i j = intMatMul B_col cert.X_mat i j)
    (hU_eq : ∀ i j : Fin n,
      intMatMul (orbUMat q_vec) B_col i j = intMatMul B_col cert.U_mat i j) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h) F.pInt F.qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  obtain ⟨_, _, hdense⟩ := FMSParam.lorentzian_and_zariski_dense h
  refine thin_of_reflPathCert (FMSParam.toTriple h) h.odd_dim hdim F.pInt F.qInt
    (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) hdense cert B_den scale hB_den hscale
    B_col delta_vec negF_vec q_vec ?_ ?_ hd0 hdn hrec hG_eq hX_eq hU_eq
  · rw [← hg_int, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
      ← FMSParam.toTriple_g_eq_map h]; rfl
  · rw [← hf_int, Polynomial.map_neg, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
      ← FMSParam.toTriple_f_eq_map h]

/-- **FMS Spectral-Dual Convenience Wrapper**: applies `thin_of_reflPathCert` to `(F.toTriple h).dual`
using `-F.fInt = Δ_Z` and `F.gInt = N_Z`, then transfers back via `dual_thin_iff`. -/
theorem fms_thin_of_reflPathCert_dual {n : ℕ} (F : FMSParam) (h : F.Admissible) (hdim : F.dim = n)
    (cert : ReflPathCert n) (B_den scale : ℕ) (hB_den : 0 < B_den) (hscale : 0 < scale)
    (B_col : Matrix (Fin n) (Fin n) ℤ)
    (delta_vec negF_vec : Fin (n + 1) → ℤ) (q_vec : Fin n → ℤ)
    (hf_int : -F.fInt = polyOfVec delta_vec)
    (hg_int : F.gInt = polyOfVec negF_vec)
    (hd0 : delta_vec ⟨0, by omega⟩ = 1)
    (hdn : delta_vec ⟨n, by omega⟩ = -1)
    (hrec : ∀ k : Fin n,
      (∑ j : Fin (k.val + 1), delta_vec ⟨j.val, by omega⟩ * q_vec ⟨k.val - j.val, by omega⟩) =
        delta_vec ⟨k.val, by omega⟩ + negF_vec ⟨k.val, by omega⟩)
    (hG_eq : ∀ i j : Fin n,
      intMatMul (intMatMul B_col.transpose (orbGramMat q_vec)) B_col i j =
        ((scale * B_den * B_den : ℕ) : ℤ) * cert.cusp.G i j)
    (hX_eq : ∀ i j : Fin n,
      intMatMul (orbXMat delta_vec) B_col i j = intMatMul B_col cert.X_mat i j)
    (hU_eq : ∀ i j : Fin n,
      intMatMul (orbUMat q_vec) B_col i j = intMatMul B_col cert.U_mat i j) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h) F.pInt F.qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  let T := FMSParam.toTriple h
  have ha := FMSParam.toTriple_admissible h
  have hodd : Odd T.d := h.odd_dim
  obtain ⟨_, hδ, _⟩ := FMSParam.lorentzian_and_zariski_dense h
  have hδ_d : 2 < |(T.dual ha).traceDifference| := by
    rw [dual_traceDifference T ha hodd]; exact hδ
  have hdense_d := zariski_dense_of_abs_delta_gt_two (T.dual ha) hodd hδ_d
  obtain ⟨hΔ_d, hN_d⟩ := dual_delta_and_negF T ha hodd
  have hthin_d := thin_of_reflPathCert (T.dual ha) hodd hdim
    (F.qInt.comp (-X)) (F.pInt.comp (-X))
    (T.dual_p_map_int ha F.qInt (FMSParam.toTriple_q_map h))
    (T.dual_q_map_int ha F.pInt (FMSParam.toTriple_p_map h))
    hdense_d cert B_den scale hB_den hscale B_col delta_vec negF_vec q_vec
    (by rw [← hf_int, Polynomial.map_neg, ← FMSParam.toTriple_f_eq_map h, hΔ_d])
    (by rw [← hg_int, ← FMSParam.toTriple_g_eq_map h, hN_d])
    hd0 hdn hrec hG_eq hX_eq hU_eq
  exact (T.dual_thin_iff ha F.pInt F.qInt (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)).mpr hthin_d

/-! ### 4. All 33 Unconditional Low-Rank Lattice Certificates (Proposition 5.4 `prop:named-nonreflective`) -/

private lemma polyOfVec_5 (a0 a1 a2 a3 a4 a5 : ℤ) :
    polyOfVec ![a0, a1, a2, a3, a4, a5] =
      C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 + C a4 * X ^ 4 + C a5 * X ^ 5 := by
  simp [polyOfVec, Fin.sum_univ_six]

private lemma polyOfVec_7 (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) :
    polyOfVec ![a0, a1, a2, a3, a4, a5, a6, a7] =
      C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 + C a4 * X ^ 4 + C a5 * X ^ 5 +
        C a6 * X ^ 6 + C a7 * X ^ 7 := by
  simp [polyOfVec, Fin.sum_univ_eight]

private lemma polyOfVec_9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℤ) :
    polyOfVec ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] =
      C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 + C a4 * X ^ 4 + C a5 * X ^ 5 +
        C a6 * X ^ 6 + C a7 * X ^ 7 + C a8 * X ^ 8 + C a9 * X ^ 9 := by
  unfold polyOfVec
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp; ring

local macro "fms_poly_eq" : tactic =>
  `(tactic| (
    simp [polyOfVec_5, polyOfVec_7, polyOfVec_9,
      FMSParam.fInt, FMSParam.gInt, FMSParam.pInt, FMSParam.qInt,
      FMSParam.kappa1, FMSParam.kappa2, geomSum, altSum, blockGeomSum, blockAltSum,
      evenGeomSum, Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.mul_comp,
      Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.zero_comp, Polynomial.C_comp, Polynomial.neg_comp,
      Nat.even_iff, Nat.odd_iff]
    ring))

/-- Unconditional Vinberg-cusp thinness certificate for `M1(1,5)` (zero Nikulin). -/
theorem thin_M1_1_5 (h : (FMSParam.M1 1 5).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M1 1 5).pInt (FMSParam.M1 1 5).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M1 1 5) h rfl
    cert_M1_1_5 cert_M1_1_5_B_den 1 (by decide) (by decide) cert_M1_1_5_B_col
    ![1, -2, 2, -2, 2, -1] ![1, 1, 0, 0, 1, 1] ![2, 3, 4, 4, 5]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `M1(3,5)` (zero Nikulin). -/
theorem thin_M1_3_5 (h : (FMSParam.M1 3 5).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M1 3 5).pInt (FMSParam.M1 3 5).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M1 3 5) h rfl
    cert_M1_3_5 cert_M1_3_5_B_den 1 (by decide) (by decide) cert_M1_3_5_B_col
    ![1, -2, 2, -2, 2, -1] ![1, 2, 3, 3, 2, 1] ![2, 4, 9, 15, 20]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `M1(1,7)` (zero Nikulin). -/
theorem thin_M1_1_7 (h : (FMSParam.M1 1 7).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M1 1 7).pInt (FMSParam.M1 1 7).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M1 1 7) h rfl
    cert_M1_1_7 cert_M1_1_7_B_den 1 (by decide) (by decide) cert_M1_1_7_B_col
    ![1, -2, 2, -2, 2, -2, 2, -1] ![1, 1, 0, 0, 0, 0, 1, 1] ![2, 3, 4, 4, 4, 4, 5]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `M1(3,7)` (zero Nikulin). -/
theorem thin_M1_3_7 (h : (FMSParam.M1 3 7).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M1 3 7).pInt (FMSParam.M1 3 7).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M1 3 7) h rfl
    cert_M1_3_7 cert_M1_3_7_B_den 1 (by decide) (by decide) cert_M1_3_7_B_col
    ![1, -2, 2, -2, 2, -2, 2, -1] ![1, 2, 2, 1, 1, 2, 2, 1] ![2, 4, 8, 11, 13, 16, 20]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `M1(5,7)` (zero Nikulin). -/
theorem thin_M1_5_7 (h : (FMSParam.M1 5 7).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M1 5 7).pInt (FMSParam.M1 5 7).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M1 5 7) h rfl
    cert_M1_5_7 cert_M1_5_7_B_den 1 (by decide) (by decide) cert_M1_5_7_B_col
    ![1, -2, 2, -2, 2, -2, 2, -1] ![1, 2, 3, 4, 4, 3, 2, 1] ![2, 4, 9, 16, 24, 31, 36]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `M1(1,9)` (zero Nikulin). -/
theorem thin_M1_1_9 (h : (FMSParam.M1 1 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M1 1 9).pInt (FMSParam.M1 1 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M1 1 9) h rfl
    cert_M1_1_9 cert_M1_1_9_B_den 1 (by decide) (by decide) cert_M1_1_9_B_col
    ![1, -2, 2, -2, 2, -2, 2, -2, 2, -1] ![1, 1, 0, 0, 0, 0, 0, 0, 1, 1] ![2, 3, 4, 4, 4, 4, 4, 4, 5]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `M1(3,9)` (zero Nikulin). -/
theorem thin_M1_3_9 (h : (FMSParam.M1 3 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M1 3 9).pInt (FMSParam.M1 3 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M1 3 9) h rfl
    cert_M1_3_9 cert_M1_3_9_B_den 1 (by decide) (by decide) cert_M1_3_9_B_col
    ![1, -2, 2, -2, 2, -2, 2, -2, 2, -1] ![1, 2, 2, 1, 0, 0, 1, 2, 2, 1] ![2, 4, 8, 11, 12, 12, 13, 16, 20]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `M1(5,9)` (zero Nikulin). -/
theorem thin_M1_5_9 (h : (FMSParam.M1 5 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M1 5 9).pInt (FMSParam.M1 5 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M1 5 9) h rfl
    cert_M1_5_9 cert_M1_5_9_B_den 1 (by decide) (by decide) cert_M1_5_9_B_col
    ![1, -2, 2, -2, 2, -2, 2, -2, 2, -1] ![1, 2, 2, 2, 3, 3, 2, 2, 2, 1] ![2, 4, 8, 12, 17, 23, 28, 32, 36]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `M1(7,9)` (zero Nikulin). -/
theorem thin_M1_7_9 (h : (FMSParam.M1 7 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M1 7 9).pInt (FMSParam.M1 7 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M1 7 9) h rfl
    cert_M1_7_9 cert_M1_7_9_B_den 1 (by decide) (by decide) cert_M1_7_9_B_col
    ![1, -2, 2, -2, 2, -2, 2, -2, 2, -1] ![1, 2, 3, 4, 4, 4, 4, 3, 2, 1] ![2, 4, 9, 16, 24, 32, 40, 47, 52]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `M2(5,7)` (zero Nikulin). -/
theorem thin_M2_5_7 (h : (FMSParam.M2 5 7).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M2 5 7).pInt (FMSParam.M2 5 7).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M2 5 7) h rfl
    cert_M2_5_7 cert_M2_5_7_B_den 1 (by decide) (by decide) cert_M2_5_7_B_col
    ![1, -1, 0, 0, 0, 0, 1, -1] ![1, 2, 1, 0, 0, 1, 2, 1] ![2, 3, 4, 4, 4, 5, 6]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `M2(7,9)` (zero Nikulin). -/
theorem thin_M2_7_9 (h : (FMSParam.M2 7 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M2 7 9).pInt (FMSParam.M2 7 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M2 7 9) h rfl
    cert_M2_7_9 cert_M2_7_9_B_den 1 (by decide) (by decide) cert_M2_7_9_B_col
    ![1, -1, 0, 0, 0, 0, 0, 0, 1, -1] ![1, 2, 1, 0, 0, 0, 0, 1, 2, 1] ![2, 3, 4, 4, 4, 4, 4, 5, 6]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `M2(3,7)` (zero Nikulin). -/
theorem thin_M2_3_7 (h : (FMSParam.M2 3 7).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M2 3 7).pInt (FMSParam.M2 3 7).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M2 3 7) h rfl
    cert_M2_3_7 cert_M2_3_7_B_den 1 (by decide) (by decide) cert_M2_3_7_B_col
    ![1, -1, 0, 0, 0, 0, 1, -1] ![1, 3, 4, 4, 4, 4, 3, 1] ![2, 4, 8, 12, 16, 20, 22]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `M2(5,9)` (zero Nikulin). -/
theorem thin_M2_5_9 (h : (FMSParam.M2 5 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M2 5 9).pInt (FMSParam.M2 5 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M2 5 9) h rfl
    cert_M2_5_9 cert_M2_5_9_B_den 1 (by decide) (by decide) cert_M2_5_9_B_col
    ![1, -1, 0, 0, 0, 0, 0, 0, 1, -1] ![1, 3, 4, 3, 1, 1, 3, 4, 3, 1] ![2, 4, 8, 11, 12, 13, 16, 20, 22]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `M2(4,9)` (zero Nikulin). -/
theorem thin_M2_4_9 (h : (FMSParam.M2 4 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M2 4 9).pInt (FMSParam.M2 4 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M2 4 9) h rfl
    cert_M2_4_9 cert_M2_4_9_B_den 1 (by decide) (by decide) cert_M2_4_9_B_col
    ![1, -1, 0, 0, 0, 0, 0, 0, 1, -1] ![1, 3, 4, 4, 4, 4, 4, 4, 3, 1] ![2, 4, 8, 12, 16, 20, 24, 28, 30]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `M2(3,9)` (zero Nikulin). -/
theorem thin_M2_3_9 (h : (FMSParam.M2 3 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M2 3 9).pInt (FMSParam.M2 3 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M2 3 9) h rfl
    cert_M2_3_9 cert_M2_3_9_B_den 1 (by decide) (by decide) cert_M2_3_9_B_col
    ![1, -1, 0, 0, 0, 0, 0, 0, 1, -1] ![1, 3, 4, 5, 7, 7, 5, 4, 3, 1] ![2, 4, 8, 13, 20, 27, 32, 36, 38]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `M2(6,9)` (zero Nikulin). -/
theorem thin_M2_6_9 (h : (FMSParam.M2 6 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.M2 6 9).pInt (FMSParam.M2 6 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.M2 6 9) h rfl
    cert_M2_6_9 cert_M2_6_9_B_den 1 (by decide) (by decide) cert_M2_6_9_B_col
    ![1, -1, 0, 0, 0, 0, 0, 0, 1, -1] ![1, 3, 5, 7, 8, 8, 7, 5, 3, 1] ![2, 4, 9, 16, 24, 32, 39, 44, 46]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N1(1,5,5)` (zero Nikulin). -/
theorem thin_N1_1_5_5 (h : (FMSParam.N1 1 5 5).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N1 1 5 5).pInt (FMSParam.N1 1 5 5).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.N1 1 5 5) h rfl
    cert_N1_1_5_5 cert_N1_1_5_5_B_den 1 (by decide) (by decide) cert_N1_1_5_5_B_col
    ![1, -1, 1, -1, 1, -1] ![1, 2, 2, 2, 2, 1] ![2, 3, 4, 4, 4]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N1(1,7,7)` (zero Nikulin). -/
theorem thin_N1_1_7_7 (h : (FMSParam.N1 1 7 7).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N1 1 7 7).pInt (FMSParam.N1 1 7 7).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.N1 1 7 7) h rfl
    cert_N1_1_7_7 cert_N1_1_7_7_B_den 1 (by decide) (by decide) cert_N1_1_7_7_B_col
    ![1, -1, 1, -1, 1, -1, 1, -1] ![1, 2, 2, 2, 2, 2, 2, 1] ![2, 3, 4, 4, 4, 4, 4]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N1(3,7,7)` (zero Nikulin). -/
theorem thin_N1_3_7_7 (h : (FMSParam.N1 3 7 7).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N1 3 7 7).pInt (FMSParam.N1 3 7 7).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.N1 3 7 7) h rfl
    cert_N1_3_7_7 cert_N1_3_7_7_B_den 1 (by decide) (by decide) cert_N1_3_7_7_B_col
    ![1, -1, 1, -1, 1, -1, 1, -1] ![1, 3, 5, 6, 6, 5, 3, 1] ![2, 4, 8, 11, 12, 11, 8]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N1(1,9,9)` (zero Nikulin). -/
theorem thin_N1_1_9_9 (h : (FMSParam.N1 1 9 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N1 1 9 9).pInt (FMSParam.N1 1 9 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.N1 1 9 9) h rfl
    cert_N1_1_9_9 cert_N1_1_9_9_B_den 1 (by decide) (by decide) cert_N1_1_9_9_B_col
    ![1, -1, 1, -1, 1, -1, 1, -1, 1, -1] ![1, 2, 2, 2, 2, 2, 2, 2, 2, 1] ![2, 3, 4, 4, 4, 4, 4, 4, 4]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N1(3,9,9)` (zero Nikulin). -/
theorem thin_N1_3_9_9 (h : (FMSParam.N1 3 9 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N1 3 9 9).pInt (FMSParam.N1 3 9 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.N1 3 9 9) h rfl
    cert_N1_3_9_9 cert_N1_3_9_9_B_den 1 (by decide) (by decide) cert_N1_3_9_9_B_col
    ![1, -1, 1, -1, 1, -1, 1, -1, 1, -1] ![1, 3, 5, 6, 6, 6, 6, 5, 3, 1] ![2, 4, 8, 11, 12, 12, 12, 11, 8]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N2(1,4,5)` (zero Nikulin). -/
theorem thin_N2_1_4_5 (h : (FMSParam.N2 1 4 5).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N2 1 4 5).pInt (FMSParam.N2 1 4 5).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert_dual (FMSParam.N2 1 4 5) h rfl
    cert_N2_1_4_5 cert_N2_1_4_5_B_den 1 (by decide) (by decide) cert_N2_1_4_5_B_col
    ![1, 0, 0, 0, 0, -1] ![1, 3, 4, 4, 3, 1] ![2, 3, 4, 4, 3]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N2(2,4,5)` (zero Nikulin). -/
theorem thin_N2_2_4_5 (h : (FMSParam.N2 2 4 5).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N2 2 4 5).pInt (FMSParam.N2 2 4 5).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert_dual (FMSParam.N2 2 4 5) h rfl
    cert_N2_2_4_5 cert_N2_2_4_5_B_den 1 (by decide) (by decide) cert_N2_2_4_5_B_col
    ![1, 0, 0, 0, 0, -1] ![1, 4, 7, 7, 4, 1] ![2, 4, 7, 7, 4]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N2(1,6,7)` (zero Nikulin). -/
theorem thin_N2_1_6_7 (h : (FMSParam.N2 1 6 7).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N2 1 6 7).pInt (FMSParam.N2 1 6 7).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert_dual (FMSParam.N2 1 6 7) h rfl
    cert_N2_1_6_7 cert_N2_1_6_7_B_den 1 (by decide) (by decide) cert_N2_1_6_7_B_col
    ![1, 0, 0, 0, 0, 0, 0, -1] ![1, 3, 4, 4, 4, 4, 3, 1] ![2, 3, 4, 4, 4, 4, 3]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N2(2,6,7)` (zero Nikulin). -/
theorem thin_N2_2_6_7 (h : (FMSParam.N2 2 6 7).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N2 2 6 7).pInt (FMSParam.N2 2 6 7).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert_dual (FMSParam.N2 2 6 7) h rfl
    cert_N2_2_6_7 cert_N2_2_6_7_B_den 1 (by decide) (by decide) cert_N2_2_6_7_B_col
    ![1, 0, 0, 0, 0, 0, 0, -1] ![1, 4, 7, 8, 8, 7, 4, 1] ![2, 4, 7, 8, 8, 7, 4]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N2(3,6,7)` (zero Nikulin). -/
theorem thin_N2_3_6_7 (h : (FMSParam.N2 3 6 7).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N2 3 6 7).pInt (FMSParam.N2 3 6 7).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert_dual (FMSParam.N2 3 6 7) h rfl
    cert_N2_3_6_7 cert_N2_3_6_7_B_den 1 (by decide) (by decide) cert_N2_3_6_7_B_col
    ![1, 0, 0, 0, 0, 0, 0, -1] ![1, 4, 8, 11, 11, 8, 4, 1] ![2, 4, 8, 11, 11, 8, 4]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N2(1,8,9)` (zero Nikulin). -/
theorem thin_N2_1_8_9 (h : (FMSParam.N2 1 8 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N2 1 8 9).pInt (FMSParam.N2 1 8 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert_dual (FMSParam.N2 1 8 9) h rfl
    cert_N2_1_8_9 cert_N2_1_8_9_B_den 1 (by decide) (by decide) cert_N2_1_8_9_B_col
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1] ![1, 3, 4, 4, 4, 4, 4, 4, 3, 1] ![2, 3, 4, 4, 4, 4, 4, 4, 3]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N2(2,8,9)` (zero Nikulin). -/
theorem thin_N2_2_8_9 (h : (FMSParam.N2 2 8 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N2 2 8 9).pInt (FMSParam.N2 2 8 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert_dual (FMSParam.N2 2 8 9) h rfl
    cert_N2_2_8_9 cert_N2_2_8_9_B_den 1 (by decide) (by decide) cert_N2_2_8_9_B_col
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1] ![1, 4, 7, 8, 8, 8, 8, 7, 4, 1] ![2, 4, 7, 8, 8, 8, 8, 7, 4]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N2(4,8,9)` (zero Nikulin). -/
theorem thin_N2_4_8_9 (h : (FMSParam.N2 4 8 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N2 4 8 9).pInt (FMSParam.N2 4 8 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert_dual (FMSParam.N2 4 8 9) h rfl
    cert_N2_4_8_9 cert_N2_4_8_9_B_den 1 (by decide) (by decide) cert_N2_4_8_9_B_col
    ![1, 0, 0, 0, 0, 0, 0, 0, 0, -1] ![1, 4, 8, 12, 15, 15, 12, 8, 4, 1] ![2, 4, 8, 12, 15, 15, 12, 8, 4]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N1(1,1,5)_ev` (zero Nikulin). -/
theorem thin_N1_1_1_5_even (h : (FMSParam.N1 1 1 5).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N1 1 1 5).pInt (FMSParam.N1 1 1 5).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.N1 1 1 5) h rfl
    cert_N1_1_1_5_even cert_N1_1_1_5_even_B_den 2 (by decide) (by decide) cert_N1_1_1_5_even_B_col
    ![1, -2, 2, -2, 2, -1] ![1, 2, 2, 2, 2, 1] ![2, 4, 8, 12, 16]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N1(1,1,7)_ev` (zero Nikulin). -/
theorem thin_N1_1_1_7_even (h : (FMSParam.N1 1 1 7).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N1 1 1 7).pInt (FMSParam.N1 1 1 7).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.N1 1 1 7) h rfl
    cert_N1_1_1_7_even cert_N1_1_1_7_even_B_den 2 (by decide) (by decide) cert_N1_1_1_7_even_B_col
    ![1, -2, 2, -2, 2, -2, 2, -1] ![1, 2, 2, 2, 2, 2, 2, 1] ![2, 4, 8, 12, 16, 20, 24]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N1(1,1,9)_ev` (zero Nikulin). -/
theorem thin_N1_1_1_9_even (h : (FMSParam.N1 1 1 9).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N1 1 1 9).pInt (FMSParam.N1 1 1 9).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert (FMSParam.N1 1 1 9) h rfl
    cert_N1_1_1_9_even cert_N1_1_1_9_even_B_den 2 (by decide) (by decide) cert_N1_1_1_9_even_B_col
    ![1, -2, 2, -2, 2, -2, 2, -2, 2, -1] ![1, 2, 2, 2, 2, 2, 2, 2, 2, 1] ![2, 4, 8, 12, 16, 20, 24, 28, 32]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Unconditional Vinberg-cusp thinness certificate for `N2(1,2,7)_L1` (zero Nikulin). -/
theorem thin_N2_1_2_7_L1 (h : (FMSParam.N2 1 2 7).Admissible) :
    HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
      (FMSParam.N2 1 2 7).pInt (FMSParam.N2 1 2 7).qInt
      (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h) := by
  refine fms_thin_of_reflPathCert_dual (FMSParam.N2 1 2 7) h rfl
    cert_N2_1_2_7_L1 cert_N2_1_2_7_L1_B_den 1 (by decide) (by decide) cert_N2_1_2_7_L1_B_col
    ![1, -1, 0, 1, -1, 0, 1, -1] ![1, 3, 4, 4, 4, 4, 3, 1] ![2, 4, 8, 11, 12, 12, 11]
    (by fms_poly_eq) (by fms_poly_eq)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


/-- **Proposition 5.4 (`prop:named-nonreflective`, 29 full-spectrum cases)**:
For every odd `n ∈ {5, 7, 9}`, every admissible group in the four full-spectrum families
`M1(j, n)`, `M2(j, n) \ {M2(3, 5)}`, `N1(j, n, n)`, and `N2(j, n - 1, n)` is thin
(certified unconditionally via the 29 Vinberg horoball cusp certificates + Theorem B,
with zero Nikulin assumptions). -/
theorem corollary_5_3_low_rank_walls :
    (∀ {j n : ℕ} (h : (FMSParam.M1 j n).Admissible), n ≤ 9 →
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.M1 j n).pInt (FMSParam.M1 j n).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (∀ {j n : ℕ} (h : (FMSParam.M2 j n).Admissible), n ≤ 9 → ¬ (j = 3 ∧ n = 5) →
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.M2 j n).pInt (FMSParam.M2 j n).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (∀ {j n : ℕ} (h : (FMSParam.N1 j n n).Admissible), n ≤ 9 →
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.N1 j n n).pInt (FMSParam.N1 j n n).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (∀ {j n : ℕ} (h : (FMSParam.N2 j (n - 1) n).Admissible), n ≤ 9 →
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.N2 j (n - 1) n).pInt (FMSParam.N2 j (n - 1) n).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Family M1(j, n), n ∈ {5, 7, 9}
    intro j n h hn9
    have ⟨hn_odd, hn5, hj1, hjn, hj_odd⟩ := h
    obtain ⟨a, rfl⟩ := hn_odd
    have ha : a = 2 ∨ a = 3 ∨ a = 4 := by omega
    obtain ⟨b, rfl⟩ := hj_odd
    rcases ha with rfl | rfl | rfl
    · have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl
      · exact thin_M1_1_5 h
      · exact thin_M1_3_5 h
    · have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases hb with rfl | rfl | rfl
      · exact thin_M1_1_7 h
      · exact thin_M1_3_7 h
      · exact thin_M1_5_7 h
    · have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases hb with rfl | rfl | rfl | rfl
      · exact thin_M1_1_9 h
      · exact thin_M1_3_9 h
      · exact thin_M1_5_9 h
      · exact thin_M1_7_9 h
  · -- Family M2(j, n) \ {M2(3, 5)}, n ∈ {5, 7, 9}
    intro j n h hn9 hne35
    have ⟨hn_odd, hn5, hj1, hjm, hodd_q⟩ := h
    by_cases hj_eq1 : j = 1
    · subst hj_eq1; exact (theorem_B_M2_1 hn_odd hn5).2.2
    · by_cases hj_eq2 : j = 2
      · subst hj_eq2; exact (theorem_B_M2_2 hn_odd hn5).2.2
      · obtain ⟨a, rfl⟩ := hn_odd
        have ha : a = 2 ∨ a = 3 ∨ a = 4 := by omega
        rcases ha with rfl | rfl | rfl
        · exfalso; exact hne35 ⟨by omega, rfl⟩
        · have hj : j = 3 ∨ j = 4 ∨ j = 5 := by omega
          rcases hj with rfl | rfl | rfl
          · exact thin_M2_3_7 h
          · exfalso; norm_num [Nat.odd_iff] at hodd_q
          · exact thin_M2_5_7 h
        · have hj : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
          rcases hj with rfl | rfl | rfl | rfl | rfl
          · exact thin_M2_3_9 h
          · exact thin_M2_4_9 h
          · exact thin_M2_5_9 h
          · exact thin_M2_6_9 h
          · exact thin_M2_7_9 h
  · -- Family N1(j, n, n), n ∈ {5, 7, 9}
    intro j n h hn9
    have ⟨hn_odd, hn5, _, _, hj1, hjn, hcop⟩ := h
    obtain ⟨a, rfl⟩ := hn_odd
    have ha : a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases ha with rfl | rfl | rfl
    · have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · exact thin_N1_1_5_5 h
      · exfalso; exact absurd hcop (by decide)
      · exfalso; exact absurd hcop (by decide)
      · exfalso; exact absurd hcop (by decide)
      · obtain ⟨h', hp, hq⟩ := FMSParam.N1_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N1_1_5_5 h')
    · have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact thin_N1_1_7_7 h
      · exfalso; exact absurd hcop (by decide)
      · exact thin_N1_3_7_7 h
      · exfalso; exact absurd hcop (by decide)
      · obtain ⟨h', hp, hq⟩ := FMSParam.N1_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N1_3_7_7 h')
      · exfalso; exact absurd hcop (by decide)
      · obtain ⟨h', hp, hq⟩ := FMSParam.N1_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N1_1_7_7 h')
    · have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact thin_N1_1_9_9 h
      · exfalso; exact absurd hcop (by decide)
      · exact thin_N1_3_9_9 h
      · exfalso; exact absurd hcop (by decide)
      · exfalso; exact absurd hcop (by decide)
      · exfalso; exact absurd hcop (by decide)
      · obtain ⟨h', hp, hq⟩ := FMSParam.N1_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N1_3_9_9 h')
      · exfalso; exact absurd hcop (by decide)
      · obtain ⟨h', hp, hq⟩ := FMSParam.N1_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N1_1_9_9 h')
  · -- Family N2(j, n - 1, n), n ∈ {5, 7, 9}
    intro j n h hn9
    have ⟨hn_odd, hn5, _, _, hj1, hjm, hcop⟩ := h
    obtain ⟨a, rfl⟩ := hn_odd
    have ha : a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases ha with rfl | rfl | rfl
    · have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hj with rfl | rfl | rfl | rfl
      · exact thin_N2_1_4_5 h
      · exact thin_N2_2_4_5 h
      · obtain ⟨h', hp, hq⟩ := FMSParam.N2_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N2_2_4_5 h')
      · obtain ⟨h', hp, hq⟩ := FMSParam.N2_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N2_1_4_5 h')
    · have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
      · exact thin_N2_1_6_7 h
      · exact thin_N2_2_6_7 h
      · exact thin_N2_3_6_7 h
      · obtain ⟨h', hp, hq⟩ := FMSParam.N2_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N2_3_6_7 h')
      · obtain ⟨h', hp, hq⟩ := FMSParam.N2_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N2_2_6_7 h')
      · obtain ⟨h', hp, hq⟩ := FMSParam.N2_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N2_1_6_7 h')
    · have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact thin_N2_1_8_9 h
      · exact thin_N2_2_8_9 h
      · exfalso; exact absurd hcop (by decide)
      · exact thin_N2_4_8_9 h
      · obtain ⟨h', hp, hq⟩ := FMSParam.N2_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N2_4_8_9 h')
      · exfalso; exact absurd hcop (by decide)
      · obtain ⟨h', hp, hq⟩ := FMSParam.N2_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N2_2_8_9 h')
      · obtain ⟨h', hp, hq⟩ := FMSParam.N2_symm h
        exact (FMSParam.thin_iff_of_eq h h' rfl hp.symm hq.symm).mpr (thin_N2_1_8_9 h')

/-- **Proposition 5.4 (`prop:named-nonreflective`, 4 special lattices)**:
The special low-rank lattices `N1(1, 1, 5)`, `N1(1, 1, 7)`, `N1(1, 1, 9)` (via the rescaled even
sublattice `q = Q / 2`) and `N2(1, 2, 7)` (via the index-3 overlattice `L_1 = L_0 + ℤ v_fix`)
are all unconditionally thin (zero Nikulin assumptions). -/
theorem proposition_5_5_special_lattices :
    (∀ (h : (FMSParam.N1 1 1 5).Admissible),
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.N1 1 1 5).pInt (FMSParam.N1 1 1 5).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (∀ (h : (FMSParam.N1 1 1 7).Admissible),
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.N1 1 1 7).pInt (FMSParam.N1 1 1 7).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (∀ (h : (FMSParam.N1 1 1 9).Admissible),
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.N1 1 1 9).pInt (FMSParam.N1 1 1 9).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) ∧
    (∀ (h : (FMSParam.N2 1 2 7).Admissible),
      HGM.CompanionCoordinates.Thin (FMSParam.toTriple h)
        (FMSParam.N2 1 2 7).pInt (FMSParam.N2 1 2 7).qInt
        (FMSParam.toTriple_p_map h) (FMSParam.toTriple_q_map h)) :=
  ⟨thin_N1_1_1_5_even, thin_N1_1_1_7_even, thin_N1_1_1_9_even, thin_N2_1_2_7_L1⟩

end HGM.Lorentzian
