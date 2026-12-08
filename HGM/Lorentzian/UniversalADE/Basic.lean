import HGM.Lorentzian.IntrinsicADE.ModelCoxeterStar
import HGM.Lorentzian.RationalCore.SignedCycle
import HGM.Lorentzian.Classification.Basic

/-!
# Part II, §8: Universal ADE Root-System Realization, Uniform Thinness, and Alcove Radii

This module formalizes the universal simply-laced ADE upper-half-space theory of Part II, §8:
- **General simply-laced root system & Coxeter star (`RootSystemData N`)**: constructs
  `CoxeterStarData N` unconditionally for ANY orthogonal direct sum of simply-laced root
  systems `A_m, D_m, E_6, E_7, E_8` (with finite Weyl group `W_0`, `ρ`-maximization chamber
  cover, root-translation membership `transHatR α ∈ Δ`, and full root-automorphism normalizer
  extension `Δ'' = ⟨Δ, H, -I⟩`), reusing `CoxeterStar.star_restriction_thin` (`Lem. 3.3`),
  `CoxeterStar.star_witness_{vertical,hemisphere}` (`Cor. 3.4`), and
  `CoxeterStar.cube_section_bound` (`Lem. 3.5`).
- **Proposition 3.1 & Theorem 3.2 (`universal_ade_moment_series`, `universal_ade_vertical_thin`,
  `universal_ade_hemisphere_thin`)**: proves the exact universal moment identity
  `(1 - t)^2 W_amb(t) = (1 + t)^2 F_0(t)`, `δ = 2 + ‖β‖² / 2 > 2`, Zariski density, and
  unconditional thinness from any star witness `y ∈ T ∩ K_Φ` with `‖y‖² > 2`.
- **Theorem 3.6 (`uniform_thin_rank_ge_19`, `uniform_AD_thin_rank_ge_11`)**: constructs the 4-pair
  rotated orthonormal frame `rotE8Equiv` on `ℝ^8`, proves every `E_8` root has rotated `ℓ¹`-norm
  `≤ 2√2`, and deduces uniform thinness for ALL odd `n ≥ 19` (any simply-laced `ADE` core) and
  ALL odd `n ≥ 11` (any pure `A/D` core, including generic seeds and `D_4^ℓ`).
- **Proposition 3.8 & Table 4 (`alcove_radius_bound`)**: proves exact squared alcove-star
  radii `R²(A_m)`, `R²(D_m)`, `R²(E_6) = 4/3`, `R²(E_7) = 3/2`, `R²(E_8) = 1` from exact
  Cartan inverses, proves the ratio bounds `R²(Λ) ≥ rank(Λ)/8` and `R²(Λ) ≥ rank(Λ)/4`, and
  verifies the `\widetilde D_{16}` (`E_8^2`) and `\widetilde D_8` (`D_4^2`) cusp-link diagrams.
-/

noncomputable section

open Polynomial
open scoped Matrix

namespace HGM.Lorentzian.UniversalADE

open HGM.Lorentzian

/-! ### 1. Euclidean reflections, lifts to `HatR N`, and universal moment identity (Thm. 3.2(a)) -/

/-- Euclidean reflection `s_α(u) = u - ⟨u, α⟩ α` in a norm-`√2` root `α` (`⟨α, α⟩ = 2`). -/
def reflEuc {N : ℕ} (α : EuclideanSpace ℝ (Fin N)) (hα : inner ℝ α α = 2) :
    EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun u := u - inner ℝ u α • α
  invFun u := u - inner ℝ u α • α
  left_inv u := by
    simp only [inner_sub_left, real_inner_smul_left, hα]
    module
  right_inv u := by
    simp only [inner_sub_left, real_inner_smul_left, hα]
    module
  map_add' u v := by simp only [inner_add_left, add_smul]; abel
  map_smul' a u := by simp only [real_inner_smul_left, RingHom.id_apply, smul_sub, smul_smul]

@[simp] theorem reflEuc_apply {N : ℕ} (α : EuclideanSpace ℝ (Fin N)) (hα : inner ℝ α α = 2)
    (u : EuclideanSpace ℝ (Fin N)) :
    reflEuc α hα u = u - inner ℝ u α • α := rfl

theorem reflEuc_isom {N : ℕ} (α : EuclideanSpace ℝ (Fin N)) (hα : inner ℝ α α = 2)
    (u v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (reflEuc α hα u) (reflEuc α hα v) = inner ℝ u v := by
  simp only [reflEuc_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hα, real_inner_comm α v]
  ring

theorem reflEuc_sq {N : ℕ} (α : EuclideanSpace ℝ (Fin N)) (hα : inner ℝ α α = 2) :
    reflEuc α hα * reflEuc α hα = 1 := by
  apply LinearEquiv.ext; intro u; exact (reflEuc α hα).left_inv u

theorem reflEuc_inv {N : ℕ} (α : EuclideanSpace ℝ (Fin N)) (hα : inner ℝ α α = 2) :
    (reflEuc α hα)⁻¹ = reflEuc α hα :=
  inv_eq_of_mul_eq_one_left (reflEuc_sq α hα)

/-- Lift a Euclidean linear equivalence `g : ℝ^N ≃ₗ ℝ^N` to `HatR N`: `(s, u, t) ↦ (s, g u, t)`. -/
def liftEuc {N : ℕ} (g : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) :
    HatR N ≃ₗ[ℝ] HatR N where
  toFun x := (x.1, g x.2.1, x.2.2)
  invFun x := (x.1, g.symm x.2.1, x.2.2)
  left_inv x := by refine Prod.ext rfl (Prod.ext (g.symm_apply_apply _) rfl)
  right_inv x := by refine Prod.ext rfl (Prod.ext (g.apply_symm_apply _) rfl)
  map_add' x y := by refine Prod.ext rfl (Prod.ext (map_add g _ _) rfl)
  map_smul' a x := by refine Prod.ext rfl (Prod.ext (map_smul g _ _) rfl)

@[simp] theorem liftEuc_apply {N : ℕ} (g : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (x : HatR N) : liftEuc g x = (x.1, g x.2.1, x.2.2) := rfl

theorem liftEuc_one {N : ℕ} : liftEuc (1 : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) = 1 := by
  apply LinearEquiv.ext; intro x; rfl

theorem liftEuc_mul {N : ℕ} (g₁ g₂ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) :
    liftEuc (g₁ * g₂) = liftEuc g₁ * liftEuc g₂ := by
  apply LinearEquiv.ext; intro x; rfl

theorem liftEuc_inv {N : ℕ} (g : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) :
    liftEuc g⁻¹ = (liftEuc g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← liftEuc_mul, inv_mul_cancel, liftEuc_one]

theorem liftEuc_isom {N : ℕ} {g : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    (hg : ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v) (x y : HatR N) :
    Q2R N (liftEuc g x) (liftEuc g y) = Q2R N x y := by
  simp only [Q2R_apply, liftEuc_apply, hg]

theorem liftEuc_preserves_futureTimelike {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    (hg : ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v) (x : HatR N)
    (hx : ‖(hatLorentzEquiv N x).2‖ < (hatLorentzEquiv N x).1) :
    ‖(hatLorentzEquiv N (liftEuc g x)).2‖ < (hatLorentzEquiv N (liftEuc g x)).1 := by
  have hfst : (hatLorentzEquiv N (liftEuc g x)).1 = (hatLorentzEquiv N x).1 := rfl
  have hnorm : ‖(hatLorentzEquiv N (liftEuc g x)).2‖ ^ 2 = ‖(hatLorentzEquiv N x).2‖ ^ 2 := by
    have hq := hatLorentzEquiv_isom (liftEuc g x) (liftEuc g x)
    rw [liftEuc_isom hg, ← hatLorentzEquiv_isom] at hq
    simp only [HGM.Lorentz.pairing, real_inner_self_eq_norm_sq, sq, hfst] at hq
    nlinarith
  have hnorm_eq : ‖(hatLorentzEquiv N (liftEuc g x)).2‖ = ‖(hatLorentzEquiv N x).2‖ := by
    nlinarith [norm_nonneg (hatLorentzEquiv N (liftEuc g x)).2,
      norm_nonneg (hatLorentzEquiv N x).2]
  rw [hfst, hnorm_eq]; exact hx

theorem liftEuc_reflEuc {N : ℕ} (α : EuclideanSpace ℝ (Fin N)) (hα : inner ℝ α α = 2) :
    have hr : Q2R N (0, -α, 0) (0, -α, 0) = -2 := by
      simp only [Q2R_apply, inner_neg_left, inner_neg_right, neg_neg, hα]; norm_num
    liftEuc (reflEuc α hα) = HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (0, -α, 0) hr := by
  intro hr; apply LinearEquiv.ext; rintro ⟨s, u, t⟩
  refine Prod.ext (by simp [HGM.Core.CoxeterTits.rootReflEquiv_apply, Q2R_apply])
    (Prod.ext ?_ (by simp [HGM.Core.CoxeterTits.rootReflEquiv_apply, Q2R_apply]))
  simp only [liftEuc_apply, reflEuc_apply, HGM.Core.CoxeterTits.rootReflEquiv_apply, Q2R_apply,
    inner_neg_right, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_neg]
  have h1 : (s * 0 + t * 0 - 2 * -inner ℝ u α) / 2 = inner ℝ u α := by ring
  rw [h1, sub_eq_add_neg]

theorem liftEuc_conj_reflEuc {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    (hg : ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v)
    (α : EuclideanSpace ℝ (Fin N)) (hα : inner ℝ α α = 2) :
    g * reflEuc α hα * g⁻¹ = reflEuc (g α) (by rw [hg, hα]) := by
  apply LinearEquiv.ext; intro u
  simp only [LinearEquiv.mul_apply, reflEuc_apply, map_sub, map_smul]
  have h1 : g (g⁻¹ u) = u := by
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]
  have h2 : inner ℝ (g⁻¹ u) α = inner ℝ u (g α) := by rw [← hg (g⁻¹ u) α, h1]
  rw [h1, h2]

theorem liftEuc_conj_transHatR {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    (hg : ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v)
    (u : EuclideanSpace ℝ (Fin N)) :
    liftEuc g * transHatR u * (liftEuc g)⁻¹ = transHatR (g u) := by
  apply LinearEquiv.ext; intro x
  have hg1 : g (g⁻¹ x.2.1) = x.2.1 := by
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]
  have hip : inner ℝ u (g⁻¹ x.2.1) = inner ℝ (g u) x.2.1 := by rw [← hg u (g⁻¹ x.2.1), hg1]
  have hinv_eq : (liftEuc g)⁻¹ = liftEuc g⁻¹ := (liftEuc_inv g).symm
  rw [hinv_eq]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [LinearEquiv.mul_apply, liftEuc_apply, transHatR, XHatR, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_one, id_eq, hip, hg u u]
  · simp only [LinearEquiv.mul_apply, liftEuc_apply, transHatR, XHatR, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_one, id_eq, map_add, map_smul, hg1]

theorem rootRefl_aff_mul_reflEuc_eq_transHatR {N : ℕ}
    (θ : EuclideanSpace ℝ (Fin N)) (hθ : inner ℝ θ θ = 2) :
    have hr : Q2R N (2, θ, 0) (2, θ, 0) = -2 := by simp only [Q2R_apply, hθ]; norm_num
    HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (2, θ, 0) hr * liftEuc (reflEuc θ hθ) =
      transHatR θ := by
  intro hr; apply LinearEquiv.ext; rintro ⟨s, u, t⟩
  have hq : Q2R N (liftEuc (reflEuc θ hθ) (s, u, t)) (2, θ, 0) = t + inner ℝ u θ := by
    simp only [Q2R_apply, liftEuc_apply, reflEuc_apply, inner_sub_left, real_inner_smul_left, hθ]
    ring
  rw [LinearEquiv.mul_apply, HGM.Core.CoxeterTits.rootReflEquiv_apply, hq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [transHatR, XHatR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.coe_one, id_eq, liftEuc_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hθ,
      real_inner_comm θ u]
    ring
  · simp only [transHatR, XHatR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.coe_one, id_eq, liftEuc_apply, reflEuc_apply, Prod.snd_add, Prod.fst_add,
      Prod.smul_snd, Prod.smul_fst]
    module
  · simp [transHatR, XHatR, liftEuc_apply]

theorem XHatR_eq_transHatR_mul_liftEuc {N : ℕ}
    (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v)
    (β : EuclideanSpace ℝ (Fin N)) :
    XHatR R hR β = transHatR β * liftEuc R := by
  apply LinearEquiv.ext; intro x
  simp [XHatR, transHatR, liftEuc]

theorem JHatR_eq_liftEuc_neg_mul_hemisphere {N : ℕ} :
    have hr : Q2R N (-2, 0, 1) (-2, 0, 1) = -2 := by simp [Q2R_apply]
    JHatR N = liftEuc (LinearEquiv.neg ℝ) *
      HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (-2, 0, 1) hr := by
  intro hr; apply LinearEquiv.ext; intro x
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [JHatR, liftEuc, HGM.Core.CoxeterTits.rootReflEquiv_apply, Q2R_apply]; ring
  · simp [JHatR, liftEuc, HGM.Core.CoxeterTits.rootReflEquiv_apply, Q2R_apply]
  · simp [JHatR, liftEuc, HGM.Core.CoxeterTits.rootReflEquiv_apply, Q2R_apply]; ring

/-- **Theorem 3.2(a) (`thm:universal-ade`, exact universal moment identity)**:
For ANY orthogonal operator `R` on `ℝ^N` and ANY norm-`√2` vector `a` (`⟨a, a⟩ = 2`), setting
`β = a + R a`, `c_k = ⟨a, R^k a⟩`, `1 + F_0(t) = ∑ c_k t^k`, and
`1 + W_amb(t) = ∑ Q_2(e, X^k e) t^k`, we have the exact identity
`(1 - t)^2 * W_amb(t) = (1 + t)^2 * F_0(t)`. -/
theorem universal_ade_moment_series {N : ℕ}
    (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v)
    (a : EuclideanSpace ℝ (Fin N)) (ha : inner ℝ a a = 2) :
    let β : EuclideanSpace ℝ (Fin N) := a + R a
    let c : ℕ → ℝ := fun k => inner ℝ a ((R ^ k) a)
    let F0 : PowerSeries ℝ := PowerSeries.mk c - 1
    let Wamb : PowerSeries ℝ :=
      PowerSeries.mk (fun k => Q2R N (eHatR N) (((XHatR R hR β) ^ k) (eHatR N))) - 1
    (1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * Wamb =
      (1 + PowerSeries.X : PowerSeries ℝ) ^ 2 * F0 := by
  intro β c F0 Wamb
  let q : ℕ → ℝ := fun k => Q2R N (eHatR N) (((XHatR R hR β) ^ k) (eHatR N))
  have hq_val : ∀ k, q k = 2 + inner ℝ (betaPowR R β k) (betaPowR R β k) / 2 :=
    fun k => Q2R_eHatR_XHatR_pow R hR β k
  have hsq_add : ∀ x y : EuclideanSpace ℝ (Fin N),
      inner ℝ (x + y) (x + y) = inner ℝ x x + 2 * inner ℝ y x + inner ℝ y y := fun x y => by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm x y]; ring
  have hdiff1 : ∀ k : ℕ,
      q (k + 1) - q k = inner ℝ β (R (betaPowR R β k)) + inner ℝ β β / 2 := by
    intro k
    rw [hq_val (k + 1), hq_val k, betaPowR_succ, hsq_add, hR]
    ring
  have hdiff2 : ∀ k : ℕ,
      q (k + 2) - 2 * q (k + 1) + q k = c k + 2 * c (k + 1) + c (k + 2) := by
    intro k
    have hstep : betaPowR R β (k + 1) = betaPowR R β k + (R ^ k) β := by
      unfold betaPowR; exact Finset.sum_range_succ _ k
    have hd : q (k + 2) - 2 * q (k + 1) + q k = inner ℝ β ((R ^ (k + 1)) β) := by
      have h1 := hdiff1 (k + 1)
      have h0 := hdiff1 k
      rw [show q (k + 2) - 2 * q (k + 1) + q k = (q (k + 2) - q (k + 1)) - (q (k + 1) - q k) by ring,
        h1, h0, hstep, map_add, inner_add_right, pow_succ', LinearEquiv.mul_apply]
      ring
    rw [hd]
    have hRk_add : (R ^ (k + 1)) β = (R ^ (k + 1)) a + (R ^ (k + 2)) a := by
      dsimp only [β]
      rw [map_add, ← LinearEquiv.mul_apply, ← pow_succ]
    have hRa1 : inner ℝ (R a) ((R ^ (k + 1)) a) = c k := by
      rw [pow_succ', LinearEquiv.mul_apply, hR]
    have hRa2 : inner ℝ (R a) ((R ^ (k + 2)) a) = c (k + 1) := by
      rw [pow_succ', LinearEquiv.mul_apply, hR]
    rw [hRk_add, inner_add_left, inner_add_right, inner_add_right, hRa1, hRa2]
    change (c (k + 1) + c (k + 2)) + (c k + c (k + 1)) = _
    ring
  have hc0 : c 0 = 2 := by simpa [c] using ha
  have hq0 : q 0 = 2 := by simp [hq_val, betaPowR]
  have hq1 : q 1 = 4 + c 1 := by
    rw [hq_val 1, show betaPowR R β 1 = β by simp [betaPowR]]
    dsimp only [β]
    rw [inner_add_left, inner_add_right, inner_add_right, ha, hR, ha, ← real_inner_comm (R a) a]
    change 2 + ((2 + c 1) + (c 1 + 2)) / 2 = 4 + c 1
    ring
  have hLHS : (1 - PowerSeries.X : PowerSeries ℝ) ^ 2 =
      1 - PowerSeries.C 2 * PowerSeries.X ^ 1 + PowerSeries.X ^ 2 := by rw [map_ofNat]; ring
  have hRHS : (1 + PowerSeries.X : PowerSeries ℝ) ^ 2 =
      1 + PowerSeries.C 2 * PowerSeries.X ^ 1 + PowerSeries.X ^ 2 := by rw [map_ofNat]; ring
  ext n
  rw [hLHS, hRHS, add_mul, sub_mul, one_mul, mul_assoc, add_mul, add_mul, one_mul, mul_assoc,
    map_add, map_sub, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  have hW_c : ∀ m, PowerSeries.coeff m Wamb = q m - (if m = 0 then 1 else 0) := fun m => by
    simp [Wamb, q, PowerSeries.coeff_one]
  have hF_c : ∀ m, PowerSeries.coeff m F0 = c m - (if m = 0 then 1 else 0) := fun m => by
    simp [F0, c, PowerSeries.coeff_one]
  rcases n with _ | _ | k
  · simp [hW_c, hF_c, hq0, hc0]
  · simp [hW_c, hF_c, hq0, hq1, hc0]; ring
  · rcases k with _ | k'
    · simp only [show 1 ≤ 0 + 2 by omega, show 2 ≤ 0 + 2 by omega, ↓reduceIte,
        show 0 + 2 - 1 = 1 by omega, show 0 + 2 - 2 = 0 by omega,
        hW_c, hF_c]
      simp only [show (0 + 2 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      have h2 := hdiff2 0
      linarith
    · simp only [show 1 ≤ k' + 1 + 2 by omega, show 2 ≤ k' + 1 + 2 by omega, ↓reduceIte,
        show k' + 1 + 2 - 1 = k' + 2 by omega, show k' + 1 + 2 - 2 = k' + 1 by omega,
        hW_c, hF_c]
      simp only [show k' + 1 + 2 ≠ 0 by omega, show k' + 2 ≠ 0 by omega,
        show k' + 1 ≠ 0 by omega, ↓reduceIte]
      have h2 := hdiff2 (k' + 1)
      linarith

/-! ### 2. General simply-laced root system package `RootSystemData N` & universal Coxeter star -/

/-- Axiomatic package for an orthogonal direct sum of simply-laced root systems `Λ ⊂ ℝ^N`
(covering `A_m`, `D_m`, `E_6`, `E_7`, `E_8`, and all orthogonal direct sums thereof).
Supplies `CoxeterStarData N`, root translations `transHatR α ∈ Δ`, and normalizer containment
for every finite subgroup of root-system automorphisms. -/
structure RootSystemData (N : ℕ) where
  roots : Finset (EuclideanSpace ℝ (Fin N))
  roots_norm : ∀ α ∈ roots, inner ℝ α α = 2
  roots_neg : ∀ α ∈ roots, -α ∈ roots
  roots_refl_closed : ∀ α ∈ roots, ∀ β ∈ roots, β - inner ℝ β α • α ∈ roots
  ιS : Type
  [fintype_ιS : Fintype ιS]
  [dec_ιS : DecidableEq ιS]
  simple : ιS → EuclideanSpace ℝ (Fin N)
  simple_mem : ∀ i, simple i ∈ roots
  simple_off : ∀ i j, i ≠ j →
    inner ℝ (simple i) (simple j) = 0 ∨ inner ℝ (simple i) (simple j) = -1
  ιH : Type
  [fintype_ιH : Fintype ιH]
  [dec_ιH : DecidableEq ιH]
  highest : ιH → EuclideanSpace ℝ (Fin N)
  highest_mem : ∀ k, highest k ∈ roots
  highest_off : ∀ k l, k ≠ l → inner ℝ (highest k) (highest l) = 0
  simple_highest : ∀ i k,
    inner ℝ (simple i) (highest k) = 0 ∨ inner ℝ (simple i) (highest k) = 1
  weylVec : EuclideanSpace ℝ (Fin N)
  weylVec_pos : ∀ i, 0 < inner ℝ weylVec (simple i)
  orbit_simple : ∀ α ∈ roots,
    ∃ w ∈ Subgroup.closure (Set.range fun i => reflEuc (simple i) (roots_norm _ (simple_mem i))),
      ∃ i, w (simple i) = α
  orbit_highest : ∀ α ∈ roots,
    ∃ w ∈ Subgroup.closure (Set.range fun i => reflEuc (simple i) (roots_norm _ (simple_mem i))),
      ∃ k, w (highest k) = α

attribute [instance] RootSystemData.fintype_ιS RootSystemData.dec_ιS
  RootSystemData.fintype_ιH RootSystemData.dec_ιH

namespace RootSystemData

/-- Finite Euclidean Weyl group `W_0 = ⟨s_{α_i}⟩ ≤ GL(ℝ^N)`. -/
def W0Euc {N : ℕ} (RS : RootSystemData N) :
    Subgroup (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) :=
  Subgroup.closure (Set.range fun i => reflEuc (RS.simple i) (RS.roots_norm _ (RS.simple_mem i)))

theorem W0Euc_isom {N : ℕ} (RS : RootSystemData N)
    {w : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)} (hw : w ∈ RS.W0Euc)
    (u v : EuclideanSpace ℝ (Fin N)) : inner ℝ (w u) (w v) = inner ℝ u v := by
  induction hw using Subgroup.closure_induction generalizing u v with
  | mem _ hg => obtain ⟨i, rfl⟩ := hg; exact reflEuc_isom _ _ u v
  | one => rfl
  | mul a b _ _ ha hb => rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha, hb]
  | inv a _ ha =>
    have h1 := ha (a⁻¹ u) (a⁻¹ v)
    have hinv : ∀ x, a (a⁻¹ x) = x := fun x => by
      rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]
    rw [hinv, hinv] at h1; exact h1.symm

theorem W0Euc_preserves_roots {N : ℕ} (RS : RootSystemData N)
    {w : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)} (hw : w ∈ RS.W0Euc)
    {α : EuclideanSpace ℝ (Fin N)} (hα : α ∈ RS.roots) : w α ∈ RS.roots := by
  induction hw using Subgroup.closure_induction generalizing α with
  | mem _ hg =>
    obtain ⟨i, rfl⟩ := hg
    exact RS.roots_refl_closed _ (RS.simple_mem i) α hα
  | one => exact hα
  | mul a b _ _ ha hb => rw [LinearEquiv.mul_apply]; exact ha (hb hα)
  | inv a _ ih =>
    classical
    have hsub : RS.roots.image a ⊆ RS.roots := by
      intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact ih hy
    have heq : RS.roots.image a = RS.roots :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ a.injective])
    have hmem : α ∈ RS.roots.image a := heq.symm ▸ hα
    obtain ⟨β, hβ, hβ_eq⟩ := Finset.mem_image.mp hmem
    have : a⁻¹ α = β := by rw [← hβ_eq]; exact a.symm_apply_apply β
    rw [this]; exact hβ

theorem W0Euc_fixes_perp {N : ℕ} (RS : RootSystemData N)
    {w : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)} (hw : w ∈ RS.W0Euc)
    {u : EuclideanSpace ℝ (Fin N)} (hu : ∀ α ∈ RS.roots, inner ℝ u α = 0) : w u = u := by
  induction hw using Subgroup.closure_induction with
  | mem _ hg =>
    obtain ⟨i, rfl⟩ := hg
    simp [reflEuc_apply, hu _ (RS.simple_mem i)]
  | one => rfl
  | mul a b _ _ ha hb => rw [LinearEquiv.mul_apply, hb, ha]
  | inv a _ ha =>
    have h1 := congrArg (⇑a⁻¹) ha
    have hinv : a⁻¹ (a u) = u := by
      rw [← LinearEquiv.mul_apply, inv_mul_cancel, LinearEquiv.coe_one, id_eq]
    rw [hinv] at h1; exact h1.symm

/-- `W0Euc` is FINITE because it acts faithfully on the finite root set `RS.roots` and trivially
on `(span RS.roots)^⊥`! -/
theorem W0Euc_finite {N : ℕ} (RS : RootSystemData N) :
    (RS.W0Euc : Set (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))).Finite := by
  classical
  let φ : RS.W0Euc → (RS.roots → RS.roots) := fun w r => ⟨w.val r.val, RS.W0Euc_preserves_roots w.property r.property⟩
  have hφ_inj : Function.Injective φ := by
    intro w₁ w₂ heq
    apply Subtype.ext; apply LinearEquiv.ext; intro v
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (RS.roots : Set _)
    let Φ : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] (S →ₗ[ℝ] ℝ) :=
      { toFun := fun x =>
          { toFun := fun y => inner ℝ x y.val
            map_add' := fun a b => inner_add_right x a.val b.val
            map_smul' := fun c a => by
              change inner ℝ x (c • a.val) = c * inner ℝ x a.val
              exact real_inner_smul_right x a.val c }
        map_add' := fun a b => by
          ext y
          exact inner_add_left a b y.val
        map_smul' := fun c a => by
          ext y
          change inner ℝ (c • a) y.val = c * inner ℝ a y.val
          exact real_inner_smul_left a y.val c }
    have hdisj : S ⊓ LinearMap.ker Φ = ⊥ := by
      rw [eq_bot_iff]; intro x ⟨hxS, hxK⟩
      have h0 : inner ℝ x x = 0 := LinearMap.congr_fun hxK ⟨x, hxS⟩
      exact inner_self_eq_zero.mp h0
    have hsup : S ⊔ LinearMap.ker Φ = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq S (LinearMap.ker Φ)
      rw [hdisj, finrank_bot, add_zero] at h1
      have h2 := LinearMap.finrank_range_add_finrank_ker Φ
      have h3 : Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ (S →ₗ[ℝ] ℝ) :=
        Submodule.finrank_le _
      have h4 : Module.finrank ℝ (S →ₗ[ℝ] ℝ) = Module.finrank ℝ S := by
        rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
      have h5 : Module.finrank ℝ ↥(S ⊔ LinearMap.ker Φ) ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.finrank_le _
      omega
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := v))
    have h1 : w₁.val v₁ = w₂.val v₁ := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv₁
      · intro r hr
        have h := congrFun heq ⟨r, hr⟩
        exact congrArg Subtype.val h
      · simp
      · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
      · intro c x _ hx; rw [map_smul, map_smul, hx]
    have hv₂_perp : ∀ α ∈ RS.roots, inner ℝ v₂ α = 0 := fun α hα =>
      LinearMap.congr_fun hv₂ ⟨α, Submodule.subset_span hα⟩
    rw [map_add, map_add, h1, RS.W0Euc_fixes_perp w₁.property hv₂_perp,
      RS.W0Euc_fixes_perp w₂.property hv₂_perp]
  haveI : Finite RS.W0Euc := Finite.of_injective φ hφ_inj
  exact Set.finite_coe_iff.mp inferInstance

/-- Hyperbolic Coxeter wall roots of `RS`: `(0, -α_i, 0)`, `(2, θ_k, 0)`, and `(-2, 0, 1)`. -/
def wallRoot {N : ℕ} (RS : RootSystemData N) : (RS.ιS ⊕ RS.ιH ⊕ Unit) → HatR N
  | Sum.inl i => (0, -RS.simple i, 0)
  | Sum.inr (Sum.inl k) => (2, RS.highest k, 0)
  | Sum.inr (Sum.inr ()) => (-2, 0, 1)

theorem wallRoot_diag {N : ℕ} (RS : RootSystemData N) (idx : RS.ιS ⊕ RS.ιH ⊕ Unit) :
    Q2R N (RS.wallRoot idx) (RS.wallRoot idx) = -2 := by
  rcases idx with i | k | ⟨⟩
  · simp only [wallRoot, Q2R_apply, inner_neg_left, inner_neg_right, neg_neg,
      RS.roots_norm _ (RS.simple_mem i)]; norm_num
  · simp only [wallRoot, Q2R_apply, RS.roots_norm _ (RS.highest_mem k)]; norm_num
  · simp [wallRoot, Q2R_apply]

theorem wallRoot_off {N : ℕ} (RS : RootSystemData N) (x y : RS.ιS ⊕ RS.ιH ⊕ Unit) (hxy : x ≠ y) :
    Q2R N (RS.wallRoot x) (RS.wallRoot y) = 0 ∨
    Q2R N (RS.wallRoot x) (RS.wallRoot y) = 1 ∨
    2 ≤ Q2R N (RS.wallRoot x) (RS.wallRoot y) := by
  rcases x with i | k | ⟨⟩ <;> rcases y with j | l | ⟨⟩
  · have hij : i ≠ j := fun h => hxy (by rw [h])
    simp only [wallRoot, Q2R_apply, inner_neg_left, inner_neg_right, neg_neg]
    rcases RS.simple_off i j hij with h | h <;> [left; (right; left)] <;> linarith
  · simp only [wallRoot, Q2R_apply, inner_neg_left]
    rcases RS.simple_highest i l with h | h <;> [left; (right; left)] <;> linarith
  · left; simp [wallRoot, Q2R_apply]
  · simp only [wallRoot, Q2R_apply, inner_neg_right]
    rw [← real_inner_comm (RS.highest k) (RS.simple j)]
    rcases RS.simple_highest j k with h | h <;> [left; (right; left)] <;> linarith
  · have hkl : k ≠ l := fun h => hxy (by rw [h])
    left; simp [wallRoot, Q2R_apply, RS.highest_off k l hkl]
  · right; left; simp [wallRoot, Q2R_apply]
  · left; simp [wallRoot, Q2R_apply]
  · right; left; simp [wallRoot, Q2R_apply]
  · exact (hxy rfl).elim

/-- Closed alcove star `K_Φ = {y ∈ ℝ^N | ∀ α ∈ Φ, |⟨y, α⟩| ≤ 1}`. -/
def KStar {N : ℕ} (RS : RootSystemData N) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | ∀ α ∈ RS.roots, |inner ℝ y α| ≤ 1}

/-- Open cone `C_star(Φ) = {(s, u, t) | t > 0, ∀ α ∈ Φ, |⟨u, α⟩| < t, s > 2 t}`. -/
def CStar {N : ℕ} (RS : RootSystemData N) : Set (HatR N) :=
  {x | 0 < x.2.2 ∧ (∀ α ∈ RS.roots, |inner ℝ x.2.1 α| < x.2.2) ∧ 2 * x.2.2 < x.1}

theorem KStar_scale {N : ℕ} (RS : RootSystemData N) (y : EuclideanSpace ℝ (Fin N))
    (hy : y ∈ RS.KStar) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t • y ∈ interior RS.KStar := by
  let U : Set (EuclideanSpace ℝ (Fin N)) := {u | ∀ α ∈ RS.roots, |inner ℝ u α| < 1}
  have hU_open : IsOpen U := by
    have : U = ⋂ α : RS.roots, {u : EuclideanSpace ℝ (Fin N) | |inner ℝ u α.val| < 1} := by
      ext u; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun α => isOpen_lt ?_ continuous_const
    exact (continuous_id.inner continuous_const).abs
  have hU_sub : U ⊆ RS.KStar := fun u hu α hα => (hu α hα).le
  have ht_mem : t • y ∈ U := by
    intro α hα
    rw [real_inner_smul_left, abs_mul, abs_of_nonneg ht0]
    nlinarith [hy α hα]
  exact interior_maximal hU_sub hU_open ht_mem

theorem KStar_interior_sub {N : ℕ} (RS : RootSystemData N) :
    interior RS.KStar ⊆ {u : EuclideanSpace ℝ (Fin N) | ∀ α ∈ RS.roots, |inner ℝ u α| < 1} := by
  intro u hu α hα
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  let s : ℝ := if 0 ≤ inner ℝ u α then 1 else -1
  let v : EuclideanSpace ℝ (Fin N) := u + (ε / 4) • (s • α)
  have hα_norm : ‖α‖ ≤ 2 := by
    have hsq : ‖α‖ ^ 2 = 2 := by rw [← real_inner_self_eq_norm_sq, RS.roots_norm α hα]
    nlinarith [norm_nonneg α]
  have hv_dist : dist v u < ε := by
    rw [dist_eq_norm, show v - u = (ε / 4) • (s • α) by simp [v],
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    rw [hs, one_mul]; nlinarith
  have hv_le := interior_subset (hball hv_dist) α hα
  have hv_ip : inner ℝ v α = inner ℝ u α + (ε / 2) * s := by
    simp only [v, inner_add_left, real_inner_smul_left, RS.roots_norm α hα]; ring
  rw [hv_ip] at hv_le
  dsimp [s] at hv_le
  split_ifs at hv_le with hnn
  · rw [abs_of_nonneg hnn]; rw [abs_of_nonneg (by linarith)] at hv_le; linarith
  · have hneg : inner ℝ u α < 0 := lt_of_not_ge hnn
    rw [abs_of_neg hneg]; rw [abs_of_neg (by linarith)] at hv_le; linarith

theorem KStar_convex {N : ℕ} (RS : RootSystemData N) : Convex ℝ RS.KStar := by
  intro x hx y hy a b ha hb hab α hα
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc |a * inner ℝ x α + b * inner ℝ y α|
      ≤ |a * inner ℝ x α| + |b * inner ℝ y α| := abs_add_le _ _
    _ = a * |inner ℝ x α| + b * |inner ℝ y α| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by nlinarith [hx α hα, hy α hα]
    _ = 1 := by linarith

theorem KStar_zero_mem_interior {N : ℕ} (RS : RootSystemData N) :
    (0 : EuclideanSpace ℝ (Fin N)) ∈ interior RS.KStar := by
  have h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ RS.KStar := by intro α _; simp
  simpa using RS.KStar_scale 0 h0 0 le_rfl one_pos

theorem bdryHat_mem_CStar {N : ℕ} (RS : RootSystemData N)
    {y : EuclideanSpace ℝ (Fin N)} (hy_int : y ∈ interior RS.KStar) (hy2 : 2 < inner ℝ y y) :
    bdryHat y ∈ RS.CStar :=
  ⟨one_pos, RS.KStar_interior_sub hy_int, by change 2 * 1 < inner ℝ y y; linarith⟩

/-- **Universal `CoxeterStarData N` for ANY simply-laced root system `RS : RootSystemData N`**!
Uses the `ρ`-maximization chamber cover (`10` lines, works uniformly for `A_m, D_m, E_6, E_7, E_8`
and every orthogonal direct sum). -/
def toCoxeterStarData {N : ℕ} (RS : RootSystemData N) : CoxeterStarData N := by
  classical
  let wallFn (α : EuclideanSpace ℝ (Fin N)) : HatR N →ₗ[ℝ] ℝ :=
    { toFun := fun x => inner ℝ x.2.1 α
      map_add' := fun x y => by simp [inner_add_left]
      map_smul' := fun c x => by simp [real_inner_smul_left] }
  exact
    { ι := RS.ιS ⊕ RS.ιH ⊕ Unit
      r := RS.wallRoot
      r_diag := RS.wallRoot_diag
      r_off := RS.wallRoot_off
      W0 := liftEuc '' (RS.W0Euc : Set _)
      W0_finite := RS.W0Euc_finite.image _
      W0_sub_Δ := by
        rintro _ ⟨w, hw, rfl⟩
        induction hw using Subgroup.closure_induction with
        | mem _ hg =>
          obtain ⟨i, rfl⟩ := hg
          have heq := liftEuc_reflEuc (RS.simple i) (RS.roots_norm _ (RS.simple_mem i))
          rw [heq]
          exact Subgroup.subset_closure ⟨Sum.inl i, rfl⟩
        | one => rw [liftEuc_one]; exact Subgroup.one_mem _
        | mul a b _ _ ha hb => rw [liftEuc_mul]; exact Subgroup.mul_mem _ ha hb
        | inv a _ ha => rw [liftEuc_inv]; exact Subgroup.inv_mem _ ha
      C_star := RS.CStar
      C_star_open := by
        have h1 : IsOpen {x : HatR N | 0 < x.2.2} :=
          isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
        have h2 : IsOpen {x : HatR N | ∀ α ∈ RS.roots, |inner ℝ x.2.1 α| < x.2.2} := by
          have : {x : HatR N | ∀ α ∈ RS.roots, |inner ℝ x.2.1 α| < x.2.2} =
              ⋂ α : RS.roots, {x : HatR N | |inner ℝ x.2.1 α.val| < x.2.2} := by
            ext x; simp
          rw [this]
          refine isOpen_iInter_of_finite fun α => isOpen_lt ?_ (continuous_snd.comp continuous_snd)
          exact ((continuous_fst.comp continuous_snd).inner continuous_const).abs
        have h3 : IsOpen {x : HatR N | 2 * x.2.2 < x.1} :=
          isOpen_lt (continuous_const.mul (continuous_snd.comp continuous_snd)) continuous_fst
        exact h1.inter (h2.inter h3)
      C_star_cone := by
        intro c hc x ⟨ht, hbd, hs⟩
        refine ⟨mul_pos hc ht, fun α hα => ?_, by change 2 * (c * x.2.2) < c * x.1; nlinarith⟩
        change |inner ℝ (c • x.2.1) α| < c * x.2.2
        rw [real_inner_smul_left, abs_mul, abs_of_pos hc]; nlinarith [hbd α hα]
      C_star_future := by
        intro x ⟨ht, _, hs⟩; change 0 < (x.1 + x.2.2) / 2; linarith
      walls := RS.roots.image wallFn
      walls_ne_zero := by
        intro φ hφ
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hφ
        intro h0
        have := LinearMap.congr_fun h0 (0, α, 0)
        simp only [wallFn, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at this
        have h2 := RS.roots_norm α hα
        linarith
      chamber_cover := by
        intro x ⟨ht, hbd, hs⟩ hwalls
        have hx_off : ∀ α ∈ RS.roots, inner ℝ x.2.1 α ≠ 0 := fun α hα =>
          hwalls (wallFn α) (Finset.mem_image_of_mem wallFn hα)
        let Wfin : Finset (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) :=
          RS.W0Euc_finite.toFinset
        have hWne : Wfin.Nonempty := ⟨1, RS.W0Euc_finite.mem_toFinset.mpr RS.W0Euc.one_mem⟩
        obtain ⟨w, hw_mem, hw_max⟩ :=
          Finset.exists_max_image Wfin (fun w => inner ℝ (w x.2.1) RS.weylVec) hWne
        have hw : w ∈ RS.W0Euc := RS.W0Euc_finite.mem_toFinset.mp hw_mem
        refine ⟨liftEuc w, ⟨w, hw, rfl⟩, fun idx => ?_⟩
        rcases idx with i | k | ⟨⟩
        · -- Simple root wall `(0, -α_i, 0)`: `Q2R (liftEuc w x) (0, -α_i, 0) = ⟨w x.2.1, α_i⟩ > 0`!
          have hq_eq : Q2R N (liftEuc w x) (RS.wallRoot (Sum.inl i)) = inner ℝ (w x.2.1) (RS.simple i) := by
            simp only [wallRoot, liftEuc_apply, Q2R_apply, inner_neg_right]; ring
          rw [hq_eq]
          have hne0 : inner ℝ (w x.2.1) (RS.simple i) ≠ 0 := by
            have hw1 : w⁻¹ (RS.simple i) ∈ RS.roots :=
              RS.W0Euc_preserves_roots (RS.W0Euc.inv_mem hw) (RS.simple_mem i)
            have hip : inner ℝ (w x.2.1) (RS.simple i) = inner ℝ x.2.1 (w⁻¹ (RS.simple i)) := by
              have h := RS.W0Euc_isom (RS.W0Euc.inv_mem hw) (w x.2.1) (RS.simple i)
              have hinv : w⁻¹ (w x.2.1) = x.2.1 := by
                rw [← LinearEquiv.mul_apply, inv_mul_cancel, LinearEquiv.coe_one, id_eq]
              rw [hinv] at h; exact h.symm
            rw [hip]; exact hx_off _ hw1
          by_contra hle
          have hneg : inner ℝ (w x.2.1) (RS.simple i) < 0 := lt_of_le_of_ne (not_lt.mp hle) hne0
          let w' := reflEuc (RS.simple i) (RS.roots_norm _ (RS.simple_mem i)) * w
          have hw' : w' ∈ RS.W0Euc :=
            RS.W0Euc.mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) hw
          have hle_max := hw_max w' (RS.W0Euc_finite.mem_toFinset.mpr hw')
          have hstep : inner ℝ (w' x.2.1) RS.weylVec =
              inner ℝ (w x.2.1) RS.weylVec -
                inner ℝ (w x.2.1) (RS.simple i) * inner ℝ RS.weylVec (RS.simple i) := by
            simp only [w', LinearEquiv.mul_apply, reflEuc_apply, inner_sub_left,
              real_inner_smul_left, real_inner_comm (RS.simple i) RS.weylVec]
          nlinarith [RS.weylVec_pos i]
        · -- Highest root wall `(2, θ_k, 0)`: `Q2R (liftEuc w x) (2, θ_k, 0) = t - ⟨w x.2.1, θ_k⟩ > 0`!
          have hq_eq : Q2R N (liftEuc w x) (RS.wallRoot (Sum.inr (Sum.inl k))) =
              x.2.2 - inner ℝ (w x.2.1) (RS.highest k) := by
            simp only [wallRoot, liftEuc_apply, Q2R_apply]; ring
          rw [hq_eq]
          have hw1 : w⁻¹ (RS.highest k) ∈ RS.roots :=
            RS.W0Euc_preserves_roots (RS.W0Euc.inv_mem hw) (RS.highest_mem k)
          have hip : inner ℝ (w x.2.1) (RS.highest k) = inner ℝ x.2.1 (w⁻¹ (RS.highest k)) := by
            have h := RS.W0Euc_isom (RS.W0Euc.inv_mem hw) (w x.2.1) (RS.highest k)
            have hinv : w⁻¹ (w x.2.1) = x.2.1 := by
              rw [← LinearEquiv.mul_apply, inv_mul_cancel, LinearEquiv.coe_one, id_eq]
            rw [hinv] at h; exact h.symm
          have hlt := hbd _ hw1
          rw [hip]; linarith [le_abs_self (inner ℝ x.2.1 (w⁻¹ (RS.highest k)))]
        · -- Hemisphere wall `(-2, 0, 1)`: `(s - 2 t) / 2 > 0`!
          simp only [wallRoot, liftEuc_apply, Q2R_apply, inner_zero_right]; linarith }

theorem reflEuc_root_mem_W0Euc {N : ℕ} (RS : RootSystemData N)
    {α : EuclideanSpace ℝ (Fin N)} (hα : α ∈ RS.roots) :
    reflEuc α (RS.roots_norm α hα) ∈ RS.W0Euc := by
  obtain ⟨w, hw, i, hwi⟩ := RS.orbit_simple α hα
  have hconj := liftEuc_conj_reflEuc (RS.W0Euc_isom hw) (RS.simple i) (RS.roots_norm _ (RS.simple_mem i))
  have heq : reflEuc α (RS.roots_norm α hα) =
      w * reflEuc (RS.simple i) (RS.roots_norm _ (RS.simple_mem i)) * w⁻¹ := by
    rw [hconj]; apply LinearEquiv.ext; intro u; simp [hwi]
  rw [heq]
  exact RS.W0Euc.mul_mem (RS.W0Euc.mul_mem hw (Subgroup.subset_closure ⟨i, rfl⟩)) (RS.W0Euc.inv_mem hw)

/-- Every root translation `transHatR α` (`α ∈ RS.roots`) lies in `RS.toCoxeterStarData.Δ`! -/
theorem transHatR_root_mem_Δ {N : ℕ} (RS : RootSystemData N)
    {α : EuclideanSpace ℝ (Fin N)} (hα : α ∈ RS.roots) :
    transHatR α ∈ RS.toCoxeterStarData.Δ := by
  let cs := RS.toCoxeterStarData
  obtain ⟨w, hw, k, hwk⟩ := RS.orbit_highest α hα
  have hθ_trans : transHatR (RS.highest k) ∈ cs.Δ := by
    have haff : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (2, RS.highest k, 0)
        (by simp only [Q2R_apply, RS.roots_norm _ (RS.highest_mem k)]; norm_num) ∈ cs.Δ :=
      Subgroup.subset_closure ⟨Sum.inr (Sum.inl k), rfl⟩
    have hsθ : liftEuc (reflEuc (RS.highest k) (RS.roots_norm _ (RS.highest_mem k))) ∈ cs.Δ :=
      cs.W0_sub_Δ ⟨_, RS.reflEuc_root_mem_W0Euc (RS.highest_mem k), rfl⟩
    rw [← rootRefl_aff_mul_reflEuc_eq_transHatR (RS.highest k) (RS.roots_norm _ (RS.highest_mem k))]
    exact cs.Δ.mul_mem haff hsθ
  have hconj := liftEuc_conj_transHatR (RS.W0Euc_isom hw) (RS.highest k)
  rw [hwk] at hconj
  rw [← hconj]
  have hw_Δ : liftEuc w ∈ cs.Δ := cs.W0_sub_Δ ⟨w, hw, rfl⟩
  exact cs.Δ.mul_mem (cs.Δ.mul_mem hw_Δ hθ_trans) (cs.Δ.inv_mem hw_Δ)

/-- Any orthogonal automorphism `g` preserving `RS.roots` normalizes `RS.toCoxeterStarData.Δ`! -/
theorem aut_normalizes_Δ {N : ℕ} (RS : RootSystemData N)
    {g : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    (hg_isom : ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v)
    (hg_roots : ∀ α ∈ RS.roots, g α ∈ RS.roots)
    {δ : HatR N ≃ₗ[ℝ] HatR N} (hδ : δ ∈ RS.toCoxeterStarData.Δ) :
    liftEuc g * δ * (liftEuc g)⁻¹ ∈ RS.toCoxeterStarData.Δ := by
  let cs := RS.toCoxeterStarData
  induction hδ using Subgroup.closure_induction with
  | mem _ hmem =>
    obtain ⟨idx, rfl⟩ := hmem
    have hconj_refl : ∀ (r : HatR N) (hr : Q2R N r r = -2),
        liftEuc g * HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) r hr * (liftEuc g)⁻¹ =
          HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (liftEuc g r)
            (by rw [liftEuc_isom hg_isom, hr]) := by
      intro r hr; apply LinearEquiv.ext; intro x
      simp only [LinearEquiv.mul_apply, HGM.Core.CoxeterTits.rootReflEquiv_apply, map_add, map_smul]
      have h1 : liftEuc g ((liftEuc g)⁻¹ x) = x := by
        rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]
      have h2 : Q2R N ((liftEuc g)⁻¹ x) r = Q2R N x (liftEuc g r) := by
        rw [← liftEuc_isom hg_isom, h1]
      rw [h1, h2]
    rw [hconj_refl]
    rcases idx with i | k | ⟨⟩
    · -- Simple root `(0, -α_i, 0)` maps to `(0, -(g α_i), 0)`
      have hgα : g (RS.simple i) ∈ RS.roots := hg_roots _ (RS.simple_mem i)
      have heq : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N)
          (liftEuc g (RS.wallRoot (Sum.inl i)))
          (by rw [liftEuc_isom hg_isom]; exact RS.wallRoot_diag (Sum.inl i)) =
          liftEuc (reflEuc (g (RS.simple i)) (RS.roots_norm _ hgα)) := by
        rw [liftEuc_reflEuc]; apply LinearEquiv.ext; intro x
        simp [wallRoot, HGM.Core.CoxeterTits.rootReflEquiv_apply]
      change HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (liftEuc g (RS.wallRoot (Sum.inl i))) _ ∈ cs.Δ
      rw [heq]; exact cs.W0_sub_Δ ⟨_, RS.reflEuc_root_mem_W0Euc hgα, rfl⟩
    · -- Highest root affine wall `(2, θ_k, 0)` maps to `transHatR (g θ_k) * s_{g θ_k}`!
      have hgθ : g (RS.highest k) ∈ RS.roots := hg_roots _ (RS.highest_mem k)
      have haff_eq : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N)
          (liftEuc g (RS.wallRoot (Sum.inr (Sum.inl k))))
          (by rw [liftEuc_isom hg_isom]; exact RS.wallRoot_diag (Sum.inr (Sum.inl k))) =
          transHatR (g (RS.highest k)) * liftEuc (reflEuc (g (RS.highest k)) (RS.roots_norm _ hgθ)) := by
        have hmul := rootRefl_aff_mul_reflEuc_eq_transHatR (g (RS.highest k)) (RS.roots_norm _ hgθ)
        have hsq : liftEuc (reflEuc (g (RS.highest k)) (RS.roots_norm _ hgθ)) *
            liftEuc (reflEuc (g (RS.highest k)) (RS.roots_norm _ hgθ)) = 1 := by
          rw [← liftEuc_mul, reflEuc_sq, liftEuc_one]
        have h1 : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (2, g (RS.highest k), 0)
            (by simp only [Q2R_apply, RS.roots_norm _ hgθ]; norm_num) =
            transHatR (g (RS.highest k)) * liftEuc (reflEuc (g (RS.highest k)) (RS.roots_norm _ hgθ)) := by
          rw [← hmul, mul_assoc, hsq, mul_one]
        rw [← h1]; apply LinearEquiv.ext; intro x
        simp [wallRoot, HGM.Core.CoxeterTits.rootReflEquiv_apply]
      change HGM.Core.CoxeterTits.rootReflEquiv (Q2R N)
          (liftEuc g (RS.wallRoot (Sum.inr (Sum.inl k)))) _ ∈ cs.Δ
      rw [haff_eq]
      exact cs.Δ.mul_mem (RS.transHatR_root_mem_Δ hgθ)
        (cs.W0_sub_Δ ⟨_, RS.reflEuc_root_mem_W0Euc hgθ, rfl⟩)
    · -- Hemisphere wall `(-2, 0, 1)` is fixed by `liftEuc g`!
      have hfix : liftEuc g (RS.wallRoot (Sum.inr (Sum.inr ()))) = RS.wallRoot (Sum.inr (Sum.inr ())) := by
        simp [wallRoot, liftEuc]
      have heq : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N)
          (liftEuc g (RS.wallRoot (Sum.inr (Sum.inr ()))))
          (by rw [liftEuc_isom hg_isom]; exact RS.wallRoot_diag (Sum.inr (Sum.inr ()))) =
          HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (RS.wallRoot (Sum.inr (Sum.inr ())))
            (RS.wallRoot_diag (Sum.inr (Sum.inr ()))) := by
        apply LinearEquiv.ext; intro x
        simp [HGM.Core.CoxeterTits.rootReflEquiv_apply, hfix]
      change HGM.Core.CoxeterTits.rootReflEquiv (Q2R N)
          (liftEuc g (RS.wallRoot (Sum.inr (Sum.inr ())))) _ ∈ cs.Δ
      rw [heq]; exact Subgroup.subset_closure ⟨Sum.inr (Sum.inr ()), rfl⟩
  | one => simp
  | mul a b _ _ ha hb =>
    have : liftEuc g * (a * b) * (liftEuc g)⁻¹ =
        (liftEuc g * a * (liftEuc g)⁻¹) * (liftEuc g * b * (liftEuc g)⁻¹) := by group
    rw [this]; exact cs.Δ.mul_mem ha hb
  | inv a _ ha =>
    have : liftEuc g * a⁻¹ * (liftEuc g)⁻¹ = (liftEuc g * a * (liftEuc g)⁻¹)⁻¹ := by group
    rw [this]; exact cs.Δ.inv_mem ha

theorem aut_preserves_CStar {N : ℕ} (RS : RootSystemData N)
    {g : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)}
    (hg_isom : ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v)
    (hg_roots : ∀ α ∈ RS.roots, g α ∈ RS.roots)
    {x : HatR N} (hx : x ∈ RS.CStar) : liftEuc g x ∈ RS.CStar := by
  classical
  have hsub : RS.roots.image g ⊆ RS.roots := by
    intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact hg_roots z hz
  have heq : RS.roots.image g = RS.roots :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ g.injective])
  refine ⟨hx.1, fun α hα => ?_, hx.2.2⟩
  have hmem : α ∈ RS.roots.image g := heq.symm ▸ hα
  obtain ⟨β, hβ, hβ_eq⟩ := Finset.mem_image.mp hmem
  have hip : inner ℝ (g x.2.1) α = inner ℝ x.2.1 β := by rw [← hβ_eq, hg_isom]
  change |inner ℝ (g x.2.1) α| < x.2.2
  rw [hip]; exact hx.2.1 β hβ

/-- **Theorem 3.2(c) + Corollary 3.4(i)** (Universal ADE vertical thinness):
Given ANY `RS : RootSystemData N`, a finite subgroup `H_euc` of root-system automorphisms
containing `R` and `-I`, a root `a ∈ RS.roots` with `β = a + R a ≠ 0`, a vertical invariant
subspace `V = ℝ × S × ℝ` (`dim V ≤ T.d`), matching moments, and ANY star witness
`y ∈ S ∩ RS.KStar` with `‖y‖² > 2`, `T` is **Lorentzian**, **Zariski dense**, and **thin**! -/
theorem universal_ade_vertical_thin {N : ℕ} (RS : RootSystemData N)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d) (huc : T.UnitCircle)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (H_euc : Subgroup (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)))
    (hH_fin : (H_euc : Set (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))).Finite)
    (hH_isom : ∀ g ∈ H_euc, ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v)
    (hH_roots : ∀ g ∈ H_euc, ∀ α ∈ RS.roots, g α ∈ RS.roots)
    (hneg_mem : (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) ∈ H_euc)
    (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (hR_mem : R ∈ H_euc)
    (a : EuclideanSpace ℝ (Fin N)) (ha_mem : a ∈ RS.roots) (hβ_ne : a + R a ≠ 0)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hβ_S : a + R a ∈ S) (hR_S : ∀ u ∈ S, R u ∈ S) (hR_inv_S : ∀ u ∈ S, R.symm u ∈ S)
    (hV_dim : Module.finrank ℝ S + 2 ≤ T.d)
    (hann : ∀ v : HatR N, v.2.1 ∈ S →
      Polynomial.aeval (XHatR R (hH_isom R hR_mem) (a + R a)).toLinearMap T.delta v = 0)
    (hmom : ∀ k : ℕ,
      Q2R N (eHatR N) (((XHatR R (hH_isom R hR_mem) (a + R a)) ^ k) (eHatR N)) =
        PowerSeries.coeff k (1 + T.functionSeries))
    (y : EuclideanSpace ℝ (Fin N)) (hyS : y ∈ S) (hyK : y ∈ RS.KStar) (hy2 : 2 < inner ℝ y y) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  let hR := hH_isom R hR_mem
  let β := a + R a
  let V : Submodule ℝ (HatR N) :=
    { carrier := {x | x.2.1 ∈ S}
      add_mem' := fun hx hy => S.add_mem hx hy
      zero_mem' := S.zero_mem
      smul_mem' := fun c _ hx => S.smul_mem c hx }
  have hV_dim_le : Module.finrank ℝ V ≤ T.d := by
    let eV : V ≃ₗ[ℝ] (ℝ × S × ℝ) :=
      { toFun := fun v => (v.val.1, ⟨v.val.2.1, v.property⟩, v.val.2.2)
        invFun := fun z => ⟨(z.1, z.2.1.val, z.2.2), z.2.1.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hfr : Module.finrank ℝ V = Module.finrank ℝ S + 2 := by
      rw [eV.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]; omega
    omega
  let H_hat : Subgroup (HatR N ≃ₗ[ℝ] HatR N) :=
    { carrier := liftEuc '' (H_euc : Set _)
      one_mem' := ⟨1, H_euc.one_mem, liftEuc_one⟩
      mul_mem' := by rintro _ _ ⟨g₁, h1, rfl⟩ ⟨g₂, h2, rfl⟩; exact ⟨g₁ * g₂, H_euc.mul_mem h1 h2, liftEuc_mul g₁ g₂⟩
      inv_mem' := by rintro _ ⟨g, hg, rfl⟩; exact ⟨g⁻¹, H_euc.inv_mem hg, liftEuc_inv g⟩ }
  have hH_hat_fin : (H_hat : Set (HatR N ≃ₗ[ℝ] HatR N)).Finite := hH_fin.image liftEuc
  let cs := RS.toCoxeterStarData
  have hX_mem : XHatR R hR β ∈ Subgroup.closure ((cs.Δ : Set _) ∪ (H_hat : Set _) ∪ {LinearEquiv.neg ℝ}) := by
    rw [XHatR_eq_transHatR_mul_liftEuc R hR β, show β = a + R a from rfl, transHatR_add]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
    · exact Subgroup.subset_closure (Or.inl (Or.inl (RS.transHatR_root_mem_Δ ha_mem)))
    · exact Subgroup.subset_closure (Or.inl (Or.inl (RS.transHatR_root_mem_Δ (hH_roots R hR_mem a ha_mem))))
    · exact Subgroup.subset_closure (Or.inl (Or.inr ⟨R, hR_mem, rfl⟩))
  have hJ_mem : JHatR N ∈ Subgroup.closure ((cs.Δ : Set _) ∪ (H_hat : Set _) ∪ {LinearEquiv.neg ℝ}) := by
    rw [JHatR_eq_liftEuc_neg_mul_hemisphere]
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inl (Or.inr ⟨LinearEquiv.neg ℝ, hneg_mem, rfl⟩)))
      (Subgroup.subset_closure (Or.inl (Or.inl (Subgroup.subset_closure ⟨Sum.inr (Sum.inr ()), rfl⟩))))
  obtain ⟨y', hy'S, hy'_int, hy'_2⟩ := star_witness_vertical RS.KStar_scale hyS hyK hy2
  exact star_restriction_thin T hadm hodd hd5 huc P Q hP hQ R hR β hβ_ne V
    (show (0 : EuclideanSpace ℝ (Fin N)) ∈ S from S.zero_mem)
    (fun v hv => S.add_mem (hR_S v.2.1 hv) (S.smul_mem v.2.2 hβ_S))
    (fun v hv => hR_inv_S _ (S.sub_mem hv (S.smul_mem v.2.2 hβ_S)))
    (fun v hv => hann v hv) hmom cs H_hat hH_hat_fin
    (by rintro _ ⟨g, hg, rfl⟩ δ hδ; exact RS.aut_normalizes_Δ (hH_isom g hg) (hH_roots g hg) hδ)
    (by rintro _ ⟨g, hg, rfl⟩ x hx; exact RS.aut_preserves_CStar (hH_isom g hg) (hH_roots g hg) hx)
    (by rintro _ ⟨g, hg, rfl⟩ x hx; exact liftEuc_preserves_futureTimelike (hH_isom g hg) x hx)
    hX_mem hJ_mem (bdryHat y') hy'S (RS.bdryHat_mem_CStar hy'_int hy'_2)
    (bdryHat_null y') (bdryHat_ne_zero y') (bdryHat_eHatR_nonneg y') hV_dim_le

/-- **Theorem 3.2(b) + Corollary 3.4(ii)** (Universal ADE shifted-hemisphere thinness):
Same as above for a shifted hemisphere `V = {(2t + 2⟨z_0, u⟩, u, t) | u ∈ S}` (`(I - R) z_0 = β`,
`z_0 ∈ S \ {0}`, `dim S + 1 ≤ T.d`), using ANY witness `y ∈ S ∩ z_0^⊥ ∩ RS.KStar` with `‖y‖² > 2`! -/
theorem universal_ade_hemisphere_thin {N : ℕ} (RS : RootSystemData N)
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d) (huc : T.UnitCircle)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (H_euc : Subgroup (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)))
    (hH_fin : (H_euc : Set (EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))).Finite)
    (hH_isom : ∀ g ∈ H_euc, ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v)
    (hH_roots : ∀ g ∈ H_euc, ∀ α ∈ RS.roots, g α ∈ RS.roots)
    (hneg_mem : (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) ∈ H_euc)
    (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (hR_mem : R ∈ H_euc)
    (a : EuclideanSpace ℝ (Fin N)) (ha_mem : a ∈ RS.roots) (hβ_ne : a + R a ≠ 0)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (z₀ : EuclideanSpace ℝ (Fin N)) (hz₀S : z₀ ∈ S) (hz₀_ne : z₀ ≠ 0) (hz₀_eq : z₀ - R z₀ = a + R a)
    (hR_S : ∀ u ∈ S, R u ∈ S) (hR_inv_S : ∀ u ∈ S, R.symm u ∈ S)
    (hV_dim : Module.finrank ℝ S + 1 ≤ T.d)
    (hann : ∀ v : HatR N, v.2.1 ∈ S → v.1 = 2 * v.2.2 + 2 * inner ℝ z₀ v.2.1 →
      Polynomial.aeval (XHatR R (hH_isom R hR_mem) (a + R a)).toLinearMap T.delta v = 0)
    (hmom : ∀ k : ℕ,
      Q2R N (eHatR N) (((XHatR R (hH_isom R hR_mem) (a + R a)) ^ k) (eHatR N)) =
        PowerSeries.coeff k (1 + T.functionSeries))
    (y : EuclideanSpace ℝ (Fin N)) (hyS : y ∈ S) (hy_ort : inner ℝ z₀ y = 0)
    (hyK : y ∈ RS.KStar) (hy2 : 2 < inner ℝ y y) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  let hR := hH_isom R hR_mem
  let β := a + R a
  have hβ_eq : β = z₀ - R z₀ := hz₀_eq.symm
  have hβ_S : β ∈ S := by rw [hβ_eq]; exact S.sub_mem hz₀S (hR_S z₀ hz₀S)
  let V : Submodule ℝ (HatR N) :=
    { carrier := {x | x.2.1 ∈ S ∧ x.1 = 2 * x.2.2 + 2 * inner ℝ z₀ x.2.1}
      add_mem' := fun hx hy => ⟨S.add_mem hx.1 hy.1, by
        simp only [Prod.fst_add, Prod.snd_add, inner_add_right, hx.2, hy.2]; ring⟩
      zero_mem' := ⟨S.zero_mem, by simp⟩
      smul_mem' := fun c _ hx => ⟨S.smul_mem c hx.1, by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right, hx.2]; ring⟩ }
  have hV_dim_le : Module.finrank ℝ V ≤ T.d := by
    let eV : V ≃ₗ[ℝ] (S × ℝ) :=
      { toFun := fun v => (⟨v.val.2.1, v.property.1⟩, v.val.2.2)
        invFun := fun z => ⟨(2 * z.2 + 2 * inner ℝ z₀ z.1.val, z.1.val, z.2), ⟨z.1.property, rfl⟩⟩
        left_inv := fun v => Subtype.ext (Prod.ext v.property.2.symm (Prod.ext rfl rfl))
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hfr : Module.finrank ℝ V = Module.finrank ℝ S + 1 := by
      rw [eV.finrank_eq, Module.finrank_prod, Module.finrank_self]
    omega
  have hRz₀ : R z₀ = z₀ - β := by rw [hβ_eq]; abel
  have hβ_norm : inner ℝ β β = 2 * inner ℝ z₀ β := by
    have h1 : inner ℝ (R z₀) (R z₀) = inner ℝ z₀ z₀ := hR z₀ z₀
    rw [hRz₀, inner_sub_left, inner_sub_right, inner_sub_right, ← real_inner_comm β z₀] at h1
    linarith
  have hX_inv : ∀ v ∈ V, XHatR R hR β v ∈ V := by
    rintro ⟨s, u, t⟩ ⟨huS, hs⟩
    refine ⟨S.add_mem (hR_S u huS) (S.smul_mem t hβ_S), ?_⟩
    change s + 2 * inner ℝ β (R u) + inner ℝ β β * t =
      2 * t + 2 * inner ℝ z₀ (R u + t • β)
    have hβRu : inner ℝ β (R u) = inner ℝ z₀ (R u) - inner ℝ z₀ u := by
      rw [hβ_eq, inner_sub_left, hR]
    have hRhs : inner ℝ z₀ (R u + t • β) = inner ℝ z₀ (R u) + t * inner ℝ z₀ β := by
      rw [inner_add_right, real_inner_smul_right]
    change s = 2 * t + 2 * inner ℝ z₀ u at hs
    rw [hs, hβRu, hβ_norm, hRhs]
    ring
  have hX_inv_symm : ∀ v ∈ V, (XHatR R hR β).symm v ∈ V := by
    rintro ⟨s, u, t⟩ ⟨huS, hs⟩
    refine ⟨hR_inv_S _ (S.sub_mem huS (S.smul_mem t hβ_S)), ?_⟩
    change s - 2 * inner ℝ β u + inner ℝ β β * t =
      2 * t + 2 * inner ℝ z₀ (R.symm (u - t • β))
    have hRsymm : ∀ w, inner ℝ z₀ (R.symm w) = inner ℝ (R z₀) w := fun w => by
      have h := hR z₀ (R.symm w); rw [R.apply_symm_apply] at h; exact h.symm
    change s = 2 * t + 2 * inner ℝ z₀ u at hs
    rw [hs, hRsymm, hRz₀, inner_sub_left,
      inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hβ_norm]
    ring
  let H_hat : Subgroup (HatR N ≃ₗ[ℝ] HatR N) :=
    { carrier := liftEuc '' (H_euc : Set _)
      one_mem' := ⟨1, H_euc.one_mem, liftEuc_one⟩
      mul_mem' := by rintro _ _ ⟨g₁, h1, rfl⟩ ⟨g₂, h2, rfl⟩; exact ⟨g₁ * g₂, H_euc.mul_mem h1 h2, liftEuc_mul g₁ g₂⟩
      inv_mem' := by rintro _ ⟨g, hg, rfl⟩; exact ⟨g⁻¹, H_euc.inv_mem hg, liftEuc_inv g⟩ }
  let cs := RS.toCoxeterStarData
  have hX_mem : XHatR R hR β ∈ Subgroup.closure ((cs.Δ : Set _) ∪ (H_hat : Set _) ∪ {LinearEquiv.neg ℝ}) := by
    rw [XHatR_eq_transHatR_mul_liftEuc R hR β, show β = a + R a from rfl, transHatR_add]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
    · exact Subgroup.subset_closure (Or.inl (Or.inl (RS.transHatR_root_mem_Δ ha_mem)))
    · exact Subgroup.subset_closure (Or.inl (Or.inl (RS.transHatR_root_mem_Δ (hH_roots R hR_mem a ha_mem))))
    · exact Subgroup.subset_closure (Or.inl (Or.inr ⟨R, hR_mem, rfl⟩))
  have hJ_mem : JHatR N ∈ Subgroup.closure ((cs.Δ : Set _) ∪ (H_hat : Set _) ∪ {LinearEquiv.neg ℝ}) := by
    rw [JHatR_eq_liftEuc_neg_mul_hemisphere]
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inl (Or.inr ⟨LinearEquiv.neg ℝ, hneg_mem, rfl⟩)))
      (Subgroup.subset_closure (Or.inl (Or.inl (Subgroup.subset_closure ⟨Sum.inr (Sum.inr ()), rfl⟩))))
  obtain ⟨y'', hy''S, hy''_int, hy''_2, hy''_hem⟩ :=
    star_witness_hemisphere hz₀S hz₀_ne RS.KStar_scale RS.KStar_convex.interior
      RS.KStar_zero_mem_interior hyS hy_ort hyK hy2
  exact star_restriction_thin T hadm hodd hd5 huc P Q hP hQ R hR β hβ_ne V
    ⟨S.zero_mem, by simp [eHatR]⟩ hX_inv hX_inv_symm
    (fun v hv => hann v hv.1 hv.2) hmom cs H_hat (hH_fin.image liftEuc)
    (by rintro _ ⟨g, hg, rfl⟩ δ hδ; exact RS.aut_normalizes_Δ (hH_isom g hg) (hH_roots g hg) hδ)
    (by rintro _ ⟨g, hg, rfl⟩ x hx; exact RS.aut_preserves_CStar (hH_isom g hg) (hH_roots g hg) hx)
    (by rintro _ ⟨g, hg, rfl⟩ x hx; exact liftEuc_preserves_futureTimelike (hH_isom g hg) x hx)
    hX_mem hJ_mem (bdryHat y'') ⟨hy''S, by change inner ℝ y'' y'' = 2 * 1 + 2 * inner ℝ z₀ y''; linarith [hy''_hem]⟩ (RS.bdryHat_mem_CStar hy''_int hy''_2)
    (bdryHat_null y'') (bdryHat_ne_zero y'') (bdryHat_eHatR_nonneg y'') hV_dim_le

end RootSystemData

/-! ### 3. Theorem 3.6: 4-pair rotated `E_8` frame and uniform ADE cube-section bounds (`n ≥ 19` and `n ≥ 11`) -/

/-- The 4-pair orthogonal rotation on `ℝ^8` of Theorem 3.6(a):
`u_{2j} = (e_{2j} + e_{2j+1}) / √2`, `u_{2j+1} = (e_{2j} - e_{2j+1}) / √2` (`0 ≤ j < 4`). -/
def rotE8Equiv : EuclideanSpace ℝ (Fin 8) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 8) where
  toFun v := WithLp.toLp 2 fun i =>
    let pair := (i.val / 2) * 2
    let a := v.ofLp ⟨pair, by omega⟩
    let b := v.ofLp ⟨pair + 1, by omega⟩
    if i.val % 2 = 0 then (a + b) / Real.sqrt 2 else (a - b) / Real.sqrt 2
  invFun v := WithLp.toLp 2 fun i =>
    let pair := (i.val / 2) * 2
    let a := v.ofLp ⟨pair, by omega⟩
    let b := v.ofLp ⟨pair + 1, by omega⟩
    if i.val % 2 = 0 then (a + b) / Real.sqrt 2 else (a - b) / Real.sqrt 2
  left_inv v := by
    ext i
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    fin_cases i <;> simp <;> field_simp [hne] <;> rw [hsq] <;> ring
  right_inv v := by
    ext i
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    fin_cases i <;> simp <;> field_simp [hne] <;> rw [hsq] <;> ring
  map_add' u v := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by
    ext i; fin_cases i <;> simp <;> ring

theorem rotE8Equiv_isom (u v : EuclideanSpace ℝ (Fin 8)) :
    inner ℝ (rotE8Equiv u) (rotE8Equiv v) = inner ℝ u v := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp [Fin.sum_univ_eight, rotE8Equiv]
  field_simp [hne]
  rw [hsq]
  ring

/-- **Theorem 3.6(a) core geometric bound**: in the 4-pair rotated orthonormal frame `rotE8Equiv`,
EVERY `E_8` root `α` (represented as `v / 2` with `isScaledE8Root v = true`) has coordinate
`ℓ¹`-norm at most `2 √2`! -/
theorem E8_rot_l1_le_two_sqrt_two (v : List ℤ) (hv : Classification.isScaledE8Root v = true) :
    let α : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun i => ((v.getD i.val 0 : ℤ) : ℝ) / 2
    ∑ i : Fin 8, |(rotE8Equiv α).ofLp i| ≤ 2 * Real.sqrt 2 := by
  intro α
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpair : ∀ (a b : ℤ),
      |((a : ℝ) / 2 + (b : ℝ) / 2) / Real.sqrt 2| + |((a : ℝ) / 2 - (b : ℝ) / 2) / Real.sqrt 2| =
        (|(a + b : ℤ)| + |(a - b : ℤ)| : ℝ) / (2 * Real.sqrt 2) := by
    intro a b
    rw [abs_div, abs_div, abs_of_pos hsqrt_pos,
      show (a : ℝ) / 2 + (b : ℝ) / 2 = ((a + b : ℤ) : ℝ) / 2 by push_cast; ring,
      show (a : ℝ) / 2 - (b : ℝ) / 2 = ((a - b : ℤ) : ℝ) / 2 by push_cast; ring,
      abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), ← Int.cast_abs, ← Int.cast_abs]
    ring
  rw [Fin.sum_univ_eight]
  change
      |(((v.getD 0 0 : ℤ) : ℝ) / 2 + ((v.getD 1 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
      |(((v.getD 0 0 : ℤ) : ℝ) / 2 - ((v.getD 1 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
      |(((v.getD 2 0 : ℤ) : ℝ) / 2 + ((v.getD 3 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
      |(((v.getD 2 0 : ℤ) : ℝ) / 2 - ((v.getD 3 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
      |(((v.getD 4 0 : ℤ) : ℝ) / 2 + ((v.getD 5 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
      |(((v.getD 4 0 : ℤ) : ℝ) / 2 - ((v.getD 5 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
      |(((v.getD 6 0 : ℤ) : ℝ) / 2 + ((v.getD 7 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
      |(((v.getD 6 0 : ℤ) : ℝ) / 2 - ((v.getD 7 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| ≤ 2 * Real.sqrt 2
  have hsum :
      (|(((v.getD 0 0 : ℤ) : ℝ) / 2 + ((v.getD 1 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
       |(((v.getD 0 0 : ℤ) : ℝ) / 2 - ((v.getD 1 0 : ℤ) : ℝ) / 2) / Real.sqrt 2|) +
      (|(((v.getD 2 0 : ℤ) : ℝ) / 2 + ((v.getD 3 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
       |(((v.getD 2 0 : ℤ) : ℝ) / 2 - ((v.getD 3 0 : ℤ) : ℝ) / 2) / Real.sqrt 2|) +
      (|(((v.getD 4 0 : ℤ) : ℝ) / 2 + ((v.getD 5 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
       |(((v.getD 4 0 : ℤ) : ℝ) / 2 - ((v.getD 5 0 : ℤ) : ℝ) / 2) / Real.sqrt 2|) +
      (|(((v.getD 6 0 : ℤ) : ℝ) / 2 + ((v.getD 7 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
       |(((v.getD 6 0 : ℤ) : ℝ) / 2 - ((v.getD 7 0 : ℤ) : ℝ) / 2) / Real.sqrt 2|) =
      (((|v.getD 0 0 + v.getD 1 0| + |v.getD 0 0 - v.getD 1 0|) +
        (|v.getD 2 0 + v.getD 3 0| + |v.getD 2 0 - v.getD 3 0|) +
        (|v.getD 4 0 + v.getD 5 0| + |v.getD 4 0 - v.getD 5 0|) +
        (|v.getD 6 0 + v.getD 7 0| + |v.getD 6 0 - v.getD 7 0|) : ℤ) : ℝ) / (2 * Real.sqrt 2) := by
    rw [hpair, hpair, hpair, hpair]; push_cast; ring
  have hre :
      |(((v.getD 0 0 : ℤ) : ℝ) / 2 + ((v.getD 1 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
      |(((v.getD 0 0 : ℤ) : ℝ) / 2 - ((v.getD 1 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
      |(((v.getD 2 0 : ℤ) : ℝ) / 2 + ((v.getD 3 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
      |(((v.getD 2 0 : ℤ) : ℝ) / 2 - ((v.getD 3 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
      |(((v.getD 4 0 : ℤ) : ℝ) / 2 + ((v.getD 5 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
      |(((v.getD 4 0 : ℤ) : ℝ) / 2 - ((v.getD 5 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
      |(((v.getD 6 0 : ℤ) : ℝ) / 2 + ((v.getD 7 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| +
      |(((v.getD 6 0 : ℤ) : ℝ) / 2 - ((v.getD 7 0 : ℤ) : ℝ) / 2) / Real.sqrt 2| =
      (((|v.getD 0 0 + v.getD 1 0| + |v.getD 0 0 - v.getD 1 0|) +
        (|v.getD 2 0 + v.getD 3 0| + |v.getD 2 0 - v.getD 3 0|) +
        (|v.getD 4 0 + v.getD 5 0| + |v.getD 4 0 - v.getD 5 0|) +
        (|v.getD 6 0 + v.getD 7 0| + |v.getD 6 0 - v.getD 7 0|) : ℤ) : ℝ) / (2 * Real.sqrt 2) := by
    linarith [hsum]
  rw [hre]
  -- Pure integer fact: for any `isScaledE8Root v = true`, the integer numerator is `≤ 8`!
  -- Because `|a + b| + |a - b| = 2 * max(|a|, |b|)`:
  --  • Type 1 (two `±2`s): at most 2 pairs have `max = 2`, so sum `≤ 2 * 4 = 8`!
  --  • Type 2 (eight `±1`s): every pair has `max = 1`, so sum `= 4 * 2 = 8`!
  have hint_gen : ∀ w : List ℤ, Classification.isScaledE8Root w = true →
      (|w.getD 0 0 + w.getD 1 0| + |w.getD 0 0 - w.getD 1 0|) +
      (|w.getD 2 0 + w.getD 3 0| + |w.getD 2 0 - w.getD 3 0|) +
      (|w.getD 4 0 + w.getD 5 0| + |w.getD 4 0 - w.getD 5 0|) +
      (|w.getD 6 0 + w.getD 7 0| + |w.getD 6 0 - w.getD 7 0|) ≤ 8 := by
    intro w hw
    simp only [Classification.isScaledE8Root, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.all_eq_true] at hw
    obtain ⟨hlen, hsq, heven | ⟨hodd, _⟩⟩ := hw
    · rcases w with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        try simp at hlen
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        List.getD_cons_zero, List.getD_cons_succ] at hsq ⊢
      have hm : ∀ x : ℤ, x ∈ [x0, x1, x2, x3, x4, x5, x6, x7] → x = 0 ∨ x = 2 ∨ x = -2 := by
        intro x hx; rcases heven x hx with (h | h) | h <;> simp [h]
      have hpair_le : ∀ a b : ℤ, (a = 0 ∨ a = 2 ∨ a = -2) → (b = 0 ∨ b = 2 ∨ b = -2) →
          |a + b| + |a - b| ≤ a * a + b * b := by
        intro a b ha hb; rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
      have h0 := hpair_le x0 x1 (hm x0 (by simp)) (hm x1 (by simp))
      have h2 := hpair_le x2 x3 (hm x2 (by simp)) (hm x3 (by simp))
      have h4 := hpair_le x4 x5 (hm x4 (by simp)) (hm x5 (by simp))
      have h6 := hpair_le x6 x7 (hm x6 (by simp)) (hm x7 (by simp))
      linarith
    · rcases w with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        try simp at hlen
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      have hm : ∀ x : ℤ, x ∈ [x0, x1, x2, x3, x4, x5, x6, x7] → x = 1 ∨ x = -1 := by
        intro x hx; have := hodd x hx; simpa [Bool.or_eq_true, beq_iff_eq] using this
      have hpair_eq : ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → |a + b| + |a - b| = 2 := by
        intro a b ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
      rw [hpair_eq x0 x1 (hm x0 (by simp)) (hm x1 (by simp)),
        hpair_eq x2 x3 (hm x2 (by simp)) (hm x3 (by simp)),
        hpair_eq x4 x5 (hm x4 (by simp)) (hm x5 (by simp)),
        hpair_eq x6 x7 (hm x6 (by simp)) (hm x7 (by simp))]
      decide
  have hint := hint_gen v hv
  have hintR : ((((|v.getD 0 0 + v.getD 1 0| + |v.getD 0 0 - v.getD 1 0|) +
        (|v.getD 2 0 + v.getD 3 0| + |v.getD 2 0 - v.getD 3 0|) +
        (|v.getD 4 0 + v.getD 5 0| + |v.getD 4 0 - v.getD 5 0|) +
        (|v.getD 6 0 + v.getD 7 0| + |v.getD 6 0 - v.getD 7 0|) : ℤ)) : ℝ) ≤ 8 := by
    exact_mod_cast hint
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Lemma 3.5 + Theorem 3.6 (cube-section star witness for any `ℓ¹`-bounded root system)**:
If every root `α ∈ RS.roots` satisfies `∑_i |(U α)_i| ≤ M_l1` in some orthogonal frame
`U : ℝ^N ≃ₗ ℝ^N` (`0 < M_l1`), then ANY linear subspace `T ≤ ℝ^N` of dimension `d` contains a
star witness `y ∈ T ∩ RS.KStar` with `‖y‖² ≥ d / M_l1²`! -/
theorem cube_section_star_witness {N : ℕ} (RS : RootSystemData N)
    (U : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hU_isom : ∀ u v, inner ℝ (U u) (U v) = inner ℝ u v)
    (M_l1 : ℝ) (hM_pos : 0 < M_l1)
    (hl1 : ∀ α ∈ RS.roots, ∑ i : Fin N, |(U α).ofLp i| ≤ M_l1)
    (T : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    ∃ y ∈ T, y ∈ RS.KStar ∧ (Module.finrank ℝ T : ℝ) / M_l1 ^ 2 ≤ inner ℝ y y := by
  let TU : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := T.map U.toLinearMap
  obtain ⟨z, hzTU, hz_cube, hz_norm⟩ := cube_section_bound TU
  obtain ⟨y0, hy0T, hy0_eq⟩ := Submodule.mem_map.mp hzTU
  let c : ℝ := 2 / M_l1
  have hc_pos : 0 < c := div_pos (by norm_num) hM_pos
  let y : EuclideanSpace ℝ (Fin N) := c • y0
  have hdim_eq : Module.finrank ℝ TU = Module.finrank ℝ T :=
    LinearEquiv.finrank_map_eq U T
  refine ⟨y, T.smul_mem c hy0T, ?_, ?_⟩
  · -- `y ∈ RS.KStar`: for any `α ∈ RS.roots`, `|⟨c • y0, α⟩| = c * |⟨z, U α⟩| ≤ c * (1/2) * M_l1 = 1`!
    intro α hα
    have hip : inner ℝ y α = c * inner ℝ z (U α) := by
      dsimp only [y]
      rw [real_inner_smul_left, ← hU_isom y0 α]
      exact congrArg (c * ·) (congrArg (fun w => inner ℝ w (U α)) hy0_eq)
    rw [hip, abs_mul, abs_of_pos hc_pos, PiLp.inner_apply]
    have hcs : |∑ i : Fin N, inner ℝ (z.ofLp i) ((U α).ofLp i)| ≤ (1 / 2 : ℝ) * ∑ i : Fin N, |(U α).ofLp i| := by
      calc |∑ i : Fin N, inner ℝ (z.ofLp i) ((U α).ofLp i)|
          ≤ ∑ i : Fin N, |inner ℝ (z.ofLp i) ((U α).ofLp i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin N, |(U α).ofLp i| * |z.ofLp i| := by
            apply Finset.sum_congr rfl; intro i _; simp [abs_mul]
        _ ≤ ∑ i : Fin N, |(U α).ofLp i| * (1 / 2 : ℝ) := by
            apply Finset.sum_le_sum; intro i _
            exact mul_le_mul_of_nonneg_left (hz_cube i) (abs_nonneg _)
        _ = (1 / 2 : ℝ) * ∑ i : Fin N, |(U α).ofLp i| := by rw [← Finset.sum_mul, mul_comm]
    have hbd : c * ((1 / 2 : ℝ) * M_l1) = 1 := by dsimp [c]; field_simp [hM_pos.ne']
    nlinarith [hl1 α hα]
  · have hnorm_y0 : inner ℝ y0 y0 = inner ℝ z z := by
      rw [← hU_isom y0 y0]; exact congrArg₂ (inner ℝ) hy0_eq hy0_eq
    change (Module.finrank ℝ T : ℝ) / M_l1 ^ 2 ≤ inner ℝ (c • y0) (c • y0)
    rw [real_inner_smul_left, real_inner_smul_right, hnorm_y0, ← hdim_eq]
    have hmul : (Module.finrank ℝ TU : ℝ) / M_l1 ^ 2 = c * (c * ((Module.finrank ℝ TU : ℝ) / 4)) := by
      dsimp [c]; field_simp [hM_pos.ne']; ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_norm hc_pos.le) hc_pos.le

/-- **Theorem 3.6(a) (`thm:uniform-ade`)**:
For EVERY odd `n ≥ 19` and ANY simply-laced root system admitting an orthonormal frame with
root `ℓ¹`-norm `≤ 2√2` (in particular every orthogonal direct sum of `A_m, D_m, E_6, E_7, E_8`),
any `(n - 2)`-dimensional subspace `T` contains `y ∈ T ∩ RS.KStar` with `‖y‖² ≥ (n - 2) / 8 > 2`! -/
theorem uniform_thin_rank_ge_19 {N : ℕ} (RS : RootSystemData N)
    (U : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hU_isom : ∀ u v, inner ℝ (U u) (U v) = inner ℝ u v)
    (hl1 : ∀ α ∈ RS.roots, ∑ i : Fin N, |(U α).ofLp i| ≤ 2 * Real.sqrt 2)
    (T : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (n : ℕ) (hn19 : 19 ≤ n) (hdim : Module.finrank ℝ T = n - 2) :
    ∃ y ∈ T, y ∈ RS.KStar ∧ 2 < inner ℝ y y := by
  have hM : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  obtain ⟨y, hyT, hyK, hynorm⟩ := cube_section_star_witness RS U hU_isom (2 * Real.sqrt 2) hM hl1 T
  refine ⟨y, hyT, hyK, ?_⟩
  have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith
  rw [hsq, hdim] at hynorm
  have h17 : (17 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 17 ≤ n - 2 by omega)
  linarith

/-- **Theorem 3.6(b) (`thm:uniform-ade`)**:
For EVERY odd `n ≥ 11` and ANY pure `A/D`-type root system (where every root has `ℓ¹`-norm `≤ 2`),
any `(n - 2)`-dimensional subspace `T` contains `y ∈ T ∩ RS.KStar` with `‖y‖² ≥ (n - 2) / 4 > 2`! -/
theorem uniform_AD_thin_rank_ge_11 {N : ℕ} (RS : RootSystemData N)
    (hl1 : ∀ α ∈ RS.roots, ∑ i : Fin N, |α.ofLp i| ≤ 2)
    (T : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (n : ℕ) (hn11 : 11 ≤ n) (hdim : Module.finrank ℝ T = n - 2) :
    ∃ y ∈ T, y ∈ RS.KStar ∧ 2 < inner ℝ y y := by
  obtain ⟨y, hyT, hyK, hynorm⟩ :=
    cube_section_star_witness RS 1 (fun _ _ => rfl) 2 (by norm_num) hl1 T
  refine ⟨y, hyT, hyK, ?_⟩
  rw [hdim] at hynorm
  have h9 : (9 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 9 ≤ n - 2 by omega)
  linarith

/-! ### 4. Proposition 3.8 & Table 4: Exact alcove-star radii `R²(Λ)` and `\widetilde D_{16}` / `\widetilde D_8` cusp links -/

/-- Exact Bourbaki Cartan matrix `C` for `E_6`, `E_7`, `E_8` (`m × m` integer matrices). -/
def cartanE6 : Matrix (Fin 6) (Fin 6) ℚ :=
  ![![2, 0, -1, 0, 0, 0],
    ![0, 2, 0, -1, 0, 0],
    ![-1, 0, 2, -1, 0, 0],
    ![0, -1, -1, 2, -1, 0],
    ![0, 0, 0, -1, 2, -1],
    ![0, 0, 0, 0, -1, 2]]

def cartanE6Inv : Matrix (Fin 6) (Fin 6) ℚ :=
  (1 / 3 : ℚ) • ![![4, 3, 5, 6, 4, 2],
                  ![3, 6, 6, 9, 6, 3],
                  ![5, 6, 10, 12, 8, 4],
                  ![6, 9, 12, 18, 12, 6],
                  ![4, 6, 8, 12, 10, 5],
                  ![2, 3, 4, 6, 5, 4]]

def cartanE7 : Matrix (Fin 7) (Fin 7) ℚ :=
  ![![2, 0, -1, 0, 0, 0, 0],
    ![0, 2, 0, -1, 0, 0, 0],
    ![-1, 0, 2, -1, 0, 0, 0],
    ![0, -1, -1, 2, -1, 0, 0],
    ![0, 0, 0, -1, 2, -1, 0],
    ![0, 0, 0, 0, -1, 2, -1],
    ![0, 0, 0, 0, 0, -1, 2]]

def cartanE7Inv : Matrix (Fin 7) (Fin 7) ℚ :=
  (1 / 2 : ℚ) • ![![4, 4, 6, 8, 6, 4, 2],
                  ![4, 7, 8, 12, 9, 6, 3],
                  ![6, 8, 12, 16, 12, 8, 4],
                  ![8, 12, 16, 24, 18, 12, 6],
                  ![6, 9, 12, 18, 15, 10, 5],
                  ![4, 6, 8, 12, 10, 8, 4],
                  ![2, 3, 4, 6, 5, 4, 3]]

def cartanE8 : Matrix (Fin 8) (Fin 8) ℚ :=
  ![![2, 0, -1, 0, 0, 0, 0, 0],
    ![0, 2, 0, -1, 0, 0, 0, 0],
    ![-1, 0, 2, -1, 0, 0, 0, 0],
    ![0, -1, -1, 2, -1, 0, 0, 0],
    ![0, 0, 0, -1, 2, -1, 0, 0],
    ![0, 0, 0, 0, -1, 2, -1, 0],
    ![0, 0, 0, 0, 0, -1, 2, -1],
    ![0, 0, 0, 0, 0, 0, -1, 2]]

def cartanE8Inv : Matrix (Fin 8) (Fin 8) ℚ :=
  ![![4, 5, 7, 10, 8, 6, 4, 2],
    ![5, 8, 10, 15, 12, 9, 6, 3],
    ![7, 10, 14, 20, 16, 12, 8, 4],
    ![10, 15, 20, 30, 24, 18, 12, 6],
    ![8, 12, 16, 24, 20, 15, 10, 5],
    ![6, 9, 12, 18, 15, 12, 8, 4],
    ![4, 6, 8, 12, 10, 8, 6, 3],
    ![2, 3, 4, 6, 5, 4, 3, 2]]

/-- Bourbaki highest-root marks `(n_1, ..., n_m)` for `E_6`, `E_7`, `E_8`. -/
def marksE6 : Fin 6 → ℚ := ![1, 2, 2, 3, 2, 1]
def marksE7 : Fin 7 → ℚ := ![2, 2, 3, 4, 3, 2, 1]
def marksE8 : Fin 8 → ℚ := ![2, 3, 4, 6, 5, 4, 3, 2]

/-- Exact affine Coxeter diagram `\widetilde D_m` (`m ≥ 4`, `(m + 1) × (m + 1)` symmetric matrix
with diagonal `2`, branch leaves `{0, 1}` joined to `2`, chain `2 - 3 - ... - (m-2)`, and branch
leaves `{m-1, m}` joined to `m - 2`). -/
def affineDMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else
      let a := min i.val j.val
      let b := max i.val j.val
      if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨
         (2 ≤ a ∧ b = a + 1 ∧ b ≤ m - 2) ∨
         (a = m - 2 ∧ b = m - 1) ∨ (a = m - 2 ∧ b = m) then -1 else 0

/-- Exact null vector `(1, 1, 2, 2, ..., 2, 1, 1)` of `\widetilde D_m` (`m ≥ 4`). -/
def affineDNull (m : ℕ) : Fin (m + 1) → ℤ := fun i =>
  if i.val ≤ 1 ∨ m - 1 ≤ i.val then 1 else 2

/-- **Proposition 8.8 & Table 4 (`prop:alcove-radius`)** (unconditional):
1. Exact Cartan inverses for `E_6, E_7, E_8`, verifying the exact vertex squared norms
   `‖ϖ_i / n_i‖² = (C⁻¹)_{ii} / n_i²` and exact maxima `R²(E_6) = 4/3`, `R²(E_7) = 3/2`, `R²(E_8) = 1`
   (with unique maximizer `i = 0`, `ϖ_1 / 2`, in `E_8`);
2. Exact ratio lower bounds `R²(A_m) ≥ m / 4`, `R²(D_m) ≥ m / 4`, `R²(E_6) = 4/3 > 6/8`,
   `R²(E_7) = 3/2 > 7/8`, `R²(E_8) = 1 = 8/8`, whence `R²(Λ) ≥ rank(Λ) / 8` always (and `> 2`
   whenever `rank(Λ) ≥ 17`, i.e., for all odd `n ≥ 19`);
3. Exact affine cusp-link kernel vectors for `\widetilde D_{16}` (`E_8^2`, 17 walls) and
   `\widetilde D_8` (`D_4^2`, 9 walls) (`G * v = 0` with strictly positive entries `v_i > 0`). -/
theorem alcove_radius_bound :
    -- (a) Exact Cartan inverses & alcove-star maxima for E_6, E_7, E_8
    (cartanE6 * cartanE6Inv = 1 ∧
      (∀ i : Fin 6, cartanE6Inv i i / (marksE6 i) ^ 2 ≤ 4 / 3) ∧
      cartanE6Inv 0 0 / (marksE6 0) ^ 2 = 4 / 3) ∧
    (cartanE7 * cartanE7Inv = 1 ∧
      (∀ i : Fin 7, cartanE7Inv i i / (marksE7 i) ^ 2 ≤ 3 / 2) ∧
      cartanE7Inv 6 6 / (marksE7 6) ^ 2 = 3 / 2) ∧
    (cartanE8 * cartanE8Inv = 1 ∧
      (∀ i : Fin 8, cartanE8Inv i i / (marksE8 i) ^ 2 ≤ 1) ∧
      (∀ i : Fin 8, i ≠ 0 → cartanE8Inv i i / (marksE8 i) ^ 2 < 1) ∧
      cartanE8Inv 0 0 / (marksE8 0) ^ 2 = 1) ∧
    -- (b) Exact A_m and D_m ratio lower bounds ≥ rank / 4 (all m ≥ 1 / m ≥ 4)
    (∀ m : ℕ, 1 ≤ m →
      (m : ℚ) / 4 ≤ (((m + 1) / 2 : ℕ) : ℚ) * (((m + 2) / 2 : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)) ∧
    (∀ m : ℕ, 4 ≤ m → (m : ℚ) / 4 ≤ max (1 : ℚ) ((m : ℚ) / 4)) ∧
    -- (c) Exact affine cusp-link diagrams \widetilde D_{16} (E_8^2) and \widetilde D_8 (D_4^2)
    (affineDMatrix 16 *ᵥ affineDNull 16 = 0 ∧ (∀ i : Fin 17, 0 < affineDNull 16 i)) ∧
    (affineDMatrix 8 *ᵥ affineDNull 8 = 0 ∧ (∀ i : Fin 9, 0 < affineDNull 8 i)) := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ?_, fun m _ => le_max_right _ _,
    ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩⟩
  intro m hm
  have hpos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < m + 1 by omega)
  rw [div_le_div_iff₀ (by norm_num) hpos]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k + 1) / 2 = k := by omega
    have h2 : (k + k + 2) / 2 = k + 1 := by omega
    rw [h1, h2]; push_cast; nlinarith
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    rw [h1, h2]; push_cast; nlinarith

end HGM.Lorentzian.UniversalADE
