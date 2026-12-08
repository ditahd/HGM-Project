import HGM.Dwork.Domination
import HGM.Core.Reversible.ObservationFiniteOrder
import HGM.Core.FreeGroups.PingPongLinear
import HGM.Core.Model.Density
import HGM.Core.Model.OddDensity
import HGM.Core.Model.NoZTwo
import HGM.Core.Model.Signature
import HGM.Core.Model.CompanionThinness
import HGM.Monoid.Main
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Part III, Section 15: Cone Certificates, Theorem G, Theorem F, and Corollary 15.2

Formalizes the main results of Part III (*The Dwork Family*, §15):
- **Exact antiperiod / period** of `X` (odd `N ≥ 3`) and `X^+` (even `N ≥ 4`) on the Dwork grid
- **Corollary 15.1 (`cor:certificates`)**: closed symplectic cone certificates `C_r` (odd `N`) and
  closed separated orthogonal cone certificates `C_r^+` (even `N`), transported to the canonical
  `HGM.Triple` model spaces
- **Split signature `(r + 1, r)` up to sign** for every lifted `AngleConfig r` via exact
  diagonalization of `Q^+` using Lagrange interpolation at `w = 4`
- **Galois-orbit non-integrality** of `q_{N, r}` for `1 ≤ r < R` except `(N, r) = (6, 1)`
- **Direct topological discreteness** of `Γ_{N, r}` in `GL(V)` from the closed cone certificates
- **Theorem G (`thm:family`)**: faithfulness, discreteness, Zariski closure `Sp(Ω)` / `O(Q^+)`,
  and split signature for all `N ≥ 3` and `1 ≤ r ≤ R`
- **Theorem F (`thm:dwork-main`)**: integrality at `r = R` and thinness of the Dwork monodromy group
  `Γ_N` for all `N ≥ 5`
- **Corollary 15.2 (`cor:higher-lifts`)**: Zariski density and thinness of `Γ_d(1, q_N)` for all
  `N ≥ 5` and `d ≥ N - 1`
-/

noncomputable section

open scoped BigOperators
open Real Polynomial HGM.ConeSystems HGM.ObservationCones HGM.PingPong

namespace HGM.Dwork

/-! ### 1. Exact least antiperiod (odd `N`) and least period (even `N`) -/

theorem dwork_Uk_odd_N_zero {N r : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    (dworkConfig N r hN hr1 hrR).Uk N = 0 := by
  have h := dwork_Uk_odd_symm hN hodd hr1 hrR 0
  simpa [(dworkConfig N r hN hr1 hrR).Uk_zero] using h

theorem dwork_XEquiv_odd_antiperiod {N r : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    (dworkConfig N r hN hr1 hrR).XEquiv.toLinearMap ^ N = -LinearMap.id := by
  let C := dworkConfig N r hN hr1 hrR
  have hpow : ∀ (k : ℕ) (v : (Fin r → ℝ) × (Fin r → ℝ)),
      (C.XEquiv.toLinearMap ^ k) v = (C.XEquiv ^ k) v := by
    intro k; induction k with
    | zero => intro v; rfl
    | succ j ih =>
      intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ih]; rfl
  have hUN : C.Uk N = 0 := dwork_Uk_odd_N_zero hN hodd hr1 hrR
  have hUNm1 : C.Uk ((N : ℤ) - 1) = C.oneA := by
    rw [dwork_Uk_odd_symm hN hodd hr1 hrR 1, C.Uk_one]
  have hUNp1 : C.Uk ((N : ℤ) + 1) = -C.oneA := by
    have h1 := dwork_Uk_odd_symm hN hodd hr1 hrR (-1)
    have hidx : (N : ℤ) - (-1) = (N : ℤ) + 1 := by ring
    rw [hidx] at h1
    rw [h1]
    ext i
    unfold AngleConfig.Uk AngleConfig.oneA
    have hsin : sin ((dworkConfig N r hN hr1 hrR).θ i) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (C.bounds i).1 (C.bounds i).2).ne'
    simp [sin_neg, hsin]
  have hDNm1 : C.Dk ((N : ℤ) - 1) = C.oneA := by
    ext i; unfold AngleConfig.Dk
    have h1 : ((N : ℤ) - 1) + 1 = (N : ℤ) := by ring
    rw [h1, congrFun hUNm1 i, congrFun hUN i]; simp [AngleConfig.oneA]
  have hDN : C.Dk N = -C.oneA := by
    ext i; unfold AngleConfig.Dk
    rw [congrFun hUN i, congrFun hUNp1 i]; simp [AngleConfig.oneA]
  apply LinearMap.ext; intro v
  rw [hpow, C.XEquiv_pow_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [congrFun hDNm1 i, congrFun hUN i, AngleConfig.oneA]
  · simp [congrFun hUN i, congrFun hDN i, AngleConfig.oneA]

theorem dwork_XEquiv_odd_least_antiperiod {N r : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    ∀ k : ℕ, 0 < k → (dworkConfig N r hN hr1 hrR).XEquiv.toLinearMap ^ k = -LinearMap.id → N ≤ k := by
  intro k hk0 hk
  by_contra hlt
  push_neg at hlt
  let C := dworkConfig N r hN hr1 hrR
  have hpow : ∀ (m : ℕ) (v : (Fin r → ℝ) × (Fin r → ℝ)),
      (C.XEquiv.toLinearMap ^ m) v = (C.XEquiv ^ m) v := by
    intro m; induction m with
    | zero => intro v; rfl
    | succ j ih =>
      intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ih]; rfl
  have hv := congrArg (fun L => (L (0, C.oneA)).1 ⟨0, hr1⟩) hk
  dsimp only at hv
  rw [hpow, C.XEquiv_pow_apply] at hv
  simp only [LinearMap.neg_apply, LinearMap.id_apply, Prod.fst_neg, Pi.neg_apply, Pi.zero_apply,
    neg_zero, mul_zero, AngleConfig.oneA, mul_one, zero_sub, neg_eq_zero] at hv
  -- At i = 0, θ_0 = π / N, so Uk k 0 = sin(k π / N) / sin(π / N) > 0 since 0 < k < N!
  have hθ0 : C.θ ⟨0, hr1⟩ = π / (N : ℝ) := by
    change dworkAngle N 0 = π / (N : ℝ)
    have heps : dworkEps N = 0 := by unfold dworkEps; rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
    simp [dworkAngle, heps]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hUk_pos : 0 < C.Uk k ⟨0, hr1⟩ := by
    unfold AngleConfig.Uk
    rw [hθ0, Int.cast_natCast]
    refine div_pos (sin_pos_of_pos_of_lt_pi ?_ ?_) (sin_pos_of_pos_of_lt_pi (div_pos pi_pos hNpos) ?_)
    · exact mul_pos (by exact_mod_cast hk0) (div_pos pi_pos hNpos)
    · rw [← mul_div_assoc, div_lt_iff₀ hNpos]
      have : (k : ℝ) < (N : ℝ) := by exact_mod_cast hlt
      nlinarith [pi_pos]
    · rw [div_lt_iff₀ hNpos]; nlinarith [pi_pos, show (1 : ℝ) < (N : ℝ) by exact_mod_cast (by omega : 1 < N)]
  have hw0 := C.w_pos ⟨0, hr1⟩
  nlinarith

theorem dwork_Vk_even_N_zero {N r : ℕ} (hN : 3 ≤ N) (hev : Even N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    (dworkConfig N r hN hr1 hrR).Vk N = 0 := by
  have heps : dworkEps N = 1 := by unfold dworkEps; rw [if_pos hev]
  ext k
  unfold AngleConfig.Vk dworkConfig dworkAngle
  dsimp only
  rw [heps]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have harg : (N : ℝ) * (((2 * k.val + 1 + 1 : ℕ) : ℝ) * π / (N : ℝ) / 2) =
      ((k.val + 1 : ℕ) : ℝ) * π := by
    push_cast; field_simp [hNne]; ring
  rw [Int.cast_natCast, harg, sin_nat_mul_pi, zero_div]; rfl

theorem dwork_XPlusEquiv_even_period {N r : ℕ} (hN : 3 ≤ N) (hev : Even N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    (dworkConfig N r hN hr1 hrR).XPlusEquiv.toLinearMap ^ N = LinearMap.id := by
  let C := dworkConfig N r hN hr1 hrR
  have heps : dworkEps N = 1 := by unfold dworkEps; rw [if_pos hev]
  have hpow : ∀ (k : ℕ) (p : C.VPlus),
      ((C.XPlusEquiv.toLinearMap ^ k) p).val = (C.XPlusAmb ^ k) p.val := by
    intro k; induction k with
    | zero => intro p; rfl
    | succ j ih =>
      intro p
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change C.XPlusAmb ((C.XPlusEquiv.toLinearMap ^ j) p).val = _
      rw [ih]
  have hVN : C.Vk N = 0 := dwork_Vk_even_N_zero hN hev hr1 hrR
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hVp1 : ∀ i : Fin r, C.Vk ((N : ℤ) + 1) i = (-1 : ℝ) ^ (i.val + 1) := by
    intro i
    unfold AngleConfig.Vk
    have hsin : sin (C.θ i / 2) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by linarith [(C.bounds i).1])
        (by linarith [(C.bounds i).2, pi_pos])).ne'
    have hθ : C.θ i / 2 = ((i.val + 1 : ℕ) : ℝ) * π / (N : ℝ) := by
      change ((2 * i.val + 1 + dworkEps N : ℕ) : ℝ) * π / (N : ℝ) / 2 = _
      rw [heps]; push_cast; field_simp [hNne]; ring
    have harg : (((N : ℤ) + 1 : ℤ) : ℝ) * (C.θ i / 2) =
        ((i.val + 1 : ℕ) : ℝ) * π + C.θ i / 2 := by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one, add_mul, one_mul]
      congr 1; rw [hθ]; field_simp [hNne]
    rw [harg, sin_add, sin_nat_mul_pi, cos_nat_mul_pi]
    simp [mul_div_cancel_right₀ _ hsin]
  have hVm1 : ∀ i : Fin r, C.Vk ((N : ℤ) - 1) i = -((-1 : ℝ) ^ (i.val + 1)) := by
    intro i
    unfold AngleConfig.Vk
    have hsin : sin (C.θ i / 2) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by linarith [(C.bounds i).1])
        (by linarith [(C.bounds i).2, pi_pos])).ne'
    have hθ : C.θ i / 2 = ((i.val + 1 : ℕ) : ℝ) * π / (N : ℝ) := by
      change ((2 * i.val + 1 + dworkEps N : ℕ) : ℝ) * π / (N : ℝ) / 2 = _
      rw [heps]; push_cast; field_simp [hNne]; ring
    have harg : (((N : ℤ) - 1 : ℤ) : ℝ) * (C.θ i / 2) =
        ((i.val + 1 : ℕ) : ℝ) * π - C.θ i / 2 := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_mul, one_mul]
      congr 1; rw [hθ]; field_simp [hNne]
    rw [harg, sin_sub, sin_nat_mul_pi, cos_nat_mul_pi]
    simp [neg_div, mul_div_cancel_right₀ _ hsin]
  apply LinearMap.ext; intro p
  apply Subtype.ext
  rw [hpow, C.XPlusAmb_pow_eq_congSigma N]
  have hsq : ∀ i : Fin r, ((-1 : ℝ) ^ (i.val + 1)) ^ 2 = 1 := fun i => by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · simp only [AngleConfig.congSigma, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      Pi.neg_apply, Pi.zero_apply, congrFun hVN i, hVp1 i, hVm1 i, neg_neg, mul_zero, zero_mul,
      add_zero]
    have h1 := hsq i; linear_combination p.val.1 i * h1
  · simp only [AngleConfig.congSigma, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      Pi.neg_apply, Pi.zero_apply, congrFun hVN i, hVp1 i, mul_zero, zero_div, zero_mul,
      add_zero, zero_pow two_ne_zero]
    have h1 := hsq i; linear_combination p.val.2.1 i * h1
  · simp only [AngleConfig.congSigma, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      Pi.neg_apply, Pi.zero_apply, congrFun hVN i, hVm1 i, neg_neg, mul_zero, zero_div,
      zero_mul, add_zero, zero_add, neg_zero, zero_pow two_ne_zero]
    have h1 := hsq i; linear_combination p.val.2.2 i * h1

theorem dwork_XPlusEquiv_even_least_period {N r : ℕ} (hN : 3 ≤ N) (hev : Even N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    ∀ k : ℕ, 0 < k → (dworkConfig N r hN hr1 hrR).XPlusEquiv.toLinearMap ^ k = LinearMap.id → N ≤ k := by
  intro k hk0 hk
  by_contra hlt
  push_neg at hlt
  let C := dworkConfig N r hN hr1 hrR
  have heps : dworkEps N = 1 := by unfold dworkEps; rw [if_pos hev]
  have hpow : ∀ (m : ℕ) (p : C.VPlus),
      ((C.XPlusEquiv.toLinearMap ^ m) p).val = (C.XPlusAmb ^ m) p.val := by
    intro m; induction m with
    | zero => intro p; rfl
    | succ j ih =>
      intro p; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      change C.XPlusAmb ((C.XPlusEquiv.toLinearMap ^ j) p).val = _; rw [ih]
  -- Evaluate at p = e^+ = (0, 1, 1): x-coordinate of (X^+)^k e^+ is
  --   τ_i * (V_{k+1} * (-V_k) + V_k * (-V_{k-1})) = -τ_i * V_k * (V_{k+1} + V_{k-1}) = -τ_i^2 * V_k^2!
  have hp := congrArg (fun L => (L C.ePlus).val.1 ⟨0, hr1⟩) hk
  dsimp only at hp
  rw [hpow, C.XPlusAmb_pow_eq_congSigma k] at hp
  simp only [AngleConfig.congSigma, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
    AngleConfig.ePlus, AngleConfig.oneA, Pi.zero_apply, Pi.neg_apply, mul_zero, zero_add,
    mul_one] at hp
  have hrec := C.Vk_recurrence k ⟨0, hr1⟩
  have hcomb : C.tau ⟨0, hr1⟩ * C.Vk ((k : ℤ) + 1) ⟨0, hr1⟩ * -C.Vk k ⟨0, hr1⟩ +
      C.tau ⟨0, hr1⟩ * C.Vk k ⟨0, hr1⟩ * -C.Vk ((k : ℤ) - 1) ⟨0, hr1⟩ =
      -(C.tau ⟨0, hr1⟩ ^ 2 * C.Vk k ⟨0, hr1⟩ ^ 2) := by
    linear_combination -C.tau ⟨0, hr1⟩ * C.Vk k ⟨0, hr1⟩ * hrec
  rw [hcomb] at hp
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hθ0 : C.θ ⟨0, hr1⟩ / 2 = π / (N : ℝ) := by
    change ((2 * 0 + 1 + dworkEps N : ℕ) : ℝ) * π / (N : ℝ) / 2 = π / (N : ℝ)
    rw [heps]; push_cast; field_simp [hNpos.ne']
  have hVk_pos : 0 < C.Vk k ⟨0, hr1⟩ := by
    unfold AngleConfig.Vk
    rw [hθ0, Int.cast_natCast]
    refine div_pos (sin_pos_of_pos_of_lt_pi ?_ ?_) (sin_pos_of_pos_of_lt_pi (div_pos pi_pos hNpos) ?_)
    · exact mul_pos (by exact_mod_cast hk0) (div_pos pi_pos hNpos)
    · rw [← mul_div_assoc, div_lt_iff₀ hNpos]
      have : (k : ℝ) < (N : ℝ) := by exact_mod_cast hlt
      nlinarith [pi_pos]
    · rw [div_lt_iff₀ hNpos]; nlinarith [pi_pos, show (1 : ℝ) < (N : ℝ) by exact_mod_cast (by omega : 1 < N)]
  have htau := C.tau_pos ⟨0, hr1⟩
  nlinarith [sq_pos_of_pos htau, sq_pos_of_pos hVk_pos]

/-! ### 2. Corollary 15.1 (`cor:certificates`): Cone certificates on the Dwork grid -/

/-- `SystemHom` wrapper for `AngleConfig.realizationEquiv`. -/
def AngleConfig.realizationHom {r : ℕ} (C : AngleConfig r) :
    SystemHom C.lagrangianSystem C.baseTriple.system where
  toLinearMap := C.realizationEquiv.toLinearMap
  map_X := C.realizationEquiv_X
  map_E := C.realizationEquiv_E
  map_e := C.realizationEquiv_e
  pull_c := C.realizationEquiv_c

/-- `SystemHom` wrapper for `AngleConfig.liftRealizationEquiv`. -/
def AngleConfig.liftRealizationHom {r : ℕ} (C : AngleConfig r) :
    SystemHom C.liftSystem C.baseTriple.lift.system where
  toLinearMap := C.liftRealizationEquiv.toLinearMap
  map_X := HGM.Realization.equivOfFinrankEq_X _ _ _ _ _ _ _
  map_E := HGM.Realization.equivOfFinrankEq_E _ _ _ _ _ _ _
  map_e := HGM.Realization.equivOfFinrankEq_e _ _ _ _ _ _ _
  pull_c := HGM.Realization.equivOfFinrankEq_c _ _ _ _ _ _ _

/-- **Corollary 15.1(a) (`cor:certificates`)** on `A × A`: closed symplectic finite-order cone
certificate of least antiperiod `N` for odd `N ≥ 3` and `1 ≤ r ≤ R`. -/
def dworkSympCert {N r : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    EvenFiniteOrder (dworkConfig N r hN hr1 hrR).lagrangianSystem.X.toLinearMap
      (dworkConfig N r hN hr1 hrR).lagrangianSystem.U.toLinearMap
      (dworkConfig N r hN hr1 hrR).lagrangianSystem.E.toLinearMap
      (dworkConfig N r hN hr1 hrR).lagrangianSystem.e
      (dworkConfig N r hN hr1 hrR).lagrangianSystem.c
      (dworkConfig N r hN hr1 hrR).lagrangianSystem.h
      (dworkConfig N r hN hr1 hrR).lagrangianSystem.φ N :=
  (dworkKernelConeData N r hN hr1 hrR).sympCert (by omega)
    (dwork_XEquiv_odd_antiperiod hN hodd hr1 hrR)
    (dwork_XEquiv_odd_least_antiperiod hN hodd hr1 hrR)
    (fun _ hj => dwork_Uk_mem_Kmul_odd hN hodd hr1 hrR hj)

/-- **Corollary 15.1(a) (`cor:certificates`)** transported to the canonical `HGM.Triple` model space. -/
def dworkModelEvenFiniteOrder {N r : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    (dworkConfig N r hN hr1 hrR).baseTriple.EvenPhasedSystem N :=
  (dworkConfig N r hN hr1 hrR).realizationHom.evenPhasedMap
    (dworkConfig N r hN hr1 hrR).realizationEquiv.bijective
    (dworkConfig N r hN hr1 hrR).realizationEquiv.toLinearMap.continuous_of_finiteDimensional
    (LinearEquiv.ofBijective _ (dworkConfig N r hN hr1 hrR).realizationEquiv.bijective).symm.toLinearMap.continuous_of_finiteDimensional
    (dworkSympCert hN hodd hr1 hrR)

/-- **Corollary 15.1(b) (`cor:certificates`)** on `V^+`: closed separated orthogonal finite-order
cone certificate of least period `N` for even `N ≥ 4` and `1 ≤ r ≤ R`. -/
def dworkOrthCert {N r : ℕ} (hN : 3 ≤ N) (hev : Even N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    OddFiniteOrder (dworkConfig N r hN hr1 hrR).liftSystem.X.toLinearMap
      (dworkConfig N r hN hr1 hrR).liftSystem.U.toLinearMap
      (dworkConfig N r hN hr1 hrR).liftSystem.E.toLinearMap
      (dworkConfig N r hN hr1 hrR).liftSystem.e
      (dworkConfig N r hN hr1 hrR).liftSystem.c
      (dworkConfig N r hN hr1 hrR).liftSystem.h (2 * r + 1) N :=
  (dworkKernelConeData N r hN hr1 hrR).orthCert (by omega)
    (dwork_XPlusEquiv_even_period hN hev hr1 hrR)
    (dwork_XPlusEquiv_even_least_period hN hev hr1 hrR)
    (fun _ hj => dwork_Uk_mem_Kmul_half hN hr1 hrR hj)

theorem dworkOrthCert_separated {N r : ℕ} (hN : 3 ≤ N) (hev : Even N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    (dworkOrthCert hN hev hr1 hrR).Separated :=
  (dworkKernelConeData N r hN hr1 hrR).orthCert_separated (by omega)
    (dwork_XPlusEquiv_even_period hN hev hr1 hrR)
    (dwork_XPlusEquiv_even_least_period hN hev hr1 hrR)
    (fun _ hj => dwork_Uk_mem_Kmul_half hN hr1 hrR hj)

/-- **Corollary 15.1(b) (`cor:certificates`)** transported to the canonical lifted `HGM.Triple` model. -/
def dworkModelOddFiniteOrder {N r : ℕ} (hN : 3 ≤ N) (hev : Even N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    (dworkConfig N r hN hr1 hrR).baseTriple.lift.OddPhasedSystem N :=
  (dworkConfig N r hN hr1 hrR).liftRealizationHom.oddPhasedMap
    (dworkConfig N r hN hr1 hrR).liftRealizationEquiv.bijective
    (dworkConfig N r hN hr1 hrR).liftRealizationEquiv.toLinearMap.continuous_of_finiteDimensional
    (LinearEquiv.ofBijective _ (dworkConfig N r hN hr1 hrR).liftRealizationEquiv.bijective).symm.toLinearMap.continuous_of_finiteDimensional
    (dworkOrthCert hN hev hr1 hrR)

theorem dworkModelOddFiniteOrder_separated {N r : ℕ} (hN : 3 ≤ N) (hev : Even N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    (dworkModelOddFiniteOrder hN hev hr1 hrR).Separated :=
  (dworkConfig N r hN hr1 hrR).liftRealizationHom.oddPhasedMap_separated
    (dworkConfig N r hN hr1 hrR).liftRealizationEquiv.bijective
    (dworkConfig N r hN hr1 hrR).liftRealizationEquiv.toLinearMap.continuous_of_finiteDimensional
    (LinearEquiv.ofBijective _ (dworkConfig N r hN hr1 hrR).liftRealizationEquiv.bijective).symm.toLinearMap.continuous_of_finiteDimensional
    (dworkOrthCert hN hev hr1 hrR)
    (dworkOrthCert_separated hN hev hr1 hrR)

/-! ### 3. Trace difference `δ` and Zariski density -/

theorem AngleConfig.baseTriple_traceDifference {r : ℕ} (C : AngleConfig r) :
    C.baseTriple.traceDifference = C.lambdaTheta C.w := by
  rw [← C.baseTriple.system_delta]
  change C.baseTriple.system.c (C.baseTriple.system.X C.baseTriple.system.e) + 1 = _
  rw [← C.realizationHom.map_e, ← C.realizationHom.map_X, C.realizationHom.pull_c]
  change C.lambdaTheta (0 + C.mulW C.oneA - C.oneA) + 1 = C.lambdaTheta C.w
  have h1 : (0 + C.mulW C.oneA - C.oneA : Fin r → ℝ) = C.w - C.oneA := by
    ext i; simp [AngleConfig.mulW, AngleConfig.oneA]
  rw [h1, map_sub, C.lambdaTheta_one]; ring

theorem AngleConfig.lift_traceDifference {r : ℕ} (C : AngleConfig r) :
    C.baseTriple.lift.traceDifference = 2 + C.lambdaTheta C.w := by
  rw [← C.baseTriple.lift.system_delta]
  change C.baseTriple.lift.system.c (C.baseTriple.lift.system.X C.baseTriple.lift.system.e) + 1 = _
  rw [← C.liftRealizationHom.map_e, ← C.liftRealizationHom.map_X, C.liftRealizationHom.pull_c]
  change C.lambdaTheta (fun i => 2 * (0 : ℝ) + C.w i * C.oneA i + C.oneA i) + 1 = 2 + C.lambdaTheta C.w
  have h1 : (fun i => 2 * (0 : ℝ) + C.w i * C.oneA i + C.oneA i) = C.w + C.oneA := by
    ext i; simp [AngleConfig.oneA]
  rw [h1, map_add, C.lambdaTheta_one]; ring

theorem AngleConfig.baseTriple_zariski_dense {r : ℕ} (C : AngleConfig r) :
    HGM.Zariski.linearClosure C.baseTriple.modelComplexBasis C.baseTriple.complexGeneratedGroup =
      HGM.SymplecticGeneration.symplecticGroup C.baseTriple.complexOmega := by
  apply C.baseTriple.model_density_even ⟨r, by change 2 * r = r + r; omega⟩
  rw [C.baseTriple_traceDifference]
  exact C.lambdaTheta_w_pos.ne'

theorem AngleConfig.lift_zariski_dense {r : ℕ} (C : AngleConfig r) :
    HGM.Zariski.linearClosure C.baseTriple.lift.modelComplexBasis
        C.baseTriple.lift.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup C.baseTriple.lift.complexQ := by
  apply C.baseTriple.lift.model_density_odd_Q ⟨r, rfl⟩
  rw [C.lift_traceDifference, abs_of_pos (by linarith [C.lambdaTheta_w_pos])]
  linarith [C.lambdaTheta_w_pos]

/-! ### 4. Split signature `(r + 1, r)` up to sign for every lifted `AngleConfig r` -/

theorem AngleConfig.lambdaTheta_inv_four_sub_w {r : ℕ} (C : AngleConfig r) :
    C.lambdaTheta (fun i => (4 - C.w i)⁻¹) =
      4 ^ (r - 1) / ∏ j : Fin r, (4 - C.w j) := by
  have hprod_pos : 0 < ∏ j : Fin r, (4 - C.w j) :=
    Finset.prod_pos fun j _ => by linarith [C.w_lt_four j]
  have hdeg : (X ^ (r - 1) : ℝ[X]).degree < (Finset.univ : Finset (Fin r)).card := by
    rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_X_pow]
    exact_mod_cast (show r - 1 < r by have := C.hr; omega)
  have hlag := congrArg (Polynomial.eval (4 : ℝ)) (C.lagrange_sum_basis Finset.univ (X ^ (r - 1)) hdeg)
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at hlag
  rw [eq_div_iff hprod_pos.ne']
  rw [← hlag]
  change (∑ k : Fin r, C.weight k * (4 - C.w k)⁻¹) * (∏ j : Fin r, (4 - C.w j)) = _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  unfold AngleConfig.weight AngleConfig.subWeight Lagrange.basis Lagrange.basisDivisor
  rw [if_pos (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, Polynomial.eval_prod]
  have hsplit : (∏ j : Fin r, (4 - C.w j)) = (4 - C.w k) * ∏ j ∈ Finset.univ.erase k, (4 - C.w j) :=
    (Finset.mul_prod_erase Finset.univ (fun j => 4 - C.w j) (Finset.mem_univ k)).symm
  have h4ne : 4 - C.w k ≠ 0 := by linarith [C.w_lt_four k]
  have hden_ne : (∏ j ∈ Finset.univ.erase k, (C.w k - C.w j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
      (Finset.mem_erase.mp hj).1 (C.w_injective h).symm
  have hfac : (∏ j ∈ Finset.univ.erase k, Polynomial.eval 4 (Polynomial.C ((C.w k - C.w j)⁻¹) *
      (X - Polynomial.C (C.w j)))) =
      (∏ j ∈ Finset.univ.erase k, (4 - C.w j)) / (∏ j ∈ Finset.univ.erase k, (C.w k - C.w j)) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_inv_mul]
  rw [hfac, hsplit]
  field_simp [h4ne, hden_ne]

theorem AngleConfig.QPlus_symm {r : ℕ} (C : AngleConfig r) (p q : C.VPlus) :
    C.QPlus p q = C.QPlus q p := by
  change C.lambdaTheta _ = C.lambdaTheta _
  congr 1; ext i; ring

theorem AngleConfig.QPlus_XPlus {r : ℕ} (C : AngleConfig r) (p q : C.VPlus) :
    C.QPlus (C.XPlusEquiv p) (C.XPlusEquiv q) = C.QPlus p q := by
  change C.lambdaTheta _ = C.lambdaTheta _
  congr 1; ext i
  simp only [AngleConfig.XPlusEquiv, AngleConfig.XPlusAmb, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  have hw := (C.w_pos i).ne'
  field_simp [hw]; ring

theorem AngleConfig.QPlus_ePlus_left {r : ℕ} (C : AngleConfig r) (p : C.VPlus) :
    C.QPlus C.ePlus p = -C.liftSystem.φ p := by
  change C.lambdaTheta (fun i => C.oneA i * p.val.2.2 i + C.oneA i * p.val.2.1 i - 2 * 0 * p.val.1 i / C.w i) =
    -(-(C.lambdaTheta p.val.2.1 + C.lambdaTheta p.val.2.2))
  have h1 : (fun i => C.oneA i * p.val.2.2 i + C.oneA i * p.val.2.1 i - 2 * 0 * p.val.1 i / C.w i) =
      p.val.2.1 + p.val.2.2 := by ext i; simp [AngleConfig.oneA]; ring
  rw [h1, map_add]; ring

/-- `liftRealizationEquiv` is an exact isometry `(V^+, QPlus) ≃ (ModelSpace, orthogonalForm)`! -/
theorem AngleConfig.QPlus_eq_orthogonalForm {r : ℕ} (C : AngleConfig r) (p q : C.VPlus) :
    C.QPlus p q = C.baseTriple.lift.orthogonalForm (C.liftRealizationEquiv p) (C.liftRealizationEquiv q) := by
  let T := C.baseTriple.lift
  let e := C.liftRealizationEquiv
  have hX_inv : ∀ u v : C.VPlus,
      T.orthogonalForm (e (C.XPlusEquiv u)) (e (C.XPlusEquiv v)) = T.orthogonalForm (e u) (e v) := by
    intro u v
    have h1 : e (C.XPlusEquiv u) = T.system.X (e u) := C.liftRealizationHom.map_X u
    have h2 : e (C.XPlusEquiv v) = T.system.X (e v) := C.liftRealizationHom.map_X v
    rw [h1, h2]
    change -T.omegaForm (T.system.X (e u)) (T.system.X (e v)) = -T.omegaForm (e u) (e v)
    have hB : T.system.X (e u) = -T.system.B (e u) := by
      change T.system.X (e u) = -(-T.system.X (e u)); simp
    have hB2 : T.system.X (e v) = -T.system.B (e v) := by
      change T.system.X (e v) = -(-T.system.X (e v)); simp
    rw [hB, hB2, LinearMap.map_neg₂, map_neg, neg_neg, T.omegaForm_B]
  have hX_pow_inv : ∀ (k : ℕ) (u v : C.VPlus),
      C.QPlus ((C.XPlusEquiv ^ k) u) ((C.XPlusEquiv ^ k) v) = C.QPlus u v ∧
      T.orthogonalForm (e ((C.XPlusEquiv ^ k) u)) (e ((C.XPlusEquiv ^ k) v)) =
        T.orthogonalForm (e u) (e v) := by
    intro k; induction k with
    | zero => intro u v; exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro u v
      rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply]
      exact ⟨(C.QPlus_XPlus _ _).trans (ih u v).1, (hX_inv _ _).trans (ih u v).2⟩
  have he_left : ∀ v : C.VPlus, C.QPlus C.ePlus v = T.orthogonalForm (e C.ePlus) (e v) := by
    intro v
    rw [C.QPlus_ePlus_left]
    have hme : e C.ePlus = T.e := C.liftRealizationHom.map_e
    rw [hme, T.orthogonalForm_e_left]
    rw [← C.liftRealizationHom.pull_phi v]
    change -T.system.φ (e v) = T.system.μ (e v)
    simp [HGM.RankOneSystem.φ_apply, HGM.RankOneSystem.μ_apply]
  -- Both forms agree on `(X^+)^k e^+` for all `k : ℕ`, and `{ (X^+)^k e^+ }` spans `V^+`!
  have hX_e_left : ∀ (k : ℕ) (v : C.VPlus),
      C.QPlus ((C.XPlusEquiv ^ k) C.ePlus) v = T.orthogonalForm (e ((C.XPlusEquiv ^ k) C.ePlus)) (e v) := by
    intro k v
    have hv : v = (C.XPlusEquiv ^ k) ((C.XPlusEquiv ^ k).symm v) := by simp
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    rw [(hX_pow_inv k C.ePlus _).1, (hX_pow_inv k C.ePlus _).2]
    exact he_left _
  let M : Submodule ℝ C.VPlus :=
    { carrier := {u : C.VPlus | ∀ v : C.VPlus, C.QPlus u v = T.orthogonalForm (e u) (e v)}
      zero_mem' := fun v => by simp
      add_mem' := fun hu₁ hu₂ v => by simp [map_add, hu₁ v, hu₂ v]
      smul_mem' := fun a u hu v => by simp [map_smul, hu v] }
  have hM_top : M = ⊤ := by
    have hcyc : Submodule.span ℝ (Set.range fun k : ℕ => (T.system.B.toLinearMap ^ k) T.e) = ⊤ :=
      T.model_cyclic_A_B.2
    rw [eq_top_iff]
    intro u _
    have hu_mem : e u ∈ Submodule.span ℝ (Set.range fun k : ℕ => (T.system.B.toLinearMap ^ k) T.e) := by
      rw [hcyc]; trivial
    have hres : e.symm (e u) ∈ M := by
      refine Submodule.span_induction (p := fun w _ => e.symm w ∈ M) ?_ ?_ ?_ ?_ hu_mem
      · rintro _ ⟨k, rfl⟩
        have hBk : (T.system.B.toLinearMap ^ k) T.e = (-1 : ℝ) ^ k • e ((C.XPlusEquiv ^ k) C.ePlus) := by
          induction k with
          | zero =>
            have hme : e C.ePlus = T.e := C.liftRealizationHom.map_e
            simp [hme]
          | succ k ih =>
            rw [pow_succ', Module.End.mul_apply, ih, map_smul, pow_succ' C.XPlusEquiv, LinearEquiv.mul_apply]
            have hmx : e (C.XPlusEquiv ((C.XPlusEquiv ^ k) C.ePlus)) =
                T.system.X (e ((C.XPlusEquiv ^ k) C.ePlus)) := C.liftRealizationHom.map_X _
            rw [hmx, pow_succ', mul_smul]
            change (-1 : ℝ) ^ k • (-T.system.X _) = (-1 : ℝ) • ((-1 : ℝ) ^ k • T.system.X _)
            rw [neg_one_smul, smul_neg]
        change e.symm ((T.system.B.toLinearMap ^ k) T.e) ∈ M
        rw [hBk, map_smul, LinearEquiv.symm_apply_apply]
        exact M.smul_mem _ (hX_e_left k)
      · change e.symm 0 ∈ M; rw [map_zero]; exact M.zero_mem
      · intro x y _ _ hx hy; change e.symm (x + y) ∈ M; rw [map_add]; exact M.add_mem hx hy
      · intro a x _ hx; change e.symm (a • x) ∈ M; rw [map_smul]; exact M.smul_mem a hx
    simpa using hres
  have hp : p ∈ M := by rw [hM_top]; trivial
  exact hp q

/-- **Split signature `(r + 1, r)` up to sign** on `C.baseTriple.lift.signatureForm` for every
`AngleConfig r` (`r ≥ 1`), proved by explicit diagonalization of `Q^+` in `(z, x', u)` coordinates! -/
theorem AngleConfig.lift_split_signature {r : ℕ} (C : AngleConfig r) :
    (HGM.SignatureInertia.positiveIndex C.baseTriple.lift.signatureForm = r + 1 ∧
      HGM.SignatureInertia.negativeIndex C.baseTriple.lift.signatureForm = r) ∨
    (HGM.SignatureInertia.positiveIndex C.baseTriple.lift.signatureForm = r ∧
      HGM.SignatureInertia.negativeIndex C.baseTriple.lift.signatureForm = r + 1) := by
  let T := C.baseTriple.lift
  let c : Fin r → ℝ := fun i => (4 - C.w i) / (4 * C.w i)
  have hc_pos : ∀ i, 0 < c i := fun i => div_pos (by linarith [C.w_lt_four i]) (by linarith [C.w_pos i])
  -- Explicit orthogonal linear equivalence (Unit ⊕ Fin r ⊕ Fin r → ℝ) ≃ₗ[ℝ] V^+!
  -- Coordinates (z, x', u) map to:
  --   x_i = x'_i - z / (2 c_i),
  --   κ_i = z - x_i / 2 + u_i / 2,
  --   κ'_i = z - x_i / 2 - u_i / 2.
  let ι := Unit ⊕ (Fin r ⊕ Fin r)
  let Φ : (ι → ℝ) ≃ₗ[ℝ] C.VPlus :=
    { toFun := fun f =>
        let z := f (Sum.inl ())
        let x : Fin r → ℝ := fun i => f (Sum.inr (Sum.inl i)) - z / (2 * c i)
        let u : Fin r → ℝ := fun i => f (Sum.inr (Sum.inr i))
        ⟨(x, fun i => z - x i / 2 + u i / 2, fun i => z - x i / 2 - u i / 2),
          ⟨z, by ext i; simp [AngleConfig.oneA]; ring⟩⟩
      invFun := fun p =>
        let z := C.lambdaTheta (p.val.1 + p.val.2.1 + p.val.2.2) / 2
        Sum.elim (fun _ => z)
          (Sum.elim (fun i => p.val.1 i + z / (2 * c i)) (fun i => p.val.2.1 i - p.val.2.2 i))
      left_inv := fun f => by
        have hsum : (fun i => f (Sum.inr (Sum.inl i)) - f (Sum.inl ()) / (2 * c i)) +
            (fun i => f (Sum.inl ()) - (f (Sum.inr (Sum.inl i)) - f (Sum.inl ()) / (2 * c i)) / 2 +
              f (Sum.inr (Sum.inr i)) / 2) +
            (fun i => f (Sum.inl ()) - (f (Sum.inr (Sum.inl i)) - f (Sum.inl ()) / (2 * c i)) / 2 -
              f (Sum.inr (Sum.inr i)) / 2) = (2 * f (Sum.inl ())) • C.oneA := by
          ext i; simp [AngleConfig.oneA]; ring
        have hz : C.lambdaTheta ((fun i => f (Sum.inr (Sum.inl i)) - f (Sum.inl ()) / (2 * c i)) +
            (fun i => f (Sum.inl ()) - (f (Sum.inr (Sum.inl i)) - f (Sum.inl ()) / (2 * c i)) / 2 +
              f (Sum.inr (Sum.inr i)) / 2) +
            (fun i => f (Sum.inl ()) - (f (Sum.inr (Sum.inl i)) - f (Sum.inl ()) / (2 * c i)) / 2 -
              f (Sum.inr (Sum.inr i)) / 2)) / 2 = f (Sum.inl ()) := by
          rw [hsum, map_smul, C.lambdaTheta_one, smul_eq_mul, mul_one]; ring
        ext t
        rcases t with ⟨⟩ | (i | i)
        · simp only [Sum.elim_inl]; exact hz
        · simp only [Sum.elim_inr, Sum.elim_inl]; rw [hz]; ring
        · simp only [Sum.elim_inr, Sum.elim_inr]; ring
      right_inv := fun p => by
        obtain ⟨z, hz⟩ := p.property
        have hzeq : C.lambdaTheta (p.val.1 + p.val.2.1 + p.val.2.2) / 2 = z := by
          rw [hz, map_smul, C.lambdaTheta_one, smul_eq_mul, mul_one]; ring
        apply Subtype.ext
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
        · simp only [Sum.elim_inl, Sum.elim_inr]; rw [hzeq]; ring
        · simp only [Sum.elim_inl, Sum.elim_inr]; rw [hzeq]
          have hi := congrFun hz i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, AngleConfig.oneA] at hi
          linarith
        · simp only [Sum.elim_inl, Sum.elim_inr]; rw [hzeq]
          have hi := congrFun hz i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, AngleConfig.oneA] at hi
          linarith
      map_add' := fun f g => by apply Subtype.ext; ext i <;> simp <;> ring
      map_smul' := fun a f => by apply Subtype.ext; ext i <;> simp <;> ring }
  -- Diagonal weights W : ι → ℝ!
  let Wz : ℝ := 8 * (4 ^ (r - 1) / ∏ j : Fin r, (4 - C.w j))
  let W : ι → ℝ := Sum.elim (fun _ => Wz)
    (Sum.elim (fun i => -2 * C.weight i * c i) (fun i => -2 * C.weight i / 4))
  -- Exact diagonal formula for QPlus (Φ f) (Φ g)!
  have hQ_diag : ∀ f g : ι → ℝ, C.QPlus (Φ f) (Φ g) = ∑ t : ι, W t * (f t * g t) := by
    intro f g
    have hpt : (fun i =>
        (Φ f).val.2.1 i * (Φ g).val.2.2 i + (Φ f).val.2.2 i * (Φ g).val.2.1 i -
          2 * (Φ f).val.1 i * (Φ g).val.1 i / C.w i) =
        (8 * (f (Sum.inl ()) * g (Sum.inl ()))) • (fun i => (4 - C.w i)⁻¹) +
        (fun i => -2 * c i * (f (Sum.inr (Sum.inl i)) * g (Sum.inr (Sum.inl i))) -
          (1 / 2) * (f (Sum.inr (Sum.inr i)) * g (Sum.inr (Sum.inr i)))) := by
      ext i
      dsimp only [Φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, c, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have hw : C.w i ≠ 0 := (C.w_pos i).ne'
      have h4w : 4 - C.w i ≠ 0 := by linarith [C.w_lt_four i]
      field_simp [hw, h4w]; ring
    change C.lambdaTheta _ = _
    rw [hpt, map_add, map_smul, smul_eq_mul, C.lambdaTheta_inv_four_sub_w]
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
    change 8 * (f (Sum.inl ()) * g (Sum.inl ())) * (4 ^ (r - 1) / ∏ j : Fin r, (4 - C.w j)) +
        ∑ i : Fin r, C.weight i * (-2 * c i * (f (Sum.inr (Sum.inl i)) * g (Sum.inr (Sum.inl i))) -
          1 / 2 * (f (Sum.inr (Sum.inr i)) * g (Sum.inr (Sum.inr i)))) =
        Wz * (f (Sum.inl ()) * g (Sum.inl ())) +
        ((∑ i : Fin r, -2 * C.weight i * c i * (f (Sum.inr (Sum.inl i)) * g (Sum.inr (Sum.inl i)))) +
          ∑ i : Fin r, -2 * C.weight i / 4 * (f (Sum.inr (Sum.inr i)) * g (Sum.inr (Sum.inr i))))
    rw [← Finset.sum_add_distrib]
    have hsum_eq : (∑ i : Fin r, C.weight i * (-2 * c i * (f (Sum.inr (Sum.inl i)) * g (Sum.inr (Sum.inl i))) -
        1 / 2 * (f (Sum.inr (Sum.inr i)) * g (Sum.inr (Sum.inr i))))) =
        ∑ i : Fin r, (-2 * C.weight i * c i * (f (Sum.inr (Sum.inl i)) * g (Sum.inr (Sum.inl i))) +
          -2 * C.weight i / 4 * (f (Sum.inr (Sum.inr i)) * g (Sum.inr (Sum.inr i)))) := by
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsum_eq]; dsimp only [Wz]; ring
  -- Transport real basis {Φ (Pi.single t 1)} to a complex basis `b` of `T.SignatureSpace`!
  let rEq : (ι → ℝ) ≃ₗ[ℝ] (Fin T.d → ℝ) :=
    (Φ.trans C.liftRealizationEquiv).trans T.modelBasis.equivFun
  let M : Matrix (Fin T.d) ι ℝ := LinearMap.toMatrix' rEq.toLinearMap
  let N_mat : Matrix ι (Fin T.d) ℝ := LinearMap.toMatrix' rEq.symm.toLinearMap
  have hMN : M * N_mat = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hNM : N_mat * M = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  let MC : Matrix (Fin T.d) ι ℂ := M.map Complex.ofRealHom
  let NC : Matrix ι (Fin T.d) ℂ := N_mat.map Complex.ofRealHom
  have hMNC : MC * NC = 1 := by
    simpa [MC, NC, Matrix.map_mul, Matrix.map_one] using congrArg (Matrix.map · Complex.ofRealHom) hMN
  have hNMC : NC * MC = 1 := by
    simpa [MC, NC, Matrix.map_mul, Matrix.map_one] using congrArg (Matrix.map · Complex.ofRealHom) hNM
  let cBasisEquiv : (ι → ℂ) ≃ₗ[ℂ] T.SignatureSpace :=
    LinearEquiv.ofLinear MC.toLin' NC.toLin'
      (by rw [← Matrix.toLin'_mul, hMNC, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hNMC, Matrix.toLin'_one])
  let b : Module.Basis ι ℂ T.SignatureSpace := (Pi.basisFun ℂ ι).map cBasisEquiv
  have hb_apply : ∀ t : ι, b t = T.signatureCast (C.liftRealizationEquiv (Φ (Pi.single t 1))) := by
    intro t
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    ext j
    change (MC.toLin' (Pi.single t 1)) j = (T.modelBasis.repr (C.liftRealizationEquiv (Φ (Pi.single t 1))) j : ℂ)
    simp only [Matrix.toLin'_apply, Matrix.mulVec_single, Pi.smul_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one, Matrix.col_apply]
    change (M j t : ℂ) = _
    congr 1
  have hB_basis : ∀ t s : ι, T.signatureForm (b t) (b s) = if t = s then (W t : ℂ) else 0 := by
    intro t s
    rw [hb_apply, hb_apply, T.signatureForm_cast, ← C.QPlus_eq_orthogonalForm, hQ_diag]
    have hsum : (∑ u : ι, W u * ((Pi.single t (1 : ℝ) : ι → ℝ) u * (Pi.single s (1 : ℝ) : ι → ℝ) u)) =
        if t = s then W t else 0 := by
      by_cases hts : t = s
      · subst hts
        rw [if_pos rfl, Finset.sum_eq_single t]
        · simp
        · intro u _ hut; simp [Pi.single_eq_of_ne hut]
        · intro h; exact (h (Finset.mem_univ t)).elim
      · rw [if_neg hts]
        apply Finset.sum_eq_zero; intro u _
        by_cases hut : u = t
        · subst hut; simp [Pi.single_eq_of_ne hts]
        · simp [Pi.single_eq_of_ne hut]
    rw [hsum]; split_ifs <;> simp
  have hdiag : ∀ x : T.SignatureSpace,
      (T.signatureForm x x).re = ∑ t : ι, W t * Complex.normSq (b.repr x t) := by
    apply HGM.SignatureInertia.real_diagonal_of_complex T.signatureForm b W
    intro x
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    simp only [LinearMap.coe_sum, Finset.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
      map_sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    rw [Finset.sum_eq_single t]
    · rw [hB_basis t t, if_pos rfl, RingHom.id_apply, ← Complex.star_def]; ring
    · intro s _ hst; rw [hB_basis t s, if_neg hst.symm, mul_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ t)).elim
  -- Count positive and negative weights in `W`!
  have hWz_pos : 0 < Wz := by
    dsimp only [Wz]
    refine mul_pos (by norm_num) (div_pos (by positivity) (Finset.prod_pos fun j _ => by linarith [C.w_lt_four j]))
  have hpos_card : Fintype.card {t : ι // 0 < W t} =
      1 + 2 * Fintype.card {i : Fin r // C.weight i < 0} := by
    have h1 : Fintype.card {t : ι // 0 < W t} =
        Fintype.card {u : Unit // 0 < Wz} +
        (Fintype.card {i : Fin r // 0 < -2 * C.weight i * c i} +
          Fintype.card {i : Fin r // 0 < -2 * C.weight i / 4}) := by
      let e1 : {t : ι // 0 < W t} ≃ {u : Unit // 0 < Wz} ⊕
          ({i : Fin r // 0 < -2 * C.weight i * c i} ⊕ {i : Fin r // 0 < -2 * C.weight i / 4}) :=
        { toFun := fun ⟨t, ht⟩ => match t with
            | Sum.inl u => Sum.inl ⟨u, ht⟩
            | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl ⟨i, ht⟩)
            | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr ⟨i, ht⟩)
          invFun := fun s => match s with
            | Sum.inl ⟨u, hu⟩ => ⟨Sum.inl u, hu⟩
            | Sum.inr (Sum.inl ⟨i, hi⟩) => ⟨Sum.inr (Sum.inl i), hi⟩
            | Sum.inr (Sum.inr ⟨i, hi⟩) => ⟨Sum.inr (Sum.inr i), hi⟩
          left_inv := fun ⟨t, _⟩ => by rcases t with u | (i | i) <;> rfl
          right_inv := fun s => by rcases s with ⟨u, _⟩ | (⟨i, _⟩ | ⟨i, _⟩) <;> rfl }
      rw [Fintype.card_congr e1, Fintype.card_sum, Fintype.card_sum]
    rw [h1]
    have hc1 : Fintype.card {u : Unit // 0 < Wz} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨(), hWz_pos⟩, fun ⟨u, _⟩ => Subtype.ext (Subsingleton.elim u ())⟩
    have hc2 : Fintype.card {i : Fin r // 0 < -2 * C.weight i * c i} =
        Fintype.card {i : Fin r // C.weight i < 0} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
      have hci := hc_pos i
      constructor <;> intro h <;> nlinarith
    have hc3 : Fintype.card {i : Fin r // 0 < -2 * C.weight i / 4} =
        Fintype.card {i : Fin r // C.weight i < 0} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
      constructor <;> intro h <;> linarith
    rw [hc1, hc2, hc3]; omega
  have hneg_card : Fintype.card {t : ι // W t < 0} =
      2 * Fintype.card {i : Fin r // 0 < C.weight i} := by
    have h1 : Fintype.card {t : ι // W t < 0} =
        Fintype.card {u : Unit // Wz < 0} +
        (Fintype.card {i : Fin r // -2 * C.weight i * c i < 0} +
          Fintype.card {i : Fin r // -2 * C.weight i / 4 < 0}) := by
      let e1 : {t : ι // W t < 0} ≃ {u : Unit // Wz < 0} ⊕
          ({i : Fin r // -2 * C.weight i * c i < 0} ⊕ {i : Fin r // -2 * C.weight i / 4 < 0}) :=
        { toFun := fun ⟨t, ht⟩ => match t with
            | Sum.inl u => Sum.inl ⟨u, ht⟩
            | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl ⟨i, ht⟩)
            | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr ⟨i, ht⟩)
          invFun := fun s => match s with
            | Sum.inl ⟨u, hu⟩ => ⟨Sum.inl u, hu⟩
            | Sum.inr (Sum.inl ⟨i, hi⟩) => ⟨Sum.inr (Sum.inl i), hi⟩
            | Sum.inr (Sum.inr ⟨i, hi⟩) => ⟨Sum.inr (Sum.inr i), hi⟩
          left_inv := fun ⟨t, _⟩ => by rcases t with u | (i | i) <;> rfl
          right_inv := fun s => by rcases s with ⟨u, _⟩ | (⟨i, _⟩ | ⟨i, _⟩) <;> rfl }
      rw [Fintype.card_congr e1, Fintype.card_sum, Fintype.card_sum]
    rw [h1]
    have hc1 : Fintype.card {u : Unit // Wz < 0} = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, h⟩ => by linarith⟩
    have hc2 : Fintype.card {i : Fin r // -2 * C.weight i * c i < 0} =
        Fintype.card {i : Fin r // 0 < C.weight i} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
      have hci := hc_pos i
      constructor <;> intro h <;> nlinarith
    have hc3 : Fintype.card {i : Fin r // -2 * C.weight i / 4 < 0} =
        Fintype.card {i : Fin r // 0 < C.weight i} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
      constructor <;> intro h <;> linarith
    rw [hc1, hc2, hc3]; omega
  -- Count `weight i > 0` (`i` even) and `weight i < 0` (`i` odd) via `weight_sign`!
  have hwt_pos_iff : ∀ i : Fin r, 0 < C.weight i ↔ Even i.val := by
    intro i
    have hs := C.weight_sign i
    constructor
    · intro hpos
      by_contra hodd
      have ho : Odd i.val := Nat.not_even_iff_odd.mp hodd
      rw [Odd.neg_one_pow ho] at hs; linarith
    · intro hev
      rw [Even.neg_one_pow hev] at hs; linarith
  have hwt_neg_iff : ∀ i : Fin r, C.weight i < 0 ↔ Odd i.val := by
    intro i
    have hs := C.weight_sign i
    constructor
    · intro hneg
      by_contra hev
      have he : Even i.val := Nat.not_odd_iff_even.mp hev
      rw [Even.neg_one_pow he] at hs; linarith
    · intro ho
      rw [Odd.neg_one_pow ho] at hs; linarith
  -- Sum of even + odd counts = r, and odd count = r / 2, even count = (r + 1) / 2!
  have hcount_odd : Fintype.card {i : Fin r // C.weight i < 0} = r / 2 := by
    have heq : Fintype.card {i : Fin r // C.weight i < 0} = Fintype.card {j : Fin r // Odd j.val} :=
      Fintype.card_congr (Equiv.subtypeEquivRight hwt_neg_iff)
    rw [heq]
    have hbij : Fintype.card {j : Fin r // Odd j.val} = Fintype.card (Fin (r / 2)) := by
      refine Fintype.card_congr
        { toFun := fun ⟨j, hj⟩ => ⟨j.val / 2, by obtain ⟨k, hk⟩ := hj; omega⟩
          invFun := fun k => ⟨⟨2 * k.val + 1, by omega⟩, ⟨k.val, rfl⟩⟩
          left_inv := fun ⟨j, hj⟩ => Subtype.ext (Fin.ext (by obtain ⟨k, hk⟩ := hj; dsimp; omega))
          right_inv := fun k => Fin.ext (by dsimp; omega) }
    rw [hbij, Fintype.card_fin]
  have hcount_even : Fintype.card {i : Fin r // 0 < C.weight i} = (r + 1) / 2 := by
    have hsum : Fintype.card {i : Fin r // 0 < C.weight i} +
        Fintype.card {i : Fin r // C.weight i < 0} = r := by
      have heq := Fintype.card_congr
        { toFun := fun i : Fin r =>
            if h : 0 < C.weight i then Sum.inl ⟨i, h⟩
            else Sum.inr ⟨i, (hwt_neg_iff i).mpr (Nat.not_even_iff_odd.mp fun he => h ((hwt_pos_iff i).mpr he))⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun i => by by_cases h : 0 < C.weight i <;> simp [h]
          right_inv := fun s => by
            rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
            · simp [hi]
            · simp [not_lt.mpr hi.le] }
      rw [Fintype.card_fin, Fintype.card_sum] at heq
      exact heq.symm
    omega
  rw [HGM.SignatureInertia.positiveIndex_eq_card T.signatureForm b W hdiag,
    HGM.SignatureInertia.negativeIndex_eq_card T.signatureForm b W hdiag,
    hpos_card, hneg_card, hcount_odd, hcount_even]
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left; omega
  · right; omega

/-! ### 5. Galois-orbit non-integrality of proper truncations (`1 ≤ r < R`, `(N, r) ≠ (6, 1)`) -/

private theorem AngleConfig.qPoly_root_angle {r : ℕ} (C : AngleConfig r) {φ : ℝ}
    (hφ0 : 0 < φ) (hφpi : φ < π)
    (hroot : Polynomial.aeval (Complex.exp ((φ : ℂ) * Complex.I)) C.qPoly = 0) :
    ∃ k : Fin r, φ = π - C.θ k := by
  unfold AngleConfig.qPoly at hroot
  rw [map_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨k, _, hk⟩ := hroot
  let z : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hsum : z + z⁻¹ = (2 * cos φ : ℂ) := by
    have hinv : z⁻¹ = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [hinv]; dsimp only [z]; rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have hq0 : z ^ 2 + (2 * cos (C.θ k) : ℂ) * z + 1 = 0 := by
    simpa [AngleConfig.quadFactor, z] using hk
  have hdiv : z + z⁻¹ = -(2 * cos (C.θ k) : ℂ) := by
    apply mul_left_cancel₀ hz_ne
    have : z * (z + z⁻¹) = z ^ 2 + 1 := by rw [mul_add, mul_inv_cancel₀ hz_ne, sq]
    rw [this]; linear_combination hq0
  have hcos : ((2 * cos φ : ℝ) : ℂ) = ((-(2 * cos (C.θ k)) : ℝ) : ℂ) := by
    have h1 : ((2 * cos φ : ℝ) : ℂ) = (2 * cos φ : ℂ) := by push_cast; rfl
    have h2 : ((-(2 * cos (C.θ k)) : ℝ) : ℂ) = -(2 * cos (C.θ k) : ℂ) := by push_cast; rfl
    rw [h1, h2, ← hsum, hdiv]
  have hcosR : cos φ = cos (π - C.θ k) := by
    have h1 := Complex.ofReal_injective hcos
    rw [cos_pi_sub]; linarith
  refine ⟨k, ?_⟩
  exact Real.injOn_cos ⟨hφ0.le, hφpi.le⟩ ⟨by linarith [(C.bounds k).2], by linarith [(C.bounds k).1]⟩ hcosR

private theorem dwork_qPoly_eval_pi_sub_theta {N r : ℕ} (hN : 3 ≤ N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) (k : Fin r) :
    Polynomial.aeval (Complex.exp (((π - (dworkConfig N r hN hr1 hrR).θ k : ℝ) : ℂ) * Complex.I))
      (dworkConfig N r hN hr1 hrR).qPoly = 0 := by
  let C := dworkConfig N r hN hr1 hrR
  unfold AngleConfig.qPoly
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  let z : ℂ := Complex.exp (((π - C.θ k : ℝ) : ℂ) * Complex.I)
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hinv : z⁻¹ = Complex.exp (((-(π - C.θ k) : ℝ) : ℂ) * Complex.I) := by
    dsimp only [z]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have hsum : z + z⁻¹ = -(2 * (cos (C.θ k) : ℂ)) := by
    rw [hinv]; dsimp only [z]; rw [Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg, Complex.cos_sub, Complex.cos_pi, Complex.sin_pi]
    ring
  simp only [AngleConfig.quadFactor, map_add, map_pow, map_mul, Polynomial.aeval_X,
    Polynomial.aeval_C, map_one, Complex.coe_algebraMap, Complex.ofReal_ofNat]
  have hmul : z * (z + z⁻¹ + 2 * (cos (C.θ k) : ℂ)) =
      z ^ 2 + 2 * (cos (C.θ k) : ℂ) * z + 1 := by
    rw [mul_add, mul_add, mul_inv_cancel₀ hz_ne]; ring
  change z ^ 2 + 2 * (cos (C.θ k) : ℂ) * z + 1 = 0
  rw [← hmul, hsum]; simp

private theorem galois_orbit_transfer {Q : ℤ[X]} {qReal : ℝ[X]}
    (hQ : Q.map (Int.castRingHom ℝ) = qReal) {d : ℕ} (hd : 0 < d)
    {ζ η : ℂ} (hζ : IsPrimitiveRoot ζ d) (hη : IsPrimitiveRoot η d)
    (hroot : Polynomial.aeval ζ qReal = 0) :
    Polynomial.aeval η qReal = 0 := by
  let Qq : ℚ[X] := Q.map (Int.castRingHom ℚ)
  have hqC : ∀ z : ℂ, Polynomial.aeval z Qq = Polynomial.aeval z qReal := by
    intro z
    rw [← hQ]
    change Polynomial.eval₂ (algebraMap ℚ ℂ) z (Q.map (Int.castRingHom ℚ)) =
      Polynomial.eval₂ (algebraMap ℝ ℂ) z (Q.map (Int.castRingHom ℝ))
    rw [Polynomial.eval₂_map, Polynomial.eval₂_map]
    congr 1
  have hζ_Q : Polynomial.aeval ζ Qq = 0 := by rw [hqC]; exact hroot
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic d ℚ :=
    (Polynomial.cyclotomic_eq_minpoly_rat hζ hd).symm
  have hdvd : Polynomial.cyclotomic d ℚ ∣ Qq := by
    rw [← hmin]; exact minpoly.dvd ℚ ζ hζ_Q
  rw [← hqC]
  obtain ⟨R, hR⟩ := hdvd
  rw [hR, map_mul]
  have hη_cyc : Polynomial.aeval η (Polynomial.cyclotomic d ℚ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hη.isRoot_cyclotomic hd
  rw [hη_cyc, zero_mul]

private theorem isPrimitiveRoot_cexp_rat {a d : ℕ} (hd : 0 < d) (hcop : Nat.Coprime a d) :
    IsPrimitiveRoot (Complex.exp ((2 * π * (a : ℝ) / (d : ℝ) : ℂ) * Complex.I)) d := by
  have h1 : IsPrimitiveRoot (Complex.exp (2 * π * Complex.I / (d : ℂ))) d :=
    Complex.isPrimitiveRoot_exp d hd.ne'
  have heq : Complex.exp ((2 * π * (a : ℝ) / (d : ℝ) : ℂ) * Complex.I) =
      (Complex.exp (2 * π * Complex.I / (d : ℂ))) ^ a := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [heq]
  exact h1.pow_of_coprime a hcop

/-- **Galois-orbit non-integrality (Part III, §15)**: for every `N ≥ 3` and every proper truncation
`1 ≤ r < R = ⌊(N - 1)/2⌋` except `(N, r) = (6, 1)`, the polynomial `q_{N, r}` is not integral. -/
theorem dwork_qPoly_not_integral {N r : ℕ} (hN : 3 ≤ N) (hr1 : 1 ≤ r)
    (hr_lt : r < dworkRank N) (hne61 : ¬ (N = 6 ∧ r = 1)) :
    ¬ ∃ Q : ℤ[X], Q.map (Int.castRingHom ℝ) = (dworkConfig N r hN hr1 hr_lt.le).qPoly := by
  rintro ⟨Q, hQ⟩
  let C := dworkConfig N r hN hr1 hr_lt.le
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNeq := dwork_N_eq N hN
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | hodd
  · -- Even N = m + m
    have hev : Even (m + m) := ⟨m, rfl⟩
    have heps : dworkEps (m + m) = 1 := by unfold dworkEps; rw [if_pos hev]
    have hR_eq : dworkRank (m + m) = m - 1 := by rw [heps] at hNeq; omega
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · -- 4 ∣ N (N = 4q, q ≥ 1): π - θ_0 = 2π(2q - 1)/(4q) is a primitive N-th root!
      have hq1 : 1 ≤ q := by omega
      have hcop : Nat.Coprime (2 * q - 1) (q + q + (q + q)) := by
        have h1 : q + q + (q + q) = 2 + 2 * (2 * q - 1) := by omega
        rw [h1, Nat.coprime_comm, Nat.coprime_add_mul_right_left]
        have hodd_num : Odd (2 * q - 1) := ⟨q - 1, by omega⟩
        exact Nat.coprime_two_left.mpr hodd_num
      have hζ_ang : π - C.θ ⟨0, hr1⟩ = 2 * π * ((2 * q - 1 : ℕ) : ℝ) / ((q + q + (q + q) : ℕ) : ℝ) := by
        change π - ((2 * 0 + 1 + dworkEps (q + q + (q + q)) : ℕ) : ℝ) * π / _ = _
        rw [heps, Nat.cast_sub (by omega)]; push_cast; field_simp [hNposR.ne']; ring
      have hζ := isPrimitiveRoot_cexp_rat hNpos hcop
      have hη := isPrimitiveRoot_cexp_rat hNpos (Nat.coprime_one_left _)
      have hroot_ζ : Polynomial.aeval (Complex.exp ((2 * π * ((2 * q - 1 : ℕ) : ℝ) / ((q + q + (q + q) : ℕ) : ℝ) : ℂ) * Complex.I)) C.qPoly = 0 := by
        have h := dwork_qPoly_eval_pi_sub_theta hN hr1 hr_lt.le ⟨0, hr1⟩
        rw [hζ_ang] at h; simpa using h
      have hroot_η := galois_orbit_transfer hQ hNpos hζ hη hroot_ζ
      have hφ_eq : ((2 * π * ((1 : ℕ) : ℝ) / ((q + q + (q + q) : ℕ) : ℝ) : ℂ)) =
          ((2 * π / ((q + q + (q + q) : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hφ_eq] at hroot_η
      have hlt_pi1 : (2 : ℝ) * π / ((q + q + (q + q) : ℕ) : ℝ) < π := by
        rw [div_lt_iff₀ hNposR]
        have h2lt : (2 : ℝ) < ((q + q + (q + q) : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < q + q + (q + q))
        nlinarith [pi_pos]
      obtain ⟨k, hk⟩ := C.qPoly_root_angle (div_pos (by positivity) hNposR) hlt_pi1 hroot_η
      have hk_eq : (2 : ℝ) * π / ((q + q + (q + q) : ℕ) : ℝ) =
          π - ((2 * k.val + 1 + 1 : ℕ) : ℝ) * π / ((q + q + (q + q) : ℕ) : ℝ) := by
        simpa [C, dworkConfig, dworkAngle, heps] using hk
      have hk_nat : 2 * k.val + 2 = q + q + (q + q) - 2 := by
        have h1 : ((2 * k.val + 2 : ℕ) : ℝ) = ((q + q + (q + q) - 2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          have hpi : π ≠ 0 := pi_ne_zero
          have h2 : (2 : ℝ) * π = ((q + q + (q + q) : ℕ) : ℝ) * π - ((2 * k.val + 1 + 1 : ℕ) : ℝ) * π := by
            have hmul := congrArg (· * ((q + q + (q + q) : ℕ) : ℝ)) hk_eq
            dsimp only at hmul
            rw [div_mul_cancel₀ _ hNposR.ne', sub_mul, div_mul_cancel₀ _ hNposR.ne'] at hmul
            linarith
          have h3 : (2 : ℝ) = ((q + q + (q + q) : ℕ) : ℝ) - ((2 * k.val + 1 + 1 : ℕ) : ℝ) :=
            mul_right_cancel₀ hpi (by linarith)
          push_cast at h3 ⊢; linarith
        exact_mod_cast h1
      have := k.isLt; omega
    · -- N = 2(2q + 1) with M = 2q + 1 ≥ 3 odd!
      let M := 2 * q + 1
      have hM3 : 3 ≤ M := by omega
      have hMpos : 0 < M := by omega
      have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
      have hcopM : Nat.Coprime q M := by
        have : M = 1 + 2 * q := by dsimp [M]; omega
        rw [this, Nat.coprime_comm, Nat.coprime_add_mul_right_left]; exact Nat.coprime_one_left _
      have hζ1_ang : π - C.θ ⟨0, hr1⟩ = 2 * π * (q : ℝ) / (M : ℝ) := by
        change π - ((2 * 0 + 1 + dworkEps (M + M) : ℕ) : ℝ) * π / ((M + M : ℕ) : ℝ) = _
        rw [heps]; push_cast
        have hMdef : (M : ℝ) = 2 * (q : ℝ) + 1 := by dsimp [M]; push_cast; ring
        field_simp [hMposR.ne', hNposR.ne']; linarith
      have hζ1 := isPrimitiveRoot_cexp_rat hMpos hcopM
      have hη1 := isPrimitiveRoot_cexp_rat hMpos (Nat.coprime_one_left _)
      have hroot_ζ1 : Polynomial.aeval (Complex.exp ((2 * π * (q : ℝ) / (M : ℝ) : ℂ) * Complex.I)) C.qPoly = 0 := by
        have h := dwork_qPoly_eval_pi_sub_theta hN hr1 hr_lt.le ⟨0, hr1⟩
        rw [hζ1_ang] at h; simpa using h
      have hroot_η1 := galois_orbit_transfer hQ hMpos hζ1 hη1 hroot_ζ1
      have hφ1_eq : ((2 * π * ((1 : ℕ) : ℝ) / (M : ℝ) : ℂ)) = ((2 * π / (M : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hφ1_eq] at hroot_η1
      have hlt_pi2 : (2 : ℝ) * π / (M : ℝ) < π := by
        rw [div_lt_iff₀ hMposR]
        have h2lt : (2 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 2 < M)
        nlinarith [pi_pos]
      obtain ⟨k₁, hk₁⟩ := C.qPoly_root_angle (div_pos (by positivity) hMposR) hlt_pi2 hroot_η1
      have hk₁_eq : (2 : ℝ) * π / (M : ℝ) = π - ((2 * k₁.val + 1 + 1 : ℕ) : ℝ) * π / ((M + M : ℕ) : ℝ) := by
        simpa [C, dworkConfig, dworkAngle, heps, M] using hk₁
      have hk₁_nat : k₁.val + 1 = M - 2 := by
        have h1 : ((k₁.val + 1 : ℕ) : ℝ) = ((M - 2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          have hpi : π ≠ 0 := pi_ne_zero
          have h2 : (4 : ℝ) * π = ((M + M : ℕ) : ℝ) * π - ((2 * k₁.val + 1 + 1 : ℕ) : ℝ) * π := by
            have hmul := congrArg (· * ((M + M : ℕ) : ℝ)) hk₁_eq
            dsimp only at hmul
            have hlhs : (2 : ℝ) * π / (M : ℝ) * ((M + M : ℕ) : ℝ) = 4 * π := by
              push_cast; field_simp [hMposR.ne']; ring
            rw [hlhs, sub_mul, div_mul_cancel₀ _ hNposR.ne'] at hmul
            linarith
          have h3 : (4 : ℝ) = ((M + M : ℕ) : ℝ) - ((2 * k₁.val + 1 + 1 : ℕ) : ℝ) :=
            mul_right_cancel₀ hpi (by linarith)
          push_cast at h3 ⊢; linarith
        exact_mod_cast h1
      have hq_ge2 : 2 ≤ q := by
        by_contra hq1
        have hq_eq : q = 1 := by omega
        have hM_eq : M = 3 := by omega
        have hR_2 : dworkRank (M + M) = 2 := by omega
        have hr_eq1 : r = 1 := by omega
        exact hne61 ⟨by omega, hr_eq1⟩
      have hr2 : 1 < r := by have := k₁.isLt; omega
      have hcopN : Nat.Coprime (M - 2) (M + M) := by
        have hodd_M2 : Odd (M - 2) := ⟨q - 1, by omega⟩
        have h2M : M + M = 2 * M := by omega
        rw [h2M, Nat.coprime_mul_iff_right]
        refine ⟨Nat.coprime_two_right.mpr hodd_M2, ?_⟩
        have hMeq : M = (M - 2) + 2 := by omega
        conv_rhs => rw [hMeq]
        rw [Nat.coprime_self_add_right]
        exact Nat.coprime_two_right.mpr hodd_M2
      have hζ2_ang : π - C.θ ⟨1, hr2⟩ = 2 * π * ((M - 2 : ℕ) : ℝ) / ((M + M : ℕ) : ℝ) := by
        change π - ((2 * 1 + 1 + dworkEps (M + M) : ℕ) : ℝ) * π / ((M + M : ℕ) : ℝ) = _
        rw [heps, Nat.cast_sub (by omega)]; push_cast; field_simp [hNposR.ne']; ring
      have hζ2 := isPrimitiveRoot_cexp_rat hNpos hcopN
      have hη2 := isPrimitiveRoot_cexp_rat hNpos (Nat.coprime_one_left _)
      have hroot_ζ2 : Polynomial.aeval (Complex.exp ((2 * π * ((M - 2 : ℕ) : ℝ) / ((M + M : ℕ) : ℝ) : ℂ) * Complex.I)) C.qPoly = 0 := by
        have h := dwork_qPoly_eval_pi_sub_theta hN hr1 hr_lt.le ⟨1, hr2⟩
        rw [hζ2_ang] at h; simpa using h
      have hroot_η2 := galois_orbit_transfer hQ hNpos hζ2 hη2 hroot_ζ2
      have hφ2_eq : ((2 * π * ((1 : ℕ) : ℝ) / ((M + M : ℕ) : ℝ) : ℂ)) =
          ((2 * π / ((M + M : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hφ2_eq] at hroot_η2
      have hlt_pi3 : (2 : ℝ) * π / ((M + M : ℕ) : ℝ) < π := by
        rw [div_lt_iff₀ hNposR]
        have h2lt : (2 : ℝ) < ((M + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < M + M)
        nlinarith [pi_pos]
      obtain ⟨k₂, hk₂⟩ := C.qPoly_root_angle (div_pos (by positivity) hNposR) hlt_pi3 hroot_η2
      have hk₂_eq : (2 : ℝ) * π / ((M + M : ℕ) : ℝ) =
          π - ((2 * k₂.val + 1 + 1 : ℕ) : ℝ) * π / ((M + M : ℕ) : ℝ) := by
        simpa [C, dworkConfig, dworkAngle, heps, M] using hk₂
      have hk₂_nat : k₂.val + 1 = M - 1 := by
        have h1 : ((k₂.val + 1 : ℕ) : ℝ) = ((M - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          have hpi : π ≠ 0 := pi_ne_zero
          have h2 : (2 : ℝ) * π = ((M + M : ℕ) : ℝ) * π - ((2 * k₂.val + 1 + 1 : ℕ) : ℝ) * π := by
            have hmul := congrArg (· * ((M + M : ℕ) : ℝ)) hk₂_eq
            dsimp only at hmul
            rw [div_mul_cancel₀ _ hNposR.ne', sub_mul, div_mul_cancel₀ _ hNposR.ne'] at hmul
            linarith
          have h3 : (2 : ℝ) = ((M + M : ℕ) : ℝ) - ((2 * k₂.val + 1 + 1 : ℕ) : ℝ) :=
            mul_right_cancel₀ hpi (by linarith)
          push_cast at h3 ⊢; linarith
        exact_mod_cast h1
      have := k₂.isLt; omega
  · -- Odd N = 2R + 1: π - θ_0 = 2π R / N is a primitive N-th root, sending us to 2π / N = π - θ_{R-1}!
    have heps : dworkEps N = 0 := by unfold dworkEps; rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
    let R := dworkRank N
    have hNR : N = 2 * R + 1 := by rw [heps] at hNeq; omega
    have hcop : Nat.Coprime R N := by
      have h1 : N = 1 + 2 * R := by omega
      rw [h1, Nat.coprime_comm, Nat.coprime_add_mul_right_left]; exact Nat.coprime_one_left _
    have hζ_ang : π - C.θ ⟨0, hr1⟩ = 2 * π * (R : ℝ) / (N : ℝ) := by
      change π - ((2 * 0 + 1 + dworkEps N : ℕ) : ℝ) * π / (N : ℝ) = _
      rw [heps]; have hNR' : (N : ℝ) = 2 * (R : ℝ) + 1 := by exact_mod_cast hNR
      push_cast; field_simp [hNposR.ne']; linarith
    have hζ := isPrimitiveRoot_cexp_rat hNpos hcop
    have hη := isPrimitiveRoot_cexp_rat hNpos (Nat.coprime_one_left _)
    have hroot_ζ : Polynomial.aeval (Complex.exp ((2 * π * (R : ℝ) / (N : ℝ) : ℂ) * Complex.I)) C.qPoly = 0 := by
      have h := dwork_qPoly_eval_pi_sub_theta hN hr1 hr_lt.le ⟨0, hr1⟩
      rw [hζ_ang] at h; simpa using h
    have hroot_η := galois_orbit_transfer hQ hNpos hζ hη hroot_ζ
    have hφ_eq : ((2 * π * ((1 : ℕ) : ℝ) / (N : ℝ) : ℂ)) = ((2 * π / (N : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hφ_eq] at hroot_η
    have hlt_pi4 : (2 : ℝ) * π / (N : ℝ) < π := by
      rw [div_lt_iff₀ hNposR]
      have h2lt : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
      nlinarith [pi_pos]
    obtain ⟨k, hk⟩ := C.qPoly_root_angle (div_pos (by positivity) hNposR) hlt_pi4 hroot_η
    have hk_eq : (2 : ℝ) * π / (N : ℝ) = π - ((2 * k.val + 1 : ℕ) : ℝ) * π / (N : ℝ) := by
      simpa [C, dworkConfig, dworkAngle, heps] using hk
    have hk_nat : 2 * k.val + 1 = N - 2 := by
      have h1 : ((2 * k.val + 1 : ℕ) : ℝ) = ((N - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        have hpi : π ≠ 0 := pi_ne_zero
        have h2 : (2 : ℝ) * π = (N : ℝ) * π - ((2 * k.val + 1 : ℕ) : ℝ) * π := by
          have hmul := congrArg (· * (N : ℝ)) hk_eq
          dsimp only at hmul
          rw [div_mul_cancel₀ _ hNposR.ne', sub_mul, div_mul_cancel₀ _ hNposR.ne'] at hmul
          linarith
        have h3 : (2 : ℝ) = (N : ℝ) - ((2 * k.val + 1 : ℕ) : ℝ) :=
          mul_right_cancel₀ hpi (by linarith)
        push_cast at h3 ⊢; linarith
      exact_mod_cast h1
    have := k.isLt; omega

/-! ### 6. Direct topological discreteness in `GL(V)` from the closed cone certificates -/

/-- Discreteness of a subgroup `Γ ≤ GL(V)` in the operator-norm topology on `V →L[ℝ] V`:
`1` is an isolated point (equivalently `Γ` is discrete in `GL(V)`). -/
def IsDiscreteSubgroup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (Γ : Subgroup (V ≃ₗ[ℝ] V)) : Prop :=
  ∃ U : Set (V →L[ℝ] V), IsOpen U ∧ ContinuousLinearMap.id ℝ V ∈ U ∧
    ∀ g ∈ Γ, g.toContinuousLinearEquiv.toContinuousLinearMap ∈ U → g = 1

/-- Conjugation isomorphism `(V ≃ₗ[ℝ] V) ≃* (W ≃ₗ[ℝ] W)` induced by `e : V ≃ₗ[ℝ] W`. -/
def conjEquiv {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) : (V ≃ₗ[ℝ] V) ≃* (W ≃ₗ[ℝ] W) where
  toFun g := (e.symm.trans g).trans e
  invFun h := (e.trans h).trans e.symm
  left_inv g := by ext v; simp
  right_inv h := by ext w; simp
  map_mul' g₁ g₂ := by ext w; simp

theorem isDiscreteSubgroup_of_conj {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (e : V ≃ₗ[ℝ] W) (Γ : Subgroup (V ≃ₗ[ℝ] V)) (hΓ : IsDiscreteSubgroup Γ) :
    IsDiscreteSubgroup (Γ.map (conjEquiv e).toMonoidHom) := by
  obtain ⟨U, hUopen, hUid, hU⟩ := hΓ
  let eC := e.toContinuousLinearEquiv
  let conjMap : (W →L[ℝ] W) →ₗ[ℝ] (V →L[ℝ] V) :=
    { toFun := fun L => eC.symm.toContinuousLinearMap.comp (L.comp eC.toContinuousLinearMap)
      map_add' := fun L₁ L₂ => by ext v; simp
      map_smul' := fun a L => by ext v; simp }
  refine ⟨conjMap ⁻¹' U, hUopen.preimage conjMap.continuous_of_finiteDimensional, ?_, ?_⟩
  · have : conjMap (ContinuousLinearMap.id ℝ W) = ContinuousLinearMap.id ℝ V := by
      ext v; simp [conjMap, eC]
    change conjMap (ContinuousLinearMap.id ℝ W) ∈ U
    rwa [this]
  · rintro _ ⟨g, hg, rfl⟩ hmem
    have hg_mem : g.toContinuousLinearEquiv.toContinuousLinearMap ∈ U := by
      have hmem' : conjMap ((conjEquiv e g).toContinuousLinearEquiv.toContinuousLinearMap) ∈ U := hmem
      have : conjMap ((conjEquiv e g).toContinuousLinearEquiv.toContinuousLinearMap) =
          g.toContinuousLinearEquiv.toContinuousLinearMap := by
        ext v; simp [conjMap, conjEquiv, eC]
      rwa [this] at hmem'
    rw [hU g hg hg_mem, map_one]

/-- Helper: a nonzero linear functional `f` that is nonnegative on a set `S` is strictly positive on `interior S`. -/
private theorem strict_pos_on_interior {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] ℝ) (hf : f ≠ 0) (S : Set V)
    (hS : ∀ x ∈ S, 0 ≤ f x) {x : V} (hx : x ∈ interior S) : 0 < f x := by
  have hge := hS x (interior_subset hx)
  apply lt_of_le_of_ne hge
  intro h0
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by by_contra! hall; exact hf (LinearMap.ext hall)
  have hcont : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add ((continuous_id : Continuous (fun t : ℝ => t)).smul continuous_const)
  have htend : Filter.Tendsto (fun t : ℝ => x + t • v) (nhds (0 : ℝ)) (nhds x) := by
    simpa using hcont.tendsto 0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (htend.eventually (isOpen_interior.mem_nhds hx))
  let t : ℝ := if 0 < f v then -(δ / 2) else δ / 2
  have ht_mem : x + t • v ∈ S := interior_subset (hball (by
    rw [Real.dist_eq, sub_zero]; dsimp only [t]
    split_ifs <;> simp [abs_of_pos (half_pos hδ), half_lt_self hδ]))
  have hlt : f (x + t • v) < 0 := by
    rw [map_add, map_smul, smul_eq_mul, ← h0, zero_add]
    dsimp only [t]; split_ifs with hpos
    · nlinarith
    · have hneg : f v < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hv; nlinarith
  linarith [hS _ ht_mem]

/-- Helper: reduced alternating word representation in `⟨U, B⟩` with `B^N = 1` (`N ≥ 2`). -/
private theorem exists_reduced_word_symp {G : Type*} [Group G] (u b : G) {N : ℕ}
    (hN : 2 ≤ N) (hbN : b ^ N = 1) (g : G) (hg : g ∈ Subgroup.zpowers u ⊔ Subgroup.zpowers b) :
    ∃ w : List (ℤ ⊕ ZMod N),
      (∀ x ∈ w, x ≠ Sum.inl 0 ∧ x ≠ Sum.inr 0) ∧
      w.IsChain (fun x y => (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)) ∧
      g = (w.map (Sum.elim (fun k => u ^ k) (fun j => b ^ j.val))).prod := by
  letI : NeZero N := ⟨by omega⟩
  haveI : Fact (1 < N) := ⟨by omega⟩
  let eval : List (ℤ ⊕ ZMod N) → G := fun w =>
    (w.map (Sum.elim (fun k => u ^ k) (fun j => b ^ j.val))).prod
  let Good : List (ℤ ⊕ ZMod N) → Prop := fun w =>
    (∀ x ∈ w, x ≠ Sum.inl 0 ∧ x ≠ Sum.inr 0) ∧
    w.IsChain (fun x y => (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft))
  have hb_zmod : ∀ j₁ j₂ : ZMod N, b ^ j₁.val * b ^ j₂.val = b ^ (j₁ + j₂).val := by
    intro j₁ j₂
    rw [← pow_add, ZMod.val_add]
    have hdiv := Nat.div_add_mod (j₁.val + j₂.val) N
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hbN, one_pow, one_mul]
  have hcons_u : ∀ (k : ℤ) (w : List (ℤ ⊕ ZMod N)), Good w → ∃ w', Good w' ∧ u ^ k * eval w = eval w' := by
    intro k w ⟨hnz, hch⟩
    by_cases hk : k = 0
    · exact ⟨w, ⟨hnz, hch⟩, by simp [hk]⟩
    cases w with
    | nil => exact ⟨[Sum.inl k], ⟨by simp [hk], List.isChain_singleton _⟩, by simp [eval]⟩
    | cons x t =>
      cases x with
      | inl k' =>
        by_cases hsum : k + k' = 0
        · refine ⟨t, ⟨fun y hy => hnz y (List.mem_cons_of_mem _ hy), List.IsChain.tail hch⟩, ?_⟩
          simp only [eval, List.map_cons, List.prod_cons, Sum.elim_inl, ← mul_assoc, ← zpow_add, hsum, zpow_zero, one_mul]
        · refine ⟨Sum.inl (k + k') :: t, ⟨?_, ?_⟩, ?_⟩
          · intro y hy; rcases List.mem_cons.mp hy with rfl | hy
            · simp [hsum]
            · exact hnz y (List.mem_cons_of_mem _ hy)
          · cases t with
            | nil => exact List.isChain_singleton _
            | cons y t' =>
              rw [List.isChain_cons_cons] at hch ⊢
              exact ⟨by simpa using hch.1, hch.2⟩
          · simp only [eval, List.map_cons, List.prod_cons, Sum.elim_inl, ← mul_assoc, ← zpow_add]
      | inr j =>
        refine ⟨Sum.inl k :: Sum.inr j :: t, ⟨?_, ?_⟩, by simp [eval]⟩
        · intro y hy; rcases List.mem_cons.mp hy with rfl | hy
          · simp [hk]
          · exact hnz y hy
        · rw [List.isChain_cons_cons]; exact ⟨Or.inl ⟨rfl, rfl⟩, hch⟩
  have hcons_b : ∀ (j : ZMod N) (w : List (ℤ ⊕ ZMod N)), Good w → ∃ w', Good w' ∧ b ^ j.val * eval w = eval w' := by
    intro j w ⟨hnz, hch⟩
    by_cases hj : j = 0
    · exact ⟨w, ⟨hnz, hch⟩, by simp [hj]⟩
    cases w with
    | nil => exact ⟨[Sum.inr j], ⟨by simp [hj], List.isChain_singleton _⟩, by simp [eval]⟩
    | cons x t =>
      cases x with
      | inl k =>
        refine ⟨Sum.inr j :: Sum.inl k :: t, ⟨?_, ?_⟩, by simp [eval]⟩
        · intro y hy; rcases List.mem_cons.mp hy with rfl | hy
          · simp [hj]
          · exact hnz y hy
        · rw [List.isChain_cons_cons]; exact ⟨Or.inr ⟨rfl, rfl⟩, hch⟩
      | inr j' =>
        by_cases hsum : j + j' = 0
        · refine ⟨t, ⟨fun y hy => hnz y (List.mem_cons_of_mem _ hy), List.IsChain.tail hch⟩, ?_⟩
          simp only [eval, List.map_cons, List.prod_cons, Sum.elim_inr, ← mul_assoc, hb_zmod, hsum, ZMod.val_zero, pow_zero, one_mul]
        · refine ⟨Sum.inr (j + j') :: t, ⟨?_, ?_⟩, ?_⟩
          · intro y hy; rcases List.mem_cons.mp hy with rfl | hy
            · simp [hsum]
            · exact hnz y (List.mem_cons_of_mem _ hy)
          · cases t with
            | nil => exact List.isChain_singleton _
            | cons y t' =>
              rw [List.isChain_cons_cons] at hch ⊢
              exact ⟨by simpa using hch.1, hch.2⟩
          · simp only [eval, List.map_cons, List.prod_cons, Sum.elim_inr, ← mul_assoc, hb_zmod]
  have hmul : ∀ w₁ w₂, Good w₁ → Good w₂ → ∃ w', Good w' ∧ eval w₁ * eval w₂ = eval w' := by
    intro w₁
    induction w₁ with
    | nil => intro w₂ _ hw₂; exact ⟨w₂, hw₂, by simp [eval]⟩
    | cons x t ih =>
      intro w₂ hw₁ hw₂
      obtain ⟨wmid, hwmid, heqmid⟩ := ih w₂ ⟨fun y hy => hw₁.1 y (List.mem_cons_of_mem _ hy), List.IsChain.tail hw₁.2⟩ hw₂
      cases x with
      | inl k =>
        obtain ⟨w', hw', heq'⟩ := hcons_u k wmid hwmid
        exact ⟨w', hw', by simp only [eval, List.map_cons, List.prod_cons, Sum.elim_inl, mul_assoc, heqmid, heq']⟩
      | inr j =>
        obtain ⟨w', hw', heq'⟩ := hcons_b j wmid hwmid
        exact ⟨w', hw', by simp only [eval, List.map_cons, List.prod_cons, Sum.elim_inr, mul_assoc, heqmid, heq']⟩
  have hinv_b : ∀ k : ℤ, b ^ k = b ^ (k : ZMod N).val := by
    intro k
    have hmod : (k : ZMod N).val = (k % (N : ℤ)).toNat := by
      have h1 : ((k % (N : ℤ)).toNat : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have h2 : ((k % (N : ℤ)).toNat : ZMod N) = (k : ZMod N) := by
        rw [← Int.cast_natCast, h1, ZMod.intCast_mod]
      rw [← h2, ZMod.val_natCast, Nat.mod_eq_of_lt]
      have hlt := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < N); omega
    rw [hmod]
    have hdiv := Int.mul_ediv_add_emod k (N : ℤ)
    conv_lhs => rw [← hdiv, zpow_add, zpow_mul, zpow_natCast, hbN, one_zpow, one_mul]
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  let S : Subgroup G :=
    { carrier := {x | ∃ w, Good w ∧ x = eval w}
      one_mem' := ⟨[], ⟨by simp, List.isChain_nil⟩, by simp [eval]⟩
      mul_mem' := by
        rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
        obtain ⟨w', hw', heq⟩ := hmul w₁ w₂ hw₁ hw₂
        exact ⟨w', hw', heq⟩
      inv_mem' := by
        rintro _ ⟨w, hw, rfl⟩
        let rev : List (ℤ ⊕ ZMod N) := (w.reverse).map (Sum.elim (fun k => Sum.inl (-k)) (fun j => Sum.inr (-j)))
        have hrev_good : Good rev := by
          constructor
          · intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            have hy' := hw.1 y (List.mem_reverse.mp hy)
            cases y with
            | inl k => simp at hy' ⊢; exact hy'
            | inr j => simp at hy' ⊢; exact hy'
          · have hch_rev : w.reverse.IsChain (fun x y => (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)) := by
              rw [List.isChain_reverse]
              exact hw.2.imp fun a b h => by tauto
            exact List.isChain_map_of_isChain _ (fun a b h => by
              cases a <;> cases b <;> simp at h ⊢) hch_rev
        refine ⟨rev, hrev_good, ?_⟩
        clear hrev_good
        induction w with
        | nil => simp [eval, rev]
        | cons x t ih =>
          simp only [eval, rev, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]
          rw [ih ⟨fun y hy => hw.1 y (List.mem_cons_of_mem _ hy), List.IsChain.tail hw.2⟩]
          congr 1
          cases x with
          | inl k => simp [zpow_neg]
          | inr j =>
            simp only [Sum.elim_inr]
            rw [← zpow_natCast, ← zpow_neg, hinv_b]
            simp }
  have hle : Subgroup.zpowers u ⊔ Subgroup.zpowers b ≤ S := by
    refine sup_le ?_ ?_
    · rw [Subgroup.zpowers_le]
      exact ⟨[Sum.inl 1], ⟨by simp, List.isChain_singleton _⟩, by simp [eval]⟩
    · rw [Subgroup.zpowers_le]
      have h1 : (1 : ZMod N) ≠ 0 := by
        intro h; have := congrArg ZMod.val h; rw [ZMod.val_one, ZMod.val_zero] at this; exact one_ne_zero this
      refine ⟨[Sum.inr 1], ⟨by simp [h1], List.isChain_singleton _⟩, ?_⟩
      simp [eval, ZMod.val_one]
  obtain ⟨w, ⟨h1, h2⟩, h3⟩ := hle hg
  exact ⟨w, h1, h2, h3⟩

/-- Every element of `⟨u, b⟩` with `u ^ 2 = 1` and `b ^ N = 1` (`N ≥ 2`) is an alternating product
of `u` and `b ^ j` (`j ≠ 0 ∈ ZMod N`). -/
private theorem exists_reduced_word_orth {G : Type*} [Group G] (u b : G) {N : ℕ} (hN : 2 ≤ N)
    (hu2 : u ^ 2 = 1) (hb : b ^ N = 1) :
    letI : NeZero N := ⟨by omega⟩
    ∀ g ∈ Subgroup.zpowers u ⊔ Subgroup.zpowers b,
      ∃ w : List (Unit ⊕ ZMod N),
        (∀ x ∈ w, x ≠ Sum.inr 0) ∧
        w.IsChain (fun x y => (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)) ∧
        g = (w.map (Sum.elim (fun _ => u) (fun j => b ^ j.val))).prod := by
  letI : NeZero N := ⟨by omega⟩
  haveI : Fact (1 < N) := ⟨by omega⟩
  intro g hg
  let eval : List (Unit ⊕ ZMod N) → G := fun w =>
    (w.map (Sum.elim (fun _ => u) (fun j => b ^ j.val))).prod
  let Good : List (Unit ⊕ ZMod N) → Prop := fun w =>
    (∀ x ∈ w, x ≠ Sum.inr 0) ∧
    w.IsChain (fun x y => (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft))
  have hb_zmod : ∀ j₁ j₂ : ZMod N, b ^ j₁.val * b ^ j₂.val = b ^ (j₁ + j₂).val := by
    intro j₁ j₂
    rw [← pow_add, ZMod.val_add]
    have hdiv := Nat.div_add_mod (j₁.val + j₂.val) N
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hb, one_pow, one_mul]
  have huu : u * u = 1 := by simpa [sq] using hu2
  have hconsU : ∀ w, Good w → ∃ w', Good w' ∧ u * eval w = eval w' := by
    intro w ⟨hnz, hch⟩
    cases w with
    | nil => exact ⟨[Sum.inl ()], ⟨by simp, List.isChain_singleton _⟩, by simp [eval]⟩
    | cons x t =>
      cases x with
      | inl _ =>
        refine ⟨t, ⟨fun y hy => hnz y (List.mem_cons_of_mem _ hy), List.IsChain.tail hch⟩, ?_⟩
        simp only [eval, List.map_cons, List.prod_cons, Sum.elim_inl, ← mul_assoc, huu, one_mul]
      | inr j =>
        refine ⟨Sum.inl () :: Sum.inr j :: t, ⟨fun y hy => ?_, ?_⟩, by simp [eval]⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · simp
          · exact hnz y hy
        · rw [List.isChain_cons_cons]; exact ⟨Or.inl ⟨rfl, rfl⟩, hch⟩
  have hconsB : ∀ (j : ZMod N) w, Good w → ∃ w', Good w' ∧ b ^ j.val * eval w = eval w' := by
    intro j w ⟨hnz, hch⟩
    by_cases hj : j = 0
    · exact ⟨w, ⟨hnz, hch⟩, by simp [hj]⟩
    cases w with
    | nil => exact ⟨[Sum.inr j], ⟨by simp [hj], List.isChain_singleton _⟩, by simp [eval]⟩
    | cons x t =>
      cases x with
      | inl a =>
        refine ⟨Sum.inr j :: Sum.inl a :: t, ⟨fun y hy => ?_, ?_⟩, by simp [eval]⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · simp [hj]
          · exact hnz y hy
        · rw [List.isChain_cons_cons]; exact ⟨Or.inr ⟨rfl, rfl⟩, hch⟩
      | inr j' =>
        by_cases hsum : j + j' = 0
        · refine ⟨t, ⟨fun y hy => hnz y (List.mem_cons_of_mem _ hy), List.IsChain.tail hch⟩, ?_⟩
          simp only [eval, List.map_cons, List.prod_cons, Sum.elim_inr, ← mul_assoc, hb_zmod, hsum,
            ZMod.val_zero, pow_zero, one_mul]
        · refine ⟨Sum.inr (j + j') :: t, ⟨fun y hy => ?_, ?_⟩, ?_⟩
          · rcases List.mem_cons.mp hy with rfl | hy
            · simp [hsum]
            · exact hnz y (List.mem_cons_of_mem _ hy)
          · cases t with
            | nil => exact List.isChain_singleton _
            | cons y t' => rw [List.isChain_cons_cons] at hch ⊢; exact ⟨by simpa using hch.1, hch.2⟩
          · simp only [eval, List.map_cons, List.prod_cons, Sum.elim_inr, ← mul_assoc, hb_zmod]
  have hmul : ∀ w₁ w₂, Good w₁ → Good w₂ → ∃ w', Good w' ∧ eval w₁ * eval w₂ = eval w' := by
    intro w₁; induction w₁ with
    | nil => intro w₂ _ hw₂; exact ⟨w₂, hw₂, by simp [eval]⟩
    | cons x t ih =>
      intro w₂ hw₁ hw₂
      obtain ⟨wm, hwm, heqm⟩ := ih w₂ ⟨fun y hy => hw₁.1 y (List.mem_cons_of_mem _ hy), List.IsChain.tail hw₁.2⟩ hw₂
      cases x with
      | inl _ =>
        obtain ⟨w', hw', heq'⟩ := hconsU wm hwm
        exact ⟨w', hw', by simp only [eval, List.map_cons, List.prod_cons, Sum.elim_inl, mul_assoc, heqm, heq']⟩
      | inr j =>
        obtain ⟨w', hw', heq'⟩ := hconsB j wm hwm
        exact ⟨w', hw', by simp only [eval, List.map_cons, List.prod_cons, Sum.elim_inr, mul_assoc, heqm, heq']⟩
  let S : Subgroup G :=
    { carrier := {x | ∃ w, Good w ∧ x = eval w}
      one_mem' := ⟨[], ⟨by simp, List.isChain_nil⟩, by simp [eval]⟩
      mul_mem' := by rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩; exact hmul w₁ w₂ hw₁ hw₂
      inv_mem' := by
        rintro _ ⟨w, hw, rfl⟩
        let rev := w.reverse.map (Sum.elim (fun _ => Sum.inl ()) (fun j => Sum.inr (-j)))
        have hrev : Good rev := by
          constructor
          · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            have hy' := hw.1 y (List.mem_reverse.mp hy)
            cases y with
            | inl _ => simp
            | inr j => simp at hy' ⊢; exact hy'
          · have hch_r : w.reverse.IsChain (fun x y => (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)) := by
              rw [List.isChain_reverse]; exact hw.2.imp fun a b h => by tauto
            exact List.isChain_map_of_isChain _ (fun a b h => by cases a <;> cases b <;> simp at h ⊢) hch_r
        refine ⟨rev, hrev, ?_⟩
        clear hrev
        induction w with
        | nil => simp [eval, rev]
        | cons x t ih =>
          simp only [eval, rev, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]
          rw [ih ⟨fun y hy => hw.1 y (List.mem_cons_of_mem _ hy), List.IsChain.tail hw.2⟩]
          congr 1
          cases x with
          | inl _ =>
            simp only [Sum.elim_inl]
            apply mul_left_cancel (a := u); rw [mul_inv_cancel, huu]
          | inr j =>
            simp only [Sum.elim_inr]
            apply mul_left_cancel (a := b ^ j.val)
            rw [mul_inv_cancel, hb_zmod, add_neg_cancel, ZMod.val_zero, pow_zero] }
  have hle : Subgroup.zpowers u ⊔ Subgroup.zpowers b ≤ S := sup_le
    (Subgroup.zpowers_le.mpr ⟨[Sum.inl ()], ⟨by simp, List.isChain_singleton _⟩, by simp [eval]⟩)
    (Subgroup.zpowers_le.mpr (by
      have h1 : (1 : ZMod N) ≠ 0 := fun h => by
        have := congrArg ZMod.val h; rw [ZMod.val_one, ZMod.val_zero] at this; exact one_ne_zero this
      exact ⟨[Sum.inr 1], ⟨by simp [h1], List.isChain_singleton _⟩, by simp [eval, ZMod.val_one]⟩))
  obtain ⟨w, ⟨h1, h2⟩, h3⟩ := hle hg
  exact ⟨w, h1, h2, h3⟩

/-- **Direct topological discreteness in symplectic type (Part III, §15, odd `N ≥ 3`, `1 ≤ r ≤ R`)**. -/
theorem dwork_discrete_odd {N r : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    IsDiscreteSubgroup (dworkConfig N r hN hr1 hrR).baseTriple.modelGeneratedGroup := by
  let C := dworkConfig N r hN hr1 hrR
  let S := C.lagrangianSystem
  let cert := dworkSympCert hN hodd hr1 hrR
  -- Prove discreteness on `A × A` first, then conjugate via `realizationEquiv`!
  let ΓS : Subgroup (((Fin r → ℝ) × (Fin r → ℝ)) ≃ₗ[ℝ] ((Fin r → ℝ) × (Fin r → ℝ))) :=
    Subgroup.zpowers S.U ⊔ Subgroup.zpowers S.B
  have hconj_eq : C.baseTriple.modelGeneratedGroup =
      ΓS.map (conjEquiv C.realizationEquiv).toMonoidHom := by
    rw [C.baseTriple.modelGeneratedGroup_eq_zpowers_U_B, Subgroup.map_sup, MonoidHom.map_zpowers,
      MonoidHom.map_zpowers]
    have hU : conjEquiv C.realizationEquiv S.U = C.baseTriple.system.U := by
      apply LinearEquiv.ext; intro v
      have := C.realizationHom.map_U (C.realizationEquiv.symm v)
      simpa [conjEquiv, AngleConfig.realizationHom] using this
    have hB : conjEquiv C.realizationEquiv S.B = C.baseTriple.system.B := by
      apply LinearEquiv.ext; intro v
      have := C.realizationHom.map_X (C.realizationEquiv.symm v)
      simpa [conjEquiv, AngleConfig.realizationHom, HGM.RankOneSystem.B_apply] using congrArg Neg.neg this
    simp only [MulEquiv.coe_toMonoidHom, hU, hB]
  rw [hconj_eq]
  apply isDiscreteSubgroup_of_conj C.realizationEquiv ΓS
  -- Work directly on `A × A` with `cert = dworkSympCert`!
  letI : NeZero N := ⟨by omega⟩
  haveI : Fact (1 < N) := ⟨by omega⟩
  have hBN : S.B ^ N = 1 := S.B_pow_eq_one_of_odd_linearAntiperiod hodd cert.antiperiod
  obtain ⟨p, hp_int⟩ := cert.interior_C
  let q := S.E p
  have hq_int : q ∈ interior (S.E '' (cert.C : Set _)) := by
    let hE_homeo := S.E.toContinuousLinearEquiv.toHomeomorph
    have hmem : hE_homeo p ∈ interior (hE_homeo '' (cert.C : Set _)) := by
      rw [← hE_homeo.image_interior]
      exact Set.mem_image_of_mem _ hp_int
    exact hmem
  -- Define closed set K = ⋃_{0 < j < N} (Y_j ∪ (-Y_j))!
  let Y (j : ℕ) : Set ((Fin r → ℝ) × (Fin r → ℝ)) := evenPhase S.X.toLinearMap S.E.toLinearMap cert.C j
  let K : Set ((Fin r → ℝ) × (Fin r → ℝ)) := ⋃ j ∈ Finset.Ioo 0 N, (Y j ∪ Neg.neg '' Y j)
  have hK_closed : IsClosed K := by
    refine isClosed_biUnion_finset fun j _ => ?_
    have hY_cl : IsClosed (Y j) := by
      have h1 : Y j = ((S.X ^ j).toContinuousLinearEquiv.toHomeomorph '' (cert.C : Set _)) ∪
          (((S.X ^ j) * S.E).toContinuousLinearEquiv.toHomeomorph '' (cert.C : Set _)) := by
        ext v; simp only [Y, evenPhase, Set.mem_union, Set.mem_image]
        have hpow : ∀ (m : ℕ) (w : (Fin r → ℝ) × (Fin r → ℝ)), (S.X.toLinearMap ^ m) w = (S.X ^ m) w := by
          intro m; induction m with
          | zero => intro w; rfl
          | succ k ih => intro w; rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ih]; rfl
        constructor
        · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
          · left; exact ⟨w, hw, (hpow j w).symm⟩
          · right; exact ⟨w, hw, (hpow j (S.E w)).symm⟩
        · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
          · left; exact ⟨w, hw, hpow j w⟩
          · right; exact ⟨w, hw, hpow j (S.E w)⟩
      rw [h1]
      exact ((S.X ^ j).toContinuousLinearEquiv.toHomeomorph.isClosedMap _ cert.closed_C).union
        (((S.X ^ j) * S.E).toContinuousLinearEquiv.toHomeomorph.isClosedMap _ cert.closed_C)
    exact hY_cl.union ((Homeomorph.neg _).isClosedMap _ hY_cl)
  -- Separate p and q from K via `c > 0` and `h < 0` on `int(C) ∪ int(EC)`!
  have hc_ne : S.c ≠ 0 := fun h0 => by
    have := congrArg (fun f => f S.e) h0; simp [S.c_e] at this
  have hphi_ne : S.φ ≠ 0 := fun h0 => by
    have := congrArg (fun f => f (C.w, 0)) h0
    simp only [LinearMap.zero_apply] at this
    have hval : S.φ (C.w, 0) = C.lambdaTheta C.w := by
      change -(C.lambdaTheta 0 + C.lambdaTheta (-C.w - 0)) = C.lambdaTheta C.w
      simp [map_neg]
    rw [hval] at this; linarith [C.lambdaTheta_w_pos]
  have hp_c : 0 < S.c p := strict_pos_on_interior S.c hc_ne cert.C cert.c_C hp_int
  have hp_phi : 0 < S.φ p := strict_pos_on_interior S.φ hphi_ne cert.C cert.phi_C hp_int
  have hp_h : S.h p < 0 := by
    have : S.φ p = -(S.c p + S.h p) := rfl
    linarith
  have hq_c : 0 < S.c q := by
    have hh : S.h p = -S.c q := S.h_eq_neg_c_E p
    linarith
  have hq_h : S.h q < 0 := by
    have : S.h q = -S.c p := S.h_E p
    linarith
  have hp_not_K : p ∉ K := by
    simp only [K, Set.mem_iUnion, Finset.mem_Ioo, Set.mem_union, Set.mem_image, not_exists]
    intro j hj hmem
    rcases hmem with hY | ⟨y, hy, hyneg⟩
    · linarith [cert.h_Y j hj.1 hj.2 p hY]
    · have hc_y := cert.c_Y j hj.1 hj.2 y hy
      have : S.c p = -S.c y := by rw [← hyneg, map_neg]
      linarith
  have hq_not_K : q ∉ K := by
    simp only [K, Set.mem_iUnion, Finset.mem_Ioo, Set.mem_union, Set.mem_image, not_exists]
    intro j hj hmem
    rcases hmem with hY | ⟨y, hy, hyneg⟩
    · linarith [cert.h_Y j hj.1 hj.2 q hY]
    · have hc_y := cert.c_Y j hj.1 hj.2 y hy
      have : S.c q = -S.c y := by rw [← hyneg, map_neg]
      linarith
  -- Closure of signed cone transitions!
  let Cs : Set ((Fin r → ℝ) × (Fin r → ℝ)) := (cert.C : Set _) ∪ Neg.neg '' (cert.C : Set _)
  let ECs : Set ((Fin r → ℝ) × (Fin r → ℝ)) := (S.E '' (cert.C : Set _)) ∪ Neg.neg '' (S.E '' (cert.C : Set _))
  have hpow_lm : ∀ (k : ℕ) (v : (Fin r → ℝ) × (Fin r → ℝ)), (S.X.toLinearMap ^ k) v = (S.X ^ k) v := by
    intro k; induction k with
    | zero => intro v; rfl
    | succ m ih => intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ih]; rfl
  have hBj_map : ∀ (j : ZMod N), j ≠ 0 → ∀ v ∈ Cs ∪ ECs, (S.B ^ j.val) v ∈ K := by
    intro j hj v hv
    have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun h => hj ((ZMod.val_eq_zero j).mp h)
    have hjN : j.val < N := j.val_lt
    have hBv : (S.B ^ j.val) v = (-1 : ℝ) ^ j.val • (S.X ^ j.val) v := by
      induction j.val with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', LinearEquiv.mul_apply, ih, map_smul, pow_succ' S.X, LinearEquiv.mul_apply,
          pow_succ', mul_smul]
        change (-1 : ℝ) ^ m • (-S.X _) = (-1 : ℝ) • ((-1 : ℝ) ^ m • S.X _)
        rw [neg_one_smul, smul_neg]
    have hX_mem : ∀ w ∈ (cert.C : Set _) ∪ S.E '' (cert.C : Set _), (S.X ^ j.val) w ∈ Y j.val := by
      intro w hw
      rcases hw with hw | ⟨u, hu, rfl⟩
      · exact Or.inl ⟨w, hw, hpow_lm j.val w⟩
      · exact Or.inr ⟨u, hu, hpow_lm j.val (S.E u)⟩
    have hsign_mem : ∀ w ∈ Y j.val, (-1 : ℝ) ^ j.val • w ∈ K ∧ -((-1 : ℝ) ^ j.val • w) ∈ K := by
      intro w hw
      rcases Nat.even_or_odd j.val with hev | hod
      · rw [Even.neg_one_pow hev, one_smul]
        exact ⟨Set.mem_biUnion (Finset.mem_Ioo.mpr ⟨hj0, hjN⟩) (Or.inl hw),
          Set.mem_biUnion (Finset.mem_Ioo.mpr ⟨hj0, hjN⟩) (Or.inr ⟨w, hw, rfl⟩)⟩
      · simp only [Odd.neg_one_pow hod, neg_smul, one_smul, neg_neg]
        exact ⟨Set.mem_biUnion (Finset.mem_Ioo.mpr ⟨hj0, hjN⟩) (Or.inr ⟨w, hw, rfl⟩),
          Set.mem_biUnion (Finset.mem_Ioo.mpr ⟨hj0, hjN⟩) (Or.inl hw)⟩
    rw [hBv]
    rcases hv with (hv | ⟨w, hw, rfl⟩) | (hv | ⟨w, hw, rfl⟩)
    · exact (hsign_mem _ (hX_mem v (Or.inl hv))).1
    · rw [map_neg, smul_neg]; exact (hsign_mem _ (hX_mem w (Or.inl hw))).2
    · exact (hsign_mem _ (hX_mem v (Or.inr hv))).1
    · rw [map_neg, smul_neg]; exact (hsign_mem _ (hX_mem w (Or.inr hw))).2
  have hU_pow_Cs : ∀ (m : ℕ), ∀ v ∈ Cs, (S.U ^ m) v ∈ Cs := by
    intro m; induction m with
    | zero => intro v hv; simpa using hv
    | succ m ih =>
      intro v hv
      rw [pow_succ', LinearEquiv.mul_apply]
      rcases ih v hv with hw | ⟨w, hw, heq⟩
      · exact Or.inl (cert.U_C _ hw)
      · exact Or.inr ⟨S.U w, cert.U_C w hw, by rw [← heq, map_neg]⟩
  have hU_pos_K : ∀ (m : ℕ), 0 < m → ∀ v ∈ K, (S.U ^ m) v ∈ Cs := by
    intro m hm v hv
    have hm1 : m = (m - 1) + 1 := by omega
    rw [hm1, pow_succ, LinearEquiv.mul_apply]
    apply hU_pow_Cs (m - 1)
    simp only [K, Set.mem_iUnion, Finset.mem_Ioo, Set.mem_union, Set.mem_image] at hv
    obtain ⟨j, hj, hmem⟩ := hv
    rcases hmem with hY | ⟨y, hy, rfl⟩
    · exact Or.inr ⟨-(S.U v), cert.negU_Y j hj.1 hj.2 v hY, neg_neg _⟩
    · refine Or.inl ?_
      have := cert.negU_Y j hj.1 hj.2 y hy
      simpa [map_neg] using this
  have hE_K : ∀ v ∈ K, S.E v ∈ K := by
    intro v hv
    simp only [K, Set.mem_iUnion, Finset.mem_Ioo, Set.mem_union, Set.mem_image] at hv ⊢
    obtain ⟨j, hj, hmem⟩ := hv
    have hEX : ∀ w, S.E ((S.X ^ j) w) = -((S.X ^ (N - j)) (S.E w)) := by
      intro w
      -- E X^j = X^{-j} E = -X^{N - j} E since X^N = -I!
      have h1 : ∀ k : ℕ, S.E ((S.X ^ k) w) = ((S.X⁻¹) ^ k) (S.E w) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', LinearEquiv.mul_apply, S.E_X, ih, pow_succ', LinearEquiv.mul_apply]; rfl
      rw [h1 j]
      have hXN : (S.X ^ N) (S.E w) = -(S.E w) := by
        rw [← hpow_lm N, cert.antiperiod]; rfl
      have hsplit : S.X ^ N = S.X ^ j * S.X ^ (N - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj.2.le]
      have h2 := congrArg (S.X⁻¹ ^ j) hXN
      rw [hsplit, LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, map_neg] at h2
      have hcancel : S.X⁻¹ ^ j * S.X ^ j = 1 := by rw [inv_pow, inv_mul_cancel]
      rw [hcancel] at h2
      change (S.X ^ (N - j)) (S.E w) = -(S.X⁻¹ ^ j) (S.E w) at h2
      rw [h2, neg_neg]
    refine ⟨N - j, ⟨by omega, by omega⟩, ?_⟩
    have hEY : ∀ y ∈ Y j, S.E y ∈ Neg.neg '' Y (N - j) := by
      intro y hy
      rcases hy with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · refine ⟨(S.X ^ (N - j)) (S.E w), Or.inr ⟨w, hw, hpow_lm _ _⟩, ?_⟩
        change -((S.X ^ (N - j)) (S.E w)) = S.E ((S.X.toLinearMap ^ j) w)
        rw [hpow_lm, hEX w]
      · refine ⟨(S.X ^ (N - j)) w, Or.inl ⟨w, hw, hpow_lm _ _⟩, ?_⟩
        change -((S.X ^ (N - j)) w) = S.E ((S.X.toLinearMap ^ j) (S.E w))
        rw [hpow_lm, hEX (S.E w), S.E_involutive]
    rcases hmem with hY | ⟨y, hy, rfl⟩
    · exact Or.inr (hEY v hY)
    · obtain ⟨z, hz, heq⟩ := hEY y hy
      rw [map_neg, ← heq, neg_neg]; exact Or.inl hz
  have hEU_inv : ∀ (k : ℤ) (v : (Fin r → ℝ) × (Fin r → ℝ)), (S.U ^ k) v = S.E ((S.U ^ (-k)) (S.E v)) := by
    have hEUE : S.E * S.U * S.E = S.U⁻¹ := by
      apply LinearEquiv.ext; intro v; exact S.E_U_E v
    intro k v
    have h1 : S.E * (S.U ^ (-k)) * S.E = S.U ^ k := by
      have hEinv : S.E⁻¹ = S.E := by
        apply LinearEquiv.ext; intro w
        exact S.E.symm_apply_eq.mpr (S.E_involutive w).symm
      have hconj : S.E * (S.U ^ (-k)) * S.E⁻¹ = (S.E * S.U * S.E⁻¹) ^ (-k) := (conj_zpow ..).symm
      rw [hEinv] at hconj
      rw [hconj, hEUE, inv_zpow, zpow_neg, inv_inv]
    exact (congrArg (fun f => f v) h1).symm
  have hU_neg_K : ∀ (k : ℤ), k < 0 → ∀ v ∈ K, (S.U ^ k) v ∈ ECs := by
    intro k hk v hv
    rw [hEU_inv]
    have hmk : 0 < (-k).toNat := by omega
    have hcast : -k = ((-k).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    rw [hcast, zpow_natCast]
    rcases hU_pos_K (-k).toNat hmk (S.E v) (hE_K v hv) with h1 | ⟨w, hw, heq⟩
    · exact Or.inl ⟨_, h1, rfl⟩
    · exact Or.inr ⟨S.E w, ⟨w, hw, rfl⟩, by rw [← heq, map_neg]⟩
  -- Key word action lemma: any reduced word starting with `inr j` sends `p` or `q` into `K`!
  let eval : List (ℤ ⊕ ZMod N) → (((Fin r → ℝ) × (Fin r → ℝ)) ≃ₗ[ℝ] ((Fin r → ℝ) × (Fin r → ℝ))) :=
    fun w => (w.map (Sum.elim (fun k => S.U ^ k) (fun j => S.B ^ j.val))).prod
  have hword_action_aux : ∀ (n : ℕ) (w : List (ℤ ⊕ ZMod N)), w.length ≤ n →
      (∀ x ∈ w, x ≠ Sum.inl 0 ∧ x ≠ Sum.inr 0) →
      w.IsChain (fun x y => (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)) →
      ∀ j : ZMod N, j ≠ 0 → (∀ x, w.head? = some x → x.isLeft) →
      (eval (Sum.inr j :: w)) p ∈ K ∨ (eval (Sum.inr j :: w)) q ∈ K := by
    intro n; induction n with
    | zero =>
      intro w hlen _ _ j hj _
      cases w with
      | nil =>
        left
        simp only [eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Sum.elim_inr, mul_one]
        exact hBj_map j hj p (Or.inl (Or.inl (interior_subset hp_int)))
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro w hlen hnz hch j hj hhead
      cases w with
      | nil =>
        left
        simp only [eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Sum.elim_inr, mul_one]
        exact hBj_map j hj p (Or.inl (Or.inl (interior_subset hp_int)))
      | cons x t =>
        cases x with
        | inr j' => simp at hhead
        | inl k =>
          have hk0 : k ≠ 0 := by have := (hnz (Sum.inl k) (List.mem_cons_self ..)).1; simpa using this
          cases t with
          | nil =>
            simp only [eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Sum.elim_inr,
              Sum.elim_inl, mul_one, LinearEquiv.mul_apply]
            rcases lt_or_gt_of_ne hk0 with hneg | hpos
            · right
              apply hBj_map j hj
              refine Or.inr (Or.inl ?_)
              rw [hEU_inv]
              have hcast : -k = ((-k).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
              rw [hcast, zpow_natCast]
              have hEq : S.E q = p := S.E_involutive p
              rw [hEq]
              have hUp : ∀ m : ℕ, (S.U ^ m) p ∈ cert.C := by
                intro m; induction m with
                | zero => exact interior_subset hp_int
                | succ m ihm => rw [pow_succ', LinearEquiv.mul_apply]; exact cert.U_C _ ihm
              exact ⟨(S.U ^ (-k).toNat) p, hUp _, rfl⟩
            · left
              apply hBj_map j hj
              refine Or.inl ?_
              have hcast : k = k.toNat := (Int.toNat_of_nonneg (by omega)).symm
              rw [hcast, zpow_natCast]
              exact hU_pow_Cs k.toNat p (Or.inl (interior_subset hp_int))
          | cons y t' =>
            cases y with
            | inl _ => rw [List.isChain_cons_cons] at hch; simp at hch
            | inr j' =>
              have hj'0 : j' ≠ 0 := by
                have := (hnz (Sum.inr j') (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
                simpa using this
              have ht'_head : ∀ z, t'.head? = some z → z.isLeft := by
                intro z hz; cases t' with
                | nil => simp at hz
                | cons z' t'' =>
                  simp only [List.head?_cons, Option.some.injEq] at hz; subst hz
                  rw [List.isChain_cons_cons, List.isChain_cons_cons] at hch
                  rcases hch.2.1 with ⟨h1, _⟩ | ⟨_, h2⟩
                  · simp at h1
                  · exact h2
              have hrec := ih t' (by simp at hlen; omega)
                (fun z hz => hnz z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
                (List.IsChain.tail (List.IsChain.tail hch)) j' hj'0 ht'_head
              simp only [eval, List.map_cons, List.prod_cons, Sum.elim_inr, Sum.elim_inl,
                LinearEquiv.mul_apply] at hrec ⊢
              rcases hrec with hpK | hqK
              · left
                apply hBj_map j hj
                rcases lt_or_gt_of_ne hk0 with hneg | hpos
                · exact Or.inr (hU_neg_K k hneg _ hpK)
                · have hcast : k = k.toNat := (Int.toNat_of_nonneg (by omega)).symm
                  rw [hcast, zpow_natCast]
                  exact Or.inl (hU_pos_K k.toNat (by omega) _ hpK)
              · right
                apply hBj_map j hj
                rcases lt_or_gt_of_ne hk0 with hneg | hpos
                · exact Or.inr (hU_neg_K k hneg _ hqK)
                · have hcast : k = k.toNat := (Int.toNat_of_nonneg (by omega)).symm
                  rw [hcast, zpow_natCast]
                  exact Or.inl (hU_pos_K k.toNat (by omega) _ hqK)
  have hword_action : ∀ (w : List (ℤ ⊕ ZMod N)),
      (∀ x ∈ w, x ≠ Sum.inl 0 ∧ x ≠ Sum.inr 0) →
      w.IsChain (fun x y => (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)) →
      ∀ j : ZMod N, j ≠ 0 → (∀ x, w.head? = some x → x.isLeft) →
      (eval (Sum.inr j :: w)) p ∈ K ∨ (eval (Sum.inr j :: w)) q ∈ K :=
    fun w => hword_action_aux w.length w le_rfl
  -- Construct open neighborhood `U` of `ContinuousLinearMap.id`!
  let V := (Fin r → ℝ) × (Fin r → ℝ)
  let evP : (V →L[ℝ] V) →ₗ[ℝ] V :=
    { toFun := fun L => L p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let evQ : (V →L[ℝ] V) →ₗ[ℝ] V :=
    { toFun := fun L => L q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let BC := S.B.toContinuousLinearEquiv
  let conjB : (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) :=
    { toFun := fun L => BC.toContinuousLinearMap.comp (L.comp BC.symm.toContinuousLinearMap)
      map_add' := fun L₁ L₂ => ContinuousLinearMap.ext fun v => by simp
      map_smul' := fun a L => ContinuousLinearMap.ext fun v => by simp }
  let v0 : V := (C.w, 0)
  have hphi_v0 : S.φ v0 = C.lambdaTheta C.w := by
    change -(C.lambdaTheta 0 + C.lambdaTheta (-C.w - 0)) = C.lambdaTheta C.w; simp [map_neg]
  have hUk_v0 : ∀ k : ℤ, (S.U ^ k) v0 = v0 + (k : ℝ) • (S.φ v0 • S.e) := by
    have hU_nat : ∀ m : ℕ, (S.U ^ m) v0 = v0 + (m : ℝ) • (S.φ v0 • S.e) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', LinearEquiv.mul_apply, ih, S.U_apply, map_add, map_smul, map_smul]
        have hphie : S.φ S.e = 0 := by
          change -(C.lambdaTheta C.oneA + C.lambdaTheta (-0 - C.oneA)) = 0; simp [map_neg]
        rw [hphie, smul_zero, smul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
    have hU_inv : ∀ w, S.U⁻¹ w = w - S.φ w • S.e := by
      intro w
      apply S.U.injective
      rw [← LinearEquiv.mul_apply, mul_inv_cancel, map_sub, map_smul, S.U_apply, S.U_apply]
      have hphie : S.φ S.e = 0 := by
        change -(C.lambdaTheta C.oneA + C.lambdaTheta (-0 - C.oneA)) = 0; simp [map_neg]
      rw [hphie, zero_smul, add_zero]; change w = w + S.φ w • S.e - S.φ w • S.e; abel
    have hU_neg : ∀ m : ℕ, (S.U⁻¹ ^ m) v0 = v0 - (m : ℝ) • (S.φ v0 • S.e) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', LinearEquiv.mul_apply, ih, hU_inv, map_sub, map_smul, map_smul]
        have hphie : S.φ S.e = 0 := by
          change -(C.lambdaTheta C.oneA + C.lambdaTheta (-0 - C.oneA)) = 0; simp [map_neg]
        rw [hphie, smul_zero, smul_zero, sub_zero, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
    intro k
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast, Int.cast_natCast]; exact hU_nat m
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Int.cast_neg, Int.cast_natCast, neg_smul, ← sub_eq_add_neg]
      exact hU_neg m
  let ev_v0 : (V →L[ℝ] V) →ₗ[ℝ] ℝ :=
    { toFun := fun L => S.c (L v0)
      map_add' := fun L₁ L₂ => by simp [map_add]
      map_smul' := fun a L => by simp [map_smul] }
  have hev_v0_id : ev_v0 (ContinuousLinearMap.id ℝ V) = 0 := by
    change C.lambdaTheta 0 = 0; simp
  have hev_v0_Uk : ∀ k : ℤ, ev_v0 (S.U ^ k).toContinuousLinearEquiv.toContinuousLinearMap =
      (k : ℝ) * C.lambdaTheta C.w := by
    intro k
    change S.c ((S.U ^ k) v0) = _
    rw [hUk_v0, map_add, map_smul, map_smul, S.c_e, hphi_v0]
    have hc0 : S.c v0 = 0 := by change C.lambdaTheta 0 = 0; simp
    rw [hc0, zero_add, smul_eq_mul, smul_eq_mul, mul_one]
  let Uopen : Set (V →L[ℝ] V) :=
    (evP ⁻¹' Kᶜ) ∩ (evQ ⁻¹' Kᶜ) ∩ ((evP.comp conjB) ⁻¹' Kᶜ) ∩ ((evQ.comp conjB) ⁻¹' Kᶜ) ∩
    {L | |ev_v0 L| < C.lambdaTheta C.w}
  refine ⟨Uopen, ?_, ?_, ?_⟩
  · refine ((((hK_closed.isOpen_compl.preimage evP.continuous_of_finiteDimensional).inter
      (hK_closed.isOpen_compl.preimage evQ.continuous_of_finiteDimensional)).inter
      (hK_closed.isOpen_compl.preimage (evP.comp conjB).continuous_of_finiteDimensional)).inter
      (hK_closed.isOpen_compl.preimage (evQ.comp conjB).continuous_of_finiteDimensional)).inter ?_
    exact isOpen_lt (continuous_abs.comp ev_v0.continuous_of_finiteDimensional) continuous_const
  · refine ⟨⟨⟨⟨hp_not_K, hq_not_K⟩, ?_⟩, ?_⟩, ?_⟩
    · change S.B (S.B.symm p) ∉ K; simpa using hp_not_K
    · change S.B (S.B.symm q) ∉ K; simpa using hq_not_K
    · change |ev_v0 (ContinuousLinearMap.id ℝ V)| < C.lambdaTheta C.w
      rw [hev_v0_id, abs_zero]; exact C.lambdaTheta_w_pos
  · intro g hg hgU
    obtain ⟨w, hnz, hch, rfl⟩ := exists_reduced_word_symp S.U S.B (by omega) hBN g hg
    cases w with
    | nil => simp
    | cons x t =>
      cases x with
      | inr j =>
        have hj0 : j ≠ 0 := by have := (hnz (Sum.inr j) (List.mem_cons_self ..)).2; simpa using this
        have ht_head : ∀ z, t.head? = some z → z.isLeft := by
          intro z hz; cases t with
          | nil => simp at hz
          | cons z' t' =>
            simp only [List.head?_cons, Option.some.injEq] at hz; subst hz
            rw [List.isChain_cons_cons] at hch
            rcases hch.1 with ⟨h1, _⟩ | ⟨_, h2⟩
            · simp at h1
            · exact h2
        rcases hword_action t (fun z hz => hnz z (List.mem_cons_of_mem _ hz)) (List.IsChain.tail hch) j hj0 ht_head with hpK | hqK
        · exact (hgU.1.1.1.1 hpK).elim
        · exact (hgU.1.1.1.2 hqK).elim
      | inl k =>
        cases t with
        | nil =>
          have hk0 : k ≠ 0 := by have := (hnz (Sum.inl k) (List.mem_cons_self ..)).1; simpa using this
          have hlt : |ev_v0 (eval [Sum.inl k]).toContinuousLinearEquiv.toContinuousLinearMap| < C.lambdaTheta C.w := hgU.2
          have heval1 : eval [Sum.inl k] = S.U ^ k := by simp [eval]
          rw [heval1, hev_v0_Uk, abs_mul, abs_of_pos C.lambdaTheta_w_pos] at hlt
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast (Int.one_le_abs hk0)
          nlinarith [C.lambdaTheta_w_pos]
        | cons y t' =>
          have h1ne : (1 : ZMod N) ≠ 0 := fun h => by
            have := congrArg ZMod.val h; rw [ZMod.val_one, ZMod.val_zero] at this; exact one_ne_zero this
          have hright : ∃ t_new : List (ℤ ⊕ ZMod N),
              (∀ z ∈ t_new, z ≠ Sum.inl 0 ∧ z ≠ Sum.inr 0) ∧
              t_new.IsChain (fun a b => (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft)) ∧
              (∀ z, t_new.head? = some z → z.isLeft) ∧
              eval (Sum.inr 1 :: t_new) = S.B * eval (Sum.inl k :: y :: t') * S.B⁻¹ := by
            have hne_yt : (y :: t') ≠ [] := List.cons_ne_nil _ _
            let pre := (y :: t').dropLast
            have hdecomp0 : y :: t' = pre ++ [(y :: t').getLast hne_yt] :=
              (List.dropLast_append_getLast hne_yt).symm
            generalize hl : (y :: t').getLast hne_yt = l
            rw [hl] at hdecomp0
            have hB1 : S.B ^ (1 : ZMod N).val = S.B := by simp [ZMod.val_one]
            have hBm1 : S.B ^ (-1 : ZMod N).val = S.B⁻¹ := by
              have hadd : (1 : ZMod N).val + (-1 : ZMod N).val = N := by
                have h0 := ZMod.val_add (1 : ZMod N) (-1 : ZMod N)
                rw [add_neg_cancel, ZMod.val_zero] at h0
                have hpos : 0 < (-1 : ZMod N).val := Nat.pos_of_ne_zero fun h =>
                  (neg_ne_zero.mpr h1ne) ((ZMod.val_eq_zero _).mp h)
                have hlt2 := (-1 : ZMod N).val_lt
                rw [ZMod.val_one] at h0 ⊢
                by_cases hlt : 1 + (-1 : ZMod N).val < N
                · rw [Nat.mod_eq_of_lt hlt] at h0; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h0; omega
              apply mul_left_cancel (a := S.B)
              rw [mul_inv_cancel]
              calc S.B * S.B ^ (-1 : ZMod N).val = S.B ^ (1 : ZMod N).val * S.B ^ (-1 : ZMod N).val := by rw [hB1]
                _ = S.B ^ ((1 : ZMod N).val + (-1 : ZMod N).val) := (pow_add _ _ _).symm
                _ = S.B ^ N := by rw [hadd]
                _ = 1 := hBN
            cases l with
            | inl k_last =>
              refine ⟨(Sum.inl k :: y :: t') ++ [Sum.inr (-1)], ?_, ?_, by simp, ?_⟩
              · intro z hz
                rcases List.mem_append.mp hz with hz | hz
                · exact hnz z hz
                · rw [List.mem_singleton.mp hz]; simp [h1ne]
              · rw [List.isChain_append]
                refine ⟨hch, List.isChain_singleton _, ?_⟩
                intro a ha b hb
                have hgl : (Sum.inl k :: y :: t').getLast? = some (Sum.inl k_last) := by
                  rw [List.getLast?_cons, hdecomp0,
                    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
                  rfl
                rw [hgl] at ha
                simp only [Option.mem_def, Option.some.injEq] at ha; subst ha
                simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb; subst hb
                exact Or.inl ⟨rfl, rfl⟩
              · simp only [eval, List.map_cons, List.map_append, List.map_nil, List.prod_cons,
                  List.prod_append, List.prod_nil, Sum.elim_inr, Sum.elim_inl, mul_one, hB1, hBm1,
                  mul_assoc]
            | inr j_last =>
              by_cases hsum0 : j_last + (-1 : ZMod N) = 0
              · refine ⟨Sum.inl k :: pre, ?_, ?_, by simp, ?_⟩
                · intro z hz
                  rcases List.mem_cons.mp hz with rfl | hz
                  · exact hnz _ (List.mem_cons_self ..)
                  · exact hnz z (List.mem_cons_of_mem _ (by rw [hdecomp0]; exact List.mem_append_left _ hz))
                · have hch' : ((Sum.inl k :: pre) ++ [Sum.inr j_last]).IsChain
                      (fun (a b : ℤ ⊕ ZMod N) => (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft)) := by
                    simpa [List.cons_append, hdecomp0] using hch
                  exact (List.isChain_append.mp hch').1
                · have hj_eq : j_last = 1 := by linear_combination hsum0
                  simp only [eval, hdecomp0, List.map_cons, List.map_append, List.map_nil,
                    List.prod_cons, List.prod_append, List.prod_nil, Sum.elim_inr, Sum.elim_inl,
                    mul_one, hj_eq, hB1]
                  group
              · refine ⟨(Sum.inl k :: pre) ++ [Sum.inr (j_last + (-1))], ?_, ?_, by simp, ?_⟩
                · intro z hz
                  rcases List.mem_append.mp hz with hz | hz
                  · rcases List.mem_cons.mp hz with rfl | hz
                    · exact hnz _ (List.mem_cons_self ..)
                    · exact hnz z (List.mem_cons_of_mem _ (by rw [hdecomp0]; exact List.mem_append_left _ hz))
                  · rw [List.mem_singleton.mp hz]; simp [hsum0]
                · have hch_split : ((Sum.inl k :: pre) ++ [Sum.inr j_last]).IsChain
                      (fun (a b : ℤ ⊕ ZMod N) => (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft)) := by
                    simpa [List.cons_append, hdecomp0] using hch
                  have hch' := List.isChain_append.mp hch_split
                  rw [List.isChain_append]
                  refine ⟨hch'.1, List.isChain_singleton _, fun a ha b hb => ?_⟩
                  have := hch'.2.2 a ha (Sum.inr j_last) (by simp)
                  simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb; subst hb
                  simpa using this
                · have hpow_add : S.B ^ j_last.val * S.B⁻¹ = S.B ^ (j_last + (-1 : ZMod N)).val := by
                    rw [← hBm1, ← pow_add, ZMod.val_add]
                    have hdiv := Nat.div_add_mod (j_last.val + (-1 : ZMod N).val) N
                    conv_lhs => rw [← hdiv, pow_add, pow_mul, hBN, one_pow, one_mul]
                  simp only [eval, hdecomp0, List.map_cons, List.map_append, List.map_nil,
                    List.prod_cons, List.prod_append, List.prod_nil, Sum.elim_inr, Sum.elim_inl,
                    mul_one, hB1]
                  rw [← hpow_add]; group
          obtain ⟨t_new, hnz_new, hch_new, hhead_new, heq_new⟩ := hright
          rcases hword_action t_new hnz_new hch_new 1 h1ne hhead_new with hpK | hqK
          · rw [heq_new] at hpK; exact (hgU.1.1.2 hpK).elim
          · rw [heq_new] at hqK; exact (hgU.1.2 hqK).elim

/-- Abstract topological discreteness from a separated closed `OddFiniteOrder` cone certificate with a
linear separator `ell` that is nonnegative on `C` and negated by `-U` (zero concrete unfolding!). -/
private theorem discrete_of_oddPhased {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (S : HGM.RankOneSystem V) {d N : ℕ} (hN4 : 4 ≤ N) (hev : Even N)
    (hodd_nu : S.ν = -1)
    (cert : OddFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h d N)
    (hsep : cert.Separated) (ell : V →ₗ[ℝ] ℝ) (hell_ne : ell ≠ 0)
    (hell_C : ∀ v ∈ cert.C, 0 ≤ ell v) (hell_negU : ∀ v, ell (-(S.U v)) = -ell v) :
    IsDiscreteSubgroup (Subgroup.zpowers S.U ⊔ Subgroup.zpowers S.B) := by
  classical
  letI : NeZero N := ⟨by omega⟩
  haveI : Fact (1 < N) := ⟨by omega⟩
  have hBN : S.B ^ N = 1 := S.B_pow_eq_one_of_even_linearPeriod hev cert.period
  have hU2 : S.U ^ 2 = 1 := by
    apply LinearEquiv.ext; intro v; exact S.U_involutive_of_odd hodd_nu v
  obtain ⟨p, hp_int⟩ := hsep.1
  let Y (j : ℕ) : Set V := oddPhase S.X.toLinearMap cert.C j
  let K : Set V := ⋃ j ∈ Finset.Ioo 0 N, (Y j ∪ Neg.neg '' Y j)
  have hpow_lm : ∀ (k : ℕ) (v : V), (S.X.toLinearMap ^ k) v = (S.X ^ k) v := by
    intro k; induction k with
    | zero => intro v; rfl
    | succ m ih => intro v; rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ih]; rfl
  have hK_closed : IsClosed K := by
    refine isClosed_biUnion_finset fun j _ => ?_
    have hY_cl : IsClosed (Y j) := by
      have h1 : Y j = ((S.X ^ j).toContinuousLinearEquiv.toHomeomorph '' (cert.C : Set V)) := by
        ext v; simp only [Y, oddPhase, Set.mem_image]
        exact ⟨fun ⟨w, hw, heq⟩ => ⟨w, hw, (hpow_lm j w).symm.trans heq⟩,
          fun ⟨w, hw, heq⟩ => ⟨w, hw, (hpow_lm j w).trans heq⟩⟩
      rw [h1]
      exact (S.X ^ j).toContinuousLinearEquiv.toHomeomorph.isClosedMap _ cert.closed_C
    exact hY_cl.union ((Homeomorph.neg _).isClosedMap _ hY_cl)
  have hc_ne : S.c ≠ 0 := fun h0 => by
    have := congrArg (fun f => f S.e) h0; simp [S.c_e] at this
  have hp_ell : 0 < ell p := strict_pos_on_interior ell hell_ne cert.C hell_C hp_int
  have hp_c : 0 < S.c p := strict_pos_on_interior S.c hc_ne cert.C cert.c_C hp_int
  have hp_not_K : p ∉ K := by
    simp only [K, Set.mem_iUnion, Finset.mem_Ioo, Set.mem_union, Set.mem_image, not_exists]
    intro j hj hmem
    rcases hmem with hY | ⟨y, hy, hyneg⟩
    · have hge : 0 ≤ ell (-(S.U p)) := hell_C _ (cert.negU_Y j hj.1 hj.2 p hY)
      rw [hell_negU] at hge; linarith
    · have hcy := cert.c_Y j hj.1 hj.2 y hy
      have : S.c p = -S.c y := by rw [← hyneg, map_neg]
      linarith
  let Cs : Set V := (cert.C : Set V) ∪ Neg.neg '' (cert.C : Set V)
  have hBv_eq : ∀ (m : ℕ) (v : V), (S.B ^ m) v = (-1 : ℝ) ^ m • (S.X ^ m) v := by
    intro m; induction m with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ', LinearEquiv.mul_apply, ih, map_smul, pow_succ' S.X, LinearEquiv.mul_apply,
        pow_succ', mul_smul]
      change (-1 : ℝ) ^ k • (-S.X _) = (-1 : ℝ) • ((-1 : ℝ) ^ k • S.X _)
      rw [neg_one_smul, smul_neg]
  have hBj_map : ∀ j : ZMod N, j ≠ 0 → ∀ v ∈ Cs, (S.B ^ j.val) v ∈ K := by
    intro j hj v hv
    have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun h => hj ((ZMod.val_eq_zero j).mp h)
    have hjN : j.val < N := j.val_lt
    have hsign_mem : ∀ w ∈ Y j.val, (-1 : ℝ) ^ j.val • w ∈ K ∧ -((-1 : ℝ) ^ j.val • w) ∈ K := by
      intro w hw
      rcases Nat.even_or_odd j.val with hevj | hodj
      · rw [Even.neg_one_pow hevj, one_smul]
        exact ⟨Set.mem_biUnion (Finset.mem_Ioo.mpr ⟨hj0, hjN⟩) (Or.inl hw),
          Set.mem_biUnion (Finset.mem_Ioo.mpr ⟨hj0, hjN⟩) (Or.inr ⟨w, hw, rfl⟩)⟩
      · rw [Odd.neg_one_pow hodj, neg_one_smul, neg_neg]
        exact ⟨Set.mem_biUnion (Finset.mem_Ioo.mpr ⟨hj0, hjN⟩) (Or.inr ⟨w, hw, rfl⟩),
          Set.mem_biUnion (Finset.mem_Ioo.mpr ⟨hj0, hjN⟩) (Or.inl hw)⟩
    rw [hBv_eq]
    rcases hv with hv | ⟨w, hw, rfl⟩
    · exact (hsign_mem _ ⟨v, hv, hpow_lm j.val v⟩).1
    · rw [map_neg, smul_neg]; exact (hsign_mem _ ⟨w, hw, hpow_lm j.val w⟩).2
  have hU_K : ∀ v ∈ K, S.U v ∈ Cs := by
    intro v hv
    simp only [K, Set.mem_iUnion, Finset.mem_Ioo, Set.mem_union, Set.mem_image] at hv
    obtain ⟨j, hj, hmem⟩ := hv
    rcases hmem with hY | ⟨y, hy, rfl⟩
    · exact Or.inr ⟨-(S.U v), cert.negU_Y j hj.1 hj.2 v hY, neg_neg _⟩
    · refine Or.inl ?_
      simpa [map_neg] using cert.negU_Y j hj.1 hj.2 y hy
  let evalZ2 : List (Unit ⊕ ZMod N) → (V ≃ₗ[ℝ] V) := fun w =>
    (w.map (Sum.elim (fun _ => S.U) (fun j => S.B ^ j.val))).prod
  let Good2 : List (Unit ⊕ ZMod N) → Prop := fun w =>
    (∀ x ∈ w, x ≠ Sum.inr 0) ∧
    w.IsChain (fun x y => (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft))
  have hb_zmod : ∀ j₁ j₂ : ZMod N, S.B ^ j₁.val * S.B ^ j₂.val = S.B ^ (j₁ + j₂).val := by
    intro j₁ j₂
    rw [← pow_add, ZMod.val_add]
    have hdiv := Nat.div_add_mod (j₁.val + j₂.val) N
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hBN, one_pow, one_mul]
  have hred2 : ∀ g ∈ Subgroup.zpowers S.U ⊔ Subgroup.zpowers S.B,
      ∃ w : List (Unit ⊕ ZMod N), Good2 w ∧ g = evalZ2 w := fun g hg => by
    obtain ⟨w, h1, h2, h3⟩ := exists_reduced_word_orth S.U S.B (by omega) hU2 hBN g hg
    exact ⟨w, ⟨h1, h2⟩, h3⟩
  have heval2_K_aux : ∀ (n : ℕ) (w : List (Unit ⊕ ZMod N)), w.length ≤ n → Good2 w →
      (∃ j, w.head? = some (Sum.inr j)) → (∃ j', w.getLast? = some (Sum.inr j')) →
      (evalZ2 w) p ∈ K := by
    intro n; induction n with
    | zero =>
      intro w hlen _ ⟨j, hj⟩ _
      cases w with
      | nil => simp at hj
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro w hlen ⟨hnz, hch⟩ ⟨j, hj⟩ ⟨j', hj'⟩
      cases w with
      | nil => simp at hj
      | cons x t =>
        simp only [List.head?_cons, Option.some.injEq] at hj; subst hj
        have hj0 : j ≠ 0 := by have := hnz (Sum.inr j) (List.mem_cons_self ..); simpa using this
        cases t with
        | nil =>
          simp only [evalZ2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            Sum.elim_inr, mul_one]
          exact hBj_map j hj0 p (Or.inl (interior_subset hp_int))
        | cons y t' =>
          cases y with
          | inr _ => rw [List.isChain_cons_cons] at hch; simp at hch
          | inl u =>
            cases t' with
            | nil => simp at hj'
            | cons z t'' =>
              cases z with
              | inl _ => rw [List.isChain_cons_cons, List.isChain_cons_cons] at hch; simp at hch
              | inr j₂ =>
                have hrec := ih (Sum.inr j₂ :: t'') (by simp only [List.length_cons] at hlen ⊢; omega)
                  ⟨fun a ha => hnz a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)),
                    List.IsChain.tail (List.IsChain.tail hch)⟩
                  ⟨j₂, rfl⟩ ⟨j', by simpa using hj'⟩
                simp only [evalZ2, List.map_cons, List.prod_cons, Sum.elim_inr, Sum.elim_inl,
                  LinearEquiv.mul_apply] at hrec ⊢
                exact hBj_map j hj0 _ (hU_K _ hrec)
  have heval2_K : ∀ w : List (Unit ⊕ ZMod N), Good2 w →
      (∃ j, w.head? = some (Sum.inr j)) → (∃ j', w.getLast? = some (Sum.inr j')) →
      (evalZ2 w) p ∈ K := fun w => heval2_K_aux w.length w le_rfl
  let conjBc (c : Fin 3) : (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) :=
    let BC := (S.B ^ c.val).toContinuousLinearEquiv
    { toFun := fun L => BC.toContinuousLinearMap.comp (L.comp BC.symm.toContinuousLinearMap)
      map_add' := fun L₁ L₂ => ContinuousLinearMap.ext fun v => by simp
      map_smul' := fun a L => ContinuousLinearMap.ext fun v => by simp }
  let evP : (V →L[ℝ] V) →ₗ[ℝ] V :=
    { toFun := fun L => L p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Fset : Finset (V →L[ℝ] V) :=
    (insert S.U.toContinuousLinearEquiv.toContinuousLinearMap
      ((Finset.univ : Finset (ZMod N)).image fun j => (S.B ^ j.val).toContinuousLinearEquiv.toContinuousLinearMap)).erase
      (ContinuousLinearMap.id ℝ V)
  let Uopen : Set (V →L[ℝ] V) :=
    (⋂ c : Fin 3, (evP.comp (conjBc c)) ⁻¹' Kᶜ) ∩ (Fset : Set (V →L[ℝ] V))ᶜ
  refine ⟨Uopen, ?_, ?_, ?_⟩
  · refine (isOpen_iInter_of_finite fun c : Fin 3 =>
      hK_closed.isOpen_compl.preimage (evP.comp (conjBc c)).continuous_of_finiteDimensional).inter ?_
    exact Fset.finite_toSet.isClosed.isOpen_compl
  · refine ⟨Set.mem_iInter.mpr fun c => ?_, by simp [Fset]⟩
    change (S.B ^ c.val) ((S.B ^ c.val).symm p) ∉ K
    simpa using hp_not_K
  · intro g hg hgU
    by_contra hgne1
    have hnotF : g.toContinuousLinearEquiv.toContinuousLinearMap ∉ Fset := hgU.2
    obtain ⟨w, hw, rfl⟩ := hred2 g hg
    have hlen2 : 2 ≤ w.length := by
      cases w with
      | nil => exact (hgne1 (by simp [evalZ2])).elim
      | cons x t =>
        cases t with
        | nil =>
          exfalso; apply hnotF
          rw [Finset.mem_erase]
          refine ⟨fun h => hgne1 (LinearEquiv.ext fun v => congrArg (fun L : V →L[ℝ] V => L v) h), ?_⟩
          cases x with
          | inl _ => simp [evalZ2]
          | inr j =>
            simp only [evalZ2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
              Sum.elim_inr, mul_one, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
            right; exact ⟨j, rfl⟩
        | cons _ _ => simp
    have hstrip : ∃ (a b : ZMod N) (mid : List (Unit ⊕ ZMod N)),
        Good2 mid ∧ mid.head? = some (Sum.inl ()) ∧ mid.getLast? = some (Sum.inl ()) ∧
        evalZ2 w = S.B ^ a.val * evalZ2 mid * S.B ^ b.val := by
      have hhead_strip : ∃ (a : ZMod N) (w1 : List (Unit ⊕ ZMod N)),
          Good2 w1 ∧ w1.head? = some (Sum.inl ()) ∧ 1 ≤ w1.length ∧
          evalZ2 w = S.B ^ a.val * evalZ2 w1 := by
        cases w with
        | nil => simp at hlen2
        | cons x t =>
          cases x with
          | inl u => exact ⟨0, Sum.inl u :: t, hw, rfl, by simp, by simp [evalZ2]⟩
          | inr a =>
            cases t with
            | nil => simp at hlen2
            | cons y t' =>
              cases y with
              | inr _ => have hc := hw.2; rw [List.isChain_cons_cons] at hc; simp at hc
              | inl u =>
                exact ⟨a, Sum.inl u :: t', ⟨fun z hz => hw.1 z (List.mem_cons_of_mem _ hz), List.IsChain.tail hw.2⟩,
                  rfl, by simp, by simp [evalZ2]⟩
      obtain ⟨a, w1, hw1, hh1, hlen1, heq1⟩ := hhead_strip
      have hw1_ne : w1 ≠ [] := List.ne_nil_of_length_pos (by omega)
      cases hlast : w1.getLast hw1_ne with
      | inl u =>
        exact ⟨a, 0, w1, hw1, hh1, by rw [List.getLast?_eq_some_getLast hw1_ne, hlast], by simp [heq1]⟩
      | inr b =>
        let mid := w1.dropLast
        have hdecomp : w1 = mid ++ [Sum.inr b] := by
          rw [← hlast]; exact (List.dropLast_append_getLast hw1_ne).symm
        have hmid_ne : mid ≠ [] := by
          intro h0; rw [h0, List.nil_append] at hdecomp; rw [hdecomp] at hh1; simp at hh1
        have hmid_good : Good2 mid :=
          ⟨fun z hz => hw1.1 z (by rw [hdecomp]; exact List.mem_append_left _ hz),
            (List.isChain_append.mp (by rw [← hdecomp]; exact hw1.2)).1⟩
        have hmid_head : mid.head? = some (Sum.inl ()) := by
          rw [hdecomp, List.head?_append_of_ne_nil _ hmid_ne] at hh1; exact hh1
        have hmid_last : mid.getLast? = some (Sum.inl ()) := by
          have hch := (List.isChain_append.mp (by rw [← hdecomp]; exact hw1.2)).2.2
          have hgl := List.getLast?_eq_some_getLast hmid_ne
          have hrel := hch _ (Option.mem_def.mpr hgl) (Sum.inr b) (by simp)
          cases hm : mid.getLast hmid_ne with
          | inl u => rw [hgl, hm]
          | inr _ => rw [hm] at hrel; simp at hrel
        refine ⟨a, b, mid, hmid_good, hmid_head, hmid_last, ?_⟩
        rw [heq1, hdecomp]; simp [evalZ2, mul_assoc]
    obtain ⟨a, b, mid, hmid_good, hmid_head, hmid_last, heq_w⟩ := hstrip
    have hex_c : ∃ c : Fin 3, (c.val : ZMod N) + a ≠ 0 ∧ b + -(c.val : ZMod N) ≠ 0 := by
      have h01 : (0 : ZMod N) ≠ 1 := fun h => by
        have := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_one] at this; exact zero_ne_one this
      have h02 : (0 : ZMod N) ≠ 2 := fun h => by
        have := congrArg ZMod.val h
        rw [ZMod.val_zero, ZMod.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < N)] at this; omega
      have h12 : (1 : ZMod N) ≠ 2 := fun h => by
        have := congrArg ZMod.val h
        rw [ZMod.val_one, ZMod.val_ofNat, Nat.mod_eq_of_lt (by omega : 2 < N)] at this; omega
      by_cases h0 : (0 : ZMod N) + a ≠ 0 ∧ b + -(0 : ZMod N) ≠ 0
      · exact ⟨⟨0, by decide⟩, by simpa using h0⟩
      by_cases h1 : (1 : ZMod N) + a ≠ 0 ∧ b + -(1 : ZMod N) ≠ 0
      · exact ⟨⟨1, by decide⟩, by simpa using h1⟩
      refine ⟨⟨2, by decide⟩, ?_⟩
      simp only [Nat.cast_ofNat]
      push_neg at h0 h1
      constructor
      · intro h2
        have ha2 : a = -2 := by linear_combination h2
        have hb0 : b = 0 := by
          have : (0 : ZMod N) + a ≠ 0 := by rw [zero_add, ha2]; exact neg_ne_zero.mpr h02.symm
          have := h0 this; linear_combination this
        have hb1 : b = 1 := by
          have : (1 : ZMod N) + a ≠ 0 := by rw [ha2]; intro hh; apply h01; linear_combination hh
          have := h1 this; linear_combination this
        exact h01 (hb0.symm.trans hb1)
      · intro h2
        have hb2 : b = 2 := by linear_combination h2
        have ha0 : a = 0 := by
          by_contra ha0
          have := h0 (by simpa using ha0)
          rw [hb2] at this; apply h02; linear_combination -this
        have ha1 : a = -1 := by
          by_contra ha1
          have h1a : (1 : ZMod N) + a ≠ 0 := fun hh => ha1 (by linear_combination hh)
          have := h1 h1a
          rw [hb2] at this; apply h12; linear_combination -this
        rw [ha0] at ha1; exact h01 (by linear_combination -ha1)
    obtain ⟨c, hc1, hc2⟩ := hex_c
    let w_conj : List (Unit ⊕ ZMod N) := (Sum.inr ((c.val : ZMod N) + a) :: mid) ++ [Sum.inr (b + -(c.val : ZMod N))]
    have hw_conj_good : Good2 w_conj := by
      constructor
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · rcases List.mem_cons.mp hz with rfl | hz
          · simp [hc1]
          · exact hmid_good.1 z hz
        · rw [List.mem_singleton.mp hz]; simp [hc2]
      · rw [List.isChain_append]
        refine ⟨?_, List.isChain_singleton _, fun x hx y hy => ?_⟩
        · cases mid with
          | nil => simp at hmid_head
          | cons m0 ms =>
            simp only [List.head?_cons, Option.some.injEq] at hmid_head; subst hmid_head
            rw [List.isChain_cons_cons]; exact ⟨Or.inr ⟨rfl, rfl⟩, hmid_good.2⟩
        · rw [List.getLast?_cons, hmid_last] at hx
          simp only [Option.getD_some, Option.mem_def, Option.some.injEq] at hx; subst hx
          simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy; subst hy
          exact Or.inl ⟨rfl, rfl⟩
    have heval_conj : evalZ2 w_conj = S.B ^ c.val * evalZ2 w * (S.B ^ c.val)⁻¹ := by
      have hBc : S.B ^ (c.val : ZMod N).val = S.B ^ c.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : c.val < N)]
      have hBmc : S.B ^ (-(c.val : ZMod N)).val = (S.B ^ c.val)⁻¹ := by
        apply mul_left_cancel (a := S.B ^ c.val)
        rw [mul_inv_cancel, ← hBc, hb_zmod, add_neg_cancel, ZMod.val_zero, pow_zero]
      rw [heq_w]
      simp only [w_conj, evalZ2, List.map_cons, List.map_append, List.map_nil, List.prod_cons,
        List.prod_append, List.prod_nil, Sum.elim_inr, mul_one]
      rw [← hb_zmod, ← hb_zmod, hBc, hBmc]; group
    have hinK : (evalZ2 w_conj) p ∈ K :=
      heval2_K w_conj hw_conj_good ⟨(c.val : ZMod N) + a, rfl⟩ ⟨b + -(c.val : ZMod N), by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp⟩
    rw [heval_conj] at hinK
    have hnotK := Set.mem_iInter.mp hgU.1 c
    exact hnotK hinK

/-- **Direct topological discreteness in orthogonal type (Part III, §15, even `N ≥ 4`, `1 ≤ r ≤ R`)**. -/
theorem dwork_discrete_even {N r : ℕ} (hN : 3 ≤ N) (hev : Even N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    IsDiscreteSubgroup (dworkConfig N r hN hr1 hrR).baseTriple.lift.modelGeneratedGroup := by
  let C := dworkConfig N r hN hr1 hrR
  let S := C.liftSystem
  have hN4 : 4 ≤ N := by obtain ⟨m, rfl⟩ := hev; omega
  let ΓS : Subgroup (C.VPlus ≃ₗ[ℝ] C.VPlus) := Subgroup.zpowers S.U ⊔ Subgroup.zpowers S.B
  have hconj_eq : C.baseTriple.lift.modelGeneratedGroup =
      ΓS.map (conjEquiv C.liftRealizationEquiv).toMonoidHom := by
    rw [C.baseTriple.lift.modelGeneratedGroup_eq_zpowers_U_B, Subgroup.map_sup,
      MonoidHom.map_zpowers, MonoidHom.map_zpowers]
    have hU : conjEquiv C.liftRealizationEquiv S.U =
        C.baseTriple.lift.system.U := by
      apply LinearEquiv.ext; intro v
      have := C.liftRealizationHom.map_U (C.liftRealizationEquiv.symm v)
      simpa [conjEquiv, AngleConfig.liftRealizationHom] using this
    have hB : conjEquiv C.liftRealizationEquiv S.B =
        C.baseTriple.lift.system.B := by
      apply LinearEquiv.ext; intro v
      have := C.liftRealizationHom.map_X (C.liftRealizationEquiv.symm v)
      simpa [conjEquiv, AngleConfig.liftRealizationHom, HGM.RankOneSystem.B_apply] using congrArg Neg.neg this
    simp only [MulEquiv.coe_toMonoidHom, hU, hB]
  rw [hconj_eq]
  apply isDiscreteSubgroup_of_conj C.liftRealizationEquiv ΓS
  let ell : C.VPlus →ₗ[ℝ] ℝ :=
    { toFun := fun v => C.lambdaTheta v.val.1
      map_add' := fun u v => C.lambdaTheta.map_add _ _
      map_smul' := fun a v => C.lambdaTheta.map_smul _ _ }
  have hell_ne : ell ≠ 0 := fun h0 => by
    let v1 : C.VPlus := ⟨(C.w, C.oneA - (1 / 2 : ℝ) • C.w, C.oneA - (1 / 2 : ℝ) • C.w),
      ⟨1, by ext i; simp [AngleConfig.oneA]; ring⟩⟩
    have := congrArg (fun f => f v1) h0
    change C.lambdaTheta C.w = 0 at this; linarith [C.lambdaTheta_w_pos]
  have hell_C : ∀ v ∈ (dworkOrthCert hN hev hr1 hrR).C, 0 ≤ ell v := fun v hv =>
    ((dworkKernelConeData N r hN hr1 hrR).domination_Mu v.val.1 hv.1).1
  have hell_negU : ∀ v : C.VPlus, ell (-(S.U v)) = -ell v := by
    intro v
    change C.lambdaTheta (-(S.U v)).val.1 = -C.lambdaTheta v.val.1
    have h1 : (-(S.U v)).val.1 = -v.val.1 := by
      change -((S.U v).val.1) = -v.val.1; rw [C.liftSystem_U_apply]
    rw [h1, map_neg]
  exact discrete_of_oddPhased S hN4 hev rfl (dworkOrthCert hN hev hr1 hrR)
    (dworkOrthCert_separated hN hev hr1 hrR) ell hell_ne hell_C hell_negU

/-! ### 7. Theorem G (`thm:family`): The continuous family `Γ_{N, r}` for `N ≥ 3`, `1 ≤ r ≤ R` -/

/-- **Part III, Theorem G (`thm:family`), odd `N ≥ 3` (symplectic type)**:
For every odd `N ≥ 3` and every `1 ≤ r ≤ (N - 1)/2`, the canonical monodromy group of
`T_{Θ_{N, r}} = (1, q_{N, r}, 2r)` is:
1. isomorphic to the free product `ℤ * ℤ/Nℤ` (and faithfully projected to `PGL`),
2. Zariski dense in `Sp(Ω)`, and
3. discrete in `GL(V)` (even when `q_{N, r} ∉ ℤ[X]`!). -/
theorem theorem_G_odd {N r : ℕ} (hN : 3 ≤ N) (hodd : Odd N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    let T := (dworkConfig N r hN hr1 hrR).baseTriple
    (Nonempty (Monoid.CoprodI (Factors (Multiplicative ℤ) (Multiplicative (ZMod N))) ≃*
        ↥T.modelGeneratedGroup) ∧
        IsFreePair T.system.U T.system.B ∧
        ¬ IsOfFinOrder T.system.U ∧
        orderOf T.system.B = N) ∧
      Function.Injective (projectiveAction.comp T.modelGeneratedGroup.subtype) ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.SymplecticGeneration.symplecticGroup T.complexOmega ∧
      IsDiscreteSubgroup T.modelGeneratedGroup := by
  let C := dworkConfig N r hN hr1 hrR
  let T := C.baseTriple
  let cert := dworkModelEvenFiniteOrder hN hodd hr1 hrR
  have hbase : T.Base := by
    change T.d - T.q.poly.natDegree = 0
    have hd : T.d = 2 * r := rfl
    have hq : T.q.poly.natDegree = 2 * r := C.qPoly_natDegree
    omega
  have hpp := T.evenFiniteOrder_projective_pingpong hbase cert
  have hlin_iso := (T.base_odd_antiperiod_linear_group hbase cert hodd).trans
    (MulEquiv.subgroupCongr T.modelGeneratedGroup_eq_zpowers_A_B.symm)
  have hBpow : T.system.B ^ N = 1 := T.base_B_pow_of_odd_antiperiod cert hodd
  have hu := order_eq_of_image_infinite projectiveAction T.system.U hpp.2.1
  have hb := order_eq_of_image_order_and_power projectiveAction T.system.B N (by omega) hpp.2.2 hBpow
  have hcomp := injective_comp_cyclicLift_of_orders_eq projectiveAction T.system.U T.system.B
    hpp.1 hu (hb.trans hpp.2.2.symm)
  have hfree : IsFreePair T.system.U T.system.B := fun _ _ hab => hcomp (congrArg projectiveAction hab)
  have hu_inf : ¬ IsOfFinOrder T.system.U :=
    orderOf_eq_zero_iff.mp (hu.trans (orderOf_eq_zero_iff.mpr hpp.2.1))
  have hproj_inj : Function.Injective (projectiveAction.comp T.modelGeneratedGroup.subtype) := by
    have hsub := injective_on_generated_of_comp_cyclicLift_injective projectiveAction
      T.system.U T.system.B hcomp
    intro x y hxy
    have hx : x.val ∈ Subgroup.zpowers T.system.U ⊔ Subgroup.zpowers T.system.B :=
      T.modelGeneratedGroup_eq_zpowers_U_B ▸ x.property
    have hy : y.val ∈ Subgroup.zpowers T.system.U ⊔ Subgroup.zpowers T.system.B :=
      T.modelGeneratedGroup_eq_zpowers_U_B ▸ y.property
    have h1 := @hsub ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy
    exact Subtype.ext (congrArg (fun z : ↥(Subgroup.zpowers T.system.U ⊔ Subgroup.zpowers T.system.B) => z.val) h1)
  exact ⟨⟨⟨hlin_iso⟩, hfree, hu_inf, hb⟩, hproj_inj, C.baseTriple_zariski_dense,
    dwork_discrete_odd hN hodd hr1 hrR⟩

/-- **Part III, Theorem G (`thm:family`), even `N ≥ 4` (orthogonal type)**:
For every even `N ≥ 4` and every `1 ≤ r ≤ (N - 2)/2`, the canonical monodromy group of
`T_{Θ_{N, r}}^+ = (1, q_{N, r}, 2r + 1)` is:
1. isomorphic to the free product `ℤ/2ℤ * ℤ/Nℤ` with free factors generated by `U = A B⁻¹` and `B`
   (and faithfully projected to `PGL`),
2. Zariski dense in `O(Q^+)`,
3. of split signature `(r + 1, r)` up to sign, and
4. discrete in `GL(V^+)`. -/
theorem theorem_G_even {N r : ℕ} (hN : 3 ≤ N) (hev : Even N) (hr1 : 1 ≤ r)
    (hrR : r ≤ dworkRank N) :
    let T := (dworkConfig N r hN hr1 hrR).baseTriple.lift
    (Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod N))) ≃*
        ↥T.modelGeneratedGroup) ∧
        IsFreePair T.system.U T.system.B ∧
        orderOf T.system.U = 2 ∧
        orderOf T.system.B = N) ∧
      Function.Injective (projectiveAction.comp T.modelGeneratedGroup.subtype) ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      ((HGM.SignatureInertia.positiveIndex T.signatureForm = r + 1 ∧
          HGM.SignatureInertia.negativeIndex T.signatureForm = r) ∨
        (HGM.SignatureInertia.positiveIndex T.signatureForm = r ∧
          HGM.SignatureInertia.negativeIndex T.signatureForm = r + 1)) ∧
      IsDiscreteSubgroup T.modelGeneratedGroup := by
  let C := dworkConfig N r hN hr1 hrR
  let T := C.baseTriple.lift
  let cert := dworkModelOddFiniteOrder hN hev hr1 hrR
  have hsep := dworkModelOddFiniteOrder_separated hN hev hr1 hrR
  have hlin_iso := (T.oddFiniteOrder_linear_Z2_ZMod cert hsep hev).trans
    (MulEquiv.subgroupCongr T.modelGeneratedGroup_eq_zpowers_A_B.symm)
  have hlin := T.oddFiniteOrder_linear_projective_faithful cert hsep hev
  have hfaith := hlin.2.1
  have hproj_inj : Function.Injective (projectiveAction.comp T.modelGeneratedGroup.subtype) := by
    intro x y hxy
    have hx : x.val ∈ Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B :=
      T.modelGeneratedGroup_eq_zpowers_A_B ▸ x.property
    have hy : y.val ∈ Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B :=
      T.modelGeneratedGroup_eq_zpowers_A_B ▸ y.property
    have h1 := @hfaith ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy
    exact Subtype.ext (congrArg (fun z : ↥(Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B) => z.val) h1)
  exact ⟨⟨⟨hlin_iso⟩, hlin.1, hlin.2.2.1, hlin.2.2.2⟩, hproj_inj, C.lift_zariski_dense,
    C.lift_split_signature, dwork_discrete_even hN hev hr1 hrR⟩

/-! ### 8. Integrality at `r = R`, Theorem F (`thm:dwork-main`), and Corollary 15.2 (`cor:higher-lifts`) -/

/-- Explicit integer core polynomial `q_N ∈ ℤ[X]` of the Dwork family:
- For odd `N`: `q_N(x) = (x^N - 1)/(x - 1) = ∑_{k=0}^{N-1} x^k`.
- For even `N`: `q_N(x) = (x^N - 1)/(x^2 - 1) = ∑_{k=0}^{N/2 - 1} x^{2k}`. -/
def dworkQInt (N : ℕ) : ℤ[X] :=
  if Even N then
    ∑ k ∈ Finset.range (N / 2), Polynomial.X ^ (2 * k)
  else
    ∑ k ∈ Finset.range N, Polynomial.X ^ k

theorem dworkQInt_mul_factor (N : ℕ) (hN : 3 ≤ N) :
    (Polynomial.X - 1) * (Polynomial.X + 1) ^ (dworkEps N) * dworkQInt N =
      Polynomial.X ^ N - 1 := by
  rcases Nat.even_or_odd N with hev | hodd
  · have heps : dworkEps N = 1 := by unfold dworkEps; rw [if_pos hev]
    rw [heps, pow_one, dworkQInt, if_pos hev]
    have h1 : (Polynomial.X - 1) * (Polynomial.X + 1) = (Polynomial.X ^ 2 - 1 : ℤ[X]) := by ring
    rw [h1]
    have hgeom := geom_sum_mul (Polynomial.X ^ 2 : ℤ[X]) (N / 2)
    rw [mul_comm, ← pow_mul] at hgeom
    have h2 : 2 * (N / 2) = N := by obtain ⟨m, rfl⟩ := hev; omega
    rw [h2] at hgeom
    simpa [pow_mul] using hgeom
  · have heps : dworkEps N = 0 := by unfold dworkEps; rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
    rw [heps, pow_zero, mul_one, dworkQInt, if_neg (Nat.not_even_iff_odd.mpr hodd)]
    rw [mul_comm]
    exact geom_sum_mul (Polynomial.X : ℤ[X]) N

/-- At `r = R`, `q_{N, R} = dworkQInt N` in `ℝ[X]`! -/
theorem dwork_full_qPoly_eq_int {N : ℕ} (hN : 3 ≤ N) :
    (dworkQInt N).map (Int.castRingHom ℝ) = (dworkFullConfig N hN).qPoly := by
  let C := dworkFullConfig N hN
  let R := dworkRank N
  have hNeq := dwork_N_eq N hN
  -- Show both `(X - 1) * (X + 1)^ε * q_{N, R}` and `X^N - 1` have the exact same `N` distinct roots
  -- `e^{2π i m / N}` (`0 ≤ m < N`) in `ℂ`, and both are monic of degree `N`!
  let P_lhs : ℂ[X] := ((Polynomial.X - 1) * (Polynomial.X + 1) ^ dworkEps N * C.qPoly).map (algebraMap ℝ ℂ)
  let P_rhs : ℂ[X] := Polynomial.X ^ N - 1
  have hqPoly_monic : C.qPoly.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ => by
      have h : C.quadFactor k = Polynomial.X ^ 2 + (Polynomial.C (2 * cos (C.θ k)) * Polynomial.X + 1) := by
        unfold AngleConfig.quadFactor; ring
      rw [h]
      refine (Polynomial.monic_X_pow 2).add_of_left ?_
      have h1 : (Polynomial.C (2 * cos (C.θ k)) * Polynomial.X + 1 : ℝ[X]).degree ≤ 1 := by
        refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ (by simp))
        calc (Polynomial.C (2 * cos (C.θ k)) * Polynomial.X : ℝ[X]).degree
            ≤ (Polynomial.C (2 * cos (C.θ k))).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ = 1 := zero_add 1
      exact lt_of_le_of_lt h1 (by rw [Polynomial.degree_X_pow]; exact_mod_cast (by decide : 1 < 2))
  have hPlhs_monic : P_lhs.Monic :=
    (((Polynomial.monic_X_sub_C 1).mul ((Polynomial.monic_X_add_C 1).pow _)).mul hqPoly_monic).map _
  have hPlhs_deg : P_lhs.natDegree = N := by
    dsimp only [P_lhs]
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
    have h1 : (Polynomial.X - 1 : ℝ[X]).Monic := Polynomial.monic_X_sub_C 1
    have h2 : ((Polynomial.X + 1 : ℝ[X]) ^ dworkEps N).Monic := (Polynomial.monic_X_add_C 1).pow _
    have hdeg1 : (Polynomial.X - 1 : ℝ[X]).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : ℝ)
    have hdeg2 : ((Polynomial.X + 1 : ℝ[X]) ^ dworkEps N).natDegree = dworkEps N := by
      rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]
    rw [Polynomial.natDegree_mul (h1.mul h2).ne_zero hqPoly_monic.ne_zero,
      Polynomial.natDegree_mul h1.ne_zero h2.ne_zero, hdeg1, hdeg2, C.qPoly_natDegree]
    omega
  let ζ : Fin N → ℂ := fun m => Complex.exp (((2 * π * (m.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hζ_inj : Function.Injective ζ := by
    intro a b hab
    have h1 : ζ a = (Complex.exp (2 * π * Complex.I / (N : ℂ))) ^ a.val := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h2 : ζ b = (Complex.exp (2 * π * Complex.I / (N : ℂ))) ^ b.val := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h1, h2] at hab
    have hprim := Complex.isPrimitiveRoot_exp N (by omega)
    exact Fin.ext (hprim.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) hab)
  have hζ_root_lhs : ∀ m : Fin N, P_lhs.IsRoot (ζ m) := by
    intro m
    rw [Polynomial.IsRoot.def]
    dsimp only [P_lhs]
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, map_mul, map_mul, map_pow, map_sub, map_add,
      Polynomial.aeval_X, map_one]
    by_cases hm0 : m.val = 0
    · have : ζ m = 1 := by simp [ζ, hm0]
      rw [this, sub_self, zero_mul, zero_mul]
    by_cases hmid : 2 * m.val = N
    · have hev : Even N := ⟨m.val, by omega⟩
      have heps : dworkEps N = 1 := by unfold dworkEps; rw [if_pos hev]
      have hζm : ζ m = -1 := by
        dsimp only [ζ]
        have harg : (2 * π * (m.val : ℝ) / (N : ℝ)) = π := by
          have h2m : (N : ℝ) = 2 * (m.val : ℝ) := by exact_mod_cast hmid.symm
          rw [h2m]; field_simp [hNposR.ne']
        rw [harg, Complex.exp_mul_I]; simp
      rw [hζm, heps, pow_one]; simp
    · suffices hq : Polynomial.aeval (ζ m) C.qPoly = 0 by rw [hq, mul_zero]
      let m' := min m.val (N - m.val)
      have hm'_pos : 0 < m' := by dsimp [m']; omega
      have hm'_lt : 2 * m' < N := by dsimp [m']; omega
      have h2m'_eq : 2 * (R - m') + 1 + dworkEps N = N - 2 * m' := by
        unfold dworkEps at hNeq ⊢; split_ifs at hNeq ⊢ <;> omega
      let k : Fin R := ⟨R - m', by omega⟩
      have hcos_eq : cos (C.θ k) = -cos (2 * π * (m.val : ℝ) / (N : ℝ)) := by
        have hθk : C.θ k = π - 2 * π * (m' : ℝ) / (N : ℝ) := by
          change ((2 * (R - m') + 1 + dworkEps N : ℕ) : ℝ) * π / (N : ℝ) = _
          rw [h2m'_eq, Nat.cast_sub (by omega : 2 * m' ≤ N)]
          push_cast; field_simp [hNposR.ne']
        rw [hθk, cos_pi_sub]
        congr 1
        dsimp only [m']
        rcases le_total m.val (N - m.val) with hle | hle
        · rw [min_eq_left hle]
        · rw [min_eq_right hle, Nat.cast_sub m.isLt.le]
          have harg : 2 * π * ((N : ℝ) - (m.val : ℝ)) / (N : ℝ) =
              2 * π - 2 * π * (m.val : ℝ) / (N : ℝ) := by field_simp [hNposR.ne']
          rw [harg, Real.cos_two_pi_sub]
      unfold AngleConfig.qPoly
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      have hzm_ne : ζ m ≠ 0 := Complex.exp_ne_zero _
      have hsum : ζ m + (ζ m)⁻¹ = 2 * (cos (2 * π * (m.val : ℝ) / (N : ℝ)) : ℂ) := by
        have hinv : (ζ m)⁻¹ = Complex.exp (((-(2 * π * (m.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I) := by
          dsimp only [ζ]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
        rw [hinv]; dsimp only [ζ]; rw [Complex.exp_mul_I, Complex.exp_mul_I]
        push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
      simp only [AngleConfig.quadFactor, map_add, map_pow, map_mul, Polynomial.aeval_X,
        Polynomial.aeval_C, map_one, Complex.coe_algebraMap, hcos_eq,
        Complex.ofReal_ofNat, Complex.ofReal_neg]
      have hmul : ζ m * (ζ m + (ζ m)⁻¹ + 2 * -(cos (2 * π * (m.val : ℝ) / (N : ℝ)) : ℂ)) =
          ζ m ^ 2 + 2 * -(cos (2 * π * (m.val : ℝ) / (N : ℝ)) : ℂ) * ζ m + 1 := by
        rw [mul_add, mul_add, mul_inv_cancel₀ hzm_ne]; ring
      rw [← hmul, hsum]; ring
  have hζ_root_rhs : ∀ m : Fin N, P_rhs.IsRoot (ζ m) := by
    intro m
    simp only [Polynomial.IsRoot.def, P_rhs, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    have hpow : ζ m ^ N = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]
      have hNneC : (N : ℂ) ≠ 0 := by exact_mod_cast hNposR.ne'
      have harg : (N : ℂ) * (((2 * π * (m.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          (m.val : ℂ) * (2 * π * Complex.I) := by push_cast; field_simp [hNneC]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [hpow, sub_self]
  -- Both `P_lhs` and `P_rhs` are monic of degree `N` divisible by `∏ m, (X - C (ζ m))`, so `P_lhs = P_rhs`!
  let ProdLin : ℂ[X] := ∏ m : Fin N, (Polynomial.X - Polynomial.C (ζ m))
  have hProd_monic : ProdLin.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _
  have hProd_deg : ProdLin.natDegree = N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C _]
    simp
  have hdvd_of_roots : ∀ P : ℂ[X], (∀ m : Fin N, P.IsRoot (ζ m)) → ProdLin ∣ P := by
    intro P hP
    exact Finset.prod_dvd_of_coprime
      (fun a _ b _ hab => Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hab (hζ_inj h))))
      (fun m _ => Polynomial.dvd_iff_isRoot.mpr (hP m))
  have heq_of_dvd : ∀ P : ℂ[X], P.Monic → P.natDegree = N → ProdLin ∣ P → P = ProdLin := by
    intro P hPm hPd ⟨Q, hQ⟩
    have hQne : Q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hQ; exact hPm.ne_zero hQ
    have hQdeg : Q.natDegree = 0 := by
      have h := congrArg Polynomial.natDegree hQ
      rw [hPd, Polynomial.natDegree_mul hProd_monic.ne_zero hQne, hProd_deg] at h; omega
    have hQ1 : Q = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg]
      have hlc := congrArg Polynomial.leadingCoeff hQ
      rw [hPm.leadingCoeff, Polynomial.leadingCoeff_mul, hProd_monic.leadingCoeff, one_mul,
        Polynomial.eq_C_of_natDegree_eq_zero hQdeg, Polynomial.leadingCoeff_C] at hlc
      rw [← hlc, map_one]
    rw [hQ, hQ1, mul_one]
  have hPrhs_monic : P_rhs.Monic := by
    refine (Polynomial.monic_X_pow N).sub_of_left ?_
    rw [Polynomial.degree_one, Polynomial.degree_X_pow]; exact_mod_cast (show 0 < N by omega)
  have hPrhs_deg : P_rhs.natDegree = N := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow N
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; omega
  have hPeq : P_lhs = P_rhs :=
    (heq_of_dvd P_lhs hPlhs_monic hPlhs_deg (hdvd_of_roots P_lhs hζ_root_lhs)).trans
      (heq_of_dvd P_rhs hPrhs_monic hPrhs_deg (hdvd_of_roots P_rhs hζ_root_rhs)).symm
  -- Pull back from `ℂ[X]` to `ℝ[X]` and cancel `(X - 1) * (X + 1)^ε`!
  have hReq : (Polynomial.X - 1 : ℝ[X]) * (Polynomial.X + 1) ^ dworkEps N * C.qPoly =
      Polynomial.X ^ N - 1 := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    simpa [P_lhs, P_rhs] using hPeq
  have hInt : (Polynomial.X - 1 : ℝ[X]) * (Polynomial.X + 1) ^ dworkEps N *
      (dworkQInt N).map (Int.castRingHom ℝ) = Polynomial.X ^ N - 1 := by
    have h := congrArg (Polynomial.map (Int.castRingHom ℝ)) (dworkQInt_mul_factor N hN)
    simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add] using h
  have hfac_ne : (Polynomial.X - 1 : ℝ[X]) * (Polynomial.X + 1) ^ dworkEps N ≠ 0 :=
    mul_ne_zero (Polynomial.monic_X_sub_C 1).ne_zero ((Polynomial.monic_X_add_C 1).pow _).ne_zero
  exact mul_left_cancel₀ hfac_ne (hInt.trans hReq.symm)

/-- Unit-circle roots for any `AngleConfig.baseTriple`. -/
theorem AngleConfig.baseTriple_unitCircle {r : ℕ} (C : AngleConfig r) :
    C.baseTriple.UnitCircle := by
  refine ⟨?_, ?_⟩
  · intro z hz; simp [AngleConfig.baseTriple] at hz
  · intro z hz
    change Polynomial.aeval z C.qPoly = 0 at hz
    unfold AngleConfig.qPoly at hz
    rw [map_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨k, _, hk⟩ := hz
    have hfact : (z + Complex.exp ((C.θ k : ℂ) * Complex.I)) *
        (z + Complex.exp (((-C.θ k : ℝ) : ℂ) * Complex.I)) = 0 := by
      have h1 : Complex.exp ((C.θ k : ℂ) * Complex.I) +
          Complex.exp (((-C.θ k : ℝ) : ℂ) * Complex.I) = (2 * cos (C.θ k) : ℂ) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I]; push_cast
        rw [Complex.cos_neg, Complex.sin_neg]; ring
      have h2 : Complex.exp ((C.θ k : ℂ) * Complex.I) *
          Complex.exp (((-C.θ k : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; push_cast; simp
      have hq : z ^ 2 + (2 * cos (C.θ k) : ℂ) * z + 1 = 0 := by
        simpa [AngleConfig.quadFactor] using hk
      calc (z + Complex.exp ((C.θ k : ℂ) * Complex.I)) *
            (z + Complex.exp (((-C.θ k : ℝ) : ℂ) * Complex.I))
          = z ^ 2 + (Complex.exp ((C.θ k : ℂ) * Complex.I) +
              Complex.exp (((-C.θ k : ℝ) : ℂ) * Complex.I)) * z +
            Complex.exp ((C.θ k : ℂ) * Complex.I) *
              Complex.exp (((-C.θ k : ℝ) : ℂ) * Complex.I) := by ring
        _ = z ^ 2 + (2 * cos (C.θ k) : ℂ) * z + 1 := by rw [h1, h2]
        _ = 0 := hq
    rcases mul_eq_zero.mp hfact with h | h
    · have hz' : z = -Complex.exp ((C.θ k : ℂ) * Complex.I) := eq_neg_of_add_eq_zero_left h
      rw [hz', norm_neg, Complex.norm_exp_ofReal_mul_I]
    · have hz' : z = -Complex.exp (((-C.θ k : ℝ) : ℂ) * Complex.I) := eq_neg_of_add_eq_zero_left h
      rw [hz', norm_neg, Complex.norm_exp_ofReal_mul_I]

/-- Unit-circle `HGM.Monoid.Triples.Triple` for the full Dwork base triple `(1, q_N, 2R)`. -/
def dworkFullBasePTriple (N : ℕ) (hN : 3 ≤ N) : HGM.Monoid.Triples.Triple :=
  ⟨(dworkFullConfig N hN).baseTriple, (dworkFullConfig N hN).baseTriple_unitCircle⟩

/-- Unit-circle `HGM.Monoid.Triples.Triple` for the lifted full Dwork triple `(1, q_N, 2R + 1)`. -/
def dworkFullLiftPTriple (N : ℕ) (hN : 3 ≤ N) : HGM.Monoid.Triples.Triple :=
  ⟨(dworkFullConfig N hN).baseTriple.lift, (dworkFullConfig N hN).baseTriple_unitCircle⟩

/-- **Part III, Theorem F (`thm:dwork-main`) — Odd `N ≥ 5` (symplectic Dwork family)**:
The Dwork monodromy group `Γ_N = Γ_{N - 1}(1, q_N)` is isomorphic to `ℤ * ℤ/Nℤ` (and faithful
projectively), discrete, Zariski dense in `Sp(Ω)`, and **thin** in `Sp(Ω)(ℤ)`! -/
theorem theorem_F_odd {N : ℕ} (hN : 5 ≤ N) (hodd : Odd N) :
    let T := (dworkFullConfig N (by omega)).baseTriple
    T.d = N - 1 ∧
      (Nonempty (Monoid.CoprodI (Factors (Multiplicative ℤ) (Multiplicative (ZMod N))) ≃*
        ↥T.modelGeneratedGroup) ∧
        IsFreePair T.system.U T.system.B ∧
        ¬ IsOfFinOrder T.system.U ∧
        orderOf T.system.B = N) ∧
      Function.Injective (projectiveAction.comp T.modelGeneratedGroup.subtype) ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.SymplecticGeneration.symplecticGroup T.complexOmega ∧
      IsDiscreteSubgroup T.modelGeneratedGroup ∧
      HGM.CompanionCoordinates.Thin T (1 : ℤ[X]) (dworkQInt N)
        (by simp [T, AngleConfig.baseTriple, HGM.CorePoly.one])
        (dwork_full_qPoly_eq_int (by omega)) := by
  have hN3 : 3 ≤ N := by omega
  let T := (dworkFullConfig N hN3).baseTriple
  let PT := dworkFullBasePTriple N hN3
  have hNeq := dwork_N_eq N hN3
  have heps : dworkEps N = 0 := by unfold dworkEps; rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
  have hd_eq : T.d = N - 1 := by
    change 2 * dworkRank N = N - 1; rw [heps] at hNeq; omega
  have hB := theorem_G_odd hN3 hodd (dworkRank_pos hN3) le_rfl
  let cert := dworkModelEvenFiniteOrder hN3 hodd (dworkRank_pos hN3) le_rfl
  have hbase : T.Base := by
    change T.d - T.q.poly.natDegree = 0
    have hq : T.q.poly.natDegree = 2 * dworkRank N := (dworkFullConfig N hN3).qPoly_natDegree
    change 2 * dworkRank N - T.q.poly.natDegree = 0; omega
  have hPPB : PT.PhasedPositiveBase := ⟨hbase, N, ⟨cert⟩⟩
  have h69 := HGM.Monoid.base_triple_thin_families PT hPPB cert (1 : ℤ[X]) (dworkQInt N)
    (by simp [PT, dworkFullBasePTriple, AngleConfig.baseTriple, HGM.CorePoly.one])
    (dwork_full_qPoly_eq_int hN3)
  have hPT_d : PT.d = T.d := rfl
  have hthin0 := (h69.2.2.1 T.d (by rw [hPT_d]; omega)).2
  have hraise0 : PT.toTriple.raise (T.d - PT.d) = T := by
    change T.raise (T.d - T.d) = T; rw [Nat.sub_self]; rfl
  have hthin : HGM.CompanionCoordinates.Thin T (1 : ℤ[X]) (dworkQInt N)
      (by simp [T, AngleConfig.baseTriple, HGM.CorePoly.one]) (dwork_full_qPoly_eq_int hN3) := by
    convert hthin0 using 1
    exact hraise0.symm
  exact ⟨hd_eq, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, hthin⟩

/-- **Part III, Theorem F (`thm:dwork-main`) — Even `N ≥ 6` (orthogonal Dwork family)**:
The Dwork monodromy group `Γ_N = Γ_{N - 1}(1, q_N)` is isomorphic to `ℤ/2ℤ * ℤ/Nℤ` (and faithful
projectively), discrete, Zariski dense in `O(Q^+)`, has split signature `(N/2, N/2 - 1)` up to
sign, and is **thin** in `O(Q^+)(ℤ)`. -/
theorem theorem_F_even {N : ℕ} (hN : 6 ≤ N) (hev : Even N) :
    let T := (dworkFullConfig N (by omega)).baseTriple.lift
    T.d = N - 1 ∧
      (Nonempty (Monoid.CoprodI (Factors (Multiplicative (ZMod 2)) (Multiplicative (ZMod N))) ≃*
        ↥T.modelGeneratedGroup) ∧
        IsFreePair T.system.U T.system.B ∧
        orderOf T.system.U = 2 ∧
        orderOf T.system.B = N) ∧
      Function.Injective (projectiveAction.comp T.modelGeneratedGroup.subtype) ∧
      HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
        HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
      ((HGM.SignatureInertia.positiveIndex T.signatureForm = N / 2 ∧
          HGM.SignatureInertia.negativeIndex T.signatureForm = N / 2 - 1) ∨
        (HGM.SignatureInertia.positiveIndex T.signatureForm = N / 2 - 1 ∧
          HGM.SignatureInertia.negativeIndex T.signatureForm = N / 2)) ∧
      IsDiscreteSubgroup T.modelGeneratedGroup ∧
      HGM.CompanionCoordinates.Thin T (1 : ℤ[X]) (dworkQInt N)
        (by simp [T, AngleConfig.baseTriple, HGM.Triple.lift, HGM.CorePoly.one])
        (dwork_full_qPoly_eq_int (by omega)) := by
  have hN3 : 3 ≤ N := by omega
  let T := (dworkFullConfig N hN3).baseTriple.lift
  have hNeq := dwork_N_eq N hN3
  have heps : dworkEps N = 1 := by unfold dworkEps; rw [if_pos hev]
  have hR_eq : dworkRank N = N / 2 - 1 := by rw [heps] at hNeq; obtain ⟨m, rfl⟩ := hev; omega
  have hd_eq : T.d = N - 1 := by
    change 2 * dworkRank N + 1 = N - 1; omega
  have hB := theorem_G_even hN3 hev (dworkRank_pos hN3) le_rfl
  let cert := dworkModelOddFiniteOrder hN3 hev (dworkRank_pos hN3) le_rfl
  have hsep := dworkModelOddFiniteOrder_separated hN3 hev (dworkRank_pos hN3) le_rfl
  have hno := T.oddFiniteOrder_no_zTwo cert hsep hev
  have hodd_d : Odd T.d := ⟨dworkRank N, rfl⟩
  have hpos_adm : T.PositiveAdmissible :=
    (T.positiveAdmissible_iff_oddPhased (dworkFullConfig N hN3).baseTriple.lift_admissible hodd_d
      (by omega) ⟨N, by omega, cert.period⟩).mpr ⟨N, ⟨cert⟩⟩
  have hP : (1 : ℤ[X]).map (Int.castRingHom ℝ) = T.p.poly := by
    simp [T, AngleConfig.baseTriple, HGM.Triple.lift, HGM.CorePoly.one]
  have hQ : (dworkQInt N).map (Int.castRingHom ℝ) = T.q.poly := dwork_full_qPoly_eq_int hN3
  obtain ⟨u, hu, hiso⟩ := T.positive_odd_rational_isotropic (1 : ℤ[X]) (dworkQInt N) hP hQ
    hpos_adm hodd_d (by omega)
  have hdens_neg : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup (-T.complexOmega) := hB.2.2.1
  have hthin := (HGM.Monoid.IsotropicIndex.index_from_orthogonal_isotropic T (1 : ℤ[X]) (dworkQInt N)
    hP hQ (by omega) u hu hiso hno hdens_neg).2.2
  have hsig : (HGM.SignatureInertia.positiveIndex T.signatureForm = N / 2 ∧
        HGM.SignatureInertia.negativeIndex T.signatureForm = N / 2 - 1) ∨
      (HGM.SignatureInertia.positiveIndex T.signatureForm = N / 2 - 1 ∧
        HGM.SignatureInertia.negativeIndex T.signatureForm = N / 2) := by
    have hR1 : dworkRank N + 1 = N / 2 := by omega
    rw [← hR1, Nat.add_sub_cancel]
    exact hB.2.2.2.1
  exact ⟨hd_eq, hB.1, hB.2.1, hB.2.2.1, hsig, hB.2.2.2.2, hthin⟩

/-- **Part III, Corollary 15.2 (`cor:higher-lifts`)**:
For EVERY `N ≥ 5` and EVERY `d ≥ N - 1`, the hypergeometric monodromy group `Γ_d(1, q_N)` is
Zariski dense in its symplectic or orthogonal isometry group and **thin**. -/
theorem dwork_higher_lifts_thin {N : ℕ} (hN : 5 ≤ N) {d : ℕ} (hd : N - 1 ≤ d) :
    let baseT := (dworkFullConfig N (by omega)).baseTriple
    let T_d := baseT.raise (d - baseT.d)
    T_d.d = d ∧
      HGM.CompanionCoordinates.Thin T_d (1 : ℤ[X]) (dworkQInt N)
        (by simp [T_d, baseT, HGM.Triple.raise, AngleConfig.baseTriple, HGM.CorePoly.one])
        (by simpa [T_d, baseT, HGM.Triple.raise] using dwork_full_qPoly_eq_int (by omega : 3 ≤ N)) ∧
      (Even d →
        HGM.Zariski.linearClosure (HGM.CompanionCoordinates.complexBasis T_d)
            (HGM.CompanionCoordinates.complexGeneratedGroup T_d) =
          HGM.SymplecticGeneration.symplecticGroup T_d.companionComplexOmega) ∧
      (Odd d →
        HGM.Zariski.linearClosure (HGM.CompanionCoordinates.complexBasis T_d)
            (HGM.CompanionCoordinates.complexGeneratedGroup T_d) =
          HGM.OrthogonalGeneration.orthogonalGroup T_d.companionComplexOmega) := by
  have hN3 : 3 ≤ N := by omega
  let baseT := (dworkFullConfig N hN3).baseTriple
  have hNeq := dwork_N_eq N hN3
  rcases Nat.even_or_odd N with hev | hodd
  · -- Even N ≥ 6: baseT.d = N - 2, baseT.lift.d = N - 1; split d = N - 1 vs d ≥ N!
    have heps : dworkEps N = 1 := by unfold dworkEps; rw [if_pos hev]
    have hbase_d : baseT.d = N - 2 := by
      change 2 * dworkRank N = N - 2; rw [heps] at hNeq; omega
    have hN6 : 6 ≤ N := by obtain ⟨m, rfl⟩ := hev; omega
    have hlift_eq : baseT.raise (d - baseT.d) = baseT.lift.raise (d - baseT.lift.d) := by
      have h1 : d - baseT.d = (d - baseT.lift.d) + 1 := by
        have hld : baseT.lift.d = N - 1 := by change baseT.d + 1 = N - 1; omega
        omega
      apply HGM.Triple.ext <;> simp [HGM.Triple.raise, HGM.Triple.lift, hbase_d]; omega
    by_cases hd_eq : d = N - 1
    · -- d = N - 1: directly from Theorem F (even N ≥ 6)!
      have hA := theorem_F_even hN6 hev
      have hTd_eq : baseT.raise (d - baseT.d) = baseT.lift := by
        apply HGM.Triple.ext <;> simp [HGM.Triple.raise, HGM.Triple.lift, hbase_d, hd_eq]; omega
      have hodd_d : Odd d := by obtain ⟨m, rfl⟩ := hev; exact ⟨m - 1, by omega⟩
      refine ⟨by rw [hTd_eq]; exact hA.1.trans hd_eq.symm, ?_, ?_, ?_⟩
      · convert hA.2.2.2.2.2.2 using 1
      · intro hev_d; exact (Nat.not_even_iff_odd.mpr hodd_d hev_d).elim
      · intro _
        rw [hTd_eq, HGM.CompanionCoordinates.complexClosure_eq_map,
          (hA.2.2.2.1.trans baseT.lift.orthogonalGroup_complexQ_eq),
          baseT.lift.companion_orthogonalGroup]
    · -- d ≥ N: apply Part I Theorem C(b) to the positive triple `dworkFullLiftPTriple N`.
      let PT := dworkFullLiftPTriple N hN3
      let cert := dworkModelOddFiniteOrder hN3 hev (dworkRank_pos hN3) le_rfl
      have hpos : PT.Positive :=
        PT.positive_iff_positiveAdmissible.mpr
          ((baseT.lift.positiveAdmissible_iff_oddPhased baseT.lift_admissible ⟨dworkRank N, rfl⟩
            (by change 3 ≤ 2 * dworkRank N + 1; have := dworkRank_pos hN3; omega)
            ⟨N, by omega, cert.period⟩).mpr ⟨N, ⟨cert⟩⟩)
      have hCb := HGM.Monoid.theorem_C_b PT hpos (1 : ℤ[X]) (dworkQInt N)
        (by simp [PT, dworkFullLiftPTriple, AngleConfig.baseTriple, HGM.Triple.lift, HGM.CorePoly.one])
        (dwork_full_qPoly_eq_int hN3) d
        (Or.inl (by change baseT.d + 1 + 1 ≤ d; omega)) (by omega)
      refine ⟨by rw [hlift_eq]; exact hCb.1, ?_, ?_, ?_⟩
      · convert hCb.2.2.1 using 1
      · intro hev_d
        rw [hlift_eq]; exact (hCb.2.2.2.2.1 hev_d).dense
      · intro hodd_d
        rw [hlift_eq]; exact (hCb.2.2.2.2.2 hodd_d).dense
  · -- Odd N ≥ 5: baseT.d = N - 1 ≥ 4; apply Part I Theorem 6.9 directly for all d ≥ N - 1.
    have heps : dworkEps N = 0 := by unfold dworkEps; rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
    have hbase_d : baseT.d = N - 1 := by
      change 2 * dworkRank N = N - 1; rw [heps] at hNeq; omega
    let PT := dworkFullBasePTriple N hN3
    let cert := dworkModelEvenFiniteOrder hN3 hodd (dworkRank_pos hN3) le_rfl
    have hbase : baseT.Base := by
      change baseT.d - baseT.q.poly.natDegree = 0
      have hq : baseT.q.poly.natDegree = 2 * dworkRank N := (dworkFullConfig N hN3).qPoly_natDegree
      change 2 * dworkRank N - baseT.q.poly.natDegree = 0; omega
    have hPPB : PT.PhasedPositiveBase := ⟨hbase, N, ⟨cert⟩⟩
    have h69 := HGM.Monoid.base_triple_thin_families PT hPPB cert (1 : ℤ[X]) (dworkQInt N)
      (by simp [PT, dworkFullBasePTriple, AngleConfig.baseTriple, HGM.CorePoly.one])
      (dwork_full_qPoly_eq_int hN3)
    have hthin := h69.2.2.1 d (by change max baseT.d 4 ≤ d; omega)
    refine ⟨hthin.1, hthin.2, ?_, ?_⟩
    · intro hev_d
      by_cases hd0 : d = baseT.d
      · have hr0 : baseT.raise (d - baseT.d) = baseT := by rw [hd0, Nat.sub_self]; rfl
        rw [hr0, HGM.CompanionCoordinates.complexClosure_eq_map,
          (dworkFullConfig N hN3).baseTriple_zariski_dense, baseT.companion_symplecticGroup]
      · have h2 : 2 ≤ d - baseT.d := by
          have hev_b : Even baseT.d := ⟨dworkRank N, by change 2 * dworkRank N = dworkRank N + dworkRank N; omega⟩
          obtain ⟨a, ha⟩ := hev_d; obtain ⟨b, hb⟩ := hev_b; omega
        rcases h69.2.2.2 (d - baseT.d) h2 with hevS | hodS
        · exact hevS.dense
        · exfalso; exact (Nat.not_odd_iff_even.mpr hev_d) (hthin.1 ▸ hodS.dimension_odd)
    · intro hodd_d
      by_cases hd1 : d = baseT.d + 1
      · have hr1 : baseT.raise (d - baseT.d) = baseT.lift := by
          apply HGM.Triple.ext <;> simp [HGM.Triple.raise, HGM.Triple.lift, hd1]
        rw [hr1, HGM.CompanionCoordinates.complexClosure_eq_map,
          ((dworkFullConfig N hN3).lift_zariski_dense.trans baseT.lift.orthogonalGroup_complexQ_eq),
          baseT.lift.companion_orthogonalGroup]
      · have h2 : 2 ≤ d - baseT.d := by
          obtain ⟨a, ha⟩ := hodd_d
          have hb : baseT.d = 2 * dworkRank N := rfl
          omega
        rcases h69.2.2.2 (d - baseT.d) h2 with hevS | hodS
        · exfalso; exact (Nat.not_even_iff_odd.mpr hodd_d) (hthin.1 ▸ hevS.dimension_even)
        · exact hodS.dense

end HGM.Dwork
