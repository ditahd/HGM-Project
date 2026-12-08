import HGM.Dwork.LagrangianModel
import HGM.Core.Reversible.ConeSystems
import HGM.Core.Reversible.FiniteCertificates
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Part III, §§13.3–13.4: The orthogonal lift inside `Sym_2(A)` and unified cone criterion

For any ordered angle configuration `C : AngleConfig r`, this module formalizes:
- **Section 13.3 & Proposition 13.4 (`prop:lift-sym`)**:
  - The `(2r + 1)`-dimensional subspace `VPlus C = {(x, κ, κ') ∈ A³ : x + κ + κ' ∈ ℝ • 1}`.
  - The linear isomorphism `liftChange : (ℝ × (A × A)) ≃ₗ[ℝ] VPlus C`, the `RankOneSystem`
    `liftSystem C` on `VPlus C` with `ν = -1`, exact response match
    `(1 - t) * liftSystem.response = (1 + t) * lagrangianSystem.response`, and intertwining
    isomorphism `liftRealizationEquiv : VPlus C ≃ₗ[ℝ] C.baseTriple.lift.ModelSpace`.
  - Symmetric-matrix congruence `Σ_τ(g)` and half-angle Chebyshev kernels `Vk j(θ) = sin(jθ/2)/sin(θ/2)`,
    proving `X^+ = Σ_τ(R_τ)`, `-U^+ = S_∂ ∘ Σ_τ(J_0)`, `-U^+ (X^+)^j = S_∂ ∘ Σ_τ(G_j)`, and
    the normalized invariant quadratic form `Q^+(S, S) = 2 λ_Θ(κ κ' - x² / w)`.
- **Section 13.4 & Proposition 13.5 (`prop:criterion`)**:
  - Given any finitely generated multiplicatively closed cone `Kmul ≤ A` containing `1` and `w`,
    with `M_u = Kmul * M_0^u` and `M_e = Kmul * M_0^e`, assuming domination
    `λ_1 ≥ 0` and `λ_1 ≥ λ_i` on `M_u`:
    - (a) If `X` has least antiperiod `n ≥ 2` and `Uk j ∈ Kmul` for `0 ≤ j ≤ n`, then
      `M_u × M_e` transports to a closed symplectic `ConeSystems.EvenFiniteOrder` certificate
      on `C.baseTriple.ModelSpace`.
    - (b) If `X^+` has least period `m ≥ 3` and `Uk j ∈ Kmul` for `0 ≤ j < m/2`, then
      `VPlus ∩ (M_u × M_e × M_e)` transports to a closed separated orthogonal
      `ConeSystems.OddFiniteOrder` certificate on `C.baseTriple.lift.ModelSpace`.
-/

noncomputable section

namespace HGM.Dwork

open Polynomial BigOperators Real HGM.ConeSystems

namespace AngleConfig

variable {r : ℕ} (C : AngleConfig r)

/-! ### Section 13.3: The lifted subspace `V^+ ⊆ A³` and symmetric-matrix realization -/

/-- Ambient space `A³ = (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ)`. -/
abbrev A3 (r : ℕ) := (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ)

/-- The `(2r + 1)`-dimensional subspace `V^+ = {(x, κ, κ') ∈ A³ : x + κ + κ' ∈ ℝ • 1}`. -/
def VPlus : Submodule ℝ (A3 r) where
  carrier := {p | ∃ z : ℝ, p.1 + p.2.1 + p.2.2 = (2 * z) • C.oneA}
  zero_mem' := ⟨0, by ext i; simp [oneA]⟩
  add_mem' := by
    rintro p q ⟨zp, hp⟩ ⟨zq, hq⟩
    refine ⟨zp + zq, ?_⟩
    ext i
    have hpi := congrFun hp i
    have hqi := congrFun hq i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, oneA] at hpi hqi ⊢
    linarith
  smul_mem' := by
    rintro a p ⟨zp, hp⟩
    refine ⟨a * zp, ?_⟩
    ext i
    have hpi := congrFun hp i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, oneA] at hpi ⊢
    linear_combination a * hpi

/-- Linear isomorphism `(ℝ × (A × A)) ≃ₗ[ℝ] VPlus C` (Eq. 2.16):
`(z, (x, y)) ↦ (x, y + z • 1, z • 1 - x - y)`. -/
def liftChange : (ℝ × ((Fin r → ℝ) × (Fin r → ℝ))) ≃ₗ[ℝ] C.VPlus where
  toFun p :=
    ⟨(p.2.1, p.2.2 + p.1 • C.oneA, p.1 • C.oneA - p.2.1 - p.2.2),
      ⟨p.1, by ext i; simp [oneA]; ring⟩⟩
  invFun q :=
    let z := C.lambdaTheta (q.val.1 + q.val.2.1 + q.val.2.2) / 2
    (z, (q.val.1, q.val.2.1 - z • C.oneA))
  left_inv p := by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · dsimp only
      have hsum : p.2.1 + (p.2.2 + p.1 • C.oneA) + (p.1 • C.oneA - p.2.1 - p.2.2) =
          (2 * p.1) • C.oneA := by ext i; simp [oneA]; ring
      rw [hsum, map_smul, C.lambdaTheta_one, smul_eq_mul, mul_one]; ring
    · dsimp only
      have hsum : p.2.1 + (p.2.2 + p.1 • C.oneA) + (p.1 • C.oneA - p.2.1 - p.2.2) =
          (2 * p.1) • C.oneA := by ext i; simp [oneA]; ring
      rw [hsum, map_smul, C.lambdaTheta_one, smul_eq_mul, mul_one]
      ext i; simp [oneA]
  right_inv q := by
    obtain ⟨z, hz⟩ := q.property
    have hz_eq : C.lambdaTheta (q.val.1 + q.val.2.1 + q.val.2.2) / 2 = z := by
      rw [hz, map_smul, C.lambdaTheta_one, smul_eq_mul, mul_one]; ring
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only; rw [hz_eq]; ext i; simp
    · dsimp only; rw [hz_eq]; ext i
      have hi := congrFun hz i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, oneA] at hi ⊢
      linarith
  map_add' p q := by apply Subtype.ext; ext i <;> simp [oneA] <;> ring
  map_smul' a p := by apply Subtype.ext; ext i <;> simp [oneA]; ring

theorem finrank_VPlus : Module.finrank ℝ C.VPlus = 2 * r + 1 := by
  rw [← C.liftChange.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    Module.finrank_pi, Fintype.card_fin]
  omega

/-- Half-angle weight `τ_i = √w_i = 2 cos(θ_i / 2) > 0`. -/
def tau (i : Fin r) : ℝ := 2 * cos (C.θ i / 2)

theorem tau_pos (i : Fin r) : 0 < C.tau i := by
  unfold tau
  have h1 : 0 < C.θ i / 2 := by linarith [(C.bounds i).1]
  have h2 : C.θ i / 2 < π / 2 := by linarith [(C.bounds i).2]
  have hcos := cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  linarith

theorem tau_sq (i : Fin r) : C.tau i ^ 2 = C.w i := by
  unfold tau w
  have h := cos_two_mul (C.θ i / 2)
  have h2 : 2 * (C.θ i / 2) = C.θ i := by ring
  rw [h2] at h
  linarith

/-- Half-angle Chebyshev kernel `V_j(θ_i) = sin(j θ_i / 2) / sin(θ_i / 2)` (Eq. 2.18). -/
def Vk (j : ℤ) (i : Fin r) : ℝ := sin ((j : ℝ) * (C.θ i / 2)) / sin (C.θ i / 2)

@[simp] theorem Vk_zero : C.Vk 0 = 0 := by ext i; simp [Vk]

@[simp] theorem Vk_one : C.Vk 1 = C.oneA := by
  ext i
  have hsin : sin (C.θ i / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith [(C.bounds i).1]) (by linarith [(C.bounds i).2, pi_pos])).ne'
  simp [Vk, oneA, div_self hsin]

theorem Vk_recurrence (j : ℤ) (i : Fin r) :
    C.Vk (j + 1) i = C.tau i * C.Vk j i - C.Vk (j - 1) i := by
  have hsin : sin (C.θ i / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith [(C.bounds i).1]) (by linarith [(C.bounds i).2, pi_pos])).ne'
  unfold Vk tau
  have htrig : sin (((j + 1 : ℤ) : ℝ) * (C.θ i / 2)) + sin (((j - 1 : ℤ) : ℝ) * (C.θ i / 2)) =
      2 * cos (C.θ i / 2) * sin ((j : ℝ) * (C.θ i / 2)) := by
    push_cast
    rw [add_mul, sub_mul, one_mul, sin_add, sin_sub]
    ring
  apply mul_right_cancel₀ hsin
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hsin, div_mul_cancel₀ _ hsin, div_mul_cancel₀ _ hsin]
  linarith

/-- Double-angle identities: `V_{2a} = τ U_a` and `V_{2a+1} = U_a + U_{a+1}`. -/
theorem Vk_two_mul (a : ℤ) (i : Fin r) : C.Vk (2 * a) i = C.tau i * C.Uk a i := by
  have hsin_h : sin (C.θ i / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith [(C.bounds i).1]) (by linarith [(C.bounds i).2, pi_pos])).ne'
  have hsin : sin (C.θ i) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (C.bounds i).1 (C.bounds i).2).ne'
  have hdbl : sin (C.θ i) = 2 * sin (C.θ i / 2) * cos (C.θ i / 2) := by
    have := sin_two_mul (C.θ i / 2); rwa [show 2 * (C.θ i / 2) = C.θ i by ring] at this
  unfold Vk Uk tau
  have harg : ((2 * a : ℤ) : ℝ) * (C.θ i / 2) = (a : ℝ) * C.θ i := by push_cast; ring
  rw [harg, hdbl]
  field_simp [hsin_h, (C.tau_pos i).ne']
  have hcos_ne : cos (C.θ i / 2) ≠ 0 := by
    have := C.tau_pos i; unfold tau at this; linarith
  field_simp [hcos_ne]

theorem Vk_two_mul_add_one (a : ℤ) (i : Fin r) :
    C.Vk (2 * a + 1) i = C.Uk a i + C.Uk (a + 1) i := by
  have hrec := C.Vk_recurrence (2 * a) i
  have h2a := C.Vk_two_mul a i
  have h2am1 : C.Vk (2 * a - 1) i = C.tau i * C.Vk (2 * a) i - C.Vk (2 * a + 1) i := by linarith
  -- Direct trig identity: sin((2a+1)α) * (2 cos α) = sin((2a+2)α) + sin(2a α)
  have hsin_h : sin (C.θ i / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith [(C.bounds i).1]) (by linarith [(C.bounds i).2, pi_pos])).ne'
  have hcos_ne : cos (C.θ i / 2) ≠ 0 := by
    have := C.tau_pos i; unfold tau at this; linarith
  have htau_ne : C.tau i ≠ 0 := (C.tau_pos i).ne'
  apply mul_left_cancel₀ htau_ne
  rw [mul_add, ← C.Vk_two_mul a i, ← C.Vk_two_mul (a + 1) i]
  have h2 : 2 * (a + 1) = (2 * a + 1) + 1 := by ring
  have h1 : 2 * a = (2 * a + 1) - 1 := by ring
  rw [h2, C.Vk_recurrence (2 * a + 1) i, ← h1]; ring

/-- Ambient shift operator `S_∂(x, κ, κ') = (x, κ + ∂ x, κ' + ∂ x)` on `A³`. -/
def shiftD : A3 r →ₗ[ℝ] A3 r where
  toFun p := (p.1, p.2.1 + C.dOp p.1, p.2.2 + C.dOp p.1)
  map_add' p q := by ext i <;> simp [map_add] <;> ring
  map_smul' a p := by ext i <;> simp [map_smul]

/-- Congruence `Σ_τ(g)` on `A³ ≅ Sym_2(A)` for `g = [[a, b], [c, d]]` over `A`:
computes `g S(x, κ, κ') g^t` in `(x, κ, κ')` coordinates!
Specifically:
`S = [[κ, x/τ], [x/τ, κ']]` ⇒
`κ_new = a² κ + 2 a b (x/τ) + b² κ'`,
`κ'_new = c² κ + 2 c d (x/τ) + d² κ'`,
`x_new = τ (a c κ + (a d + b c) (x/τ) + b d κ') = (a d + b c) x + τ a c κ + τ b d κ'`. -/
def congSigma (a b c d : Fin r → ℝ) : A3 r →ₗ[ℝ] A3 r where
  toFun p :=
    (fun i => (a i * d i + b i * c i) * p.1 i + C.tau i * a i * c i * p.2.1 i +
        C.tau i * b i * d i * p.2.2 i,
     fun i => a i ^ 2 * p.2.1 i + 2 * a i * b i / C.tau i * p.1 i + b i ^ 2 * p.2.2 i,
     fun i => c i ^ 2 * p.2.1 i + 2 * c i * d i / C.tau i * p.1 i + d i ^ 2 * p.2.2 i)
  map_add' p q := by ext i <;> simp <;> ring
  map_smul' s p := by ext i <;> simp <;> ring

/-- The lifted operator `X^+` on `A³`: `X^+(x, κ, κ') = (-x - w κ, 2 x + w κ + κ', κ)` (Eq. 2.17). -/
def XPlusAmb : A3 r →ₗ[ℝ] A3 r where
  toFun p :=
    (fun i => -p.1 i - C.w i * p.2.1 i,
     fun i => 2 * p.1 i + C.w i * p.2.1 i + p.2.2 i,
     p.2.1)
  map_add' p q := by ext i <;> simp <;> ring
  map_smul' a p := by ext i <;> simp <;> ring

/-- Inverse of `X^+` on `A³`: `(X^+)⁻¹(x, κ, κ') = (-x - w κ', κ', 2 x + κ + w κ')`. -/
def XPlusAmbInv : A3 r →ₗ[ℝ] A3 r where
  toFun p :=
    (fun i => -p.1 i - C.w i * p.2.2 i,
     p.2.2,
     fun i => 2 * p.1 i + p.2.1 i + C.w i * p.2.2 i)
  map_add' p q := by ext i <;> simp <;> ring
  map_smul' a p := by ext i <;> simp <;> ring

theorem XPlusAmb_preserves_VPlus (p : C.VPlus) : C.XPlusAmb p.val ∈ C.VPlus := by
  obtain ⟨z, hz⟩ := p.property
  refine ⟨z, ?_⟩
  ext i
  have hi := congrFun hz i
  simp only [XPlusAmb, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, oneA] at hi ⊢
  linarith

theorem XPlusAmbInv_preserves_VPlus (p : C.VPlus) : C.XPlusAmbInv p.val ∈ C.VPlus := by
  obtain ⟨z, hz⟩ := p.property
  refine ⟨z, ?_⟩
  ext i
  have hi := congrFun hz i
  simp only [XPlusAmbInv, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, oneA] at hi ⊢
  linarith

/-- `X^+` as a linear automorphism of `V^+`. -/
def XPlusEquiv : C.VPlus ≃ₗ[ℝ] C.VPlus where
  toFun p := ⟨C.XPlusAmb p.val, C.XPlusAmb_preserves_VPlus p⟩
  invFun p := ⟨C.XPlusAmbInv p.val, C.XPlusAmbInv_preserves_VPlus p⟩
  left_inv p := by apply Subtype.ext; ext i <;> simp [XPlusAmb, XPlusAmbInv]; ring
  right_inv p := by apply Subtype.ext; ext i <;> simp [XPlusAmb, XPlusAmbInv]; ring
  map_add' p q := by apply Subtype.ext; exact C.XPlusAmb.map_add p.val q.val
  map_smul' a p := by apply Subtype.ext; exact C.XPlusAmb.map_smul a p.val

/-- Reversing involution `E^+(x, κ, κ') = (-x, -κ', -κ)` on `V^+`. -/
def EPlusEquiv : C.VPlus ≃ₗ[ℝ] C.VPlus where
  toFun p := ⟨(-p.val.1, -p.val.2.2, -p.val.2.1), by
    obtain ⟨z, hz⟩ := p.property
    refine ⟨-z, ?_⟩
    ext i; have hi := congrFun hz i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, oneA] at hi ⊢
    linarith⟩
  invFun p := ⟨(-p.val.1, -p.val.2.2, -p.val.2.1), by
    obtain ⟨z, hz⟩ := p.property
    refine ⟨-z, ?_⟩
    ext i; have hi := congrFun hz i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, oneA] at hi ⊢
    linarith⟩
  left_inv p := by apply Subtype.ext; ext i <;> simp
  right_inv p := by apply Subtype.ext; ext i <;> simp
  map_add' p q := by apply Subtype.ext; ext i <;> simp <;> ring
  map_smul' a p := by apply Subtype.ext; ext i <;> simp

/-- Distinguished lifted seed `e^+ = (0, 1, 1) ∈ V^+`. -/
def ePlus : C.VPlus := ⟨(0, C.oneA, C.oneA), ⟨1, by ext i; simp [oneA]; ring⟩⟩

/-- Observation functional `c^+(x, κ, κ') = λ_Θ(κ)`. -/
def cPlus : C.VPlus →ₗ[ℝ] ℝ where
  toFun p := C.lambdaTheta p.val.2.1
  map_add' p q := C.lambdaTheta.map_add p.val.2.1 q.val.2.1
  map_smul' a p := C.lambdaTheta.map_smul a p.val.2.1

/-- The `RankOneSystem` on `V^+` realizing `T_Θ^+ = (1, 1, 1) ⊛ T_Θ` (Proposition 13.4). -/
def liftSystem : HGM.RankOneSystem C.VPlus where
  ν := -1
  ν_sq := by norm_num
  X := C.XPlusEquiv
  E := C.EPlusEquiv
  e := C.ePlus
  c := C.cPlus
  E_involutive p := C.EPlusEquiv.left_inv p
  reverse p := by
    apply Subtype.ext; ext i <;> simp [XPlusEquiv, EPlusEquiv, XPlusAmb, XPlusAmbInv] <;> ring
  c_E p := by
    change C.lambdaTheta (-p.val.2.2) = -C.lambdaTheta p.val.2.2
    rw [map_neg]
  c_e := C.lambdaTheta_one
  E_e := by apply Subtype.ext; ext i <;> simp [EPlusEquiv, ePlus, oneA]

theorem liftSystem_h_apply (p : C.VPlus) :
    C.liftSystem.h p = C.lambdaTheta p.val.2.2 := rfl

theorem liftSystem_U_apply (p : C.VPlus) :
    (C.liftSystem.U p).val = (p.val.1, C.dOp p.val.1 - p.val.2.2, C.dOp p.val.1 - p.val.2.1) := by
  obtain ⟨z, hz⟩ := p.property
  have hphi : C.liftSystem.φ p = -(C.lambdaTheta p.val.2.1 + C.lambdaTheta p.val.2.2) := rfl
  have hsum : C.lambdaTheta p.val.1 + C.lambdaTheta p.val.2.1 + C.lambdaTheta p.val.2.2 = 2 * z := by
    have := congrArg C.lambdaTheta hz
    simp only [map_add, map_smul, C.lambdaTheta_one, smul_eq_mul, mul_one] at this
    exact this
  have hu : C.liftSystem.U p = p + C.liftSystem.φ p • C.ePlus := C.liftSystem.U_apply p
  rw [hu, hphi]
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · simp [Submodule.coe_add, ePlus]
  · have hi := congrFun hz i
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      ePlus, dOp_apply, oneA] at hi ⊢
    linarith
  · have hi := congrFun hz i
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Prod.snd_add,
      Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      ePlus, dOp_apply, oneA] at hi ⊢
    linarith

/-- **Proposition 13.4 (`prop:lift-sym`), congruence formulas (Eq. 2.18)**:
`X^+ = Σ_τ(R_τ)`, `-U^+ = S_∂ ∘ Σ_τ(J_0)`, and for every `j : ℕ`,
`-U^+ (X^+)^j = S_∂ ∘ Σ_τ(G_j)` where `G_j = [[V_j, V_{j-1}], [V_{j+1}, V_j]]`! -/
theorem XPlusAmb_eq_congSigma :
    C.XPlusAmb = C.congSigma C.tau C.oneA (-C.oneA) 0 := by
  apply LinearMap.ext; intro p
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · simp only [XPlusAmb, congSigma, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, Pi.zero_apply, oneA]
    rw [← C.tau_sq i]; ring
  · simp only [XPlusAmb, congSigma, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, Pi.zero_apply, oneA]
    have htau : C.tau i ≠ 0 := (C.tau_pos i).ne'
    rw [← C.tau_sq i]; field_simp [htau]; ring
  · simp [XPlusAmb, congSigma, oneA]

theorem XPlusAmb_pow_eq_congSigma (j : ℕ) :
    C.XPlusAmb ^ j = C.congSigma (C.Vk (j + 1)) (C.Vk j) (-C.Vk j) (-C.Vk ((j : ℤ) - 1)) := by
  induction j with
  | zero =>
    apply LinearMap.ext; intro p
    have hm1 : ∀ i, C.Vk (-1) i = -1 := fun i => by
      unfold Vk; simp only [Int.cast_neg, Int.cast_one, neg_one_mul, sin_neg]
      have hsin : sin (C.θ i / 2) ≠ 0 :=
        (sin_pos_of_pos_of_lt_pi (by linarith [(C.bounds i).1]) (by linarith [(C.bounds i).2, pi_pos])).ne'
      rw [neg_div, div_self hsin]
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · simp [congSigma, hm1 i, oneA]
    · simp [congSigma, oneA]
    · simp [congSigma, hm1 i, oneA]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_eq_comp, ih]
    apply LinearMap.ext; intro p
    have hj1 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
    have hj2 : ((j + 1 : ℕ) : ℤ) + 1 = (j : ℤ) + 2 := by push_cast; ring
    have hj0 : ((j : ℤ) + 1) - 1 = (j : ℤ) := by ring
    rw [hj2, hj1, hj0]
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · -- First coordinate: -x - w κ
      have htau : C.tau i ≠ 0 := (C.tau_pos i).ne'
      have htsq : C.tau i ^ 2 = C.w i := C.tau_sq i
      have hrec1 : C.Vk ((j : ℤ) + 2) i = C.tau i * C.Vk ((j : ℤ) + 1) i - C.Vk j i := by
        simpa [add_assoc] using C.Vk_recurrence ((j : ℤ) + 1) i
      have hrec0 : C.Vk ((j : ℤ) + 1) i = C.tau i * C.Vk j i - C.Vk ((j : ℤ) - 1) i :=
        C.Vk_recurrence j i
      simp only [LinearMap.comp_apply, XPlusAmb, congSigma, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.neg_apply]
      rw [← htsq]; field_simp [htau]; rw [hrec1, hrec0]; ring
    · -- Second coordinate: 2 x + w κ + κ'
      have htau : C.tau i ≠ 0 := (C.tau_pos i).ne'
      have htsq : C.tau i ^ 2 = C.w i := C.tau_sq i
      have hrec1 : C.Vk ((j : ℤ) + 2) i = C.tau i * C.Vk ((j : ℤ) + 1) i - C.Vk j i := by
        simpa [add_assoc] using C.Vk_recurrence ((j : ℤ) + 1) i
      have hrec0 : C.Vk ((j : ℤ) + 1) i = C.tau i * C.Vk j i - C.Vk ((j : ℤ) - 1) i :=
        C.Vk_recurrence j i
      simp only [LinearMap.comp_apply, XPlusAmb, congSigma, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.neg_apply]
      rw [← htsq]; field_simp [htau]; rw [hrec1, hrec0]; ring
    · -- Third coordinate: κ
      simp only [LinearMap.comp_apply, XPlusAmb, congSigma, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.neg_apply]
      ring

theorem neg_UPlus_XPlus_pow_apply (j : ℕ) (p : C.VPlus) :
    (-(C.liftSystem.U ((C.XPlusEquiv ^ j) p))).val =
      C.shiftD (C.congSigma (C.Vk j) (C.Vk ((j : ℤ) - 1)) (C.Vk (j + 1)) (C.Vk j) p.val) := by
  have hpow : ((C.XPlusEquiv ^ j) p).val = (C.XPlusAmb ^ j) p.val := by
    induction j with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', LinearEquiv.mul_apply, Module.End.mul_apply, ← ih]; rfl
  have hnegU : (-(C.liftSystem.U ((C.XPlusEquiv ^ j) p))).val =
      C.shiftD (C.congSigma 0 (-C.oneA) C.oneA 0 ((C.XPlusEquiv ^ j) p).val) := by
    have hu := C.liftSystem_U_apply ((C.XPlusEquiv ^ j) p)
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · change -((C.liftSystem.U ((C.XPlusEquiv ^ j) p)).val.1 i) = _
      rw [hu]; simp [shiftD, congSigma, oneA]
    · change -((C.liftSystem.U ((C.XPlusEquiv ^ j) p)).val.2.1 i) = _
      rw [hu]
      have hneg : (fun i => -((C.XPlusEquiv ^ j) p).val.1 i) = -((C.XPlusEquiv ^ j) p).val.1 := rfl
      simp [shiftD, congSigma, oneA]
      rw [hneg, map_neg]; ring
    · change -((C.liftSystem.U ((C.XPlusEquiv ^ j) p)).val.2.2 i) = _
      rw [hu]
      have hneg : (fun i => -((C.XPlusEquiv ^ j) p).val.1 i) = -((C.XPlusEquiv ^ j) p).val.1 := rfl
      simp [shiftD, congSigma, oneA]
      rw [hneg, map_neg]; ring
  rw [hnegU, hpow, C.XPlusAmb_pow_eq_congSigma j]
  congr 1
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
    simp [congSigma, oneA]; ring

/-- Exact response match `(1 - t) * liftSystem.response = (1 + t) * lagrangianSystem.response`,
giving `liftSystem.response = C.baseTriple.lift.system.response`! -/
theorem liftSystem_response_eq :
    C.liftSystem.response = C.baseTriple.lift.system.response := by
  -- Track (X^+)^k (e^+) in liftChange.symm coordinates: (z, v) = (1, ∑_{j=0}^{k-1} X^j (I + X) e)
  have hstep : ∀ p : ℝ × ((Fin r → ℝ) × (Fin r → ℝ)),
      C.liftChange.symm (C.XPlusEquiv (C.liftChange p)) =
        (p.1, C.XEquiv p.2 + p.1 • (C.eVec + C.XEquiv C.eVec)) := by
    intro ⟨z, x, y⟩
    apply C.liftChange.injective
    rw [C.liftChange.apply_symm_apply]
    apply Subtype.ext
    ext i <;> simp [liftChange, XPlusEquiv, XPlusAmb, XEquiv, eVec, mulW, oneA] <;> ring
  have hc_change : ∀ p : ℝ × ((Fin r → ℝ) × (Fin r → ℝ)),
      C.liftSystem.c (C.liftChange p) = p.1 + C.lagrangianSystem.c p.2 := by
    intro ⟨z, x, y⟩
    change C.lambdaTheta (y + z • C.oneA) = z + C.lambdaTheta y
    rw [map_add, map_smul, C.lambdaTheta_one, smul_eq_mul, mul_one, add_comm]
  have he_change : C.liftChange (1, (0, 0)) = C.ePlus := by
    apply Subtype.ext; ext i <;> simp [liftChange, ePlus, oneA]
  -- By induction on k, liftChange.symm ((X^+)^k e^+) = (1, ∑_{j < k} X^j (e + X e))
  have hpow_orbit : ∀ k : ℕ,
      C.liftChange.symm ((C.XPlusEquiv ^ k) C.ePlus) =
        (1, ∑ j ∈ Finset.range k, (C.XEquiv ^ j) (C.eVec + C.XEquiv C.eVec)) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero]
      change C.liftChange.symm C.ePlus = (1, ∑ j ∈ Finset.range 0, _)
      rw [← he_change, C.liftChange.symm_apply_apply]
      simp
    | succ k ih =>
      rw [pow_succ', LinearEquiv.mul_apply]
      have h1 : (C.XPlusEquiv ^ k) C.ePlus =
          C.liftChange (1, ∑ j ∈ Finset.range k, (C.XEquiv ^ j) (C.eVec + C.XEquiv C.eVec)) := by
        rw [← ih, C.liftChange.apply_symm_apply]
      rw [h1, hstep, Finset.sum_range_succ']
      simp only [one_smul, map_sum, pow_zero]
      refine Prod.ext rfl ?_
      change (∑ j ∈ Finset.range k, C.XEquiv ((C.XEquiv ^ j) (C.eVec + C.XEquiv C.eVec))) +
        (C.eVec + C.XEquiv C.eVec) =
        (∑ j ∈ Finset.range k, (C.XEquiv ^ (j + 1)) (C.eVec + C.XEquiv C.eVec)) +
        (C.eVec + C.XEquiv C.eVec)
      congr 1
      apply Finset.sum_congr rfl; intro j _
      rw [pow_succ', LinearEquiv.mul_apply]
  -- Hence a_{k+1} - a_k = s_k + s_{k+1}, so (1 - t) * liftSystem.response = (1 + t) * lagrangianSystem.response!
  have hrel : ((1 - Polynomial.X : ℝ[X]) : PowerSeries ℝ) * C.liftSystem.response =
      ((1 + Polynomial.X : ℝ[X]) : PowerSeries ℝ) * C.lagrangianSystem.response := by
    ext k
    have hcoeff_lift : ∀ m, PowerSeries.coeff m C.liftSystem.response =
        1 + ∑ j ∈ Finset.range m, (PowerSeries.coeff j C.lagrangianSystem.response +
          PowerSeries.coeff (j + 1) C.lagrangianSystem.response) := by
      intro m
      rw [HGM.RankOneSystem.coeff_response]
      have h1 : (C.XPlusEquiv ^ m) C.ePlus =
          C.liftChange (1, ∑ j ∈ Finset.range m, (C.XEquiv ^ j) (C.eVec + C.XEquiv C.eVec)) := by
        rw [← hpow_orbit m, C.liftChange.apply_symm_apply]
      change C.liftSystem.c ((C.XPlusEquiv ^ m) C.ePlus) = _
      rw [h1, hc_change, map_sum]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      rw [map_add, map_add, HGM.RankOneSystem.coeff_response, HGM.RankOneSystem.coeff_response]
      congr 1
    cases k with
    | zero =>
      simp [PowerSeries.coeff_mul, hcoeff_lift, HGM.RankOneSystem.coeff_response,
        lagrangianSystem, cLin, eVec, C.lambdaTheta_one]
    | succ k =>
      have hlhs : PowerSeries.coeff (k + 1)
          (((1 - Polynomial.X : ℝ[X]) : PowerSeries ℝ) * C.liftSystem.response) =
          PowerSeries.coeff (k + 1) C.liftSystem.response -
          PowerSeries.coeff k C.liftSystem.response := by
        rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sub_mul, one_mul,
          map_sub, PowerSeries.coeff_succ_X_mul]
      have hrhs : PowerSeries.coeff (k + 1)
          (((1 + Polynomial.X : ℝ[X]) : PowerSeries ℝ) * C.lagrangianSystem.response) =
          PowerSeries.coeff (k + 1) C.lagrangianSystem.response +
          PowerSeries.coeff k C.lagrangianSystem.response := by
        rw [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, add_mul, one_mul,
          map_add, PowerSeries.coeff_succ_X_mul]
      rw [hlhs, hrhs, hcoeff_lift (k + 1), hcoeff_lift k, Finset.sum_range_succ]
      ring
  -- Match against C.baseTriple.lift.system.response = C.baseTriple.lift.responseSeries
  rw [C.baseTriple.lift.system_response]
  have hdelta_lift : C.baseTriple.lift.delta = (1 - Polynomial.X) * C.baseTriple.delta := by
    simp only [HGM.Triple.delta, HGM.Triple.lift_g, Polynomial.mul_comp, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.one_comp]
    ring
  have hnum_lift : C.baseTriple.lift.responseNumerator =
      (1 + Polynomial.X) * C.baseTriple.responseNumerator := by
    rw [HGM.Triple.responseNumerator, HGM.Triple.responseNumerator, HGM.Triple.lift_kappa1]
    have hp : C.baseTriple.lift.p = C.baseTriple.p := rfl
    rw [hp]
    have hk1 : C.baseTriple.kappa1 + 1 - 1 = (C.baseTriple.kappa1 - 1) + 1 := by
      have := C.baseTriple.kappa1_pos; omega
    rw [hk1, pow_succ']; ring
  have hunit : IsUnit (C.baseTriple.lift.delta : PowerSeries ℝ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, C.baseTriple.lift.delta_series_constantCoeff]
    exact isUnit_one
  apply hunit.mul_left_cancel
  rw [C.baseTriple.lift.delta_mul_responseSeries, hdelta_lift, hnum_lift]
  have hrel' : (1 - PowerSeries.X) * C.liftSystem.response =
      (1 + PowerSeries.X) * C.lagrangianSystem.response := by
    simpa only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X] using hrel
  push_cast
  calc
    (1 - PowerSeries.X) * (C.baseTriple.delta : PowerSeries ℝ) * C.liftSystem.response
        = (C.baseTriple.delta : PowerSeries ℝ) * ((1 - PowerSeries.X) * C.liftSystem.response) := by ring
    _ = (C.baseTriple.delta : PowerSeries ℝ) * ((1 + PowerSeries.X) * C.lagrangianSystem.response) := by
          rw [hrel']
    _ = (1 + PowerSeries.X) * ((C.baseTriple.delta : PowerSeries ℝ) * C.baseTriple.responseSeries) := by
          rw [C.lagrangianSystem_response_eq, C.baseTriple.system_response]; ring
    _ = (1 + PowerSeries.X) * (C.baseTriple.responseNumerator : PowerSeries ℝ) := by
          rw [C.baseTriple.delta_mul_responseSeries]

/-- **Proposition 13.4 (`prop:lift-sym`)**: canonical intertwining isomorphism
`VPlus C ≃ₗ[ℝ] C.baseTriple.lift.ModelSpace`! -/
def liftRealizationEquiv : C.VPlus ≃ₗ[ℝ] C.baseTriple.lift.ModelSpace :=
  HGM.Realization.equivOfFinrankEq C.liftSystem C.baseTriple.lift.system
    C.baseTriple.lift.system_reachable C.baseTriple.lift.system_observable
    (by
      change (-1 : ℝ) = C.baseTriple.lift.nu
      rw [HGM.Triple.nu]
      have hd : C.baseTriple.lift.d = 2 * r + 1 := rfl
      rw [hd, Odd.neg_one_pow ⟨r, rfl⟩])
    C.liftSystem_response_eq
    (by rw [C.finrank_VPlus, C.baseTriple.lift.model_finrank]; rfl)

/-- Normalized invariant quadratic form `Q^+(S, S) = 2 λ_Θ(κ κ' - x² / w)` on `V^+` (Eq. 2.19). -/
def QPlus : LinearMap.BilinForm ℝ C.VPlus :=
  LinearMap.mk₂ ℝ
    (fun p q => C.lambdaTheta fun i =>
      p.val.2.1 i * q.val.2.2 i + p.val.2.2 i * q.val.2.1 i - 2 * p.val.1 i * q.val.1 i / C.w i)
    (fun p₁ p₂ q => by
      dsimp only; rw [← map_add]; congr 1; ext i; simp; ring)
    (fun a p q => by
      dsimp only; rw [← map_smul]; congr 1; ext i; simp; ring)
    (fun p q₁ q₂ => by
      dsimp only; rw [← map_add]; congr 1; ext i; simp; ring)
    (fun a p q => by
      dsimp only; rw [← map_smul]; congr 1; ext i; simp; ring)

theorem QPlus_diag (p : C.VPlus) :
    C.QPlus p p = 2 * C.lambdaTheta (fun i => p.val.2.1 i * p.val.2.2 i - p.val.1 i ^ 2 / C.w i) := by
  change C.lambdaTheta _ = 2 * C.lambdaTheta _
  rw [← smul_eq_mul, ← map_smul]
  congr 1; ext i; simp; ring

/-! ### Section 13.4: Unified Certificate Criterion (Proposition 13.5) -/

/-- Pointwise cone product of two finitely generated cones in `A = Fin r → ℝ`. -/
def coneMul (K M : Finset (Fin r → ℝ)) : PointedCone ℝ (Fin r → ℝ) :=
  HGM.FiniteCertificates.finiteCone ((K.product M).image fun p => fun i => p.1 i * p.2 i)

/-- Closedness of a finitely generated cone carrying a strictly positive linear functional.
If `M : Finset V` in a finite-dimensional normed space `V` admits `ℓ : V →ₗ[ℝ] ℝ` with
`∀ x ∈ M, 0 < ℓ x`, then `finiteCone M` is closed via compactness of the weighted simplex
`{c : M → ℝ | (∀ x, 0 ≤ c x) ∧ ∑ x, c x * ℓ x = 1}`. -/
theorem isClosed_finiteCone_of_strict_functional {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (M : Finset V) (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ∀ x ∈ M, 0 < ℓ x) :
    IsClosed (HGM.FiniteCertificates.finiteCone M : Set V) := by
  classical
  by_cases hM : M = ∅
  · subst hM
    have hbot : (HGM.FiniteCertificates.finiteCone (∅ : Finset V) : Set V) = {0} := by
      ext v; simp [HGM.FiniteCertificates.finiteCone]
    rw [hbot]; exact isClosed_singleton
  have hMne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM
  -- Compactness of the weighted simplex Δ = {c : M → ℝ | (∀ x, 0 ≤ c x) ∧ ∑ x, c x * ℓ x = 1}
  let Δ : Set (M → ℝ) := {c | (∀ x : M, 0 ≤ c x) ∧ ∑ x : M, c x * ℓ x.val = 1}
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed {c : M → ℝ | ∀ x : M, 0 ≤ c x} := by
      have : {c : M → ℝ | ∀ x : M, 0 ≤ c x} = ⋂ x : M, {c : M → ℝ | 0 ≤ c x} := by ext c; simp
      rw [this]
      exact isClosed_iInter fun x : M => isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {c : M → ℝ | ∑ x : M, c x * ℓ x.val = 1} :=
      isClosed_eq (continuous_finset_sum _ fun x _ => (continuous_apply x).mul continuous_const)
        continuous_const
    exact h1.inter h2
  have hΔ_bdd : Bornology.IsBounded Δ := by
    -- Every coordinate c x ≤ 1 / ℓ x.val
    let B : ℝ := (M.image fun x => (ℓ x)⁻¹).max' (hMne.image _)
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max B 1, fun c hc => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro x
    have hterm_le : c x * ℓ x.val ≤ 1 := by
      rw [← hc.2]
      exact Finset.single_le_sum (fun y _ => mul_nonneg (hc.1 y) (hℓ y.val y.property).le)
        (Finset.mem_univ x)
    have hcx_le : c x ≤ (ℓ x.val)⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ (hℓ x.val x.property)).mpr hterm_le
    have hleB : (ℓ x.val)⁻¹ ≤ B :=
      Finset.le_max' (M.image fun x => (ℓ x)⁻¹) _ (Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩)
    rw [Real.norm_of_nonneg (hc.1 x)]
    exact (hcx_le.trans hleB).trans (le_max_left B 1)
  have hΔ_compact : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded hΔ_closed hΔ_bdd
  let φ : (M → ℝ) → V := fun c => ∑ x : M, c x • x.val
  have hφ_cont : Continuous φ :=
    continuous_finset_sum _ fun x _ => (continuous_apply x).smul continuous_const
  have hS_compact : IsCompact (φ '' Δ) := hΔ_compact.image hφ_cont
  -- Show norm bound: ∀ v ∈ finiteCone M, ‖v‖ ≤ K_norm * ℓ v
  let K_norm : ℝ := (M.image fun x => ‖x‖ / ℓ x).max' (hMne.image _)
  have hK_nn : 0 ≤ K_norm := by
    obtain ⟨x₀, hx₀⟩ := hMne
    exact le_trans (div_nonneg (norm_nonneg _) (hℓ x₀ hx₀).le)
      (Finset.le_max' (M.image fun x => ‖x‖ / ℓ x) _ (Finset.mem_image.mpr ⟨x₀, hx₀, rfl⟩))
  have hnorm_bound : ∀ v ∈ HGM.FiniteCertificates.finiteCone M, ‖v‖ ≤ K_norm * ℓ v := by
    intro v hv
    obtain ⟨a, hsupp, ha_nn, rfl⟩ := (HGM.FiniteCertificates.mem_finiteCone M v).mp hv
    rw [Finsupp.sum, map_sum, Finset.mul_sum]
    calc ‖∑ x ∈ a.support, a x • x‖
        ≤ ∑ x ∈ a.support, ‖a x • x‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ a.support, K_norm * ℓ (a x • x) := by
          apply Finset.sum_le_sum; intro x hx
          have hxM : x ∈ M := hsupp hx
          rw [norm_smul, Real.norm_of_nonneg (ha_nn x), map_smul, smul_eq_mul]
          have hle : ‖x‖ / ℓ x ≤ K_norm :=
            Finset.le_max' (M.image fun x => ‖x‖ / ℓ x) _ (Finset.mem_image.mpr ⟨x, hxM, rfl⟩)
          have h1 : ‖x‖ ≤ K_norm * ℓ x := (div_le_iff₀ (hℓ x hxM)).mp hle
          nlinarith [ha_nn x]
  -- Also every v ∈ finiteCone M with ℓ v = 1 lies in φ '' Δ, and φ '' Δ ⊆ finiteCone M!
  have hS_sub : φ '' Δ ⊆ (HGM.FiniteCertificates.finiteCone M : Set V) := by
    rintro _ ⟨c, hc, rfl⟩
    refine Submodule.sum_mem _ fun x _ => ?_
    exact (HGM.FiniteCertificates.finiteCone M).smul_mem (hc.1 x)
      (Submodule.subset_span x.property)
  have hmem_S : ∀ v ∈ HGM.FiniteCertificates.finiteCone M, ℓ v = 1 → v ∈ φ '' Δ := by
    intro v hv hℓ1
    obtain ⟨a, hsupp, ha_nn, rfl⟩ := (HGM.FiniteCertificates.mem_finiteCone M v).mp hv
    refine ⟨fun x : M => a x.val, ⟨fun x => ha_nn x.val, ?_⟩, ?_⟩
    · rw [← hℓ1, Finsupp.sum, map_sum]
      symm
      calc ∑ x ∈ a.support, ℓ (a x • x)
          = ∑ x ∈ a.support, a x * ℓ x := by
              apply Finset.sum_congr rfl; intro x _; rw [map_smul, smul_eq_mul]
        _ = ∑ x ∈ M, a x * ℓ x := by
              apply Finset.sum_subset (fun x hx => hsupp hx)
              intro x _ hxnot; simp [Finsupp.notMem_support_iff.mp hxnot]
        _ = ∑ x : M, a x.val * ℓ x.val := (Finset.sum_attach M fun x => a x * ℓ x).symm
    · rw [Finsupp.sum]
      symm
      calc ∑ x ∈ a.support, a x • x
          = ∑ x ∈ M, a x • x := by
              apply Finset.sum_subset (fun x hx => hsupp hx)
              intro x _ hxnot; simp [Finsupp.notMem_support_iff.mp hxnot]
        _ = ∑ x : M, a x.val • x.val := (Finset.sum_attach M fun x => a x • x).symm
  -- Prove closedness via sequences!
  rw [← isSeqClosed_iff_isClosed]
  intro u v hu hv
  have hℓ_cont : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have hℓ_tend : Filter.Tendsto (fun n => ℓ (u n)) Filter.atTop (nhds (ℓ v)) :=
    (hℓ_cont.tendsto v).comp hv
  have hℓ_nn : ∀ n, 0 ≤ ℓ (u n) := fun n =>
    (HGM.FiniteCertificates.nonnegative_finiteCone_iff ℓ M).mpr
      (fun x hx => (hℓ x hx).le) (u n) (hu n)
  have hℓv_nn : 0 ≤ ℓ v := ge_of_tendsto' hℓ_tend hℓ_nn
  rcases eq_or_lt_of_le hℓv_nn with hℓv0 | hℓv_pos
  · -- ℓ v = 0 ⇒ ‖u n‖ ≤ K_norm * ℓ (u n) → 0 ⇒ v = 0 ∈ finiteCone M!
    have hnorm_tend : Filter.Tendsto (fun n => ‖u n‖) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => hnorm_bound (u n) (hu n)) ?_
      simpa [← hℓv0] using (tendsto_const_nhds (x := K_norm)).mul hℓ_tend
    have hu0 : Filter.Tendsto u Filter.atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend
    have hv0 : v = 0 := tendsto_nhds_unique hv hu0
    rw [hv0]; exact (HGM.FiniteCertificates.finiteCone M).zero_mem
  · -- ℓ v > 0 ⇒ eventually ℓ (u n) > 0, so (ℓ (u n))⁻¹ • u n ∈ φ '' Δ converges to (ℓ v)⁻¹ • v ∈ φ '' Δ!
    have hev : ∀ᶠ n in Filter.atTop, 0 < ℓ (u n) :=
      hℓ_tend.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hℓv_pos)
    have hscaled_tend : Filter.Tendsto (fun n => (ℓ (u n))⁻¹ • u n) Filter.atTop
        (nhds ((ℓ v)⁻¹ • v)) :=
      (hℓ_tend.inv₀ hℓv_pos.ne').smul hv
    have hscaled_mem : ∀ᶠ n in Filter.atTop, (ℓ (u n))⁻¹ • u n ∈ φ '' Δ := by
      filter_upwards [hev] with n hn
      have hsmul : (ℓ (u n))⁻¹ • u n ∈ HGM.FiniteCertificates.finiteCone M :=
        (HGM.FiniteCertificates.finiteCone M).smul_mem (inv_nonneg.mpr hn.le) (hu n)
      exact hmem_S _ hsmul (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hn.ne'])
    have hlim_mem : (ℓ v)⁻¹ • v ∈ φ '' Δ := hS_compact.isClosed.mem_of_tendsto hscaled_tend hscaled_mem
    have hcone := hS_sub hlim_mem
    have hv_eq : v = ℓ v • ((ℓ v)⁻¹ • v) := by
      rw [smul_smul, mul_inv_cancel₀ hℓv_pos.ne', one_smul]
    rw [hv_eq]
    exact (HGM.FiniteCertificates.finiteCone M).smul_mem hℓv_pos.le hcone

/-- **Proposition 13.5 (`prop:criterion`), Part (a) (symplectic finite-order cone certificate)**:
Given a finite generator set `K_gens : Finset (Fin r → ℝ)` whose cone `Kmul = finiteCone K_gens`
is multiplicatively closed, contains `1`, `w`, and `Uk j` for `0 ≤ j ≤ n`, and satisfies
domination (`λ_1 ≥ 0` and `λ_1 ≥ λ_i` on `M_u = Kmul * M_0^u`), together with a strict positivity
witness `∀ x ∈ M_u_gens, 0 < λ_1(x)` (or automatic from domination + `λ_1 > 0` on generators!),
if `X` has least antiperiod `n ≥ 2`, then `C = M_u × M_e` is a closed symplectic `EvenFiniteOrder`
cone certificate on `A × A` (and transports via `realizationEquiv` to `C.baseTriple.ModelSpace`)! -/
structure KernelConeData where
  K_gens : Finset (Fin r → ℝ)
  K_mul_closed : ∀ a ∈ K_gens, ∀ b ∈ K_gens,
    (fun i => a i * b i) ∈ HGM.FiniteCertificates.finiteCone K_gens
  one_mem : C.oneA ∈ HGM.FiniteCertificates.finiteCone K_gens
  w_mem : C.w ∈ HGM.FiniteCertificates.finiteCone K_gens
  -- Domination on all generators f * 1_s of M_u:
  domination_gens : ∀ f ∈ K_gens, ∀ s : Fin r,
    0 ≤ C.lambdaTheta (fun i => f i * C.partialUnit s i) ∧
    ∀ k : Fin r, C.tailState k (fun i => f i * C.partialUnit s i) ≤
      C.lambdaTheta (fun i => f i * C.partialUnit s i)
  -- Strict positivity of λ_1 on nonzero generators (ensuring polyhedral closedness without zeros):
  K_gens_pos : ∀ f ∈ K_gens, ∀ s : Fin r,
    (fun i => f i * C.partialUnit s i) ≠ 0 → 0 < C.lambdaTheta (fun i => f i * C.partialUnit s i)

namespace KernelConeData

variable {C} (KD : C.KernelConeData)

/-- The kernel cone `Kmul = finiteCone K_gens ⊆ A`. -/
def Kmul : PointedCone ℝ (Fin r → ℝ) := HGM.FiniteCertificates.finiteCone KD.K_gens

/-- Nonzero generators of `M_u = Kmul * M_0^u`. -/
def MuGens : Finset (Fin r → ℝ) :=
  ((KD.K_gens.product (Finset.univ : Finset (Fin r))).image
    fun p => fun i => p.1 i * C.partialUnit p.2 i).filter (· ≠ 0)

/-- Nonzero generators of `M_e = Kmul * M_0^e = w⁻¹ M_u`. -/
def MeGens : Finset (Fin r → ℝ) :=
  KD.MuGens.image fun x => fun i => (C.w i)⁻¹ * x i

/-- Enlarged mirror cones `M_u` and `M_e`. -/
def Mu : PointedCone ℝ (Fin r → ℝ) := HGM.FiniteCertificates.finiteCone KD.MuGens
def Me : PointedCone ℝ (Fin r → ℝ) := HGM.FiniteCertificates.finiteCone KD.MeGens

theorem prod_mem_Mu {f : Fin r → ℝ} (hf : f ∈ KD.Kmul) (s : Fin r) :
    (fun i => f i * C.partialUnit s i) ∈ KD.Mu := by
  obtain ⟨a, hsupp, ha_nn, rfl⟩ := (HGM.FiniteCertificates.mem_finiteCone KD.K_gens f).mp hf
  have heq : (fun i => (a.sum fun g r => r • g) i * C.partialUnit s i) =
      a.sum fun g r => r • (fun i => g i * C.partialUnit s i) := by
    ext i; simp [Finsupp.sum, Finset.sum_mul, mul_assoc]
  rw [heq, Finsupp.sum]
  refine Submodule.sum_mem _ fun g hg => ?_
  by_cases hz : (fun i => g i * C.partialUnit s i) = 0
  · rw [hz, smul_zero]; exact KD.Mu.zero_mem
  · refine KD.Mu.smul_mem (ha_nn g) (Submodule.subset_span ?_)
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(g, s), Finset.mem_product.mpr ⟨hsupp hg, Finset.mem_univ s⟩, rfl⟩, hz⟩

theorem mul_Kmul_mem_Kmul {a b : Fin r → ℝ} (ha : a ∈ KD.Kmul) (hb : b ∈ KD.Kmul) :
    (fun i => a i * b i) ∈ KD.Kmul := by
  obtain ⟨fa, hfa, ha_nn, rfl⟩ := (HGM.FiniteCertificates.mem_finiteCone KD.K_gens a).mp ha
  obtain ⟨fb, hfb, hb_nn, rfl⟩ := (HGM.FiniteCertificates.mem_finiteCone KD.K_gens b).mp hb
  have heq : (fun i => (fa.sum fun x rx => rx • x) i * (fb.sum fun y ry => ry • y) i) =
      ∑ x ∈ fa.support, ∑ y ∈ fb.support, (fa x * fb y) • (fun i => x i * y i) := by
    ext i
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [heq]
  refine Submodule.sum_mem _ fun x hx => Submodule.sum_mem _ fun y hy => ?_
  exact KD.Kmul.smul_mem (mul_nonneg (ha_nn x) (hb_nn y))
    (KD.K_mul_closed x (hfa hx) y (hfb hy))

theorem mul_Kmul_mem_Mu {a x : Fin r → ℝ} (ha : a ∈ KD.Kmul) (hx : x ∈ KD.Mu) :
    (fun i => a i * x i) ∈ KD.Mu := by
  obtain ⟨fx, hfx, hx_nn, rfl⟩ := (HGM.FiniteCertificates.mem_finiteCone KD.MuGens x).mp hx
  have heq : (fun i => a i * (fx.sum fun y ry => ry • y) i) =
      ∑ y ∈ fx.support, fx y • (fun i => a i * y i) := by
    ext i; simp [Finsupp.sum, Finset.mul_sum]; congr 1; ext y; ring
  rw [heq]
  refine Submodule.sum_mem _ fun y hy => KD.Mu.smul_mem (hx_nn y) ?_
  have hy_mem := Finset.mem_filter.mp (hfx hy)
  obtain ⟨⟨g, s⟩, hgs, rfl⟩ := Finset.mem_image.mp hy_mem.1
  have hgK : g ∈ KD.Kmul := Submodule.subset_span (Finset.mem_product.mp hgs).1
  have hprod := KD.mul_Kmul_mem_Kmul ha hgK
  have heq2 : (fun i => a i * (g i * C.partialUnit s i)) = fun i => (a i * g i) * C.partialUnit s i := by
    ext i; ring
  rw [heq2]
  exact KD.prod_mem_Mu hprod s

theorem mem_Me_iff (y : Fin r → ℝ) : y ∈ KD.Me ↔ C.mulW y ∈ KD.Mu := by
  let invW : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun x i => (C.w i)⁻¹ * x i
      map_add' := fun a b => by ext i; simp [mul_add]
      map_smul' := fun r a => by ext i; simp; ring }
  have hmap : KD.Me = KD.Mu.map invW := by
    rw [Me, MeGens, Mu, HGM.FiniteCertificates.map_finiteCone]
    rfl
  rw [hmap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmul : C.mulW (invW x) = x := by
      ext i; simp [mulW, invW, mul_inv_cancel_left₀ (C.w_pos i).ne']
    change C.mulW (invW x) ∈ KD.Mu
    rwa [hmul]
  · intro hwy
    refine ⟨C.mulW y, hwy, ?_⟩
    ext i; simp [mulW, invW, inv_mul_cancel_left₀ (C.w_pos i).ne']

theorem mul_Kmul_mem_Me {a y : Fin r → ℝ} (ha : a ∈ KD.Kmul) (hy : y ∈ KD.Me) :
    (fun i => a i * y i) ∈ KD.Me := by
  rw [KD.mem_Me_iff] at hy ⊢
  have heq : C.mulW (fun i => a i * y i) = fun i => a i * C.mulW y i := by
    ext i; simp [mulW]; ring
  rw [heq]
  exact KD.mul_Kmul_mem_Mu ha hy

theorem Mu_le_Me : KD.Mu ≤ KD.Me := by
  intro x hx
  rw [KD.mem_Me_iff]
  exact KD.mul_Kmul_mem_Mu KD.w_mem hx

theorem M0u_le_Mu : C.M0u ≤ KD.Mu := by
  rw [M0u, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  have h := KD.prod_mem_Mu KD.one_mem s
  simpa [oneA] using h

theorem M0e_le_Me : C.M0e ≤ KD.Me := by
  intro y hy
  rw [KD.mem_Me_iff]
  apply KD.M0u_le_Mu
  rw [← C.mulW_M0e_eq_M0u]
  exact ⟨y, hy, rfl⟩

theorem oneA_mem_Me : C.oneA ∈ KD.Me := by
  apply KD.M0e_le_Me
  rw [C.mem_M0e_iff]
  intro i
  rw [tailState, C.subState_one (C.tailSet i) ⟨i, by simp [tailSet]⟩]
  norm_num

theorem domination_Mu (x : Fin r → ℝ) (hx : x ∈ KD.Mu) :
    0 ≤ C.lambdaTheta x ∧ ∀ k : Fin r, C.tailState k x ≤ C.lambdaTheta x := by
  obtain ⟨a, hsupp, ha_nn, rfl⟩ := (HGM.FiniteCertificates.mem_finiteCone KD.MuGens x).mp hx
  rw [Finsupp.sum]
  constructor
  · rw [map_sum]
    refine Finset.sum_nonneg fun y hy => ?_
    rw [map_smul, smul_eq_mul]
    have hy' := Finset.mem_filter.mp (hsupp hy)
    obtain ⟨⟨g, s⟩, hgs, rfl⟩ := Finset.mem_image.mp hy'.1
    exact mul_nonneg (ha_nn _) (KD.domination_gens g (Finset.mem_product.mp hgs).1 s).1
  · intro k
    rw [map_sum, map_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hy' := Finset.mem_filter.mp (hsupp hy)
    obtain ⟨⟨g, s⟩, hgs, rfl⟩ := Finset.mem_image.mp hy'.1
    exact mul_le_mul_of_nonneg_left
      ((KD.domination_gens g (Finset.mem_product.mp hgs).1 s).2 k) (ha_nn _)

theorem dOp_Mu_le_Me {x : Fin r → ℝ} (hx : x ∈ KD.Mu) : C.dOp x ∈ KD.Me := by
  apply KD.M0e_le_Me
  rw [C.mem_M0e_iff]
  intro i
  rw [C.dOp_expand_flagE, map_sum]
  simp only [map_smul, smul_eq_mul, C.tailState_flagE, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  linarith [(KD.domination_Mu x hx).2 i]

theorem lambdaTheta_nonneg_Me {y : Fin r → ℝ} (hy : y ∈ KD.Me) : 0 ≤ C.lambdaTheta y := by
  rw [KD.mem_Me_iff] at hy
  have h1 := C.w_mul_tailState_inv ⟨0, C.hr⟩ (C.mulW y)
  have hinv : (fun k => (C.w k)⁻¹ * C.mulW y k) = y := by
    ext k; simp [mulW, inv_mul_cancel_left₀ (C.w_pos k).ne']
  rw [hinv, C.tailState_zero] at h1
  have hdom := KD.domination_Mu (C.mulW y) hy
  have hge0 : 0 ≤ C.w ⟨0, C.hr⟩ * C.lambdaTheta y := by
    rw [h1]
    split_ifs with hlt
    · linarith [hdom.2 ⟨1, hlt⟩]
    · linarith [hdom.1]
  exact nonneg_of_mul_nonneg_right hge0 (C.w_pos ⟨0, C.hr⟩)

theorem isClosed_Mu : IsClosed (KD.Mu : Set (Fin r → ℝ)) := by
  apply isClosed_finiteCone_of_strict_functional KD.MuGens C.lambdaTheta
  intro x hx
  have hx' := Finset.mem_filter.mp hx
  obtain ⟨⟨g, s⟩, hgs, rfl⟩ := Finset.mem_image.mp hx'.1
  exact KD.K_gens_pos g (Finset.mem_product.mp hgs).1 s hx'.2

theorem isClosed_Me : IsClosed (KD.Me : Set (Fin r → ℝ)) := by
  have heq : (KD.Me : Set (Fin r → ℝ)) = C.mulW ⁻¹' (KD.Mu : Set (Fin r → ℝ)) := by
    ext y; exact KD.mem_Me_iff y
  rw [heq]
  exact KD.isClosed_Mu.preimage C.mulW.continuous_of_finiteDimensional

theorem oneA_mem_interior_Me : C.oneA ∈ interior (KD.Me : Set (Fin r → ℝ)) := by
  -- `oneA = ∑ e_s` lies in the open positive orthant `{y | ∀ i, 0 < λ_i(y)} ⊆ M_0^e ⊆ M_e`!
  rw [mem_interior]
  refine ⟨{y : Fin r → ℝ | ∀ i : Fin r, 0 < C.tailState i y}, ?_, ?_, ?_⟩
  · intro y hy
    exact KD.M0e_le_Me ((C.mem_M0e_iff y).mpr fun i => (hy i).le)
  · have heq : {y : Fin r → ℝ | ∀ i : Fin r, 0 < C.tailState i y} =
        ⋂ i : Fin r, {y | 0 < C.tailState i y} := by ext y; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (C.tailState i).continuous_of_finiteDimensional
  · intro i
    rw [tailState, C.subState_one (C.tailSet i) ⟨i, by simp [tailSet]⟩]; norm_num

theorem w_mem_interior_Mu : C.w ∈ interior (KD.Mu : Set (Fin r → ℝ)) := by
  -- `mulW` is a linear homeomorphism sending `oneA ∈ int(Me)` to `w ∈ int(Mu)`!
  let eW : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) :=
    { C.mulW with
      invFun := fun x i => (C.w i)⁻¹ * x i
      left_inv := fun y => by ext i; simp [mulW, inv_mul_cancel_left₀ (C.w_pos i).ne']
      right_inv := fun x => by ext i; simp [mulW, mul_inv_cancel_left₀ (C.w_pos i).ne'] }
  have heW_homeo : IsOpenMap eW :=
    (eW.toContinuousLinearEquiv).toHomeomorph.isOpenMap
  have h1 : eW C.oneA ∈ eW '' interior (KD.Me : Set (Fin r → ℝ)) :=
    Set.mem_image_of_mem eW KD.oneA_mem_interior_Me
  have hw_eq : eW C.oneA = C.w := by ext i; simp [eW, mulW, oneA]
  rw [hw_eq] at h1
  rw [mem_interior]
  refine ⟨eW '' interior (KD.Me : Set (Fin r → ℝ)), ?_, heW_homeo _ isOpen_interior, h1⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (KD.mem_Me_iff y).mp (interior_subset hy)

/-- **Proposition 13.5(a) (`prop:criterion`)**: the closed symplectic finite-order cone
certificate `C = M_u × M_e` on `A × A`. -/
def sympCert {n : ℕ} (hn_pos : 0 < n)
    (hanti : C.XEquiv.toLinearMap ^ n = -LinearMap.id)
    (hleast : ∀ k, 0 < k → C.XEquiv.toLinearMap ^ k = -LinearMap.id → n ≤ k)
    (hUk : ∀ j : ℕ, j ≤ n → C.Uk j ∈ KD.Kmul) :
    EvenFiniteOrder C.lagrangianSystem.X.toLinearMap C.lagrangianSystem.U.toLinearMap
      C.lagrangianSystem.E.toLinearMap C.lagrangianSystem.e
      C.lagrangianSystem.c C.lagrangianSystem.h C.lagrangianSystem.φ n := by
  have hXpow : ∀ (k : ℕ) (v : (Fin r → ℝ) × (Fin r → ℝ)),
      (C.lagrangianSystem.X.toLinearMap ^ k) v = (C.XEquiv ^ k) v := by
    intro k; induction k with
    | zero => intro v; rfl
    | succ j ih =>
      intro v
      rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ih]; rfl
  refine
    { antiperiod_pos := hn_pos
      antiperiod := hanti
      least_antiperiod := hleast
      C := KD.Mu.prod KD.Me
      closed_C := KD.isClosed_Mu.prod KD.isClosed_Me
      interior_C := by
        have hprod : ((KD.Mu.prod KD.Me : PointedCone ℝ ((Fin r → ℝ) × (Fin r → ℝ))) :
            Set ((Fin r → ℝ) × (Fin r → ℝ))) = (KD.Mu : Set _) ×ˢ (KD.Me : Set _) := by
          ext v; rfl
        rw [hprod, interior_prod_eq]
        exact ⟨(C.w, C.oneA), KD.w_mem_interior_Mu, KD.oneA_mem_interior_Me⟩
      seed := ⟨KD.Mu.zero_mem, KD.oneA_mem_Me⟩
      c_C := fun v hv => KD.lambdaTheta_nonneg_Me hv.2
      phi_C := fun v hv => by
        have hphi : C.lagrangianSystem.φ v = C.lambdaTheta v.1 := by
          change -(C.lambdaTheta v.2 + C.lambdaTheta (-v.1 - v.2)) = C.lambdaTheta v.1
          rw [show -v.1 - v.2 = -(v.1 + v.2) by ext i; simp; ring, map_neg, map_add]; ring
        rw [hphi]
        exact (KD.domination_Mu v.1 hv.1).1
      c_Y := by
        intro k hk0 hkn v hv
        have hDk : C.Dk k ∈ KD.Kmul := KD.Kmul.add_mem (hUk k hkn.le) (hUk (k + 1) hkn)
        rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
        · dsimp only
          rw [hXpow]
          change 0 ≤ C.lambdaTheta ((C.XEquiv ^ k) w).2
          rw [C.XEquiv_pow_apply]
          apply KD.lambdaTheta_nonneg_Me
          exact KD.Me.add_mem
            (KD.Mu_le_Me (KD.mul_Kmul_mem_Mu (hUk k hkn.le) hw.1))
            (KD.mul_Kmul_mem_Me hDk hw.2)
        · dsimp only
          rw [hXpow]
          change 0 ≤ C.lambdaTheta ((C.XEquiv ^ k) (C.EEquiv w)).2
          rw [C.XEquiv_pow_apply]
          have hsimp : (fun i => C.Uk k i * (C.EEquiv w).1 i + C.Dk k i * (C.EEquiv w).2 i) =
              fun i => C.Uk (k + 1 : ℕ) i * w.1 i + C.Dk k i * w.2 i := by
            ext i; simp only [EEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
              Pi.neg_apply, Pi.add_apply, Dk]; push_cast; ring
          rw [hsimp]
          apply KD.lambdaTheta_nonneg_Me
          exact KD.Me.add_mem
            (KD.Mu_le_Me (KD.mul_Kmul_mem_Mu (hUk (k + 1) hkn) hw.1))
            (KD.mul_Kmul_mem_Me hDk hw.2)
      h_Y := by
        intro k hk0 hkn v hv
        have hDkm1 : C.Dk ((k : ℤ) - 1) ∈ KD.Kmul := by
          have heq : C.Dk ((k : ℤ) - 1) = C.Uk (k - 1 : ℕ) + C.Uk k := by
            ext i; unfold Dk; congr 2 <;> omega
          rw [heq]; exact KD.Kmul.add_mem (hUk (k - 1) (by omega)) (hUk k hkn.le)
        rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
        · dsimp only
          rw [hXpow]
          have h1 : C.lagrangianSystem.h ((C.XEquiv ^ k) w) = C.lagrangianSystem.c ((C.XEquiv ^ (k - 1)) w) := by
            have hk' : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk', pow_succ', LinearEquiv.mul_apply]
            exact C.lagrangianSystem.h_X _
          rw [h1]
          change 0 ≤ C.lambdaTheta ((C.XEquiv ^ (k - 1)) w).2
          rw [C.XEquiv_pow_apply]
          apply KD.lambdaTheta_nonneg_Me
          exact KD.Me.add_mem
            (KD.Mu_le_Me (KD.mul_Kmul_mem_Mu (hUk (k - 1) (by omega)) hw.1))
            (KD.mul_Kmul_mem_Me (by
              have : C.Dk (k - 1 : ℕ) = C.Dk ((k : ℤ) - 1) := by congr 1; omega
              rw [this]; exact hDkm1) hw.2)
        · dsimp only
          rw [hXpow]
          change 0 ≤ C.lagrangianSystem.h ((C.XEquiv ^ k) (C.EEquiv w))
          have h1 : C.lagrangianSystem.h ((C.XEquiv ^ k) (C.EEquiv w)) =
              C.lagrangianSystem.c ((C.XEquiv ^ (k - 1)) (C.EEquiv w)) := by
            have hk' : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk', pow_succ', LinearEquiv.mul_apply]
            exact C.lagrangianSystem.h_X _
          rw [h1]
          change 0 ≤ C.lambdaTheta ((C.XEquiv ^ (k - 1)) (C.EEquiv w)).2
          rw [C.XEquiv_pow_apply]
          have hsimp : (fun i => C.Uk (k - 1 : ℕ) i * (C.EEquiv w).1 i + C.Dk (k - 1 : ℕ) i * (C.EEquiv w).2 i) =
              fun i => C.Uk k i * w.1 i + C.Dk ((k : ℤ) - 1) i * w.2 i := by
            ext i; simp only [EEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
              Pi.neg_apply, Pi.add_apply, Dk]
            have hkm : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
            have hkm1 : ((k : ℤ) - 1) + 1 = (k : ℤ) := by ring
            rw [hkm, hkm1]; ring
          rw [hsimp]
          apply KD.lambdaTheta_nonneg_Me
          exact KD.Me.add_mem
            (KD.Mu_le_Me (KD.mul_Kmul_mem_Mu (hUk k hkn.le) hw.1))
            (KD.mul_Kmul_mem_Me hDkm1 hw.2)
      U_C := by
        intro v hv
        change C.lagrangianSystem.U v ∈ KD.Mu.prod KD.Me
        rw [C.lagrangianSystem_U_apply]
        refine ⟨hv.1, KD.Me.add_mem ?_ hv.2⟩
        change C.lambdaTheta v.1 • C.oneA ∈ KD.Me
        exact KD.Me.smul_mem (KD.domination_Mu v.1 hv.1).1 KD.oneA_mem_Me
      negU_Y := by
        intro k hk0 hkn v hv
        have hDk : C.Dk k ∈ KD.Kmul := KD.Kmul.add_mem (hUk k hkn.le) (hUk (k + 1) hkn)
        have hDkm1 : C.Dk ((k : ℤ) - 1) ∈ KD.Kmul := by
          have heq : C.Dk ((k : ℤ) - 1) = C.Uk (k - 1 : ℕ) + C.Uk k := by
            ext i; unfold Dk; congr 2 <;> omega
          rw [heq]; exact KD.Kmul.add_mem (hUk (k - 1) (by omega)) (hUk k hkn.le)
        have hUkm1 : C.Uk ((k : ℤ) - 1) ∈ KD.Kmul := by
          have : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
          rw [this]; exact hUk (k - 1) (by omega)
        rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
        · dsimp only
          rw [hXpow]
          change -(C.lagrangianSystem.U ((C.XEquiv ^ k) w)) ∈ KD.Mu.prod KD.Me
          rw [C.neg_U_X_pow_apply]
          have hx_mem : (fun i => C.Dk ((k : ℤ) - 1) i * w.1 i + C.w i * C.Uk k i * w.2 i) ∈ KD.Mu := by
            refine KD.Mu.add_mem (KD.mul_Kmul_mem_Mu hDkm1 hw.1) ?_
            have hrew : (fun i => C.w i * C.Uk k i * w.2 i) = fun i => C.Uk k i * C.mulW w.2 i := by
              ext i; simp [mulW]; ring
            rw [hrew]
            exact KD.mul_Kmul_mem_Mu (hUk k hkn.le) ((KD.mem_Me_iff w.2).mp hw.2)
          have hy_mem : (fun i => C.Uk ((k : ℤ) - 1) i * w.1 i + C.Dk ((k : ℤ) - 1) i * w.2 i) ∈ KD.Me :=
            KD.Me.add_mem (KD.Mu_le_Me (KD.mul_Kmul_mem_Mu hUkm1 hw.1)) (KD.mul_Kmul_mem_Me hDkm1 hw.2)
          exact ⟨hx_mem, KD.Me.add_mem (KD.dOp_Mu_le_Me hx_mem) hy_mem⟩
        · dsimp only
          rw [hXpow]
          change -(C.lagrangianSystem.U ((C.XEquiv ^ k) (C.EEquiv w))) ∈ KD.Mu.prod KD.Me
          rw [C.neg_U_X_pow_E_apply]
          have hx_mem : (fun i => C.Dk k i * w.1 i + C.w i * C.Uk k i * w.2 i) ∈ KD.Mu := by
            refine KD.Mu.add_mem (KD.mul_Kmul_mem_Mu hDk hw.1) ?_
            have hrew : (fun i => C.w i * C.Uk k i * w.2 i) = fun i => C.Uk k i * C.mulW w.2 i := by
              ext i; simp [mulW]; ring
            rw [hrew]
            exact KD.mul_Kmul_mem_Mu (hUk k hkn.le) ((KD.mem_Me_iff w.2).mp hw.2)
          have hy_mem : (fun i => C.Uk k i * w.1 i + C.Dk ((k : ℤ) - 1) i * w.2 i) ∈ KD.Me :=
            KD.Me.add_mem (KD.Mu_le_Me (KD.mul_Kmul_mem_Mu (hUk k hkn.le) hw.1)) (KD.mul_Kmul_mem_Me hDkm1 hw.2)
          exact ⟨hx_mem, KD.Me.add_mem (KD.dOp_Mu_le_Me hx_mem) hy_mem⟩ }

/-- Ambient lifted cone `M_u × M_e × M_e ⊆ A³`, intersected with `V^+`. -/
def liftedCone : PointedCone ℝ C.VPlus where
  carrier := {p : C.VPlus | p.val.1 ∈ KD.Mu ∧ p.val.2.1 ∈ KD.Me ∧ p.val.2.2 ∈ KD.Me}
  zero_mem' := ⟨KD.Mu.zero_mem, KD.Me.zero_mem, KD.Me.zero_mem⟩
  add_mem' := fun hp hq =>
    ⟨KD.Mu.add_mem hp.1 hq.1, KD.Me.add_mem hp.2.1 hq.2.1, KD.Me.add_mem hp.2.2 hq.2.2⟩
  smul_mem' := fun a _p hp =>
    ⟨KD.Mu.smul_mem a.property hp.1, KD.Me.smul_mem a.property hp.2.1, KD.Me.smul_mem a.property hp.2.2⟩

/-- **Proposition 13.5(b) (`prop:criterion`)**: the closed SEPARATED orthogonal finite-order cone
certificate `C^+ = V^+ ∩ (M_u × M_e × M_e)` on `V^+`!
Note: `V_m = 0` and (for even `m`) `U_{m/2} = 0` are derived directly from `(X^+)^m = I`. -/
def orthCert {m : ℕ} (hm_pos : 0 < m)
    (hper : C.XPlusEquiv.toLinearMap ^ m = LinearMap.id)
    (hleast : ∀ k, 0 < k → C.XPlusEquiv.toLinearMap ^ k = LinearMap.id → m ≤ k)
    (hUk_half : ∀ j : ℕ, 2 * j < m → C.Uk j ∈ KD.Kmul) :
    OddFiniteOrder C.liftSystem.X.toLinearMap C.liftSystem.U.toLinearMap
      C.liftSystem.E.toLinearMap C.liftSystem.e
      C.liftSystem.c C.liftSystem.h (2 * r + 1) m := by
  -- Derive V_m = 0 and (for even m) U_{m/2} = 0 directly from (X^+)^m = I!
  have hVk_m : C.Vk m = 0 := by
    have hpow : ∀ j : ℕ, ∀ p : C.VPlus,
        ((C.XPlusEquiv.toLinearMap ^ j) p).val = (C.XPlusAmb ^ j) p.val := by
      intro j
      induction j with
      | zero => intro p; rfl
      | succ j ih =>
        intro p
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        change C.XPlusAmb ((C.XPlusEquiv.toLinearMap ^ j) p).val = _
        rw [ih]
    ext i
    have hp := congrArg (fun L => (L C.ePlus).val.1 i) hper
    dsimp only at hp
    rw [hpow, C.XPlusAmb_pow_eq_congSigma m] at hp
    simp only [AngleConfig.congSigma, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      AngleConfig.ePlus, AngleConfig.oneA, Pi.zero_apply, Pi.neg_apply, mul_zero, zero_add,
      mul_one] at hp
    have hrec := C.Vk_recurrence m i
    have hcomb : C.tau i * C.Vk ((m : ℤ) + 1) i * -C.Vk m i +
        C.tau i * C.Vk m i * -C.Vk ((m : ℤ) - 1) i =
        -(C.tau i ^ 2 * C.Vk m i ^ 2) := by
      linear_combination -C.tau i * C.Vk m i * hrec
    rw [hcomb] at hp
    have htau := C.tau_pos i
    have hsq : C.Vk m i ^ 2 = 0 := by nlinarith [sq_pos_of_pos htau, sq_nonneg (C.Vk m i)]
    exact sq_eq_zero_iff.mp hsq
  have hUk_half_even : Even m → C.Uk (m / 2 : ℕ) = 0 := by
    rintro ⟨a, ha⟩
    have hdiv : m / 2 = a := by omega
    rw [hdiv]
    ext i
    have h1 := congrFun hVk_m i
    have hm : (m : ℤ) = 2 * (a : ℤ) := by omega
    rw [hm, C.Vk_two_mul a i] at h1
    exact (mul_eq_zero.mp h1).resolve_left (C.tau_pos i).ne'
  -- Helper: check the Z/2Z-graded congruence preservation for G_j (0 < j < m)!
  have hVk_odd : ∀ j : ℕ, j < m → Odd j → C.Vk j ∈ KD.Kmul := by
    intro j hjm ⟨a, ha⟩
    have hj : (j : ℤ) = 2 * (a : ℤ) + 1 := by omega
    have h1 : C.Vk j = C.Uk a + C.Uk (a + 1) := by
      ext i; rw [hj]; exact C.Vk_two_mul_add_one a i
    rw [h1]
    have ha1 : 2 * a < m := by omega
    have ha2 : C.Uk ((a : ℤ) + 1) ∈ KD.Kmul := by
      have ha_cast : ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [ha_cast]
      by_cases hlt : 2 * (a + 1) < m
      · exact hUk_half (a + 1) hlt
      · have heq : 2 * (a + 1) = m := by omega
        have hev : Even m := ⟨a + 1, by omega⟩
        have hdiv : m / 2 = a + 1 := by omega
        rw [← hdiv, hUk_half_even hev]
        exact KD.Kmul.zero_mem
    exact KD.Kmul.add_mem (hUk_half a ha1) ha2
  have hVk_even : ∀ j : ℕ, j ≤ m → Even j → ∃ u ∈ KD.Kmul, C.Vk j = fun i => C.tau i * u i := by
    intro j hjm ⟨a, ha⟩
    have hj : (j : ℤ) = 2 * (a : ℤ) := by omega
    by_cases hlt : 2 * a < m
    · refine ⟨C.Uk a, hUk_half a hlt, ?_⟩
      ext i; rw [hj]; exact C.Vk_two_mul a i
    · have heqm : j = m := by omega
      subst heqm
      refine ⟨0, KD.Kmul.zero_mem, ?_⟩
      ext i; simp [hVk_m]
  have hcong_pres : ∀ j : ℕ, 0 < j → j < m →
      ∀ p : C.VPlus, p ∈ KD.liftedCone →
        let q := C.congSigma (C.Vk j) (C.Vk ((j : ℤ) - 1)) (C.Vk (j + 1)) (C.Vk j) p.val
        q.1 ∈ KD.Mu ∧ q.2.1 ∈ KD.Me ∧ q.2.2 ∈ KD.Me := by
    intro j hj0 hjm p hp
    have hjm1 : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
    have hjp1 : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by omega
    dsimp only
    rw [hjm1, hjp1]
    rcases Nat.even_or_odd j with hev | hodd
    · -- j even: V_j = τ u_j, V_{j-1} ∈ Kmul, V_{j+1} ∈ Kmul
      obtain ⟨uj, huj, hVj⟩ := hVk_even j hjm.le hev
      have hVm1 : C.Vk (j - 1 : ℕ) ∈ KD.Kmul := hVk_odd (j - 1) (by omega) (by
        obtain ⟨a, ha⟩ := hev; exact ⟨a - 1, by omega⟩)
      have hVp1 : C.Vk (j + 1 : ℕ) ∈ KD.Kmul := by
        by_cases hlt : j + 1 < m
        · exact hVk_odd (j + 1) hlt (by obtain ⟨a, ha⟩ := hev; exact ⟨a, by omega⟩)
        · have heqm : j + 1 = m := by omega
          rw [heqm, hVk_m]; exact KD.Kmul.zero_mem
      have hsq : ∀ i, C.tau i * C.tau i = C.w i := fun i => by simpa [sq] using C.tau_sq i
      have h1 : (C.congSigma (C.Vk j) (C.Vk (j - 1 : ℕ)) (C.Vk (j + 1 : ℕ)) (C.Vk j) p.val).1 ∈ KD.Mu := by
        have heq : (C.congSigma (C.Vk j) (C.Vk (j - 1 : ℕ)) (C.Vk (j + 1 : ℕ)) (C.Vk j) p.val).1 =
            (fun i => (C.w i * (uj i * uj i) + C.Vk (j - 1 : ℕ) i * C.Vk (j + 1 : ℕ) i) * p.val.1 i) +
            (fun i => (uj i * C.Vk (j + 1 : ℕ) i) * C.mulW p.val.2.1 i) +
            (fun i => (C.Vk (j - 1 : ℕ) i * uj i) * C.mulW p.val.2.2 i) := by
          ext i; simp only [congSigma, LinearMap.coe_mk, AddHom.coe_mk, hVj, mulW, Pi.add_apply]
          linear_combination (uj i * uj i * p.val.1 i + uj i * C.Vk (j + 1 : ℕ) i * p.val.2.1 i +
            C.Vk (j - 1 : ℕ) i * uj i * p.val.2.2 i) * (hsq i)
        rw [heq]
        refine KD.Mu.add_mem (KD.Mu.add_mem ?_ ?_) ?_
        · exact KD.mul_Kmul_mem_Mu (KD.Kmul.add_mem
            (KD.mul_Kmul_mem_Kmul KD.w_mem (KD.mul_Kmul_mem_Kmul huj huj))
            (KD.mul_Kmul_mem_Kmul hVm1 hVp1)) hp.1
        · exact KD.mul_Kmul_mem_Mu (KD.mul_Kmul_mem_Kmul huj hVp1) ((KD.mem_Me_iff _).mp hp.2.1)
        · exact KD.mul_Kmul_mem_Mu (KD.mul_Kmul_mem_Kmul hVm1 huj) ((KD.mem_Me_iff _).mp hp.2.2)
      have h2 : (C.congSigma (C.Vk j) (C.Vk (j - 1 : ℕ)) (C.Vk (j + 1 : ℕ)) (C.Vk j) p.val).2.1 ∈ KD.Me := by
        have heq : (C.congSigma (C.Vk j) (C.Vk (j - 1 : ℕ)) (C.Vk (j + 1 : ℕ)) (C.Vk j) p.val).2.1 =
            (fun i => (C.w i * (uj i * uj i)) * p.val.2.1 i) +
            (fun i => ((2 : ℝ) * (uj i * C.Vk (j - 1 : ℕ) i)) * p.val.1 i) +
            (fun i => (C.Vk (j - 1 : ℕ) i * C.Vk (j - 1 : ℕ) i) * p.val.2.2 i) := by
          ext i; simp only [congSigma, LinearMap.coe_mk, AddHom.coe_mk, hVj, Pi.add_apply]
          have htau : C.tau i ≠ 0 := (C.tau_pos i).ne'
          rw [← C.tau_sq i]; field_simp [htau]
        rw [heq]
        refine KD.Me.add_mem (KD.Me.add_mem ?_ ?_) ?_
        · exact KD.mul_Kmul_mem_Me (KD.mul_Kmul_mem_Kmul KD.w_mem (KD.mul_Kmul_mem_Kmul huj huj)) hp.2.1
        · exact KD.Mu_le_Me (KD.mul_Kmul_mem_Mu (KD.Kmul.smul_mem (by norm_num : (0 : ℝ) ≤ 2)
            (KD.mul_Kmul_mem_Kmul huj hVm1)) hp.1)
        · exact KD.mul_Kmul_mem_Me (KD.mul_Kmul_mem_Kmul hVm1 hVm1) hp.2.2
      have h3 : (C.congSigma (C.Vk j) (C.Vk (j - 1 : ℕ)) (C.Vk (j + 1 : ℕ)) (C.Vk j) p.val).2.2 ∈ KD.Me := by
        have heq : (C.congSigma (C.Vk j) (C.Vk (j - 1 : ℕ)) (C.Vk (j + 1 : ℕ)) (C.Vk j) p.val).2.2 =
            (fun i => (C.Vk (j + 1 : ℕ) i * C.Vk (j + 1 : ℕ) i) * p.val.2.1 i) +
            (fun i => ((2 : ℝ) * (C.Vk (j + 1 : ℕ) i * uj i)) * p.val.1 i) +
            (fun i => (C.w i * (uj i * uj i)) * p.val.2.2 i) := by
          ext i; simp only [congSigma, LinearMap.coe_mk, AddHom.coe_mk, hVj, Pi.add_apply]
          have htau : C.tau i ≠ 0 := (C.tau_pos i).ne'
          rw [← C.tau_sq i]; field_simp [htau]
        rw [heq]
        refine KD.Me.add_mem (KD.Me.add_mem ?_ ?_) ?_
        · exact KD.mul_Kmul_mem_Me (KD.mul_Kmul_mem_Kmul hVp1 hVp1) hp.2.1
        · exact KD.Mu_le_Me (KD.mul_Kmul_mem_Mu (KD.Kmul.smul_mem (by norm_num : (0 : ℝ) ≤ 2)
            (KD.mul_Kmul_mem_Kmul hVp1 huj)) hp.1)
        · exact KD.mul_Kmul_mem_Me (KD.mul_Kmul_mem_Kmul KD.w_mem (KD.mul_Kmul_mem_Kmul huj huj)) hp.2.2
      exact ⟨h1, h2, h3⟩
    · -- j odd: V_j ∈ Kmul, V_{j-1} = τ um, V_{j+1} = τ up
      have hVj : C.Vk j ∈ KD.Kmul := hVk_odd j hjm hodd
      obtain ⟨um, hum, hVm1⟩ := hVk_even (j - 1) (by omega) (by obtain ⟨a, ha⟩ := hodd; exact ⟨a, by omega⟩)
      obtain ⟨up, hup, hVp1⟩ := hVk_even (j + 1) (by omega) (by obtain ⟨a, ha⟩ := hodd; exact ⟨a + 1, by omega⟩)
      have hsq : ∀ i, C.tau i * C.tau i = C.w i := fun i => by simpa [sq] using C.tau_sq i
      have h1 : (C.congSigma (C.Vk j) (C.Vk (j - 1 : ℕ)) (C.Vk (j + 1 : ℕ)) (C.Vk j) p.val).1 ∈ KD.Mu := by
        have heq : (C.congSigma (C.Vk j) (C.Vk (j - 1 : ℕ)) (C.Vk (j + 1 : ℕ)) (C.Vk j) p.val).1 =
            (fun i => (C.Vk j i * C.Vk j i + C.w i * (um i * up i)) * p.val.1 i) +
            (fun i => (C.Vk j i * up i) * C.mulW p.val.2.1 i) +
            (fun i => (um i * C.Vk j i) * C.mulW p.val.2.2 i) := by
          ext i; simp only [congSigma, LinearMap.coe_mk, AddHom.coe_mk, hVm1, hVp1, mulW, Pi.add_apply]
          linear_combination (um i * up i * p.val.1 i + C.Vk j i * up i * p.val.2.1 i +
            um i * C.Vk j i * p.val.2.2 i) * (hsq i)
        rw [heq]
        refine KD.Mu.add_mem (KD.Mu.add_mem ?_ ?_) ?_
        · exact KD.mul_Kmul_mem_Mu (KD.Kmul.add_mem (KD.mul_Kmul_mem_Kmul hVj hVj)
            (KD.mul_Kmul_mem_Kmul KD.w_mem (KD.mul_Kmul_mem_Kmul hum hup))) hp.1
        · exact KD.mul_Kmul_mem_Mu (KD.mul_Kmul_mem_Kmul hVj hup) ((KD.mem_Me_iff _).mp hp.2.1)
        · exact KD.mul_Kmul_mem_Mu (KD.mul_Kmul_mem_Kmul hum hVj) ((KD.mem_Me_iff _).mp hp.2.2)
      have h2 : (C.congSigma (C.Vk j) (C.Vk (j - 1 : ℕ)) (C.Vk (j + 1 : ℕ)) (C.Vk j) p.val).2.1 ∈ KD.Me := by
        have heq : (C.congSigma (C.Vk j) (C.Vk (j - 1 : ℕ)) (C.Vk (j + 1 : ℕ)) (C.Vk j) p.val).2.1 =
            (fun i => (C.Vk j i * C.Vk j i) * p.val.2.1 i) +
            (fun i => ((2 : ℝ) * (C.Vk j i * um i)) * p.val.1 i) +
            (fun i => (C.w i * (um i * um i)) * p.val.2.2 i) := by
          ext i; simp only [congSigma, LinearMap.coe_mk, AddHom.coe_mk, hVm1, Pi.add_apply]
          have htau : C.tau i ≠ 0 := (C.tau_pos i).ne'
          rw [← C.tau_sq i]; field_simp [htau]
        rw [heq]
        refine KD.Me.add_mem (KD.Me.add_mem ?_ ?_) ?_
        · exact KD.mul_Kmul_mem_Me (KD.mul_Kmul_mem_Kmul hVj hVj) hp.2.1
        · exact KD.Mu_le_Me (KD.mul_Kmul_mem_Mu (KD.Kmul.smul_mem (by norm_num : (0 : ℝ) ≤ 2)
            (KD.mul_Kmul_mem_Kmul hVj hum)) hp.1)
        · exact KD.mul_Kmul_mem_Me (KD.mul_Kmul_mem_Kmul KD.w_mem (KD.mul_Kmul_mem_Kmul hum hum)) hp.2.2
      have h3 : (C.congSigma (C.Vk j) (C.Vk (j - 1 : ℕ)) (C.Vk (j + 1 : ℕ)) (C.Vk j) p.val).2.2 ∈ KD.Me := by
        have heq : (C.congSigma (C.Vk j) (C.Vk (j - 1 : ℕ)) (C.Vk (j + 1 : ℕ)) (C.Vk j) p.val).2.2 =
            (fun i => (C.w i * (up i * up i)) * p.val.2.1 i) +
            (fun i => ((2 : ℝ) * (up i * C.Vk j i)) * p.val.1 i) +
            (fun i => (C.Vk j i * C.Vk j i) * p.val.2.2 i) := by
          ext i; simp only [congSigma, LinearMap.coe_mk, AddHom.coe_mk, hVp1, Pi.add_apply]
          have htau : C.tau i ≠ 0 := (C.tau_pos i).ne'
          rw [← C.tau_sq i]; field_simp [htau]
        rw [heq]
        refine KD.Me.add_mem (KD.Me.add_mem ?_ ?_) ?_
        · exact KD.mul_Kmul_mem_Me (KD.mul_Kmul_mem_Kmul KD.w_mem (KD.mul_Kmul_mem_Kmul hup hup)) hp.2.1
        · exact KD.Mu_le_Me (KD.mul_Kmul_mem_Mu (KD.Kmul.smul_mem (by norm_num : (0 : ℝ) ≤ 2)
            (KD.mul_Kmul_mem_Kmul hup hVj)) hp.1)
        · exact KD.mul_Kmul_mem_Me (KD.mul_Kmul_mem_Kmul hVj hVj) hp.2.2
      exact ⟨h1, h2, h3⟩
  have hXPlusPow : ∀ (k : ℕ) (p : C.VPlus),
      (C.liftSystem.X.toLinearMap ^ k) p = (C.XPlusEquiv ^ k) p := by
    intro k; induction k with
    | zero => intro p; rfl
    | succ j ih =>
      intro p
      rw [pow_succ', pow_succ', Module.End.mul_apply, LinearEquiv.mul_apply, ih]; rfl
  have hXPlusAmbPow : ∀ (k : ℕ) (p : C.VPlus),
      ((C.XPlusEquiv ^ k) p).val = (C.XPlusAmb ^ k) p.val := by
    intro k; induction k with
    | zero => intro p; rfl
    | succ j ih =>
      intro p
      rw [pow_succ', pow_succ', LinearEquiv.mul_apply, Module.End.mul_apply, ← ih]; rfl
  refine
    { dimension_at_least_three := by have := C.hr; omega
      dimension_odd := ⟨r, rfl⟩
      period_pos := hm_pos
      period := hper
      least_period := hleast
      C := KD.liftedCone
      closed_C := by
        have heq : (KD.liftedCone : Set C.VPlus) =
            Subtype.val ⁻¹' ((KD.Mu : Set _) ×ˢ ((KD.Me : Set _) ×ˢ (KD.Me : Set _))) := rfl
        rw [heq]
        exact (KD.isClosed_Mu.prod (KD.isClosed_Me.prod KD.isClosed_Me)).preimage continuous_subtype_val
      seed := ⟨KD.Mu.zero_mem, KD.oneA_mem_Me, KD.oneA_mem_Me⟩
      c_C := fun p hp => KD.lambdaTheta_nonneg_Me hp.2.1
      h_C := fun p hp => KD.lambdaTheta_nonneg_Me hp.2.2
      negE_C_eq := by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨by simpa [liftSystem, EPlusEquiv] using hq.1,
            by simpa [liftSystem, EPlusEquiv] using hq.2.2,
            by simpa [liftSystem, EPlusEquiv] using hq.2.1⟩
        · intro hp
          refine ⟨-(C.EPlusEquiv p),
            ⟨by simpa [EPlusEquiv] using hp.1,
             by simpa [EPlusEquiv] using hp.2.2,
             by simpa [EPlusEquiv] using hp.2.1⟩, ?_⟩
          apply Subtype.ext; ext i <;> simp [liftSystem, EPlusEquiv]
      c_Y := by
        rintro k hk0 hkm _ ⟨p, hp, rfl⟩
        have hq := hcong_pres k hk0 hkm p hp
        have hswap : (C.congSigma (C.Vk k) (C.Vk ((k : ℤ) - 1)) (C.Vk (k + 1)) (C.Vk k) p.val).2.2 =
            ((C.XPlusEquiv ^ k) p).val.2.1 := by
          rw [hXPlusAmbPow k p, C.XPlusAmb_pow_eq_congSigma k]
          ext i; simp [congSigma]
        dsimp only
        rw [hXPlusPow]
        change 0 ≤ C.lambdaTheta ((C.XPlusEquiv ^ k) p).val.2.1
        rw [← hswap]
        exact KD.lambdaTheta_nonneg_Me hq.2.2
      h_Y := by
        rintro k hk0 hkm _ ⟨p, hp, rfl⟩
        have hq := hcong_pres k hk0 hkm p hp
        have hswap : (C.congSigma (C.Vk k) (C.Vk ((k : ℤ) - 1)) (C.Vk (k + 1)) (C.Vk k) p.val).2.1 =
            ((C.XPlusEquiv ^ k) p).val.2.2 := by
          rw [hXPlusAmbPow k p, C.XPlusAmb_pow_eq_congSigma k]
          ext i; simp [congSigma]
        dsimp only
        rw [hXPlusPow]
        change 0 ≤ C.lambdaTheta ((C.XPlusEquiv ^ k) p).val.2.2
        rw [← hswap]
        exact KD.lambdaTheta_nonneg_Me hq.2.1
      negU_Y := by
        rintro k hk0 hkm _ ⟨p, hp, rfl⟩
        have hq := hcong_pres k hk0 hkm p hp
        dsimp only
        rw [hXPlusPow]
        change (-(C.liftSystem.U ((C.XPlusEquiv ^ k) p))).val.1 ∈ KD.Mu ∧
          (-(C.liftSystem.U ((C.XPlusEquiv ^ k) p))).val.2.1 ∈ KD.Me ∧
          (-(C.liftSystem.U ((C.XPlusEquiv ^ k) p))).val.2.2 ∈ KD.Me
        rw [C.neg_UPlus_XPlus_pow_apply k p]
        exact ⟨hq.1, KD.Me.add_mem hq.2.1 (KD.dOp_Mu_le_Me hq.1),
          KD.Me.add_mem hq.2.2 (KD.dOp_Mu_le_Me hq.1)⟩ }

/-- Separation of `orthCert` (Proposition 13.5(b)): witnessed by `ℓ_+(x, κ, κ') = λ_Θ(x)`! -/
theorem orthCert_separated {m : ℕ} (hm_pos : 0 < m)
    (hper : C.XPlusEquiv.toLinearMap ^ m = LinearMap.id)
    (hleast : ∀ k, 0 < k → C.XPlusEquiv.toLinearMap ^ k = LinearMap.id → m ≤ k)
    (hUk_half : ∀ j : ℕ, 2 * j < m → C.Uk j ∈ KD.Kmul) :
    (KD.orthCert hm_pos hper hleast hUk_half).Separated := by
  let S := KD.orthCert hm_pos hper hleast hUk_half
  -- 1. Interior of C^+ is nonempty: pick small a > 0 so (a w, 1 - a/2 w, 1 - a/2 w) ∈ int(M_u × M_e × M_e) ∩ V^+!
  have h1_int := KD.oneA_mem_interior_Me
  have hsub_cont : Continuous (fun a : ℝ => C.oneA - (a / 2) • C.w) :=
    continuous_const.sub ((continuous_id.div_const 2).smul continuous_const)
  have hev_a : ∀ᶠ a in nhds (0 : ℝ), C.oneA - (a / 2) • C.w ∈ interior (KD.Me : Set (Fin r → ℝ)) := by
    apply (hsub_cont.tendsto 0).eventually
    simpa using isOpen_interior.mem_nhds h1_int
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_a
  let a : ℝ := δ / 2
  have ha_pos : 0 < a := half_pos hδ_pos
  have ha_Me : C.oneA - (a / 2) • C.w ∈ interior (KD.Me : Set (Fin r → ℝ)) :=
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]; exact half_lt_self hδ_pos)
  have ha_Mu : a • C.w ∈ interior (KD.Mu : Set (Fin r → ℝ)) := by
    -- Scaling by a > 0 is a homeomorphism preserving KD.Mu!
    let sc : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) :=
      { toFun := fun x => a • x
        invFun := fun x => a⁻¹ • x
        left_inv := fun x => by dsimp only; rw [smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
        right_inv := fun x => by dsimp only; rw [smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
        map_add' := fun x y => smul_add a x y
        map_smul' := fun r x => smul_comm a r x }
    have hopen : IsOpen (sc '' interior (KD.Mu : Set (Fin r → ℝ))) :=
      sc.toContinuousLinearEquiv.toHomeomorph.isOpenMap _ isOpen_interior
    rw [mem_interior]
    refine ⟨sc '' interior (KD.Mu : Set (Fin r → ℝ)), ?_, hopen,
      Set.mem_image_of_mem sc KD.w_mem_interior_Mu⟩
    rintro _ ⟨x, hx, rfl⟩
    exact KD.Mu.smul_mem ha_pos.le (interior_subset hx)
  let p_int : C.VPlus :=
    ⟨(a • C.w, C.oneA - (a / 2) • C.w, C.oneA - (a / 2) • C.w),
      ⟨1, by ext i; simp [oneA]; ring⟩⟩
  have hp_int : p_int ∈ interior (S.C : Set C.VPlus) := by
    let O : Set C.VPlus :=
      Subtype.val ⁻¹' (interior (KD.Mu : Set _) ×ˢ (interior (KD.Me : Set _) ×ˢ interior (KD.Me : Set _)))
    have hO_open : IsOpen O :=
      (isOpen_interior.prod (isOpen_interior.prod isOpen_interior)).preimage continuous_subtype_val
    rw [mem_interior]
    refine ⟨O, ?_, hO_open, ⟨ha_Mu, ha_Me, ha_Me⟩⟩
    intro q hq
    exact ⟨interior_subset hq.1, interior_subset hq.2.1, interior_subset hq.2.2⟩
  -- 2. Disjointness via the nonzero linear functional ℓ_+(x, κ, κ') = λ_Θ(x)!
  let ell : C.VPlus →ₗ[ℝ] ℝ :=
    { toFun := fun p => C.lambdaTheta p.val.1
      map_add' := fun p q => C.lambdaTheta.map_add _ _
      map_smul' := fun r p => C.lambdaTheta.map_smul _ _ }
  have hell_ne : ell ≠ 0 := by
    intro h0
    have h := congrArg (fun f : C.VPlus →ₗ[ℝ] ℝ => f p_int) h0
    change C.lambdaTheta (a • C.w) = 0 at h
    rw [map_smul, smul_eq_mul] at h
    nlinarith [ha_pos, C.lambdaTheta_w_pos]
  have hell_C : ∀ p ∈ S.C, 0 ≤ ell p := fun p hp => (KD.domination_Mu p.val.1 hp.1).1
  have hell_Y : ∀ k, 0 < k → k < m → ∀ p ∈ oddPhase C.liftSystem.X.toLinearMap S.C k, ell p ≤ 0 := by
    intro k hk0 hkm p hp
    have hnegU := S.negU_Y k hk0 hkm p hp
    have hge : 0 ≤ ell (-(C.liftSystem.U p)) := hell_C _ hnegU
    have heq : ell (-(C.liftSystem.U p)) = -ell p := by
      change C.lambdaTheta (-(C.liftSystem.U p)).val.1 = -C.lambdaTheta p.val.1
      have h1 : (-(C.liftSystem.U p)).val.1 = -p.val.1 := by
        change -((C.liftSystem.U p).val.1) = -p.val.1
        rw [C.liftSystem_U_apply]
      rw [h1, map_neg]
    linarith
  refine ⟨⟨p_int, hp_int⟩, fun k hk0 hkm => ?_⟩
  -- A nonzero linear functional is strictly positive on int(C^+) and strictly negative on int(Y_k^+)!
  rw [Set.disjoint_left]
  intro q hqC hqY
  obtain ⟨v, hv⟩ : ∃ v : C.VPlus, ell v ≠ 0 := by
    by_contra! hall; exact hell_ne (LinearMap.ext hall)
  have hstrict_pos : 0 < ell q := by
    have hge : 0 ≤ ell q := hell_C q (interior_subset hqC)
    apply lt_of_le_of_ne hge
    intro h0
    have hopen : IsOpen (interior (S.C : Set C.VPlus)) := isOpen_interior
    have htend : Filter.Tendsto (fun t : ℝ => q + t • v) (nhds (0 : ℝ)) (nhds q) := by
      have hcont : Continuous (fun t : ℝ => q + t • v) :=
        continuous_const.add ((continuous_id : Continuous (fun t : ℝ => t)).smul continuous_const)
      simpa using hcont.tendsto 0
    obtain ⟨δ', hδ', hball⟩ := Metric.eventually_nhds_iff.mp (htend.eventually (hopen.mem_nhds hqC))
    let t := if 0 < ell v then -(δ' / 2) else δ' / 2
    have ht_mem : q + t • v ∈ S.C :=
      interior_subset (hball (by
        rw [Real.dist_eq, sub_zero]
        dsimp [t]; split_ifs <;> simp [abs_of_pos (half_pos hδ'), half_lt_self hδ']))
    have hlt : ell (q + t • v) < 0 := by
      rw [map_add, map_smul, smul_eq_mul, ← h0, zero_add]
      dsimp [t]; split_ifs with hpos
      · nlinarith
      · have hneg : ell v < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hv
        nlinarith
    linarith [hell_C _ ht_mem]
  have hle : ell q ≤ 0 := hell_Y k hk0 hkm q (interior_subset hqY)
  linarith

end KernelConeData

end AngleConfig

end HGM.Dwork
