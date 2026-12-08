import HGM.Core.Hyperbolic.CoxeterTits
import HGM.Core.Hyperbolic.CollarThinness
import HGM.Lorentzian.Classification.Families

/-!
# Part II, §§8.1–8.2: Ambient Lorentz Model, Coxeter Alcove Stars, and Cube Sections

This module constructs the ambient rational/real upper-half-space Lorentz model
`(\widehat{V}_N, Q_2, e, X, J)` of Eqs. (3.2)–(3.7), proves the unconditional Coxeter
chamber-disjointness and finite-overlap theorem for any simply-laced alcove star `K`
via `HGM.Core.CoxeterTits` and `HGM.Core.CollarThinness` (replacing both `[LM, Thm. 3.1]`
and Borel–Harish-Chandra `[BHC]` with zero external assumptions), establishes Lemma 3.3
(`star_restriction_thin`), Corollary 3.4 (`star_witness_vertical` and
`star_witness_hemisphere`), the explicit `D_N` alcove star and its hyperoctahedral
normalizer, the cube-section bound Lemma 3.5 (`cube_section_bound`), and the ambient
dimension criterion supporting Theorem 3.6(b) (`ambient_dimension_witness`).
-/

noncomputable section

open Polynomial

namespace HGM.Lorentzian

/-! ### 1. Ambient rational and real Lorentz space `(\widehat{V}_N, Q_2, e, X, J)` -/

/-- Rational Euclidean dot product on `Fin N → ℚ`. -/
def dotQ {N : ℕ} (u v : Fin N → ℚ) : ℚ := ∑ i : Fin N, u i * v i

theorem dotQ_comm {N : ℕ} (u v : Fin N → ℚ) : dotQ u v = dotQ v u := by
  simp only [dotQ, mul_comm]

theorem dotQ_add_left {N : ℕ} (u v w : Fin N → ℚ) : dotQ (u + v) w = dotQ u w + dotQ v w := by
  simp only [dotQ, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dotQ_add_right {N : ℕ} (u v w : Fin N → ℚ) : dotQ u (v + w) = dotQ u v + dotQ u w := by
  simp only [dotQ, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dotQ_smul_left {N : ℕ} (a : ℚ) (u v : Fin N → ℚ) : dotQ (a • u) v = a * dotQ u v := by
  simp only [dotQ, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem dotQ_smul_right {N : ℕ} (a : ℚ) (u v : Fin N → ℚ) : dotQ u (a • v) = a * dotQ u v := by
  rw [dotQ_comm, dotQ_smul_left, dotQ_comm]

theorem dotQ_neg_left {N : ℕ} (u v : Fin N → ℚ) : dotQ (-u) v = -dotQ u v := by
  simp only [dotQ, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem dotQ_neg_right {N : ℕ} (u v : Fin N → ℚ) : dotQ u (-v) = -dotQ u v := by
  rw [dotQ_comm, dotQ_neg_left, dotQ_comm]

theorem dotQ_zero_left {N : ℕ} (v : Fin N → ℚ) : dotQ 0 v = 0 := by simp [dotQ]
theorem dotQ_zero_right {N : ℕ} (u : Fin N → ℚ) : dotQ u 0 = 0 := by simp [dotQ]

theorem dotQ_self_pos_of_ne_zero {N : ℕ} {u : Fin N → ℚ} (hu : u ≠ 0) : 0 < dotQ u u := by
  have hne : ∃ i : Fin N, u i ≠ 0 := by
    by_contra! hall; apply hu; ext i; exact hall i
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg (u i))
    ⟨i₀, Finset.mem_univ _, mul_self_pos.mpr hi₀⟩

/-- Ambient rational Lorentz space `\widehat{V}_N(\ℚ) = ℚ × ℚ^N × ℚ`. -/
abbrev HatQ (N : ℕ) := ℚ × (Fin N → ℚ) × ℚ

/-- Ambient real Lorentz space `\widehat{V}_N(\ℝ) = ℝ × ℝ^N × ℝ`. -/
abbrev HatR (N : ℕ) := ℝ × EuclideanSpace ℝ (Fin N) × ℝ

/-- Standard Euclidean coercion `(Fin N → ℚ) →ₗ[ℚ] EuclideanSpace ℝ (Fin N)`. -/
def eucCast (N : ℕ) : (Fin N → ℚ) →ₗ[ℚ] EuclideanSpace ℝ (Fin N) where
  toFun u := WithLp.toLp 2 (fun i => (u i : ℝ))
  map_add' u v := by ext i; simp
  map_smul' a u := by ext i; simp [Rat.smul_def]

theorem inner_eucCast {N : ℕ} (u v : Fin N → ℚ) :
    inner ℝ (eucCast N u) (eucCast N v) = (dotQ u v : ℝ) := by
  rw [PiLp.inner_apply]
  simp only [eucCast, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial,
    dotQ, Rat.cast_sum, Rat.cast_mul, mul_comm]

/-- Canonical rational-to-real inclusion `HatQ N →ₗ[ℚ] HatR N`. -/
def hatCast (N : ℕ) : HatQ N →ₗ[ℚ] HatR N where
  toFun x := ((x.1 : ℝ), eucCast N x.2.1, (x.2.2 : ℝ))
  map_add' x y := by ext <;> simp
  map_smul' a x := by
    ext
    · simp [Rat.smul_def]
    · simp [eucCast, Rat.smul_def]
    · simp [Rat.smul_def]

/-- Ambient rational Lorentz bilinear form `Q_2` (Eq. 3.1). -/
def Q2Q (N : ℕ) : LinearMap.BilinForm ℚ (HatQ N) :=
  LinearMap.mk₂ ℚ
    (fun x y => (x.1 * y.2.2 + x.2.2 * y.1 - 2 * dotQ x.2.1 y.2.1) / 2)
    (fun x y z => by
      simp only [Prod.fst_add, Prod.snd_add, dotQ_add_left]; ring)
    (fun a x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dotQ_smul_left]; ring)
    (fun x y z => by
      simp only [Prod.fst_add, Prod.snd_add, dotQ_add_right]; ring)
    (fun a x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dotQ_smul_right]; ring)

/-- Ambient real Lorentz bilinear form `Q_2` (Eq. 3.1). -/
def Q2R (N : ℕ) : LinearMap.BilinForm ℝ (HatR N) :=
  LinearMap.mk₂ ℝ
    (fun x y => (x.1 * y.2.2 + x.2.2 * y.1 - 2 * inner ℝ x.2.1 y.2.1) / 2)
    (fun x y z => by
      simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun a x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]; ring)
    (fun x y z => by
      simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun a x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right]; ring)

theorem Q2R_apply {N : ℕ} (x y : HatR N) :
    Q2R N x y = (x.1 * y.2.2 + x.2.2 * y.1 - 2 * inner ℝ x.2.1 y.2.1) / 2 := rfl

theorem Q2Q_apply {N : ℕ} (x y : HatQ N) :
    Q2Q N x y = (x.1 * y.2.2 + x.2.2 * y.1 - 2 * dotQ x.2.1 y.2.1) / 2 := rfl

theorem Q2R_isSymm (N : ℕ) : (Q2R N).IsSymm := by
  constructor; intro x y
  simp only [Q2R_apply, real_inner_comm]; ring

theorem Q2R_hatCast {N : ℕ} (x y : HatQ N) :
    Q2R N (hatCast N x) (hatCast N y) = (Q2Q N x y : ℝ) := by
  simp only [Q2R_apply, Q2Q_apply, hatCast, LinearMap.coe_mk, AddHom.coe_mk, inner_eucCast]
  push_cast; ring

/-- Standard Lorentz normal-form isometry `HatR N ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (N + 1)))`. -/
def hatLorentzEquiv (N : ℕ) : HatR N ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin (N + 1))) where
  toFun x := ((x.1 + x.2.2) / 2, WithLp.toLp 2 (Fin.snoc x.2.1.ofLp ((x.1 - x.2.2) / 2)))
  invFun z :=
    (z.1 + z.2.ofLp (Fin.last N),
      WithLp.toLp 2 (Fin.init z.2.ofLp),
      z.1 - z.2.ofLp (Fin.last N))
  left_inv x := by
    rcases x with ⟨s, u, t⟩
    refine Prod.ext (by simp; ring) (Prod.ext ?_ (by simp; ring))
    ext i
    simp [Fin.init_snoc]
  right_inv z := by
    rcases z with ⟨x0, v⟩
    refine Prod.ext (by simp) ?_
    ext i
    change Fin.snoc (Fin.init v.ofLp) (((x0 + v.ofLp (Fin.last N)) - (x0 - v.ofLp (Fin.last N))) / 2) i = v.ofLp i
    have hlast : ((x0 + v.ofLp (Fin.last N)) - (x0 - v.ofLp (Fin.last N))) / 2 = v.ofLp (Fin.last N) := by ring
    rw [hlast]
    exact congrFun (Fin.snoc_init_self v.ofLp) i
  map_add' x y := by
    refine Prod.ext (by simp; ring) ?_
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp; ring
    · intro j; simp
  map_smul' a x := by
    refine Prod.ext (by simp; ring) ?_
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp; ring
    · intro j; simp

theorem hatLorentzEquiv_isom {N : ℕ} (x y : HatR N) :
    HGM.Lorentz.pairing (hatLorentzEquiv N x) (hatLorentzEquiv N y) = Q2R N x y := by
  dsimp only [HGM.Lorentz.pairing, hatLorentzEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Q2R_apply]
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, conj_trivial]
  ring

/-- Basepoint `e = (2, 0, 1) ∈ HatQ N` (`Q_2(e, e) = 2`). -/
def eHatQ (N : ℕ) : HatQ N := (2, 0, 1)

/-- Basepoint `e = (2, 0, 1) ∈ HatR N` (`Q_2(e, e) = 2`). -/
def eHatR (N : ℕ) : HatR N := (2, 0, 1)

theorem hatCast_eHatQ (N : ℕ) : hatCast N (eHatQ N) = eHatR N := by
  refine Prod.ext (by simp [hatCast, eHatQ, eHatR]) (Prod.ext ?_ (by simp [hatCast, eHatQ, eHatR]))
  ext i; simp [hatCast, eucCast, eHatQ, eHatR]

theorem Q2R_eHatR_eHatR (N : ℕ) : Q2R N (eHatR N) (eHatR N) = 2 := by
  simp [Q2R_apply, eHatR]

/-- Real extension of a rational linear equivalence `R : (Fin N → ℚ) ≃ₗ[ℚ] (Fin N → ℚ)` to
`EuclideanSpace ℝ (Fin N)`. -/
def eucExtend {N : ℕ} (R : (Fin N → ℚ) ≃ₗ[ℚ] (Fin N → ℚ)) :
    EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
  let M : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => ((R (Pi.single j 1) i : ℚ) : ℝ)
  let Minv : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => ((R.symm (Pi.single j 1) i : ℚ) : ℝ)
  have hL : Minv * M = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, M, Minv]
    have hq : ∑ k : Fin N, R.symm (Pi.single k 1) i * R (Pi.single j 1) k =
        if i = j then (1 : ℚ) else 0 := by
      have hdecomp : R (Pi.single j 1) = ∑ k : Fin N, R (Pi.single j 1) k • Pi.single k 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have h1 := congrFun (congrArg R.symm hdecomp) i
      rw [LinearEquiv.symm_apply_apply, map_sum] at h1
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h1
      simpa [mul_comm, eq_comm] using h1.symm
    have hqR := congrArg (Rat.cast : ℚ → ℝ) hq
    simpa only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one,
      Rat.cast_zero] using hqR
  have hR : M * Minv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, M, Minv]
    have hq : ∑ k : Fin N, R (Pi.single k 1) i * R.symm (Pi.single j 1) k =
        if i = j then (1 : ℚ) else 0 := by
      have hdecomp : R.symm (Pi.single j 1) = ∑ k : Fin N, R.symm (Pi.single j 1) k • Pi.single k 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have h1 := congrFun (congrArg R hdecomp) i
      rw [LinearEquiv.apply_symm_apply, map_sum] at h1
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h1
      simpa [mul_comm, eq_comm] using h1.symm
    have hqR := congrArg (Rat.cast : ℚ → ℝ) hq
    simpa only [Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one,
      Rat.cast_zero] using hqR
  { toFun := fun u => WithLp.toLp 2 (M.mulVec u.ofLp)
    invFun := fun u => WithLp.toLp 2 (Minv.mulVec u.ofLp)
    left_inv := fun u => by ext i; change (Minv.mulVec (M.mulVec u.ofLp)) i = u.ofLp i; rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
    right_inv := fun u => by ext i; change (M.mulVec (Minv.mulVec u.ofLp)) i = u.ofLp i; rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
    map_add' := fun u v => by ext i; simp [Matrix.mulVec_add]
    map_smul' := fun a u => by ext i; simp [Matrix.mulVec_smul] }

theorem eucExtend_eucCast {N : ℕ} (R : (Fin N → ℚ) ≃ₗ[ℚ] (Fin N → ℚ)) (u : Fin N → ℚ) :
    eucExtend R (eucCast N u) = eucCast N (R u) := by
  ext i
  change ∑ j : Fin N, ((R (Pi.single j 1) i : ℚ) : ℝ) * (u j : ℝ) = (R u i : ℝ)
  have hu : u = ∑ j : Fin N, u j • Pi.single j 1 := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : R u i = ∑ j : Fin N, R (Pi.single j 1) i * u j := by
    conv_lhs => rw [hu]
    rw [map_sum]; simp [Finset.sum_apply, mul_comm]
  rw [h1]; push_cast; rfl

theorem eucExtend_isom {N : ℕ} (R : (Fin N → ℚ) ≃ₗ[ℚ] (Fin N → ℚ))
    (hR : ∀ u v, dotQ (R u) (R v) = dotQ u v)
    (u v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (eucExtend R u) (eucExtend R v) = inner ℝ u v := by
  have hbasis : ∀ j k : Fin N,
      inner ℝ (eucExtend R (eucCast N (Pi.single j 1))) (eucExtend R (eucCast N (Pi.single k 1))) =
        inner ℝ (eucCast N (Pi.single j 1)) (eucCast N (Pi.single k 1)) := by
    intro j k; rw [eucExtend_eucCast, eucExtend_eucCast, inner_eucCast, inner_eucCast, hR]
  have hdecomp : ∀ w : EuclideanSpace ℝ (Fin N),
      w = ∑ j : Fin N, w.ofLp j • eucCast N (Pi.single j 1) := by
    intro w; ext i
    simp [eucCast, Finset.sum_apply, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  conv_lhs => rw [hdecomp u, hdecomp v]
  conv_rhs => rw [hdecomp u, hdecomp v]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    hbasis]

/-- Ambient linear map `X(s, u, t) = (s + 2⟨β, R u⟩ + ‖β‖^2 t, R u + t β, t)` on `HatR N` (Eq. 3.1). -/
def XHatR {N : ℕ} (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (_hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v) (β : EuclideanSpace ℝ (Fin N)) :
    HatR N ≃ₗ[ℝ] HatR N where
  toFun x := (x.1 + 2 * inner ℝ β (R x.2.1) + inner ℝ β β * x.2.2, R x.2.1 + x.2.2 • β, x.2.2)
  invFun x := (x.1 - 2 * inner ℝ β x.2.1 + inner ℝ β β * x.2.2, R.symm (x.2.1 - x.2.2 • β), x.2.2)
  left_inv x := by
    rcases x with ⟨s, u, t⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [inner_add_right, real_inner_smul_right]; ring
    · simp
  right_inv x := by
    rcases x with ⟨s, u, t⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [LinearEquiv.apply_symm_apply, inner_sub_right, real_inner_smul_right]; ring
    · simp
  map_add' x y := by
    rcases x with ⟨s, u, t⟩; rcases y with ⟨s', u', t'⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [Prod.fst_add, Prod.snd_add, map_add, inner_add_right]; ring
    · change R (u + u') + (t + t') • β = (R u + t • β) + (R u' + t' • β)
      rw [map_add, add_smul]; abel
  map_smul' a x := by
    rcases x with ⟨s, u, t⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul, map_smul,
        real_inner_smul_right]; ring
    · change R (a • u) + (a * t) • β = a • (R u + t • β)
      rw [map_smul, smul_add, smul_smul]

theorem XHatR_isom {N : ℕ} (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v) (β : EuclideanSpace ℝ (Fin N))
    (x y : HatR N) :
    Q2R N (XHatR R hR β x) (XHatR R hR β y) = Q2R N x y := by
  simp only [Q2R_apply, XHatR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hR,
    real_inner_comm (R x.2.1) β, real_inner_comm (R y.2.1) β]
  ring

/-- Ambient involution `J(s, u, t) = (2 t, -u, s / 2)` on `HatR N` (Eq. 3.1). -/
def JHatR (N : ℕ) : HatR N ≃ₗ[ℝ] HatR N where
  toFun x := (2 * x.2.2, -x.2.1, x.1 / 2)
  invFun x := (2 * x.2.2, -x.2.1, x.1 / 2)
  left_inv x := by rcases x with ⟨s, u, t⟩; refine Prod.ext (by ring) (Prod.ext (neg_neg u) (by ring))
  right_inv x := by rcases x with ⟨s, u, t⟩; refine Prod.ext (by ring) (Prod.ext (neg_neg u) (by ring))
  map_add' x y := by refine Prod.ext (by simp; ring) (Prod.ext (by simp; abel) (by simp; ring))
  map_smul' a x := by refine Prod.ext (by simp; ring) (Prod.ext (by simp) (by simp; ring))

theorem JHatR_eq_refl {N : ℕ} (x : HatR N) :
    JHatR N x = Q2R N x (eHatR N) • eHatR N - x := by
  rcases x with ⟨s, u, t⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [JHatR, Q2R_apply, eHatR]; ring
  · simp [JHatR, Q2R_apply, eHatR]
  · simp [JHatR, Q2R_apply, eHatR]; ring

theorem JHatR_isom {N : ℕ} (x y : HatR N) : Q2R N (JHatR N x) (JHatR N y) = Q2R N x y := by
  simp only [Q2R_apply, JHatR, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    inner_neg_left, inner_neg_right, neg_neg]
  ring

/-- Reflection `U = -J` on `HatR N`: `U x = x - Q_2(x, e) e`. -/
def UHatR (N : ℕ) : HatR N ≃ₗ[ℝ] HatR N :=
  (LinearEquiv.neg ℝ).trans (JHatR N)

theorem UHatR_apply {N : ℕ} (x : HatR N) :
    UHatR N x = x - Q2R N x (eHatR N) • eHatR N := by
  change JHatR N (-x) = _
  rw [map_neg, JHatR_eq_refl]; abel

/-- Cumulative displacement `β_k = ∑_{i=0}^{k-1} R^i β`. -/
def betaPowR {N : ℕ} (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (β : EuclideanSpace ℝ (Fin N)) (k : ℕ) : EuclideanSpace ℝ (Fin N) :=
  ∑ i ∈ Finset.range k, (R ^ i) β

theorem betaPowR_succ {N : ℕ} (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (β : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    betaPowR R β (k + 1) = R (betaPowR R β k) + β := by
  unfold betaPowR
  rw [Finset.sum_range_succ', map_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [pow_succ', LinearEquiv.mul_apply]

/-- **Equation (3.2)**: `(X^k) e = (2 + ‖β_k‖^2, β_k, 1)` and `Q_2(e, X^k e) = 2 + ‖β_k‖^2 / 2`. -/
theorem XHatR_pow_eHatR {N : ℕ} (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v) (β : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    ((XHatR R hR β) ^ k) (eHatR N) =
      (2 + inner ℝ (betaPowR R β k) (betaPowR R β k), betaPowR R β k, 1) := by
  induction k with
  | zero => simp [betaPowR, eHatR]
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, betaPowR_succ]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change 2 + inner ℝ (betaPowR R β k) (betaPowR R β k) +
          2 * inner ℝ β (R (betaPowR R β k)) + inner ℝ β β * 1 =
        2 + inner ℝ (R (betaPowR R β k) + β) (R (betaPowR R β k) + β)
      simp only [inner_add_left, inner_add_right, hR, real_inner_comm (R (betaPowR R β k)) β]
      ring
    · change R (betaPowR R β k) + (1 : ℝ) • β = R (betaPowR R β k) + β
      simp

theorem Q2R_eHatR_XHatR_pow {N : ℕ} (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v) (β : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    Q2R N (eHatR N) (((XHatR R hR β) ^ k) (eHatR N)) =
      2 + inner ℝ (betaPowR R β k) (betaPowR R β k) / 2 := by
  rw [XHatR_pow_eHatR]
  simp only [Q2R_apply, eHatR, inner_zero_left]
  ring

/-! ### 2. Hyperplane avoidance and unconditional Coxeter-star finite overlap -/

/-- Elementary hyperplane avoidance: in a real topological vector space, any nonempty open set
contains a point outside any finite collection of proper linear hyperplanes. -/
theorem exists_mem_open_avoid_linear_finset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {U : Set E} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (S : Finset (E →ₗ[ℝ] ℝ)) (hS : ∀ φ ∈ S, φ ≠ 0) :
    ∃ x ∈ U, ∀ φ ∈ S, φ x ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hU_ne
    exact ⟨x, hx, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert φ S hφ_not ih =>
    have hS' : ∀ ψ ∈ S, ψ ≠ 0 := fun ψ hψ => hS ψ (Finset.mem_insert_of_mem hψ)
    obtain ⟨x, hxU, hxS⟩ := ih hS'
    have hφ_ne : φ ≠ 0 := hS φ (Finset.mem_insert_self φ S)
    obtain ⟨v, hv⟩ : ∃ v : E, φ v ≠ 0 := by
      by_contra! hall; exact hφ_ne (LinearMap.ext hall)
    -- Open set of `t : ℝ` for which `x + t • v ∈ U` and `ψ (x + t • v) ≠ 0` for all `ψ ∈ S`
    let f : ℝ → E := fun t => x + t • v
    have hf_cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    have hopen_U : IsOpen (f ⁻¹' U) := hU_open.preimage hf_cont
    have hopen_S : IsOpen {t : ℝ | ∀ ψ ∈ S, ψ (f t) ≠ 0} := by
      have : {t : ℝ | ∀ ψ ∈ S, ψ (f t) ≠ 0} =
          ⋂ ψ ∈ S, {t : ℝ | ψ x + t * ψ v ≠ 0} := by
        ext t; simp [f, map_add, map_smul, smul_eq_mul]
      rw [this]
      refine isOpen_biInter_finset fun ψ _ => ?_
      exact isOpen_ne_fun (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
    have h0_mem : (0 : ℝ) ∈ f ⁻¹' U ∩ {t : ℝ | ∀ ψ ∈ S, ψ (f t) ≠ 0} := by
      refine ⟨by simpa [f] using hxU, fun ψ hψ => by simpa [f] using hxS ψ hψ⟩
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp (hopen_U.inter hopen_S) 0 h0_mem
    -- Choose `t ∈ (-ε, ε)` avoiding the single root `-φ x / φ v` of `φ (x + t • v) = 0`!
    let t₁ : ℝ := ε / 2
    let t₂ : ℝ := -(ε / 2)
    have ht1_mem : t₁ ∈ Metric.ball (0 : ℝ) ε := by
      simp [Metric.mem_ball, t₁, abs_of_pos hε_pos]; linarith
    have ht2_mem : t₂ ∈ Metric.ball (0 : ℝ) ε := by
      simp [Metric.mem_ball, t₂, abs_of_pos hε_pos]; linarith
    by_cases h1 : φ (f t₁) ≠ 0
    · refine ⟨f t₁, (hball ht1_mem).1, fun ψ hψ => ?_⟩
      rcases Finset.mem_insert.mp hψ with rfl | hψS
      · exact h1
      · exact (hball ht1_mem).2 ψ hψS
    · push_neg at h1
      have h2 : φ (f t₂) ≠ 0 := by
        intro h2
        have hsub : φ (f t₁) - φ (f t₂) = 0 := by rw [h1, h2, sub_self]
        simp only [f, map_add, map_smul, smul_eq_mul] at hsub
        have : (t₁ - t₂) * φ v = 0 := by linarith
        rcases mul_eq_zero.mp this with ht | hv0
        · simp only [t₁, t₂] at ht; linarith
        · exact hv hv0
      refine ⟨f t₂, (hball ht2_mem).1, fun ψ hψ => ?_⟩
      rcases Finset.mem_insert.mp hψ with rfl | hψS
      · exact h2
      · exact (hball ht2_mem).2 ψ hψS

/-- Every spacelike `(-2)`-root reflection preserves the open future timelike cone in `HatR N`! -/
theorem rootReflEquiv_preserves_futureTimelike {N : ℕ} (r : HatR N) (hr : Q2R N r r = -2)
    {x : HatR N} (hx : ‖(hatLorentzEquiv N x).2‖ < (hatLorentzEquiv N x).1) :
    ‖(hatLorentzEquiv N (HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) r hr x)).2‖ <
      (hatLorentzEquiv N (HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) r hr x)).1 := by
  let y := HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) r hr x
  have hQxx : 0 < Q2R N x x := by
    rw [← hatLorentzEquiv_isom]
    have hq : HGM.Lorentz.pairing (hatLorentzEquiv N x) (hatLorentzEquiv N x) =
        (hatLorentzEquiv N x).1 ^ 2 - ‖(hatLorentzEquiv N x).2‖ ^ 2 := by
      simp [HGM.Lorentz.pairing, sq]
    rw [hq]; nlinarith [norm_nonneg (hatLorentzEquiv N x).2]
  have hQyy : 0 < Q2R N y y := by
    have hisom := HGM.Core.CoxeterTits.rootRefl_isometry (Q2R_isSymm N) hr x x
    change Q2R N y y = Q2R N x x at hisom
    linarith
  have hQxy : 0 < Q2R N x y := by
    change 0 < Q2R N x (x + Q2R N x r • r)
    rw [map_add, map_smul, smul_eq_mul]
    nlinarith [sq_nonneg (Q2R N x r)]
  have hLyy : 0 < (hatLorentzEquiv N y).1 ^ 2 - ‖(hatLorentzEquiv N y).2‖ ^ 2 := by
    have : HGM.Lorentz.pairing (hatLorentzEquiv N y) (hatLorentzEquiv N y) =
        (hatLorentzEquiv N y).1 ^ 2 - ‖(hatLorentzEquiv N y).2‖ ^ 2 := by
      simp [HGM.Lorentz.pairing, sq]
    rw [← this, hatLorentzEquiv_isom]; exact hQyy
  have hy1_pos : 0 < (hatLorentzEquiv N y).1 := by
    by_contra hle; push_neg at hle
    have hneg_y : -hatLorentzEquiv N y ∈ HGM.Lorentz.futureCone := by
      rw [HGM.Lorentz.mem_futureCone]
      simp only [Prod.fst_neg, Prod.snd_neg, norm_neg]
      nlinarith [norm_nonneg (hatLorentzEquiv N y).2]
    have hx_fut : hatLorentzEquiv N x ∈ HGM.Lorentz.futureCone :=
      (HGM.Lorentz.mem_futureCone _).mpr hx.le
    have hnn := HGM.Lorentz.pairing_nonneg hx_fut hneg_y
    rw [HGM.Lorentz.pairing_neg_right, hatLorentzEquiv_isom] at hnn
    linarith
  nlinarith [norm_nonneg (hatLorentzEquiv N y).2]

/-- Abstract Coxeter alcove-star package in `HatR N` (handles both `D_N` and `A`-block products!). -/
structure CoxeterStarData (N : ℕ) where
  ι : Type
  r : ι → HatR N
  r_diag : ∀ i, Q2R N (r i) (r i) = -2
  r_off : ∀ i j, i ≠ j → Q2R N (r i) (r j) = 0 ∨ Q2R N (r i) (r j) = 1 ∨ 2 ≤ Q2R N (r i) (r j)
  W0 : Set (HatR N ≃ₗ[ℝ] HatR N)
  W0_finite : W0.Finite
  W0_sub_Δ : W0 ⊆ Subgroup.closure
    (Set.range (fun i => HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (r i) (r_diag i)))
  C_star : Set (HatR N)
  C_star_open : IsOpen C_star
  C_star_cone : ∀ c : ℝ, 0 < c → ∀ x ∈ C_star, c • x ∈ C_star
  C_star_future : ∀ x ∈ C_star, 0 < (hatLorentzEquiv N x).1
  walls : Finset (HatR N →ₗ[ℝ] ℝ)
  walls_ne_zero : ∀ φ ∈ walls, φ ≠ 0
  chamber_cover : ∀ x ∈ C_star, (∀ φ ∈ walls, φ x ≠ 0) →
    ∃ w ∈ W0, ∀ i, 0 < Q2R N (w x) (r i)

namespace CoxeterStarData

/-- The ambient hyperbolic Coxeter reflection group `Δ = ⟨s_{r_i}⟩`. -/
def Δ {N : ℕ} (cs : CoxeterStarData N) : Subgroup (HatR N ≃ₗ[ℝ] HatR N) :=
  Subgroup.closure (Set.range (fun i => HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (cs.r i) (cs.r_diag i)))

theorem Δ_preserves_futureTimelike_iff {N : ℕ} (cs : CoxeterStarData N) {g : HatR N ≃ₗ[ℝ] HatR N}
    (hg : g ∈ cs.Δ) (x : HatR N) :
    ‖(hatLorentzEquiv N (g x)).2‖ < (hatLorentzEquiv N (g x)).1 ↔
      ‖(hatLorentzEquiv N x).2‖ < (hatLorentzEquiv N x).1 := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    constructor
    · intro h
      have h2 := rootReflEquiv_preserves_futureTimelike (cs.r i) (cs.r_diag i) h
      have hinv : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (cs.r i) (cs.r_diag i)
          (HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (cs.r i) (cs.r_diag i) x) = x :=
        HGM.Core.CoxeterTits.rootRefl_involutive (cs.r_diag i) x
      rwa [hinv] at h2
    · exact rootReflEquiv_preserves_futureTimelike (cs.r i) (cs.r_diag i)
  | one => simp
  | mul a b _ _ ha hb =>
    rw [LinearEquiv.mul_apply, ha, hb]
  | inv a _ ha =>
    have h1 := ha (a⁻¹ x)
    have hinv : a (a⁻¹ x) = x := by
      rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]
    rw [hinv] at h1
    exact h1.symm

/-- **Unconditional Coxeter-star finite overlap for `Δ`** (uses `HGM.Core.CoxeterTits`, ZERO `[LM]`!):
for every `x₀ ∈ cs.C_star`, any `g ∈ cs.Δ` with `g x₀ ∈ cs.C_star` lies in `{w₂⁻¹ * w₁ | w₁, w₂ ∈ W0}`. -/
theorem Δ_overlap_subset {N : ℕ} (cs : CoxeterStarData N) {x₀ : HatR N} (hx₀ : x₀ ∈ cs.C_star)
    {g : HatR N ≃ₗ[ℝ] HatR N} (hg : g ∈ cs.Δ) (hgx₀ : g x₀ ∈ cs.C_star) :
    ∃ w₁ ∈ cs.W0, ∃ w₂ ∈ cs.W0, g = w₂⁻¹ * w₁ := by
  classical
  let U : Set (HatR N) := cs.C_star ∩ g ⁻¹' cs.C_star
  have hU_open : IsOpen U :=
    cs.C_star_open.inter (cs.C_star_open.preimage g.toContinuousLinearEquiv.continuous)
  have hU_ne : U.Nonempty := ⟨x₀, hx₀, hgx₀⟩
  let walls_g : Finset (HatR N →ₗ[ℝ] ℝ) := cs.walls.image (fun φ => φ.comp g.toLinearMap)
  let S : Finset (HatR N →ₗ[ℝ] ℝ) := cs.walls ∪ walls_g
  have hS_ne : ∀ φ ∈ S, φ ≠ 0 := by
    intro φ hφ
    rcases Finset.mem_union.mp hφ with h1 | h2
    · exact cs.walls_ne_zero φ h1
    · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp h2
      intro h0
      apply cs.walls_ne_zero ψ hψ
      apply LinearMap.ext; intro v
      have := LinearMap.congr_fun h0 (g.symm v)
      simpa using this
  obtain ⟨x₁, ⟨hx₁C, hgx₁C⟩, hx₁S⟩ :=
    exists_mem_open_avoid_linear_finset hU_open hU_ne S hS_ne
  have hx₁_walls : ∀ φ ∈ cs.walls, φ x₁ ≠ 0 := fun φ hφ =>
    hx₁S φ (Finset.mem_union_left _ hφ)
  have hgx₁_walls : ∀ φ ∈ cs.walls, φ (g x₁) ≠ 0 := fun φ hφ =>
    hx₁S (φ.comp g.toLinearMap) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hφ))
  obtain ⟨w₁, hw₁, hw₁_pos⟩ := cs.chamber_cover x₁ hx₁C hx₁_walls
  obtain ⟨w₂, hw₂, hw₂_pos⟩ := cs.chamber_cover (g x₁) hgx₁C hgx₁_walls
  -- Apply `HGM.Core.CoxeterTits.chamber_disjoint_of_roots` to `w₂ * g * w₁⁻¹ ∈ cs.Δ`!
  have hmem : w₂ * g * w₁⁻¹ ∈ cs.Δ :=
    cs.Δ.mul_mem (cs.Δ.mul_mem (cs.W0_sub_Δ hw₂) hg) (cs.Δ.inv_mem (cs.W0_sub_Δ hw₁))
  have hconj : (w₂ * g * w₁⁻¹) (w₁ x₁) = w₂ (g x₁) := by
    simp only [LinearEquiv.mul_apply]
    have : w₁⁻¹ (w₁ x₁) = x₁ := by
      rw [← LinearEquiv.mul_apply, inv_mul_cancel, LinearEquiv.coe_one, id_eq]
    rw [this]
  have h1 : w₂ * g * w₁⁻¹ = 1 :=
    HGM.Core.CoxeterTits.chamber_disjoint_of_roots (Q2R N) (Q2R_isSymm N) cs.r cs.r_diag cs.r_off
      (w₂ * g * w₁⁻¹) hmem ⟨w₁ x₁, hw₁_pos, fun i => by rw [hconj]; exact hw₂_pos i⟩
  refine ⟨w₁, hw₁, w₂, hw₂, ?_⟩
  calc g = w₂⁻¹ * (w₂ * g * w₁⁻¹) * w₁ := by group
    _ = w₂⁻¹ * 1 * w₁ := by rw [h1]
    _ = w₂⁻¹ * w₁ := by simp

/-- **Finite overlap for the extended normalizer group `Δ'' = ⟨Δ, H, -I⟩`**:
if `H` is a finite subgroup of `GL(HatR N)` normalizing `Δ`, preserving `C_star`, and
preserving the open future timelike cone, then `{g ∈ ⟨Δ, H, -I⟩ | g x₀ ∈ C_star}` is FINITE
for every future timelike `x₀ ∈ C_star`! -/
theorem normalizer_ext_finite_overlap {N : ℕ} (cs : CoxeterStarData N)
    (H : Subgroup (HatR N ≃ₗ[ℝ] HatR N)) (hH_fin : (H : Set (HatR N ≃ₗ[ℝ] HatR N)).Finite)
    (hH_norm : ∀ h ∈ H, ∀ δ ∈ cs.Δ, h * δ * h⁻¹ ∈ cs.Δ)
    (hH_star : ∀ h ∈ H, ∀ x ∈ cs.C_star, h x ∈ cs.C_star)
    (hH_fut : ∀ h ∈ H, ∀ x : HatR N,
      ‖(hatLorentzEquiv N x).2‖ < (hatLorentzEquiv N x).1 →
      ‖(hatLorentzEquiv N (h x)).2‖ < (hatLorentzEquiv N (h x)).1) :
    let negI : HatR N ≃ₗ[ℝ] HatR N := LinearEquiv.neg ℝ
    let Δ'' : Subgroup (HatR N ≃ₗ[ℝ] HatR N) :=
      Subgroup.closure ((cs.Δ : Set _) ∪ (H : Set _) ∪ {negI})
    ∀ x₀ ∈ cs.C_star, ‖(hatLorentzEquiv N x₀).2‖ < (hatLorentzEquiv N x₀).1 →
      Set.Finite {g : HatR N ≃ₗ[ℝ] HatR N | g ∈ Δ'' ∧ g x₀ ∈ cs.C_star} := by
  intro negI Δ'' x₀ hx₀ hfut₀
  have hnegI_comm : ∀ g : HatR N ≃ₗ[ℝ] HatR N, negI * g = g * negI := fun g => by
    apply LinearEquiv.ext; intro x; simp [negI]
  have hnegI_sq : negI * negI = 1 := by apply LinearEquiv.ext; intro x; simp [negI]
  -- Every element of `Δ''` has the form `δ * h` or `negI * (δ * h)` with `δ ∈ Δ, h ∈ H`!
  let M : Set (HatR N ≃ₗ[ℝ] HatR N) :=
    {g | ∃ (s : Bool) (δ : HatR N ≃ₗ[ℝ] HatR N) (h : HatR N ≃ₗ[ℝ] HatR N),
      δ ∈ cs.Δ ∧ h ∈ H ∧ g = (if s then negI else 1) * (δ * h)}
  have hM_sub : (Δ'' : Set _) ⊆ M := by
    let M_grp : Subgroup (HatR N ≃ₗ[ℝ] HatR N) :=
      { carrier := M
        one_mem' := ⟨false, 1, 1, cs.Δ.one_mem, H.one_mem, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨s₁, δ₁, h₁, hδ₁, hh₁, rfl⟩ ⟨s₂, δ₂, h₂, hδ₂, hh₂, rfl⟩
          refine ⟨xor s₁ s₂, δ₁ * (h₁ * δ₂ * h₁⁻¹), h₁ * h₂,
            cs.Δ.mul_mem hδ₁ (hH_norm h₁ hh₁ δ₂ hδ₂), H.mul_mem hh₁ hh₂, ?_⟩
          have hswap : (if s₂ then negI else 1) * (δ₁ * h₁) =
              (δ₁ * h₁) * (if s₂ then negI else 1) := by
            cases s₂ <;> simp [hnegI_comm]
          have hsign : (if s₁ then negI else 1) * (if s₂ then negI else 1) =
              (if xor s₁ s₂ then negI else 1) := by
            cases s₁ <;> cases s₂ <;> simp [hnegI_sq]
          calc (if s₁ then negI else 1) * (δ₁ * h₁) * ((if s₂ then negI else 1) * (δ₂ * h₂))
              = (if s₁ then negI else 1) * ((δ₁ * h₁) * (if s₂ then negI else 1)) * (δ₂ * h₂) := by group
            _ = (if s₁ then negI else 1) * ((if s₂ then negI else 1) * (δ₁ * h₁)) * (δ₂ * h₂) := by rw [← hswap]
            _ = (if xor s₁ s₂ then negI else 1) * (δ₁ * (h₁ * δ₂ * h₁⁻¹) * (h₁ * h₂)) := by
                rw [← hsign]; group
        inv_mem' := by
          rintro _ ⟨s, δ, h, hδ, hh, rfl⟩
          refine ⟨s, h⁻¹ * δ⁻¹ * (h⁻¹)⁻¹, h⁻¹,
            hH_norm h⁻¹ (H.inv_mem hh) δ⁻¹ (cs.Δ.inv_mem hδ), H.inv_mem hh, ?_⟩
          have hinv_s : (if s then negI else 1)⁻¹ = (if s then negI else 1) := by
            cases s
            · simp
            · exact inv_eq_of_mul_eq_one_left hnegI_sq
          have hcomm_s : ∀ u, u * (if s then negI else 1) = (if s then negI else 1) * u := fun u => by
            cases s <;> simp [hnegI_comm]
          rw [mul_inv_rev, mul_inv_rev, hinv_s, hcomm_s]
          group }
    have hle : Δ'' ≤ M_grp := by
      rw [Subgroup.closure_le]
      intro g hg
      rcases hg with (hδ | hh) | hneg
      · exact ⟨false, g, 1, hδ, H.one_mem, by simp⟩
      · exact ⟨false, 1, g, cs.Δ.one_mem, hh, by simp⟩
      · rw [Set.mem_singleton_iff.mp hneg]
        exact ⟨true, 1, 1, cs.Δ.one_mem, H.one_mem, by simp⟩
    exact fun g hg => hle hg
  -- Any `g ∈ Δ''` with `g x₀ ∈ C_star` MUST have `s = false`, and `δ = w₂⁻¹ * w₁`!
  let Fset : Set (HatR N ≃ₗ[ℝ] HatR N) :=
    (fun p : ((HatR N ≃ₗ[ℝ] HatR N) × (HatR N ≃ₗ[ℝ] HatR N)) × (HatR N ≃ₗ[ℝ] HatR N) =>
      p.1.2⁻¹ * p.1.1 * p.2) '' ((cs.W0 ×ˢ cs.W0) ×ˢ (H : Set _))
  have hF_fin : Fset.Finite := ((cs.W0_finite.prod cs.W0_finite).prod hH_fin).image _
  refine hF_fin.subset ?_
  rintro g ⟨hgΔ'', hgx₀⟩
  obtain ⟨s, δ, h, hδ, hh, rfl⟩ := hM_sub hgΔ''
  have h_fut_δh : ‖(hatLorentzEquiv N ((δ * h) x₀)).2‖ < (hatLorentzEquiv N ((δ * h) x₀)).1 := by
    rw [LinearEquiv.mul_apply, cs.Δ_preserves_futureTimelike_iff hδ]
    exact hH_fut h hh x₀ hfut₀
  cases s with
  | true =>
    exfalso
    have hpos := cs.C_star_future _ hgx₀
    simp only [↓reduceIte] at hpos
    have hneg_eq : (negI * (δ * h)) x₀ = -((δ * h) x₀) := rfl
    rw [hneg_eq, map_neg, Prod.fst_neg] at hpos
    have h1 : 0 < (hatLorentzEquiv N ((δ * h) x₀)).1 :=
      lt_of_le_of_lt (norm_nonneg _) h_fut_δh
    linarith
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hgx₀ ⊢
    have hhx₀ : h x₀ ∈ cs.C_star := hH_star h hh x₀ hx₀
    obtain ⟨w₁, hw₁, w₂, hw₂, hδ_eq⟩ := cs.Δ_overlap_subset hhx₀ hδ hgx₀
    exact ⟨⟨⟨w₁, w₂⟩, h⟩, ⟨⟨hw₁, hw₂⟩, hh⟩, by rw [hδ_eq]⟩

end CoxeterStarData

/-! ### 3. Lemma 3.3: Unconditional Coxeter-star restriction to thinness (ZERO `[LM]`, ZERO `[BHC]`) -/

/-- Helper: restriction of `XHatR R hR β` to an invariant subspace `V ≤ HatR N` yields an
isometric linear equivalence `T.ModelSpace ≃ₗ[ℝ] V`, Lorentzian signature `(1, d - 1)`,
`|δ| > 2`, Zariski density in `O(Q)`, and exact dimension `finrank ℝ V = T.d`. -/
theorem realization_lorentzian_zariski_dense {N : ℕ}
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d)
    (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v)
    (β : EuclideanSpace ℝ (Fin N)) (hβ_ne : β ≠ 0)
    (V : Submodule ℝ (HatR N))
    (he_mem : eHatR N ∈ V)
    (hX_inv : ∀ v ∈ V, XHatR R hR β v ∈ V)
    (hX_inv_symm : ∀ v ∈ V, (XHatR R hR β).symm v ∈ V)
    (hann : ∀ v ∈ V, Polynomial.aeval (XHatR R hR β).toLinearMap T.delta v = 0)
    (hmom : ∀ k : ℕ, Q2R N (eHatR N) (((XHatR R hR β) ^ k) (eHatR N)) =
      PowerSeries.coeff k (1 + T.functionSeries))
    (hV_dim : Module.finrank ℝ V ≤ T.d) :
    T.Lorentzian ∧
    2 < |T.traceDifference| ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    Module.finrank ℝ V = T.d ∧
    ∃ eΦ : T.ModelSpace ≃ₗ[ℝ] V,
      (∀ u v, Q2R N (eΦ u).val (eΦ v).val = T.orthogonalForm u v) ∧
      (eΦ T.e).val = eHatR N ∧
      (∀ v, (eΦ (T.system.X v)).val = XHatR R hR β (eΦ v).val) ∧
      (∀ v, (eΦ (T.system.U v)).val = UHatR N (eΦ v).val) ∧
      (∀ v, (eΦ (T.system.B v)).val =
        ((LinearEquiv.neg ℝ : HatR N ≃ₗ[ℝ] HatR N) * XHatR R hR β) (eΦ v).val) := by
  let XV : V ≃ₗ[ℝ] V :=
    { toFun := fun v => ⟨XHatR R hR β v.val, hX_inv v.val v.property⟩
      invFun := fun v => ⟨(XHatR R hR β).symm v.val, hX_inv_symm v.val v.property⟩
      left_inv := fun v => Subtype.ext ((XHatR R hR β).symm_apply_apply v.val)
      right_inv := fun v => Subtype.ext ((XHatR R hR β).apply_symm_apply v.val)
      map_add' := fun u v => Subtype.ext (map_add _ u.val v.val)
      map_smul' := fun a v => Subtype.ext (map_smul _ a v.val) }
  let eV : V := ⟨eHatR N, he_mem⟩
  let QV : LinearMap.BilinForm ℝ V := (Q2R N).comp V.subtype V.subtype
  have hQV_symm : QV.IsSymm := ⟨fun u v => (Q2R_isSymm N).eq u.val v.val⟩
  have hXV_pow_val : ∀ (k : ℕ) (v : V), ((XV ^ k) v).val = ((XHatR R hR β) ^ k) v.val := by
    intro k; induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v; rw [pow_succ', pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply]
      exact congrArg (XHatR R hR β) (ih v)
  have hXV_isom : ∀ u v : V, QV (XV u) (XV v) = QV u v := fun u v => XHatR_isom R hR β u.val v.val
  have hXV_ann : Polynomial.aeval XV.toLinearMap (charpolyX T) eV = 0 := by
    have hval : ∀ (p : ℝ[X]) (v : V), (Polynomial.aeval XV.toLinearMap p v).val =
        Polynomial.aeval (XHatR R hR β).toLinearMap p v.val := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => intro v; simp [map_add, hp, hq]
      | monomial k a =>
        intro v
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Module.End.mul_apply,
          LinearMap.smul_apply, Module.End.one_apply]
        have hpow : ∀ (n : ℕ) (w : V), ((XV.toLinearMap ^ n) w).val =
            (((XHatR R hR β).toLinearMap ^ n) w.val) := by
          intro n; induction n with
          | zero => intro w; rfl
          | succ n ih =>
            intro w
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
            exact congrArg (XHatR R hR β) (ih w)
        exact congrArg (a • ·) (hpow k v)
    apply Subtype.ext
    rw [charpolyX, map_neg, LinearMap.neg_apply, Submodule.coe_neg, hval, hann eV.val eV.property, neg_zero]
    rfl
  have hmomV : ∀ k : ℕ, QV eV ((XV ^ k) eV) = PowerSeries.coeff k (1 + T.functionSeries) := by
    intro k; change Q2R N (eHatR N) (((XV ^ k) eV).val) = _
    rw [hXV_pow_val]; exact hmom k
  let ΦV : T.ModelSpace →ₗ[ℝ] V := realizationMap T XV eV
  have hΦV_isom : ∀ u v, QV (ΦV u) (ΦV v) = T.orthogonalForm u v :=
    realizationMap_isometry T hodd QV hQV_symm XV hXV_isom eV hXV_ann hmomV
  have hΦV_inj : Function.Injective ΦV :=
    realizationMap_injective T hodd QV hQV_symm XV hXV_isom eV hXV_ann hmomV
  have hdim_eq : Module.finrank ℝ V = T.d := by
    have hle := LinearMap.finrank_range_of_inj hΦV_inj
    have hge : Module.finrank ℝ (LinearMap.range ΦV) ≤ Module.finrank ℝ V := Submodule.finrank_le _
    rw [T.model_finrank] at hle
    omega
  have hΦV_top : LinearMap.range ΦV = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hΦV_inj, T.model_finrank, hdim_eq]
  let eΦ : T.ModelSpace ≃ₗ[ℝ] V := (LinearEquiv.ofInjective ΦV hΦV_inj).trans (LinearEquiv.ofTop _ hΦV_top)
  have heΦ_apply : ∀ v, eΦ v = ΦV v := fun _ => rfl
  have hΦR_isom : ∀ u v, Q2R N (eΦ u).val (eΦ v).val = T.orthogonalForm u v := hΦV_isom
  have hΦR_e : (eΦ T.e).val = eHatR N := congrArg Subtype.val (realizationMap_e T XV eV)
  have hΦR_X : ∀ v, (eΦ (T.system.X v)).val = XHatR R hR β (eΦ v).val := fun v =>
    congrArg Subtype.val (realizationMap_X T XV eV hXV_ann v)
  have hΦR_U : ∀ v, (eΦ (T.system.U v)).val = UHatR N (eΦ v).val := fun v => by
    have h1 := congrArg Subtype.val (realizationMap_U T hodd QV hQV_symm XV hXV_isom eV hXV_ann hmomV v)
    rw [UHatR_apply]; exact h1
  have hΦR_B : ∀ v, (eΦ (T.system.B v)).val =
      ((LinearEquiv.neg ℝ : HatR N ≃ₗ[ℝ] HatR N) * XHatR R hR β) (eΦ v).val := fun v => by
    rw [HGM.RankOneSystem.B_apply, map_neg, Submodule.coe_neg, hΦR_X]; rfl
  have hsig : T.HasLorentzSignature 1 :=
    hasLorentzSignature_of_lorentz_embedding T hodd
      ((hatLorentzEquiv N).toLinearMap.comp (V.subtype.comp ΦV))
      (fun u v => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hatLorentzEquiv_isom]
        exact hΦV_isom u v)
  have hδ_val : T.traceDifference = 2 + inner ℝ β β / 2 := by
    rw [← orthogonalForm_e_X_e T hodd, ← hΦR_isom, hΦR_e, hΦR_X, hΦR_e]
    have h2 := Q2R_eHatR_XHatR_pow R hR β 1
    simpa [betaPowR] using h2
  have hβ_pos : 0 < inner ℝ β β := real_inner_self_pos.mpr hβ_ne
  have hδ : 2 < |T.traceDifference| := by
    rw [hδ_val, abs_of_pos (by linarith)]; linarith
  have hd3 : 3 ≤ T.d := by
    by_contra hlt
    have hd1 : T.d = 1 := by obtain ⟨k, hk⟩ := hodd; omega
    have hδ2 : T.traceDifference = 2 := by
      have hp0 : T.p.poly.natDegree = 0 := by have := T.p_degree_lt; omega
      have hq0 : T.q.poly.natDegree = 0 := by
        have := T.q_degree_le; obtain ⟨k, hk⟩ := T.q.even_degree; omega
      have hp1 : T.p.poly = 1 := Polynomial.eq_one_of_monic_natDegree_zero T.p.monic hp0
      have hq1 : T.q.poly = 1 := Polynomial.eq_one_of_monic_natDegree_zero T.q.monic hq0
      have hk1 : T.kappa1 = 1 := by change T.d - T.p.poly.natDegree = 1; omega
      have hk2 : T.kappa2 = 1 := by change T.d - T.q.poly.natDegree = 1; omega
      have hnu : T.nu = -1 := by
        change (-1 : ℝ) ^ T.d = -1; rw [hd1, pow_one]
      have hf : T.f = X - 1 := by
        change (X - 1 : ℝ[X]) ^ T.kappa1 * T.p.poly = X - 1
        rw [hk1, hp1, pow_one, mul_one]
      have hg : T.g = X + 1 := by
        change (X + 1 : ℝ[X]) ^ T.kappa2 * T.q.poly = X + 1
        rw [hk2, hq1, pow_one, mul_one]
      rw [HGM.Triple.traceDifference_eq_low_coeff, hnu, hf, hg]
      simp; ring
    linarith
  have hLor : T.Lorentzian := ⟨hadm, hodd, hsig, hd3⟩
  have hdense : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ :=
    zariski_dense_of_abs_delta_gt_two T hodd hδ
  exact ⟨hLor, hδ, hdense, hdim_eq, ⟨eΦ, hΦR_isom, hΦR_e, hΦR_X, hΦR_U, hΦR_B⟩⟩

set_option maxHeartbeats 400000 in
/-- **Lemma 3.3 (`lem:star-restriction`) + Lemma 2.4**:
Suppose an odd-degree (`n ≥ 5`) integral triple `(T, P, Q)` with `T.UnitCircle` realizes into
`(\widehat{V}_N, Q_2, e, X, J)` via `XHatR R hR β` (`β ≠ 0`), such that `XHatR` and `JHatR` lie
in the normalizer extension `Δ'' = ⟨Δ, H, -I⟩` of a `CoxeterStarData N` (`cs`), and there is
a boundary point `uStar ∈ V ∩ cs.C_star` with `Q_2(uStar, uStar) = 0`, `uStar ≠ 0`, `Q_2(uStar, e) ≥ 0`.
Then `T` is **Lorentzian**, **Zariski dense** in `O(Q)`, and **thin**! -/
theorem star_restriction_thin {N : ℕ}
    (T : HGM.Triple) (hadm : T.Admissible) (hodd : Odd T.d) (hd5 : 5 ≤ T.d)
    (huc : T.UnitCircle)
    (P Q : ℤ[X]) (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (R : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (hR : ∀ u v, inner ℝ (R u) (R v) = inner ℝ u v)
    (β : EuclideanSpace ℝ (Fin N)) (hβ_ne : β ≠ 0)
    (V : Submodule ℝ (HatR N))
    (he_mem : eHatR N ∈ V)
    (hX_inv : ∀ v ∈ V, XHatR R hR β v ∈ V)
    (hX_inv_symm : ∀ v ∈ V, (XHatR R hR β).symm v ∈ V)
    (hann : ∀ v ∈ V, Polynomial.aeval (XHatR R hR β).toLinearMap T.delta v = 0)
    (hmom : ∀ k : ℕ, Q2R N (eHatR N) (((XHatR R hR β) ^ k) (eHatR N)) =
      PowerSeries.coeff k (1 + T.functionSeries))
    (cs : CoxeterStarData N)
    (H : Subgroup (HatR N ≃ₗ[ℝ] HatR N)) (hH_fin : (H : Set (HatR N ≃ₗ[ℝ] HatR N)).Finite)
    (hH_norm : ∀ h ∈ H, ∀ δ ∈ cs.Δ, h * δ * h⁻¹ ∈ cs.Δ)
    (hH_star : ∀ h ∈ H, ∀ x ∈ cs.C_star, h x ∈ cs.C_star)
    (hH_fut : ∀ h ∈ H, ∀ x : HatR N,
      ‖(hatLorentzEquiv N x).2‖ < (hatLorentzEquiv N x).1 →
      ‖(hatLorentzEquiv N (h x)).2‖ < (hatLorentzEquiv N (h x)).1)
    (hX_mem : XHatR R hR β ∈ Subgroup.closure ((cs.Δ : Set _) ∪ (H : Set _) ∪ {LinearEquiv.neg ℝ}))
    (hJ_mem : JHatR N ∈ Subgroup.closure ((cs.Δ : Set _) ∪ (H : Set _) ∪ {LinearEquiv.neg ℝ}))
    (uStar : HatR N) (huStar_V : uStar ∈ V) (huStar_star : uStar ∈ cs.C_star)
    (huStar_null : Q2R N uStar uStar = 0) (huStar_ne : uStar ≠ 0)
    (huStar_e : 0 ≤ Q2R N uStar (eHatR N))
    (hV_dim : Module.finrank ℝ V ≤ T.d) :
    T.Lorentzian ∧
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  obtain ⟨hLor, _, hdense, _, eΦ, hΦR_isom0, hΦR_e0, _, hΦR_U0, hΦR_B0⟩ :=
    realization_lorentzian_zariski_dense T hadm hodd R hR β hβ_ne V he_mem hX_inv hX_inv_symm
      hann hmom hV_dim
  let ΦR : T.ModelSpace →ₗ[ℝ] HatR N := V.subtype.comp eΦ.toLinearMap
  have hΦR_isom : ∀ u v, Q2R N (ΦR u) (ΦR v) = T.orthogonalForm u v := hΦR_isom0
  have hΦR_e : ΦR T.e = eHatR N := hΦR_e0
  have hΦR_U : ∀ v, ΦR (T.system.U v) = UHatR N (ΦR v) := hΦR_U0
  have hΦR_B : ∀ v, ΦR (T.system.B v) =
      ((LinearEquiv.neg ℝ : HatR N ≃ₗ[ℝ] HatR N) * XHatR R hR β) (ΦR v) := hΦR_B0
  have hΦR_inj : Function.Injective ΦR := V.injective_subtype.comp eΦ.injective
  have hsig : T.HasLorentzSignature 1 := hLor.2.2.1
  refine ⟨hLor, hdense, ?_⟩
  -- Step 3: Apply `HGM.Core.CollarThinness.collar_index_eq_zero` via the `C_star` collar!
  obtain ⟨L, _⟩ := T.lorentz_normalized_data hodd huc (Or.inl hsig)
  have hcone_eq := L.cone_eq_lightCone
  let Pq := P.map (Int.castRingHom ℚ)
  let Qq := Q.map (Int.castRingHom ℚ)
  have hPq : Pq.map (Rat.castHom ℝ) = T.p.poly := (HGM.Triple.intPolynomial_map_rat_real P).trans hP
  have hQq : Qq.map (Rat.castHom ℝ) = T.q.poly := (HGM.Triple.intPolynomial_map_rat_real Q).trans hQ
  -- Check `Q` and `Λ` hypotheses for `collar_index_eq_zero`:
  have hsymm : (T.integralOrthogonalForm P Q hP hQ).IsSymm := by
    constructor; intro a b
    have h1 := (T.rationalOmegaForm_symmetric Pq Qq hPq hQq hodd).eq a b
    change -T.integralOmegaForm P Q hP hQ a b = -T.integralOmegaForm P Q hP hQ b a
    exact congrArg Neg.neg h1
  have hnd : (T.integralOrthogonalForm P Q hP hQ).Nondegenerate := by
    have hndO := T.rationalOmegaForm_nondegenerate Pq Qq hPq hQq
    refine ⟨fun a ha => hndO.1 a fun b => ?_, fun b hb => hndO.2 b fun a => ?_⟩
    · have := ha b; change -(T.rationalOmegaForm Pq Qq hPq hQq a b) = 0 at this; linarith
    · have := hb a; change -(T.rationalOmegaForm Pq Qq hPq hQq a b) = 0 at this; linarith
  have hdim5 : 5 ≤ Module.finrank ℚ T.rationalStates := by
    rw [T.rationalStates_finrank Qq hQq]; exact hd5
  have hcompat : ∀ x y : T.rationalStates,
      HGM.Lorentz.pairing (L.coords x.val) (L.coords y.val) =
        (T.integralOrthogonalForm P Q hP hQ x y : ℝ) := by
    intro x y
    rw [← L.form, T.integralOrthogonalForm_cast]
  -- `DenseRange (fun x : T.rationalStates => L.coords x.val)` via `modelInitialEquiv`!
  have hdense_rat : DenseRange (fun x : T.rationalStates => L.coords x.val) := by
    let eR : (Fin T.d → ℝ) ≃L[ℝ] (ℝ × T.LorentzSpatial) :=
      (T.modelInitialEquiv.symm.trans L.coords).toContinuousLinearEquiv
    have hpi : DenseRange (fun v : Fin T.d → ℚ => fun i : Fin T.d => (v i : ℝ)) :=
      DenseRange.piMap (fun _ => Rat.denseRange_cast)
    have hcomp : DenseRange (fun v : Fin T.d → ℚ => eR (fun i => (v i : ℝ))) :=
      eR.surjective.denseRange.comp hpi eR.continuous
    refine hcomp.mono ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨(T.rationalInitialEquiv Qq hQq).symm v, ?_⟩
    have hinit : T.modelInitialEquiv ((T.rationalInitialEquiv Qq hQq).symm v).val =
        fun i => (v i : ℝ) := by
      ext i
      have hc := T.rationalInitial_cast ((T.rationalInitialEquiv Qq hQq).symm v) i
      have hv : T.rationalInitial ((T.rationalInitialEquiv Qq hQq).symm v) = v :=
        (T.rationalInitialEquiv Qq hQq).apply_symm_apply v
      rw [hv] at hc
      simpa only [HGM.Triple.modelInitialEquiv, HGM.Sequence.initialEquiv_apply] using hc.symm
    change L.coords ((T.rationalInitialEquiv Qq hQq).symm v).val =
      L.coords (T.modelInitialEquiv.symm (fun i => (v i : ℝ)))
    rw [← hinit, LinearEquiv.symm_apply_apply]
  -- Pull `cs.C_star` back to `U ⊆ ℝ × T.LorentzSpatial`:
  let U : Set (ℝ × T.LorentzSpatial) := (ΦR.comp L.coords.symm.toLinearMap) ⁻¹' cs.C_star
  have hU_open : IsOpen U :=
    cs.C_star_open.preimage (ΦR.comp L.coords.symm.toLinearMap).continuous_of_finiteDimensional
  have hU_cone : ∀ c : ℝ, 0 < c → ∀ z ∈ U, c • z ∈ U := by
    intro c hc z hz
    change ΦR (L.coords.symm (c • z)) ∈ cs.C_star
    rw [map_smul, map_smul]; exact cs.C_star_cone c hc _ hz
  -- Pull `uStar ∈ V ∩ cs.C_star` back to `uStar_L : ℝ × T.LorentzSpatial`:
  let uStar_M : T.ModelSpace := eΦ.symm ⟨uStar, huStar_V⟩
  have hΦR_uStar : ΦR uStar_M = uStar := by
    have := eΦ.apply_symm_apply ⟨uStar, huStar_V⟩
    exact congrArg Subtype.val this
  let uStar_L : ℝ × T.LorentzSpatial := L.coords uStar_M
  have huStar_mem : uStar_L ∈ U := by
    change ΦR (L.coords.symm (L.coords uStar_M)) ∈ cs.C_star
    rw [LinearEquiv.symm_apply_apply, hΦR_uStar]; exact huStar_star
  have huStar_L_ne : uStar_L ≠ 0 := by
    intro h0
    have hM0 : uStar_M = 0 := L.coords.injective (by simpa [uStar_L] using h0)
    exact huStar_ne (by rw [← hΦR_uStar, hM0, map_zero])
  have huStar_L_null : HGM.Lorentz.quadratic uStar_L = 0 := by
    change HGM.Lorentz.pairing (L.coords uStar_M) (L.coords uStar_M) = 0
    rw [← L.form, ← hΦR_isom, hΦR_uStar, huStar_null]
  have huStar_L_fut : uStar_L ∈ HGM.Lorentz.futureCone := by
    have hlc : uStar_M ∈ T.lightCone := by
      refine ⟨?_, ?_⟩
      · rw [← hΦR_isom, hΦR_uStar, huStar_null]
      · rw [← hΦR_isom, hΦR_uStar, hΦR_e]; exact huStar_e
    rw [← hcone_eq] at hlc
    exact hlc
  -- Connect `Γ_Q := (T.integralModelHom ...)` in `HGM.integralFormGroup (T.integralOrthogonalForm ...) T.integralStates`!
  have hgrp_eq : HGM.integralFormGroup (T.integralOrthogonalForm P Q hP hQ) T.integralStates =
      HGM.integralFormGroup (T.integralOmegaForm P Q hP hQ) T.integralStates := by
    ext g
    change ((∀ u v, -T.integralOmegaForm P Q hP hQ (g u) (g v) = -T.integralOmegaForm P Q hP hQ u v) ∧ _) ↔
      ((∀ u v, T.integralOmegaForm P Q hP hQ (g u) (g v) = T.integralOmegaForm P Q hP hQ u v) ∧ _)
    simp only [neg_inj]
  let eGrp : ↥(HGM.integralFormGroup (T.integralOmegaForm P Q hP hQ) T.integralStates) ≃*
      ↥(HGM.integralFormGroup (T.integralOrthogonalForm P Q hP hQ) T.integralStates) :=
    { toFun := fun g => ⟨g.val, (SetLike.ext_iff.mp hgrp_eq g.val).mpr g.property⟩
      invFun := fun g => ⟨g.val, (SetLike.ext_iff.mp hgrp_eq g.val).mp g.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let Γ_Q : Subgroup (HGM.integralFormGroup (T.integralOrthogonalForm P Q hP hQ) T.integralStates) :=
    (T.integralModelHom P Q hP hQ).range.map eGrp.toMonoidHom
  -- Prove `hoverlap` using `G_hat = Subgroup.closure {UHatR N, -XHatR R hR β} ≤ Δ''`!
  let negI : HatR N ≃ₗ[ℝ] HatR N := LinearEquiv.neg ℝ
  let Δ'' : Subgroup (HatR N ≃ₗ[ℝ] HatR N) :=
    Subgroup.closure ((cs.Δ : Set _) ∪ (H : Set _) ∪ {negI})
  let UHat := UHatR N
  let BHat := negI * XHatR R hR β
  have hUHat_mem : UHat ∈ Δ'' := by
    have hneg_mem : negI ∈ Δ'' := Subgroup.subset_closure (Or.inr (Set.mem_singleton _))
    have hUeq : UHat = JHatR N * negI := by apply LinearEquiv.ext; intro x; rfl
    rw [hUeq]; exact Δ''.mul_mem hJ_mem hneg_mem
  have hBHat_mem : BHat ∈ Δ'' :=
    Δ''.mul_mem (Subgroup.subset_closure (Or.inr (Set.mem_singleton _))) hX_mem
  -- Every element `g ∈ T.modelGeneratedGroup` has a lift `g_hat ∈ Δ''` intertwining `ΦR`!
  have hlift_intertwine : ∀ g ∈ T.modelGeneratedGroup,
      ∃ g_hat ∈ Δ'', ∀ v : T.ModelSpace, ΦR (g v) = g_hat (ΦR v) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem f hf =>
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · -- `A = U * B`!
        refine ⟨UHat * BHat, Δ''.mul_mem hUHat_mem hBHat_mem, fun v => ?_⟩
        rw [HGM.PingPong.A_eq_U_mul_B, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hΦR_U, hΦR_B]
      · rw [Set.mem_singleton_iff.mp hf]
        exact ⟨BHat, hBHat_mem, hΦR_B⟩
    | one => exact ⟨1, Δ''.one_mem, fun v => rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨a_hat, ha_mem, ha_eq⟩ := ha
      obtain ⟨b_hat, hb_mem, hb_eq⟩ := hb
      exact ⟨a_hat * b_hat, Δ''.mul_mem ha_mem hb_mem, fun v => by
        rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha_eq, hb_eq]⟩
    | inv a _ ha =>
      obtain ⟨a_hat, ha_mem, ha_eq⟩ := ha
      refine ⟨a_hat⁻¹, Δ''.inv_mem ha_mem, fun v => ?_⟩
      have h1 := ha_eq (a⁻¹ v)
      have h2 : a (a⁻¹ v) = v := by
        rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]
      rw [h2] at h1
      have h3 : a_hat⁻¹ (ΦR v) = a_hat⁻¹ (a_hat (ΦR (a⁻¹ v))) := congrArg (⇑a_hat⁻¹) h1
      have h4 : a_hat⁻¹ (a_hat (ΦR (a⁻¹ v))) = ΦR (a⁻¹ v) := by
        rw [← LinearEquiv.mul_apply, inv_mul_cancel, LinearEquiv.coe_one, id_eq]
      rw [h4] at h3; exact h3.symm
  -- Verify `hoverlap`!
  have hoverlap : ∀ x₀ : ℝ × T.LorentzSpatial,
      x₀ ∈ U → ‖x₀.2‖ < x₀.1 →
      Set.Finite {g : Γ_Q | L.coords (T.realExtensionHom Pq Qq hPq hQq g.val.val (L.coords.symm x₀)) ∈ U} := by
    intro x₀ hx₀U hx₀_time
    let v₀ : T.ModelSpace := L.coords.symm x₀
    let w₀ : HatR N := ΦR v₀
    have hw₀_star : w₀ ∈ cs.C_star := hx₀U
    have hw₀_fut : ‖(hatLorentzEquiv N w₀).2‖ < (hatLorentzEquiv N w₀).1 := by
      have hQpos : 0 < Q2R N w₀ w₀ := by
        rw [hΦR_isom, L.form, LinearEquiv.apply_symm_apply]
        have hq : HGM.Lorentz.pairing x₀ x₀ = x₀.1 ^ 2 - ‖x₀.2‖ ^ 2 := by
          simp [HGM.Lorentz.pairing, sq]
        rw [hq]; nlinarith [norm_nonneg x₀.2]
      have hLpos : 0 < (hatLorentzEquiv N w₀).1 ^ 2 - ‖(hatLorentzEquiv N w₀).2‖ ^ 2 := by
        have hq : HGM.Lorentz.pairing (hatLorentzEquiv N w₀) (hatLorentzEquiv N w₀) =
            (hatLorentzEquiv N w₀).1 ^ 2 - ‖(hatLorentzEquiv N w₀).2‖ ^ 2 := by
          simp [HGM.Lorentz.pairing, sq]
        rw [← hq, hatLorentzEquiv_isom]; exact hQpos
      have hw1 : 0 < (hatLorentzEquiv N w₀).1 := cs.C_star_future w₀ hw₀_star
      nlinarith [norm_nonneg (hatLorentzEquiv N w₀).2]
    have hfin_hat : Set.Finite {g_hat : HatR N ≃ₗ[ℝ] HatR N | g_hat ∈ Δ'' ∧ g_hat w₀ ∈ cs.C_star} :=
      cs.normalizer_ext_finite_overlap H hH_fin hH_norm hH_star hH_fut w₀ hw₀_star hw₀_fut
    -- Every `g ∈ S_Γ` maps to a distinct element of `{g_hat | g_hat ∈ Δ'' ∧ g_hat w₀ ∈ cs.C_star}`!
    let S_Γ := {g : Γ_Q | L.coords (T.realExtensionHom Pq Qq hPq hQq g.val.val (L.coords.symm x₀)) ∈ U}
    have hex_hat : ∀ g : S_Γ, ∃ g_hat : HatR N ≃ₗ[ℝ] HatR N,
        (g_hat ∈ Δ'' ∧ g_hat w₀ ∈ cs.C_star) ∧
        ∀ v : T.ModelSpace, ΦR (T.realExtensionHom Pq Qq hPq hQq g.val.val.val v) = g_hat (ΦR v) := by
      intro ⟨g, hg⟩
      obtain ⟨g₀, ⟨g_mod, rfl⟩, hg_eq⟩ := g.property
      have hval_eq : g.val.val = T.rationalModelHom Pq Qq hPq hQq g_mod := by
        exact congrArg Subtype.val hg_eq.symm
      have hext_eq : T.realExtensionHom Pq Qq hPq hQq g.val.val = g_mod.val := by
        rw [hval_eq]; exact T.realExtension_model Pq Qq hPq hQq g_mod
      obtain ⟨g_hat, hg_hat_mem, hg_hat_eq⟩ := hlift_intertwine g_mod.val g_mod.property
      refine ⟨g_hat, ⟨hg_hat_mem, ?_⟩, fun v => by rw [hext_eq]; exact hg_hat_eq v⟩
      change ΦR (L.coords.symm (L.coords (T.realExtensionHom Pq Qq hPq hQq g.val.val v₀))) ∈ cs.C_star at hg
      rw [LinearEquiv.symm_apply_apply, hext_eq, hg_hat_eq] at hg
      exact hg
    choose f_hat hf_mem hf_eq using hex_hat
    have hf_inj : Function.Injective f_hat := by
      intro g₁ g₂ h12
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      apply LinearEquiv.ext; intro a
      apply Subtype.ext
      have h1 := hf_eq g₁ a.val
      have h2 := hf_eq g₂ a.val
      rw [h12] at h1
      have hΦ_eq : ΦR (T.realExtensionHom Pq Qq hPq hQq g₁.val.val.val a.val) =
          ΦR (T.realExtensionHom Pq Qq hPq hQq g₂.val.val.val a.val) := h1.trans h2.symm
      have hM_eq : T.realExtension Pq Qq hPq hQq g₁.val.val.val a.val =
          T.realExtension Pq Qq hPq hQq g₂.val.val.val a.val :=
        hΦR_inj hΦ_eq
      rw [T.realExtension_apply_rational Pq Qq hPq hQq,
        T.realExtension_apply_rational Pq Qq hPq hQq] at hM_eq
      exact hM_eq
    have hS_fin : Finite S_Γ := by
      have hfin_sub : Finite {g_hat : HatR N ≃ₗ[ℝ] HatR N | g_hat ∈ Δ'' ∧ g_hat w₀ ∈ cs.C_star} :=
        Set.Finite.to_subtype hfin_hat
      exact Finite.of_injective (fun g : S_Γ => (⟨f_hat g, hf_mem g⟩ :
        {g_hat : HatR N ≃ₗ[ℝ] HatR N | g_hat ∈ Δ'' ∧ g_hat w₀ ∈ cs.C_star}))
        (fun g₁ g₂ h => hf_inj (congrArg Subtype.val h))
    exact Set.finite_coe_iff.mp hS_fin
  -- Invoke `HGM.Core.CollarThinness.collar_index_eq_zero`!
  have hidx_Q : Γ_Q.index = 0 :=
    HGM.Core.CollarThinness.collar_index_eq_zero (by omega : 1 ≤ T.d - 1)
      (T.integralOrthogonalForm P Q hP hQ) hsymm hnd hdim5
      T.integralStates (T.integralStates_fg Q hQ) (T.integralStates_span Q hQ)
      T.rationalStates.subtype L.coords hcompat hdense_rat
      (T.realExtensionHom Pq Qq hPq hQq)
      (fun g x => T.realExtension_apply_rational Pq Qq hPq hQq g x)
      U hU_open hU_cone uStar_L huStar_mem huStar_L_ne huStar_L_fut huStar_L_null
      Γ_Q hoverlap
  -- Transfer `Γ_Q.index = 0` back to `(T.integralModelHom P Q hP hQ).range.index = 0`!
  have hidx_O : (T.integralModelHom P Q hP hQ).range.index = 0 := by
    have heq := Subgroup.index_map_equiv (T.integralModelHom P Q hP hQ).range eGrp
    exact heq.symm.trans hidx_Q
  have hdenseS : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.SymplecticGeneration.symplecticGroup T.complexOmega :=
    hdense.trans (orthogonalGroup_neg_complexOmega_eq T)
  exact (HGM.CompanionCoordinates.thin_iff_modelThin T P Q hP hQ).mpr
    ((T.modelThin_iff_integral_index_eq_zero P Q hP hQ hdenseS).mpr hidx_O)

/-! ### 4. Corollary 3.4: Star witness criteria for vertical slices and shifted hemispheres -/

/-- Boundary point `(‖y‖^2, y, 1) ∈ HatR N` associated to `y ∈ EuclideanSpace ℝ (Fin N)`. -/
def bdryHat {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) : HatR N :=
  (inner ℝ y y, y, 1)

theorem bdryHat_null {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    Q2R N (bdryHat y) (bdryHat y) = 0 := by
  simp [Q2R_apply, bdryHat]; ring

theorem bdryHat_ne_zero {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) : bdryHat y ≠ 0 := by
  intro h; have := congrArg (fun x : HatR N => x.2.2) h; norm_num [bdryHat] at this

theorem bdryHat_eHatR_nonneg {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    0 ≤ Q2R N (bdryHat y) (eHatR N) := by
  simp only [Q2R_apply, bdryHat, eHatR, inner_zero_right]
  linarith [real_inner_self_nonneg (x := y)]

/-- **Corollary 3.4(i)** (vertical slice `V = ℝ × S × ℝ`):
if `y ∈ S` lies in the closed star `K` (`∀ φ ∈ bounds, |φ y| ≤ 1`) with `‖y‖^2 > 2`, then
scaling `y` slightly toward `0` yields `y' ∈ S` with `‖y'‖^2 > 2` and `∀ φ ∈ bounds, |φ y'| < 1`! -/
theorem star_witness_vertical {N : ℕ} {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK_scale : ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → t < 1 → t • y ∈ interior K)
    {y : EuclideanSpace ℝ (Fin N)} (hyS : y ∈ S) (hyK : y ∈ K) (hy2 : 2 < inner ℝ y y) :
    ∃ y' ∈ S, y' ∈ interior K ∧ 2 < inner ℝ y' y' := by
  -- Pick `t ∈ (0, 1)` close enough to `1` that `t^2 * ‖y‖^2 > 2`!
  have hsq : 2 / inner ℝ y y < 1 := (div_lt_one (by linarith)).mpr hy2
  let t : ℝ := (Real.sqrt (2 / inner ℝ y y) + 1) / 2
  have hsqrt_lt : Real.sqrt (2 / inner ℝ y y) < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hsq
  have ht_nonneg : 0 ≤ t := by
    have := Real.sqrt_nonneg (2 / inner ℝ y y); dsimp [t]; linarith
  have ht_lt1 : t < 1 := by dsimp [t]; linarith
  have ht_gt : Real.sqrt (2 / inner ℝ y y) < t := by dsimp [t]; linarith
  refine ⟨t • y, S.smul_mem t hyS, hK_scale y hyK t ht_nonneg ht_lt1, ?_⟩
  rw [real_inner_smul_left, real_inner_smul_right]
  have htsq : 2 / inner ℝ y y < t ^ 2 := by
    have h1 := pow_lt_pow_left₀ ht_gt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (div_nonneg (by norm_num) (by linarith))] at h1
  have hmul : 2 < t ^ 2 * inner ℝ y y := by
    have hpos : 0 < inner ℝ y y := by linarith
    have := (div_lt_iff₀ hpos).mp htsq; linarith
  nlinarith

/-- **Corollary 3.4(ii)** (shifted hemisphere `V = {(2 t + 2⟨z₀, u⟩, u, t) | u ∈ S}`):
if `y ∈ S ∩ z₀^⊥ ∩ K` with `‖y‖^2 > 2` and `z₀ ∈ S \ {0}`, then perturbing `y` slightly in
the `+z₀` direction and scaling back onto the boundary sphere `‖y''‖^2 - 2⟨z₀, y''⟩ = 2` yields
`y'' ∈ S ∩ interior K` with `‖y''‖^2 > 2` and `‖y''‖^2 = 2 + 2⟨z₀, y''⟩` (so `bdryHat y'' ∈ V`)! -/
theorem star_witness_hemisphere {N : ℕ} {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {z₀ : EuclideanSpace ℝ (Fin N)} (hz₀S : z₀ ∈ S) (hz₀_ne : z₀ ≠ 0)
    {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK_scale : ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → t < 1 → t • y ∈ interior K)
    (hK_int_conv : Convex ℝ (interior K))
    (h0_int : (0 : EuclideanSpace ℝ (Fin N)) ∈ interior K)
    {y : EuclideanSpace ℝ (Fin N)} (hyS : y ∈ S) (hy_ort : inner ℝ z₀ y = 0)
    (hyK : y ∈ K) (hy2 : 2 < inner ℝ y y) :
    ∃ y'' ∈ S, y'' ∈ interior K ∧ 2 < inner ℝ y'' y'' ∧
      inner ℝ y'' y'' = 2 + 2 * inner ℝ z₀ y'' := by
  -- Step 1: Scale `y` slightly into `interior K` retaining `‖y₁‖^2 > 2` and `⟨z₀, y₁⟩ = 0`!
  obtain ⟨y₁, hy₁S, hy₁_int, hy₁_2⟩ := star_witness_vertical hK_scale hyS hyK hy2
  -- Keep `y₁` orthogonal to `z₀` by choosing `t` explicitly.
  have hsq : 2 / inner ℝ y y < 1 := (div_lt_one (by linarith)).mpr hy2
  let t : ℝ := (Real.sqrt (2 / inner ℝ y y) + 1) / 2
  have hsqrt_lt : Real.sqrt (2 / inner ℝ y y) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hsq
  let w : EuclideanSpace ℝ (Fin N) := t • y
  have hwS : w ∈ S := S.smul_mem t hyS
  have hw_int : w ∈ interior K := hK_scale y hyK t (by have := Real.sqrt_nonneg (2 / inner ℝ y y); dsimp [t]; linarith) (by dsimp [t]; linarith)
  have hw_ort : inner ℝ z₀ w = 0 := by simp [w, real_inner_smul_right, hy_ort]
  have hw_2 : 2 < inner ℝ w w := by
    have ht_gt : Real.sqrt (2 / inner ℝ y y) < t := by dsimp [t]; linarith
    have htsq : 2 / inner ℝ y y < t ^ 2 := by
      have h1 := pow_lt_pow_left₀ ht_gt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
      rwa [Real.sq_sqrt (div_nonneg (by norm_num) (by linarith))] at h1
    have hpos : 0 < inner ℝ y y := by linarith
    have hmul : 2 < t ^ 2 * inner ℝ y y := by have := (div_lt_iff₀ hpos).mp htsq; linarith
    change 2 < inner ℝ (t • y) (t • y)
    rw [real_inner_smul_left, real_inner_smul_right]; nlinarith
  -- Step 2: Perturb `w` slightly in the `+z₀` direction to `y' = w + ε • z₀ ∈ interior K` with `F(y') > 2`!
  have hz₀_pos : 0 < inner ℝ z₀ z₀ := real_inner_self_pos.mpr hz₀_ne
  have hopen_int : IsOpen (interior K) := isOpen_interior
  have hcont : Continuous (fun ε : ℝ => w + ε • z₀) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0_mem : (0 : ℝ) ∈ (fun ε : ℝ => w + ε • z₀) ⁻¹' interior K := by simpa using hw_int
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hopen_int.preimage hcont) 0 h0_mem
  let ε : ℝ := min (δ / 2) ((inner ℝ w w - 2) / (4 * inner ℝ z₀ z₀))
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have hε_ball : ε ∈ Metric.ball (0 : ℝ) δ := by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    linarith [min_le_left (δ / 2) ((inner ℝ w w - 2) / (4 * inner ℝ z₀ z₀))]
  let y' : EuclideanSpace ℝ (Fin N) := w + ε • z₀
  have hy'S : y' ∈ S := S.add_mem hwS (S.smul_mem ε hz₀S)
  have hy'_int : y' ∈ interior K := hball hε_ball
  have hc_pos : 0 < inner ℝ z₀ y' := by
    simp only [y', inner_add_right, real_inner_smul_right, hw_ort, zero_add]
    exact mul_pos hε_pos hz₀_pos
  have hFy'_gt : 2 < inner ℝ y' y' - 2 * inner ℝ z₀ y' := by
    have hw_ort' : inner ℝ w z₀ = 0 := by rw [real_inner_comm]; exact hw_ort
    have hcalc : inner ℝ y' y' - 2 * inner ℝ z₀ y' =
        inner ℝ w w + ε ^ 2 * inner ℝ z₀ z₀ - 2 * ε * inner ℝ z₀ z₀ := by
      simp only [y', inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hw_ort, hw_ort']
      ring
    rw [hcalc]
    have hle : ε ≤ (inner ℝ w w - 2) / (4 * inner ℝ z₀ z₀) := min_le_right _ _
    have hmul : 2 * ε * inner ℝ z₀ z₀ ≤ (inner ℝ w w - 2) / 2 := by
      have := (le_div_iff₀ (show (0 : ℝ) < 4 * inner ℝ z₀ z₀ by linarith)).mp hle
      linarith
    nlinarith [sq_nonneg ε]
  -- Step 3: Solve `F(λ • y') = λ^2 ‖y'‖^2 - 2 λ c = 2` for the positive root `λ ∈ (0, 1)`!
  let A : ℝ := inner ℝ y' y'
  let c : ℝ := inner ℝ z₀ y'
  have hA_pos : 0 < A := by linarith
  let lam : ℝ := (c + Real.sqrt (c ^ 2 + 2 * A)) / A
  have hdisc_pos : 0 < c ^ 2 + 2 * A := by nlinarith
  have hlam_pos : 0 < lam := div_pos (by linarith [Real.sqrt_nonneg (c ^ 2 + 2 * A)]) hA_pos
  have hlam_lt1 : lam < 1 := by
    rw [div_lt_one hA_pos]
    have h1 : Real.sqrt (c ^ 2 + 2 * A) < A - c := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    linarith
  have hquad : lam ^ 2 * A - 2 * lam * c = 2 := by
    have hsq2 : Real.sqrt (c ^ 2 + 2 * A) ^ 2 = c ^ 2 + 2 * A := Real.sq_sqrt hdisc_pos.le
    dsimp [lam]
    field_simp [hA_pos.ne']
    nlinarith
  refine ⟨lam • y', S.smul_mem lam hy'S, ?_, ?_, ?_⟩
  · -- Convex combination `(1 - lam) • 0 + lam • y' ∈ interior K`!
    have hcomb := hK_int_conv h0_int hy'_int (show 0 ≤ 1 - lam by linarith) hlam_pos.le (by ring)
    simpa using hcomb
  · rw [real_inner_smul_left, real_inner_smul_right]
    change 2 < lam * (lam * A)
    have : lam * (lam * A) = 2 + 2 * lam * c := by nlinarith
    nlinarith
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    change lam * (lam * A) = 2 + 2 * (lam * c)
    nlinarith

/-! ### 5. Explicit `D_N` Coxeter alcove star and full hyperoctahedral normalizer `B_N` -/

/-- Standard coordinate basis vector `e_i` in `EuclideanSpace ℝ (Fin N)`. -/
def eucBasis {N : ℕ} (i : Fin N) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

@[simp] theorem eucBasis_ofLp {N : ℕ} (i k : Fin N) :
    (eucBasis i).ofLp k = if k = i then 1 else 0 := by
  simp [eucBasis]

theorem inner_eucBasis_left {N : ℕ} (i : Fin N) (u : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (eucBasis i) u = u.ofLp i := by
  rw [PiLp.inner_apply]
  simp [eucBasis]

theorem inner_eucBasis_right {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    inner ℝ u (eucBasis i) = u.ofLp i := by
  rw [real_inner_comm, inner_eucBasis_left]

theorem inner_eucBasis_eucBasis {N : ℕ} (i j : Fin N) :
    inner ℝ (eucBasis i) (eucBasis j) = if i = j then 1 else 0 := by
  rw [inner_eucBasis_left]; simp [eucBasis_ofLp]

/-- Simple Euclidean roots of `D_N` (`N ≥ 3`): `α_0 = e_0 + e_1`, `α_k = e_k - e_{k-1}` (`k ≥ 1`). -/
def DN_simpleRoot {N : ℕ} (hN : 3 ≤ N) (k : Fin N) : EuclideanSpace ℝ (Fin N) :=
  if hk : k.val = 0 then
    eucBasis ⟨0, by omega⟩ + eucBasis ⟨1, by omega⟩
  else
    eucBasis k - eucBasis ⟨k.val - 1, by omega⟩

/-- Highest root of `D_N` (`N ≥ 3`): `θ = e_{N-2} + e_{N-1}`. -/
def DN_highestRoot {N : ℕ} (hN : 3 ≤ N) : EuclideanSpace ℝ (Fin N) :=
  eucBasis ⟨N - 2, by omega⟩ + eucBasis ⟨N - 1, by omega⟩

/-- The `N + 2` hyperbolic Coxeter wall roots of `P(D_N)` in `HatR N`:
- `0 ≤ k < N`: `(0, -α_k, 0)`,
- `k = N`: `(2, θ, 0)` (affine wall `⟨θ, y⟩ = 1`),
- `k = N + 1`: `(-2, 0, 1)` (hemisphere `‖y‖^2 + h^2 = 2`). -/
def DN_wallRoot {N : ℕ} (hN : 3 ≤ N) (idx : Fin (N + 2)) : HatR N :=
  if h1 : idx.val < N then
    (0, -DN_simpleRoot hN ⟨idx.val, h1⟩, 0)
  else if idx.val = N then
    (2, DN_highestRoot hN, 0)
  else
    (-2, 0, 1)

theorem DN_wallRoot_diag {N : ℕ} (hN : 3 ≤ N) (idx : Fin (N + 2)) :
    Q2R N (DN_wallRoot hN idx) (DN_wallRoot hN idx) = -2 := by
  unfold DN_wallRoot
  split_ifs with h1 h2
  · simp only [Q2R_apply, inner_neg_left, inner_neg_right, neg_neg]
    unfold DN_simpleRoot
    split_ifs with hk
    · simp only [inner_add_left, inner_add_right, inner_eucBasis_eucBasis]
      have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      simp [h01, h01.symm]; ring
    · simp only [inner_sub_left, inner_sub_right, inner_eucBasis_eucBasis]
      dsimp only at hk
      have hne : (⟨idx.val, h1⟩ : Fin N) ≠ ⟨idx.val - 1, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      simp [hne, hne.symm]; ring
  · simp only [Q2R_apply, DN_highestRoot, inner_add_left, inner_add_right, inner_eucBasis_eucBasis]
    have hne : (⟨N - 2, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
    simp [hne, hne.symm]; ring
  · simp [Q2R_apply]

theorem DN_wallRoot_off {N : ℕ} (hN : 3 ≤ N) (i j : Fin (N + 2)) (hij : i ≠ j) :
    Q2R N (DN_wallRoot hN i) (DN_wallRoot hN j) = 0 ∨
    Q2R N (DN_wallRoot hN i) (DN_wallRoot hN j) = 1 ∨
    2 ≤ Q2R N (DN_wallRoot hN i) (DN_wallRoot hN j) := by
  have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hsimple_pair : ∀ (a b : Fin N), a ≠ b →
      inner ℝ (DN_simpleRoot hN a) (DN_simpleRoot hN b) = 0 ∨
      inner ℝ (DN_simpleRoot hN a) (DN_simpleRoot hN b) = -1 := by
    intro a b hab
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    unfold DN_simpleRoot
    split_ifs with ha hb
    · omega
    · simp only [inner_add_left, inner_sub_right, inner_eucBasis_eucBasis, Fin.ext_iff]
      by_cases hb1 : b.val = 1
      · simp [hb1]
      · by_cases hb2 : b.val = 2
        · simp [hb2]
        · have h1 : ¬ (0 = b.val) := by omega
          have h2 : ¬ (0 = b.val - 1) := by omega
          have h3 : ¬ (1 = b.val) := by omega
          have h4 : ¬ (1 = b.val - 1) := by omega
          simp [h1, h2, h3, h4]
    · simp only [inner_sub_left, inner_add_right, inner_eucBasis_eucBasis, Fin.ext_iff]
      by_cases ha1 : a.val = 1
      · simp [ha1]
      · by_cases ha2 : a.val = 2
        · simp [ha2]
        · have h1 : ¬ (a.val = 0) := by omega
          have h2 : ¬ (a.val = 1) := by omega
          have h3 : ¬ (a.val - 1 = 0) := by omega
          have h4 : ¬ (a.val - 1 = 1) := by omega
          simp [h1, h2, h3, h4]
    · simp only [inner_sub_left, inner_sub_right, inner_eucBasis_eucBasis, Fin.ext_iff]
      split_ifs <;> first | omega | (left; linarith) | (right; linarith)
  have hhighest_pair : ∀ (a : Fin N),
      inner ℝ (DN_simpleRoot hN a) (DN_highestRoot hN) = 0 ∨
      inner ℝ (DN_simpleRoot hN a) (DN_highestRoot hN) = 1 := by
    intro a
    unfold DN_simpleRoot DN_highestRoot
    split_ifs with ha
    · simp only [inner_add_left, inner_add_right, inner_eucBasis_eucBasis, Fin.ext_iff]
      by_cases h3 : N = 3
      · subst h3; simp
      · have h1 : ¬ (0 = N - 2) := by omega
        have h2 : ¬ (0 = N - 1) := by omega
        have h3' : ¬ (1 = N - 2) := by omega
        have h4 : ¬ (1 = N - 1) := by omega
        simp [h1, h2, h3', h4]
    · simp only [inner_sub_left, inner_add_right, inner_eucBasis_eucBasis, Fin.ext_iff]
      split_ifs <;> first | omega | (left; linarith) | (right; linarith)
  unfold DN_wallRoot
  by_cases hi1 : i.val < N <;> by_cases hj1 : j.val < N
  · simp only [hi1, hj1, ↓reduceDIte, Q2R_apply, inner_neg_left, inner_neg_right, neg_neg]
    have hne : (⟨i.val, hi1⟩ : Fin N) ≠ ⟨j.val, hj1⟩ := by simp [Fin.ext_iff]; omega
    rcases hsimple_pair _ _ hne with h0 | hm1
    · left; linarith
    · right; left; linarith
  · by_cases hj2 : j.val = N
    · simp only [hi1, hj1, ↓reduceDIte]
      simp only [hj2, ↓reduceIte, Q2R_apply, inner_neg_left]
      rcases hhighest_pair ⟨i.val, hi1⟩ with h0 | h1
      · left; linarith
      · right; left; linarith
    · left; simp only [hi1, hj1, ↓reduceDIte]; simp [hj2, Q2R_apply]
  · by_cases hi2 : i.val = N
    · simp only [hi1, hj1, ↓reduceDIte]
      simp only [hi2, ↓reduceIte, Q2R_apply, inner_neg_right]
      rw [real_inner_comm]
      rcases hhighest_pair ⟨j.val, hj1⟩ with h0 | h1
      · left; linarith
      · right; left; linarith
    · left; simp only [hi1, hj1, ↓reduceDIte]; simp [hi2, Q2R_apply]
  · by_cases hi2 : i.val = N <;> by_cases hj2 : j.val = N
    · omega
    · right; left; simp only [hi1, hj1, ↓reduceDIte]; simp [hi2, hj2, Q2R_apply]
    · right; left; simp only [hi1, hj1, ↓reduceDIte]; simp [hi2, hj2, Q2R_apply]
    · omega

/-- Signed permutation linear automorphism of `HatR N` acting on the Euclidean coordinate by
`(π, ε) : Equiv.Perm (Fin N) × (Fin N → Bool)` (`(u')_i = (if ε i then -1 else 1) * u_{π i}`). -/
def signedPermHat {N : ℕ} (π : Equiv.Perm (Fin N)) (ε : Fin N → Bool) : HatR N ≃ₗ[ℝ] HatR N where
  toFun x := (x.1, WithLp.toLp 2 (fun i => (if ε i then (-1 : ℝ) else 1) * x.2.1.ofLp (π i)), x.2.2)
  invFun x := (x.1, WithLp.toLp 2 (fun i => (if ε (π.symm i) then (-1 : ℝ) else 1) * x.2.1.ofLp (π.symm i)), x.2.2)
  left_inv x := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext i; dsimp only
    rw [Equiv.apply_symm_apply]
    cases ε (π.symm i) <;> simp
  right_inv x := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext i; dsimp only
    rw [Equiv.symm_apply_apply]
    cases ε i <;> simp
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext i; simp [mul_add]
  map_smul' a x := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    ext i; simp

theorem signedPermHat_isom {N : ℕ} (π : Equiv.Perm (Fin N)) (ε : Fin N → Bool) (x y : HatR N) :
    Q2R N (signedPermHat π ε x) (signedPermHat π ε y) = Q2R N x y := by
  simp only [Q2R_apply, signedPermHat, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  have hinner : inner ℝ (WithLp.toLp 2 fun i => (if ε i = true then (-1 : ℝ) else 1) * x.2.1.ofLp (π i))
      (WithLp.toLp 2 fun i => (if ε i = true then (-1 : ℝ) else 1) * y.2.1.ofLp (π i)) =
      inner ℝ x.2.1 y.2.1 := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Fintype.sum_equiv π _ _ (fun i => ?_)
    simp only [RCLike.inner_apply, conj_trivial]
    cases ε i <;> simp
  rw [hinner]

theorem signedPermHat_mul {N : ℕ} (π₁ π₂ : Equiv.Perm (Fin N)) (ε₁ ε₂ : Fin N → Bool) :
    signedPermHat π₁ ε₁ * signedPermHat π₂ ε₂ =
      signedPermHat (π₁.trans π₂) (fun i => xor (ε₁ i) (ε₂ (π₁ i))) := by
  apply LinearEquiv.ext; intro x
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ext i
  simp only [LinearEquiv.mul_apply, signedPermHat, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Equiv.trans_apply]
  rcases Bool.eq_false_or_eq_true (ε₁ i) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (ε₂ (π₁ i)) with h2 | h2 <;> simp [h1, h2]

theorem signedPermHat_one {N : ℕ} :
    signedPermHat (1 : Equiv.Perm (Fin N)) (fun _ => false) = 1 := by
  apply LinearEquiv.ext; intro x
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ext i; simp [signedPermHat]

theorem signedPermHat_inv {N : ℕ} (π : Equiv.Perm (Fin N)) (ε : Fin N → Bool) :
    (signedPermHat π ε)⁻¹ = signedPermHat π⁻¹ (fun i => ε (π⁻¹ i)) := by
  apply inv_eq_of_mul_eq_one_left
  rw [signedPermHat_mul]
  have h1 : π⁻¹.trans π = 1 := Equiv.symm_trans_self π
  have h2 : (fun i => xor (ε (π⁻¹ i)) (ε (π⁻¹ i))) = (fun _ => false) := by
    ext i; cases ε (π⁻¹ i) <;> rfl
  rw [h1, h2, signedPermHat_one]

/-- The full finite hyperoctahedral subgroup `B_N ≤ GL(HatR N)` of all signed permutations! -/
def hyperoctGroup (N : ℕ) : Subgroup (HatR N ≃ₗ[ℝ] HatR N) where
  carrier := Set.range (fun p : Equiv.Perm (Fin N) × (Fin N → Bool) => signedPermHat p.1 p.2)
  one_mem' := ⟨(1, fun _ => false), signedPermHat_one⟩
  mul_mem' := by
    rintro _ _ ⟨⟨π₁, ε₁⟩, rfl⟩ ⟨⟨π₂, ε₂⟩, rfl⟩
    exact ⟨⟨π₁.trans π₂, fun i => xor (ε₁ i) (ε₂ (π₁ i))⟩, (signedPermHat_mul π₁ π₂ ε₁ ε₂).symm⟩
  inv_mem' := by
    rintro _ ⟨⟨π, ε⟩, rfl⟩
    exact ⟨⟨π⁻¹, fun i => ε (π⁻¹ i)⟩, (signedPermHat_inv π ε).symm⟩

theorem hyperoctGroup_finite (N : ℕ) : (hyperoctGroup N : Set (HatR N ≃ₗ[ℝ] HatR N)).Finite :=
  Set.finite_range _

theorem hyperoctGroup_preserves_futureTimelike {N : ℕ} {h : HatR N ≃ₗ[ℝ] HatR N}
    (hh : h ∈ hyperoctGroup N) (x : HatR N)
    (hx : ‖(hatLorentzEquiv N x).2‖ < (hatLorentzEquiv N x).1) :
    ‖(hatLorentzEquiv N (h x)).2‖ < (hatLorentzEquiv N (h x)).1 := by
  obtain ⟨⟨π, ε⟩, rfl⟩ := hh
  have hfst : (hatLorentzEquiv N (signedPermHat π ε x)).1 = (hatLorentzEquiv N x).1 := rfl
  have hnorm : ‖(hatLorentzEquiv N (signedPermHat π ε x)).2‖ ^ 2 = ‖(hatLorentzEquiv N x).2‖ ^ 2 := by
    have hq := hatLorentzEquiv_isom (signedPermHat π ε x) (signedPermHat π ε x)
    rw [signedPermHat_isom, ← hatLorentzEquiv_isom] at hq
    simp only [HGM.Lorentz.pairing, real_inner_self_eq_norm_sq, sq, hfst] at hq
    nlinarith
  have hnorm_eq : ‖(hatLorentzEquiv N (signedPermHat π ε x)).2‖ = ‖(hatLorentzEquiv N x).2‖ := by
    nlinarith [norm_nonneg (hatLorentzEquiv N (signedPermHat π ε x)).2,
      norm_nonneg (hatLorentzEquiv N x).2]
  rw [hfst, hnorm_eq]; exact hx

/-- Parity of sign flips in `ε : Fin N → Bool`: `true` iff even number of `true`s. -/
def evenSigns {N : ℕ} (ε : Fin N → Bool) : Prop :=
  Even (Finset.univ.filter (fun i : Fin N => ε i = true)).card

/-- Open cone `C_star(D_N) = {(s, u, t) | t > 0, ∀ i ≠ j, |u_i| + |u_j| < t, s > 2 t}`! -/
def DN_C_star (N : ℕ) : Set (HatR N) :=
  {x | 0 < x.2.2 ∧ (∀ i j : Fin N, i ≠ j → |x.2.1.ofLp i| + |x.2.1.ofLp j| < x.2.2) ∧
    2 * x.2.2 < x.1}

/-- Closed alcove star `K_{D_N} = {y ∈ ℝ^N | ∀ i ≠ j, |y_i| + |y_j| ≤ 1}` (Eq. 3.4). -/
def DN_K (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | ∀ i j : Fin N, i ≠ j → |y.ofLp i| + |y.ofLp j| ≤ 1}

theorem DN_K_scale {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (hy : y ∈ DN_K N)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : t • y ∈ interior (DN_K N) := by
  let U : Set (EuclideanSpace ℝ (Fin N)) :=
    {u | ∀ i j : Fin N, i ≠ j → |u.ofLp i| + |u.ofLp j| < 1}
  have hU_open : IsOpen U := by
    have : U = ⋂ (p : {p : Fin N × Fin N // p.1 ≠ p.2}),
        {u : EuclideanSpace ℝ (Fin N) | |u.ofLp p.1.1| + |u.ofLp p.1.2| < 1} := by
      ext u; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun p => isOpen_lt ?_ continuous_const
    exact ((PiLp.continuous_apply 2 _ p.1.1).abs).add ((PiLp.continuous_apply 2 _ p.1.2).abs)
  have hU_sub : U ⊆ DN_K N := fun u hu i j hij => (hu i j hij).le
  have ht_mem : t • y ∈ U := by
    intro i j hij
    have h1 := hy i j hij
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
    nlinarith
  exact interior_maximal hU_sub hU_open ht_mem

theorem DN_K_interior_eq {N : ℕ} :
    interior (DN_K N) ⊆ {u : EuclideanSpace ℝ (Fin N) | ∀ i j : Fin N, i ≠ j → |u.ofLp i| + |u.ofLp j| < 1} := by
  intro u hu i j hij
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  let s_i : ℝ := if 0 ≤ u.ofLp i then 1 else -1
  let s_j : ℝ := if 0 ≤ u.ofLp j then 1 else -1
  let v : EuclideanSpace ℝ (Fin N) := u + (ε / 4) • (s_i • eucBasis i + s_j • eucBasis j)
  have hv_dist : dist v u < ε := by
    rw [dist_eq_norm, show v - u = (ε / 4) • (s_i • eucBasis i + s_j • eucBasis j) by simp [v],
      norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hnsq : ‖s_i • eucBasis i + s_j • eucBasis j‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_eucBasis_eucBasis, ↓reduceIte, hij, hij.symm]
      have hsi : s_i * s_i = 1 := by dsimp [s_i]; split_ifs <;> norm_num
      have hsj : s_j * s_j = 1 := by dsimp [s_j]; split_ifs <;> norm_num
      linarith
    have hn_le : ‖s_i • eucBasis i + s_j • eucBasis j‖ ≤ 2 := by nlinarith [norm_nonneg (s_i • eucBasis i + s_j • eucBasis j)]
    nlinarith
  have hv_K : v ∈ DN_K N := interior_subset (hball hv_dist)
  have hv_le := hv_K i j hij
  have hvi : |v.ofLp i| = |u.ofLp i| + ε / 4 := by
    have hval : v.ofLp i = u.ofLp i + (ε / 4) * s_i := by
      simp [v, eucBasis_ofLp, hij]
    rw [hval]; dsimp [s_i]; split_ifs with h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_neg (lt_of_not_ge h), abs_of_neg (by linarith)]; ring
  have hvj : |v.ofLp j| = |u.ofLp j| + ε / 4 := by
    have hval : v.ofLp j = u.ofLp j + (ε / 4) * s_j := by
      simp [v, eucBasis_ofLp, hij.symm]
    rw [hval]; dsimp [s_j]; split_ifs with h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_neg (lt_of_not_ge h), abs_of_neg (by linarith)]; ring
  linarith

theorem DN_K_convex (N : ℕ) : Convex ℝ (DN_K N) := by
  intro x hx y hy a b ha hb hab i j hij
  have h1 := hx i j hij
  have h2 := hy i j hij
  have ha1 : |a * x.ofLp i + b * y.ofLp i| ≤ a * |x.ofLp i| + b * |y.ofLp i| := by
    calc |a * x.ofLp i + b * y.ofLp i| ≤ |a * x.ofLp i| + |b * y.ofLp i| := abs_add_le _ _
      _ = a * |x.ofLp i| + b * |y.ofLp i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have ha2 : |a * x.ofLp j + b * y.ofLp j| ≤ a * |x.ofLp j| + b * |y.ofLp j| := by
    calc |a * x.ofLp j + b * y.ofLp j| ≤ |a * x.ofLp j| + |b * y.ofLp j| := abs_add_le _ _
      _ = a * |x.ofLp j| + b * |y.ofLp j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  change |(a • x + b • y).ofLp i| + |(a • x + b • y).ofLp j| ≤ 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith

theorem DN_zero_mem_interior (N : ℕ) : (0 : EuclideanSpace ℝ (Fin N)) ∈ interior (DN_K N) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ DN_K N := by intro i j _; simp
  simpa using DN_K_scale (0 : EuclideanSpace ℝ (Fin N)) h0 0 le_rfl one_pos

theorem bdryHat_mem_DN_C_star {N : ℕ} {y : EuclideanSpace ℝ (Fin N)}
    (hy_int : y ∈ interior (DN_K N)) (hy2 : 2 < inner ℝ y y) :
    bdryHat y ∈ DN_C_star N :=
  ⟨one_pos, DN_K_interior_eq hy_int, by change 2 * 1 < inner ℝ y y; linarith⟩

/-- Helper: reflection in a `D_N` root `(0, -(e_i - e_j), 0)` is the transposition `swap i j`,
and reflection in `(0, -(e_i + e_j), 0)` is `swap i j` followed by flipping signs on `{i, j}`! -/
private theorem rootRefl_sub_eq_swap {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    let r : HatR N := (0, -(eucBasis i - eucBasis j), 0)
    have hr : Q2R N r r = -2 := by
      simp only [Q2R_apply, r, inner_neg_left, inner_neg_right,
        inner_sub_left, inner_sub_right, inner_eucBasis_eucBasis, ↓reduceIte, hij, hij.symm]; ring
    HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) r hr =
      signedPermHat (Equiv.swap i j) (fun _ => false) := by
  intro r hr
  apply LinearEquiv.ext; intro x
  refine Prod.ext (by simp [r, HGM.Core.CoxeterTits.rootReflEquiv_apply, Q2R_apply, signedPermHat])
    (Prod.ext ?_ (by simp [r, HGM.Core.CoxeterTits.rootReflEquiv_apply, Q2R_apply, signedPermHat]))
  ext k
  simp only [HGM.Core.CoxeterTits.rootReflEquiv_apply, signedPermHat, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Q2R_apply, r, inner_neg_right, inner_sub_right,
    inner_eucBasis_right, Bool.false_eq_true, ↓reduceIte, one_mul, Prod.snd_add, Prod.smul_snd]
  by_cases hki : k = i
  · subst hki; simp [hij]; ring
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]; ring
    · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

private theorem rootRefl_add_eq_signedSwap {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    let r : HatR N := (0, -(eucBasis i + eucBasis j), 0)
    have hr : Q2R N r r = -2 := by
      simp only [Q2R_apply, r, inner_neg_left, inner_neg_right,
        inner_add_left, inner_add_right, inner_eucBasis_eucBasis, ↓reduceIte, hij, hij.symm]; ring
    HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) r hr =
      signedPermHat (Equiv.swap i j) (fun k => decide (k = i ∨ k = j)) := by
  intro r hr
  apply LinearEquiv.ext; intro x
  refine Prod.ext (by simp [r, HGM.Core.CoxeterTits.rootReflEquiv_apply, Q2R_apply, signedPermHat])
    (Prod.ext ?_ (by simp [r, HGM.Core.CoxeterTits.rootReflEquiv_apply, Q2R_apply, signedPermHat]))
  ext k
  simp only [HGM.Core.CoxeterTits.rootReflEquiv_apply, signedPermHat, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, Q2R_apply, r, inner_neg_right, inner_add_right,
    inner_eucBasis_right, Prod.snd_add, Prod.smul_snd]
  by_cases hki : k = i
  · subst hki; simp [hij]; ring
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]; ring
    · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Every even-sign-flip signed permutation lies in the `D_N` Coxeter group `Δ(D_N)`! -/
theorem even_signedPermHat_mem_DN_Δ {N : ℕ} (hN : 3 ≤ N)
    (π : Equiv.Perm (Fin N)) (ε : Fin N → Bool) (heven : evenSigns ε) :
    signedPermHat π ε ∈ Subgroup.closure
      (Set.range (fun idx : Fin (N + 2) =>
        HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (DN_wallRoot hN idx) (DN_wallRoot_diag hN idx))) := by
  let Δ := Subgroup.closure
    (Set.range (fun idx : Fin (N + 2) =>
      HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (DN_wallRoot hN idx) (DN_wallRoot_diag hN idx)))
  -- Step 1: Every adjacent swap `swap (k - 1) k` (`1 ≤ k < N`) is a generator of `Δ`!
  have hadj : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkN : k < N),
      signedPermHat (Equiv.swap ⟨k, hkN⟩ ⟨k - 1, by omega⟩) (fun _ => false) ∈ Δ := by
    intro k hk1 hkN
    have hgen : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N)
        (DN_wallRoot hN ⟨k, by omega⟩) (DN_wallRoot_diag hN ⟨k, by omega⟩) ∈ Δ :=
      Subgroup.subset_closure ⟨⟨k, by omega⟩, rfl⟩
    have hroot : DN_wallRoot hN ⟨k, by omega⟩ =
        (0, -(eucBasis ⟨k, hkN⟩ - eucBasis ⟨k - 1, by omega⟩), 0) := by
      simp [DN_wallRoot, DN_simpleRoot, hkN, show k ≠ 0 by omega]
    have heq := rootRefl_sub_eq_swap (⟨k, hkN⟩ : Fin N) ⟨k - 1, by omega⟩
      (by simp [Fin.ext_iff]; omega)
    have htrans : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N)
        (DN_wallRoot hN ⟨k, by omega⟩) (DN_wallRoot_diag hN ⟨k, by omega⟩) =
        signedPermHat (Equiv.swap ⟨k, hkN⟩ ⟨k - 1, by omega⟩) (fun _ => false) := by
      rw [← heq]; apply LinearEquiv.ext; intro x; simp [HGM.Core.CoxeterTits.rootReflEquiv_apply, hroot]
    rwa [← htrans]
  -- Step 2: Every transposition `swap i j` lies in `Δ` (by induction on `j - i`)!
  have hswap_lt : ∀ (d : ℕ) (i j : Fin N), i.val < j.val → j.val - i.val = d →
      signedPermHat (Equiv.swap i j) (fun _ => false) ∈ Δ := by
    intro d
    induction d with
    | zero => intro i j hlt hd; omega
    | succ d ih =>
      intro i j hlt hd
      by_cases hd0 : d = 0
      · have hj1 : 1 ≤ j.val := by omega
        have hi_eq : i = ⟨j.val - 1, by omega⟩ := Fin.ext (show i.val = j.val - 1 by omega)
        rw [hi_eq, Equiv.swap_comm]
        exact hadj j.val hj1 j.isLt
      · let m : Fin N := ⟨j.val - 1, by omega⟩
        have him : i.val < m.val := by change i.val < j.val - 1; omega
        have hm1 : 1 ≤ j.val := by omega
        have h1 : signedPermHat (Equiv.swap i m) (fun _ => false) ∈ Δ :=
          ih i m him (by change j.val - 1 - i.val = d; omega)
        have h2 : signedPermHat (Equiv.swap j m) (fun _ => false) ∈ Δ :=
          hadj j.val hm1 j.isLt
        have him_ne : i ≠ m := fun h => by rw [h] at him; exact lt_irrefl _ him
        have hij_ne : i ≠ j := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
        have hjm_ne : j ≠ m := fun h => by
          have : j.val = j.val - 1 := congrArg Fin.val h; omega
        -- `swap i j = swap j m * swap i m * swap j m`!
        have hconj : Equiv.swap i j = (Equiv.swap j m).trans ((Equiv.swap i m).trans (Equiv.swap j m)) := by
          ext k
          simp only [Equiv.trans_apply]
          by_cases hki : k = i
          · subst hki; simp [Equiv.swap_apply_of_ne_of_ne hij_ne him_ne]
          · by_cases hkj : k = j
            · subst hkj; simp [Equiv.swap_apply_of_ne_of_ne hij_ne him_ne]
            · by_cases hkm : k = m
              · subst hkm
                simp [Equiv.swap_apply_of_ne_of_ne hij_ne.symm hjm_ne,
                  Equiv.swap_apply_of_ne_of_ne him_ne.symm hjm_ne.symm]
              · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_of_ne_of_ne hkj hkm,
                  Equiv.swap_apply_of_ne_of_ne hki hkm]
        have hprod : signedPermHat (Equiv.swap j m) (fun _ => false) *
            (signedPermHat (Equiv.swap i m) (fun _ => false) *
            signedPermHat (Equiv.swap j m) (fun _ => false)) =
            signedPermHat (Equiv.swap i j) (fun _ => false) := by
          rw [signedPermHat_mul, signedPermHat_mul, hconj]; rfl
        rw [← hprod]
        exact Δ.mul_mem h2 (Δ.mul_mem h1 h2)
  have hperm_all : ∀ σ : Equiv.Perm (Fin N), signedPermHat σ (fun _ => false) ∈ Δ := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => rw [signedPermHat_one]; exact Δ.one_mem
    | swap_mul f a b hab ih =>
      have hsw : signedPermHat (Equiv.swap a b) (fun _ => false) ∈ Δ := by
        rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
        · exact hswap_lt _ a b hlt rfl
        · rw [Equiv.swap_comm]; exact hswap_lt _ b a hgt rfl
      have hmul : signedPermHat f (fun _ => false) * signedPermHat (Equiv.swap a b) (fun _ => false) =
          signedPermHat (Equiv.swap a b * f) (fun _ => false) := by
        rw [signedPermHat_mul]; rfl
      rw [← hmul]; exact Δ.mul_mem ih hsw
  -- Step 3: Simultaneous sign flip on `{0, 1}` is `s_{e_0 + e_1} * s_{e_1 - e_0} ∈ Δ`,
  -- hence simultaneous sign flip on ANY pair `{a, b}` (`a ≠ b`) lies in `Δ`!
  have hpair_flip : ∀ (a b : Fin N), a ≠ b →
      signedPermHat 1 (fun k => decide (k = a ∨ k = b)) ∈ Δ := by
    intro a b hab
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    have h01_ne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have h01_add : signedPermHat (Equiv.swap i0 i1)
        (fun k => decide (k = i0 ∨ k = i1)) ∈ Δ := by
      have hgen : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N)
          (DN_wallRoot hN ⟨0, by omega⟩) (DN_wallRoot_diag hN ⟨0, by omega⟩) ∈ Δ :=
        Subgroup.subset_closure ⟨⟨0, by omega⟩, rfl⟩
      have hroot : DN_wallRoot hN ⟨0, by omega⟩ =
          (0, -(eucBasis i0 + eucBasis i1), 0) := by
        simp [DN_wallRoot, DN_simpleRoot, i0, i1, show 0 < N by omega]
      have heq := rootRefl_add_eq_signedSwap i0 i1 h01_ne
      have htrans : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N)
          (DN_wallRoot hN ⟨0, by omega⟩) (DN_wallRoot_diag hN ⟨0, by omega⟩) =
          signedPermHat (Equiv.swap i0 i1)
            (fun k => decide (k = i0 ∨ k = i1)) := by
        rw [← heq]; apply LinearEquiv.ext; intro x
        simp only [HGM.Core.CoxeterTits.rootReflEquiv_apply]; rw [hroot]
      rwa [← htrans]
    have h01_flip : signedPermHat 1 (fun k => decide (k = i0 ∨ k = i1)) ∈ Δ := by
      have hmul : signedPermHat (Equiv.swap i0 i1) (fun k => decide (k = i0 ∨ k = i1)) *
          signedPermHat (Equiv.swap i0 i1) (fun _ => false) =
          signedPermHat 1 (fun k => decide (k = i0 ∨ k = i1)) := by
        rw [signedPermHat_mul]
        congr 1
        · ext k; simp
        · ext k; simp
      rw [← hmul]
      exact Δ.mul_mem h01_add (hperm_all _)
    -- Pick a permutation `τ` sending `a ↦ 0` and `b ↦ 1`!
    let τ₁ : Equiv.Perm (Fin N) := Equiv.swap a i0
    let b' : Fin N := τ₁ b
    have hb'_ne : b' ≠ i0 := by
      intro h; have := τ₁.injective (h.trans (Equiv.swap_apply_left a i0).symm)
      exact hab this.symm
    let τ : Equiv.Perm (Fin N) := Equiv.swap b' i1 * τ₁
    have hτa : τ a = i0 := by
      simp only [τ, Equiv.Perm.mul_apply, τ₁, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hb'_ne.symm h01_ne
    have hτb : τ b = i1 := by simp [τ, b']
    have hconj : signedPermHat τ (fun _ => false) *
        signedPermHat 1 (fun k => decide (k = i0 ∨ k = i1)) *
        signedPermHat τ⁻¹ (fun _ => false) =
        signedPermHat 1 (fun k => decide (k = a ∨ k = b)) := by
      rw [signedPermHat_mul, signedPermHat_mul]
      congr 1
      · ext k; simp
      · ext k
        simp only [Bool.false_xor, Bool.xor_false]
        have : (τ k = i0 ∨ τ k = i1) ↔ (k = a ∨ k = b) := by
          rw [← hτa, ← hτb, τ.injective.eq_iff, τ.injective.eq_iff]
        simp [this]
    rw [← hconj]
    exact Δ.mul_mem (Δ.mul_mem (hperm_all τ) h01_flip) (hperm_all τ⁻¹)
  -- Step 4: Any even-sign-flip `ε` is a product of pairwise sign flips (by strong induction on card)!
  have hsign_even : ∀ (m : ℕ) (η : Fin N → Bool),
      (Finset.univ.filter (fun i : Fin N => η i = true)).card = 2 * m →
      signedPermHat 1 η ∈ Δ := by
    intro m
    induction m with
    | zero =>
      intro η hcard
      have hη : η = fun _ => false := by
        ext i; cases h : η i
        · rfl
        · exfalso
          have hmem : i ∈ Finset.univ.filter (fun j : Fin N => η j = true) := by simp [h]
          have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
      rw [hη, signedPermHat_one]; exact Δ.one_mem
    | succ m ih =>
      intro η hcard
      let S := Finset.univ.filter (fun i : Fin N => η i = true)
      have hScard : S.card = 2 * (m + 1) := hcard
      obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have haT : η a = true := (Finset.mem_filter.mp haS).2
      have hbT : η b = true := (Finset.mem_filter.mp hbS).2
      let η' : Fin N → Bool := fun k => xor (η k) (decide (k = a ∨ k = b))
      have hS'_eq : Finset.univ.filter (fun i : Fin N => η' i = true) = (S.erase a).erase b := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S, η']
        by_cases hka : k = a
        · subst k; simp [haT]
        · by_cases hkb : k = b
          · subst k; simp [hbT]
          · simp [hka, hkb]
      have hcard' : (Finset.univ.filter (fun i : Fin N => η' i = true)).card = 2 * m := by
        rw [hS'_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbS⟩),
          Finset.card_erase_of_mem haS]
        omega
      have hmul : signedPermHat 1 η' * signedPermHat 1 (fun k => decide (k = a ∨ k = b)) =
          signedPermHat 1 η := by
        rw [signedPermHat_mul]
        congr 1
        ext k
        simp only [η', Equiv.Perm.one_apply]
        rcases Bool.eq_false_or_eq_true (η k) with h1 | h1 <;>
          rcases Bool.eq_false_or_eq_true (decide (k = a ∨ k = b)) with h2 | h2 <;> simp [h1, h2]
      rw [← hmul]
      exact Δ.mul_mem (ih η' hcard') (hpair_flip a b hab)
  -- Step 5: Combine `signedPermHat 1 ε * signedPermHat π false = signedPermHat π ε`!
  obtain ⟨m, hm⟩ := heven
  have hε : signedPermHat 1 ε ∈ Δ := hsign_even m ε (by omega)
  have hmul : signedPermHat 1 ε * signedPermHat π (fun _ => false) = signedPermHat π ε := by
    rw [signedPermHat_mul]; congr 1
    ext k; simp
  rw [← hmul]; exact Δ.mul_mem hε (hperm_all π)

open Classical in
/-- Finite family of reflection hyperplanes `u_i ± u_j = 0` (`i ≠ j`) inside `DN_C_star N`. -/
private noncomputable def DN_walls (N : ℕ) : Finset (HatR N →ₗ[ℝ] ℝ) :=
  ((Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).image (fun p =>
    ({ toFun := fun x : HatR N => x.2.1.ofLp p.1 - x.2.1.ofLp p.2
       map_add' := fun x y => by simp; ring
       map_smul' := fun a x => by simp; ring } : HatR N →ₗ[ℝ] ℝ))) ∪
  ((Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).image (fun p =>
    ({ toFun := fun x : HatR N => x.2.1.ofLp p.1 + x.2.1.ofLp p.2
       map_add' := fun x y => by simp; ring
       map_smul' := fun a x => by simp; ring } : HatR N →ₗ[ℝ] ℝ)))

/-- **Explicit `CoxeterStarData N` for the `D_N` alcove star (`N ≥ 3`)**! -/
def DN_coxeterStarData {N : ℕ} (hN : 3 ≤ N) : CoxeterStarData N where
  ι := Fin (N + 2)
  r := DN_wallRoot hN
  r_diag := DN_wallRoot_diag hN
  r_off := DN_wallRoot_off hN
  W0 := {g | ∃ (π : Equiv.Perm (Fin N)) (ε : Fin N → Bool), evenSigns ε ∧ g = signedPermHat π ε}
  W0_finite := by
    refine (hyperoctGroup_finite N).subset ?_
    rintro _ ⟨π, ε, _, rfl⟩; exact ⟨⟨π, ε⟩, rfl⟩
  W0_sub_Δ := by
    rintro _ ⟨π, ε, hev, rfl⟩
    exact even_signedPermHat_mem_DN_Δ hN π ε hev
  C_star := DN_C_star N
  C_star_open := by
    have h1 : IsOpen {x : HatR N | 0 < x.2.2} := isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
    have h2 : IsOpen {x : HatR N | ∀ i j : Fin N, i ≠ j → |x.2.1.ofLp i| + |x.2.1.ofLp j| < x.2.2} := by
      have : {x : HatR N | ∀ i j : Fin N, i ≠ j → |x.2.1.ofLp i| + |x.2.1.ofLp j| < x.2.2} =
          ⋂ (p : {p : Fin N × Fin N // p.1 ≠ p.2}),
            {x : HatR N | |x.2.1.ofLp p.1.1| + |x.2.1.ofLp p.1.2| < x.2.2} := by ext x; simp
      rw [this]
      refine isOpen_iInter_of_finite fun p => isOpen_lt ?_ (continuous_snd.comp continuous_snd)
      exact (((PiLp.continuous_apply 2 _ p.1.1).comp (continuous_fst.comp continuous_snd)).abs).add
        (((PiLp.continuous_apply 2 _ p.1.2).comp (continuous_fst.comp continuous_snd)).abs)
    have h3 : IsOpen {x : HatR N | 2 * x.2.2 < x.1} :=
      isOpen_lt (continuous_const.mul (continuous_snd.comp continuous_snd)) continuous_fst
    exact h1.inter (h2.inter h3)
  C_star_cone := by
    intro c hc x ⟨ht, hbd, hs⟩
    refine ⟨mul_pos hc ht, fun i j hij => ?_, by change 2 * (c * x.2.2) < c * x.1; nlinarith⟩
    have h1 := hbd i j hij
    change |c * x.2.1.ofLp i| + |c * x.2.1.ofLp j| < c * x.2.2
    rw [abs_mul, abs_mul, abs_of_pos hc]; nlinarith
  C_star_future := by
    intro x ⟨ht, _, hs⟩
    change 0 < (x.1 + x.2.2) / 2; linarith
  walls := DN_walls N
  walls_ne_zero := by
    classical
    intro φ hφ
    unfold DN_walls at hφ
    rcases Finset.mem_union.mp hφ with h1 | h2
    · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp h1
      have hne : i ≠ j := (Finset.mem_filter.mp hij).2
      intro h0
      have := LinearMap.congr_fun h0 (0, eucBasis i, 0)
      simp [eucBasis_ofLp, hne.symm] at this
    · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp h2
      have hne : i ≠ j := (Finset.mem_filter.mp hij).2
      intro h0
      have := LinearMap.congr_fun h0 (0, eucBasis i, 0)
      simp [eucBasis_ofLp, hne.symm] at this
  chamber_cover := by
    classical
    intro x ⟨ht, hbd, hs⟩ hwalls
    -- All `|u_i|` are pairwise distinct because `u_i ≠ ±u_j` for `i ≠ j`!
    have hdist : Function.Injective (fun i : Fin N => |x.2.1.ofLp i|) := by
      intro i j hij
      by_contra hne
      rcases abs_eq_abs.mp hij with h1 | h2
      · let φ : HatR N →ₗ[ℝ] ℝ :=
          { toFun := fun z : HatR N => z.2.1.ofLp i - z.2.1.ofLp j
            map_add' := fun z w => by simp; ring
            map_smul' := fun a z => by simp; ring }
        have hmem : φ ∈ DN_walls N := by
          unfold DN_walls
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
        exact hwalls φ hmem (sub_eq_zero.mpr h1)
      · let φ : HatR N →ₗ[ℝ] ℝ :=
          { toFun := fun z : HatR N => z.2.1.ofLp i + z.2.1.ofLp j
            map_add' := fun z w => by simp; ring
            map_smul' := fun a z => by simp; ring }
        have hmem : φ ∈ DN_walls N := by
          unfold DN_walls
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
        exact hwalls φ hmem (by change x.2.1.ofLp i + x.2.1.ofLp j = 0; linarith)
    -- Sort `Fin N` in strictly increasing order of `|u_i|` via `Finset.orderIsoOfFin`!
    let S_vals : Finset ℝ := Finset.univ.image (fun i : Fin N => |x.2.1.ofLp i|)
    have hS_card : S_vals.card = N := by
      rw [Finset.card_image_of_injective _ hdist, Finset.card_univ, Fintype.card_fin]
    let o : Fin N ≃o S_vals := S_vals.orderIsoOfFin hS_card
    let f_val : Fin N → S_vals := fun i => ⟨|x.2.1.ofLp i|, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hf_bij : Function.Bijective f_val := by
      refine ⟨fun i j h => hdist (congrArg Subtype.val h), fun ⟨y, hy⟩ => ?_⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
      exact ⟨i, Subtype.ext hi⟩
    let π : Equiv.Perm (Fin N) := o.toEquiv.trans (Equiv.ofBijective f_val hf_bij).symm
    have hπ_val : ∀ k : Fin N, |x.2.1.ofLp (π k)| = (o k).val := fun k => by
      have h1 : f_val (π k) = o k := (Equiv.ofBijective f_val hf_bij).apply_symm_apply (o k)
      exact congrArg Subtype.val h1
    have hstrict : StrictMono (fun k : Fin N => |x.2.1.ofLp (π k)|) := fun a b hab => by
      dsimp only; rw [hπ_val a, hπ_val b]; exact o.strictMono hab
    -- Choose signs `ε k` for `k ≥ 1` so `w_k = |u_{π k}| > 0`, and `ε 0` to make total count even!
    let ε_tail : Fin N → Bool := fun k => if k.val = 0 then false else decide (x.2.1.ofLp (π k) < 0)
    let odd_tail : Bool := decide (Odd (Finset.univ.filter (fun k : Fin N => ε_tail k = true)).card)
    let ε : Fin N → Bool := fun k => if k.val = 0 then odd_tail else ε_tail k
    have hev : evenSigns ε := by
      unfold evenSigns
      let S_tail := Finset.univ.filter (fun k : Fin N => ε_tail k = true)
      have h0_not : (⟨0, by omega⟩ : Fin N) ∉ S_tail := by simp [S_tail, ε_tail]
      by_cases ho : Odd S_tail.card
      · have hodd_true : odd_tail = true := decide_eq_true ho
        have hS_eq : Finset.univ.filter (fun k : Fin N => ε k = true) =
            insert ⟨0, by omega⟩ S_tail := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            S_tail, ε]
          by_cases hk : k.val = 0
          · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
            rw [hk, hk0]; simp [hodd_true]
          · have hk0 : k ≠ ⟨0, by omega⟩ := fun h => hk (congrArg Fin.val h)
            simp [hk, hk0]
        rw [hS_eq, Finset.card_insert_of_notMem h0_not]
        obtain ⟨m, hm⟩ := ho; exact ⟨m + 1, by omega⟩
      · have hodd_false : odd_tail = false := decide_eq_false ho
        have hS_eq : Finset.univ.filter (fun k : Fin N => ε k = true) = S_tail := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_tail, ε]
          by_cases hk : k.val = 0
          · simp [hk, hodd_false, ε_tail]
          · simp [hk]
        rw [hS_eq]; exact Nat.not_odd_iff_even.mp ho
    refine ⟨signedPermHat π ε, ⟨π, ε, hev, rfl⟩, fun idx => ?_⟩
    -- Evaluate coordinate `w k = (signedPermHat π ε x).2.1.ofLp k`:
    have hw_pos : ∀ k : Fin N, 1 ≤ k.val →
        (signedPermHat π ε x).2.1.ofLp k = |x.2.1.ofLp (π k)| := by
      intro k hk1
      simp only [signedPermHat, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, ε, ε_tail,
        show k.val ≠ 0 by omega, ↓reduceIte]
      by_cases hneg : x.2.1.ofLp (π k) < 0
      · simp [hneg, abs_of_neg hneg]
      · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
    have hw0_abs : |(signedPermHat π ε x).2.1.ofLp ⟨0, by omega⟩| =
        |x.2.1.ofLp (π ⟨0, by omega⟩)| := by
      simp only [signedPermHat, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      cases ε ⟨0, by omega⟩ <;> simp
    unfold DN_wallRoot
    split_ifs with h1 h2
    · -- Simple root `(0, -α_k, 0)`: `Q_2(w, (0, -α_k, 0)) = ⟨w, α_k⟩`!
      simp only [Q2R_apply, inner_neg_right, mul_zero, add_zero, zero_sub]
      unfold DN_simpleRoot
      split_ifs with hk0
      · rw [inner_add_right, inner_eucBasis_right, inner_eucBasis_right, hw_pos ⟨1, by omega⟩ le_rfl]
        have hlt := hstrict (show (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        have hle := neg_le_abs ((signedPermHat π ε x).2.1.ofLp ⟨0, by omega⟩)
        rw [hw0_abs] at hle; linarith
      · dsimp only at hk0
        rw [inner_sub_right, inner_eucBasis_right, inner_eucBasis_right,
          hw_pos ⟨idx.val, h1⟩ (show 1 ≤ (⟨idx.val, h1⟩ : Fin N).val by dsimp; omega)]
        by_cases hk1 : idx.val = 1
        · have hprev : (⟨idx.val - 1, by omega⟩ : Fin N) = ⟨0, by omega⟩ :=
            Fin.ext (show idx.val - 1 = 0 by omega)
          rw [hprev]
          have hlt := hstrict (show (⟨0, by omega⟩ : Fin N) < ⟨idx.val, h1⟩ from Fin.mk_lt_mk.mpr (by omega))
          have hle := le_abs_self ((signedPermHat π ε x).2.1.ofLp ⟨0, by omega⟩)
          rw [hw0_abs] at hle; linarith
        · rw [hw_pos ⟨idx.val - 1, by omega⟩ (show 1 ≤ (⟨idx.val - 1, by omega⟩ : Fin N).val by dsimp; omega)]
          have hlt := hstrict (show (⟨idx.val - 1, by omega⟩ : Fin N) < ⟨idx.val, h1⟩ from Fin.mk_lt_mk.mpr (by omega))
          linarith
    · -- Affine wall `(2, θ, 0)`: `Q_2(w, (2, θ, 0)) = t - (w_{N-2} + w_{N-1}) > 0`!
      simp only [Q2R_apply, DN_highestRoot, inner_add_right, inner_eucBasis_right]
      rw [hw_pos ⟨N - 2, by omega⟩ (show 1 ≤ (⟨N - 2, by omega⟩ : Fin N).val by dsimp; omega),
        hw_pos ⟨N - 1, by omega⟩ (show 1 ≤ (⟨N - 1, by omega⟩ : Fin N).val by dsimp; omega)]
      have hne : π ⟨N - 2, by omega⟩ ≠ π ⟨N - 1, by omega⟩ :=
        π.injective.ne (by simp [Fin.ext_iff]; omega)
      have hlt := hbd _ _ hne
      have hs1 : (signedPermHat π ε x).1 = x.1 := rfl
      have hs2 : (signedPermHat π ε x).2.2 = x.2.2 := rfl
      rw [hs1, hs2]; linarith
    · -- Hemisphere wall `(-2, 0, 1)`: `Q_2(w, (-2, 0, 1)) = (s - 2 t) / 2 > 0`!
      simp only [Q2R_apply, inner_zero_right]
      have hs1 : (signedPermHat π ε x).1 = x.1 := rfl
      have hs2 : (signedPermHat π ε x).2.2 = x.2.2 := rfl
      rw [hs1, hs2]; linarith

/-- Translation `XHatR 1 β` by any Euclidean vector `β`. -/
def transHatR {N : ℕ} (β : EuclideanSpace ℝ (Fin N)) : HatR N ≃ₗ[ℝ] HatR N :=
  XHatR 1 (fun _ _ => rfl) β

theorem transHatR_add {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    transHatR (u + v) = transHatR u * transHatR v := by
  apply LinearEquiv.ext; intro x
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [transHatR, XHatR, LinearEquiv.mul_apply, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, LinearEquiv.coe_one, id_eq, inner_add_left, inner_add_right,
      real_inner_smul_right, real_inner_comm v u]
    ring
  · simp [transHatR, XHatR, smul_add]; abel

theorem transHatR_neg {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    transHatR (-u) = (transHatR u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← transHatR_add, neg_add_cancel]
  apply LinearEquiv.ext; intro x
  refine Prod.ext (by simp [transHatR, XHatR]) (Prod.ext (by simp [transHatR, XHatR]) rfl)

theorem signedPermHat_conj_transHatR {N : ℕ} (π : Equiv.Perm (Fin N)) (ε : Fin N → Bool)
    (u : EuclideanSpace ℝ (Fin N)) :
    signedPermHat π ε * transHatR u * (signedPermHat π ε)⁻¹ =
      transHatR ((signedPermHat π ε (0, u, 0)).2.1) := by
  have hisom : ∀ a b : EuclideanSpace ℝ (Fin N),
      inner ℝ (signedPermHat π ε (0, a, 0)).2.1 (signedPermHat π ε (0, b, 0)).2.1 = inner ℝ a b := by
    intro a b
    have h := signedPermHat_isom π ε (0, a, 0) (0, b, 0)
    simp only [Q2R_apply] at h
    change (0 * 0 + 0 * 0 - 2 * inner ℝ (signedPermHat π ε (0, a, 0)).2.1
      (signedPermHat π ε (0, b, 0)).2.1) / 2 = (0 * 0 + 0 * 0 - 2 * inner ℝ a b) / 2 at h
    linarith
  apply LinearEquiv.ext; intro x
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only [LinearEquiv.mul_apply, transHatR, XHatR, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, LinearEquiv.coe_one, id_eq]
    have h1 : inner ℝ u ((signedPermHat π ε)⁻¹ x).2.1 =
        inner ℝ (signedPermHat π ε (0, u, 0)).2.1 x.2.1 := by
      have h := hisom u ((signedPermHat π ε)⁻¹ x).2.1
      rw [← h]; congr 1
      have h2 : (signedPermHat π ε ((signedPermHat π ε).symm x)).2.1 = x.2.1 :=
        congrArg (fun z : HatR N => z.2.1) ((signedPermHat π ε).apply_symm_apply x)
      exact h2
    have h2 : inner ℝ u u = inner ℝ (signedPermHat π ε (0, u, 0)).2.1
        (signedPermHat π ε (0, u, 0)).2.1 := (hisom u u).symm
    change x.1 + 2 * inner ℝ u ((signedPermHat π ε)⁻¹ x).2.1 + inner ℝ u u * x.2.2 =
      x.1 + 2 * inner ℝ (signedPermHat π ε (0, u, 0)).2.1 x.2.1 +
        inner ℝ (signedPermHat π ε (0, u, 0)).2.1 (signedPermHat π ε (0, u, 0)).2.1 * x.2.2
    rw [h1, h2]
  · change (signedPermHat π ε (0, ((signedPermHat π ε)⁻¹ x).2.1 + x.2.2 • u, 0)).2.1 =
      x.2.1 + x.2.2 • (signedPermHat π ε (0, u, 0)).2.1
    have h1 : ((0 : ℝ), ((signedPermHat π ε)⁻¹ x).2.1 + x.2.2 • u, (0 : ℝ)) =
        ((0 : ℝ), ((signedPermHat π ε)⁻¹ x).2.1, (0 : ℝ)) + x.2.2 • ((0 : ℝ), u, (0 : ℝ)) := by
      refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    rw [h1, map_add, map_smul]
    change (signedPermHat π ε (0, ((signedPermHat π ε)⁻¹ x).2.1, 0)).2.1 +
        x.2.2 • (signedPermHat π ε (0, u, 0)).2.1 = _
    congr 1
    have h2 : (signedPermHat π ε ((signedPermHat π ε).symm x)).2.1 = x.2.1 :=
      congrArg (fun z : HatR N => z.2.1) ((signedPermHat π ε).apply_symm_apply x)
    exact h2

/-- Translation by ANY `D_N` root `±e_i ± e_j` (`i ≠ j`) lies in `(DN_coxeterStarData hN).Δ`! -/
theorem transHatR_DN_root_mem_Δ {N : ℕ} (hN : 3 ≤ N) (i j : Fin N) (hij : i ≠ j)
    (s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    transHatR (s₁ • eucBasis i + s₂ • eucBasis j) ∈ (DN_coxeterStarData hN).Δ := by
  let cs := DN_coxeterStarData hN
  -- Step 1: `transHatR θ = aff_θ * s_θ ∈ Δ` where `θ = e_{N-2} + e_{N-1}`!
  have hθ_trans : transHatR (DN_highestRoot hN) ∈ cs.Δ := by
    let aff := HGM.Core.CoxeterTits.rootReflEquiv (Q2R N)
      (DN_wallRoot hN ⟨N, by omega⟩) (DN_wallRoot_diag hN ⟨N, by omega⟩)
    have haff_mem : aff ∈ cs.Δ := Subgroup.subset_closure ⟨⟨N, by omega⟩, rfl⟩
    let iA : Fin N := ⟨N - 2, by omega⟩
    let iB : Fin N := ⟨N - 1, by omega⟩
    have hAB : iA ≠ iB := by simp [iA, iB, Fin.ext_iff]; omega
    let sθ := signedPermHat (Equiv.swap iA iB) (fun k => decide (k = iA ∨ k = iB))
    have hsθ_mem : sθ ∈ cs.Δ := even_signedPermHat_mem_DN_Δ hN _ _ (by
      unfold evenSigns
      have hfilt : Finset.univ.filter (fun k : Fin N => decide (k = iA ∨ k = iB) = true) = {iA, iB} := by
        ext k; simp
      rw [hfilt, Finset.card_pair hAB]; exact ⟨1, rfl⟩)
    have heq : aff * sθ = transHatR (DN_highestRoot hN) := by
      have hθ_eq : DN_wallRoot hN ⟨N, by omega⟩ = (2, DN_highestRoot hN, 0) := by
        simp [DN_wallRoot]
      have hθ_norm : inner ℝ (DN_highestRoot hN) (DN_highestRoot hN) = 2 := by
        simp only [DN_highestRoot, inner_add_left, inner_add_right, inner_eucBasis_eucBasis,
          ↓reduceIte]
        have hne : (⟨N - 2, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := hAB
        simp [hne, hne.symm]; ring
      have hsθ_inner : ∀ (u : EuclideanSpace ℝ (Fin N)),
          inner ℝ (sθ (0, u, 0)).2.1 (DN_highestRoot hN) = -inner ℝ u (DN_highestRoot hN) := by
        intro u
        simp only [DN_highestRoot, inner_add_right, inner_eucBasis_right, sθ, signedPermHat,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        change (if decide (iA = iA ∨ iA = iB) = true then (-1 : ℝ) else 1) * u.ofLp (Equiv.swap iA iB iA) +
          (if decide (iB = iA ∨ iB = iB) = true then (-1 : ℝ) else 1) * u.ofLp (Equiv.swap iA iB iB) =
          -(u.ofLp iA + u.ofLp iB)
        simp
      apply LinearEquiv.ext; intro x
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (sθ x).1 + Q2R N (sθ x) (DN_wallRoot hN ⟨N, by omega⟩) * (DN_wallRoot hN ⟨N, by omega⟩).1 =
          x.1 + 2 * inner ℝ (DN_highestRoot hN) x.2.1 +
            inner ℝ (DN_highestRoot hN) (DN_highestRoot hN) * x.2.2
        rw [hθ_eq, hθ_norm]
        have h1 : Q2R N (sθ x) (2, DN_highestRoot hN, 0) = x.2.2 + inner ℝ x.2.1 (DN_highestRoot hN) := by
          simp only [Q2R_apply]
          have hs1 : (sθ x).2.2 = x.2.2 := rfl
          have hs2 : inner ℝ (sθ x).2.1 (DN_highestRoot hN) = -inner ℝ x.2.1 (DN_highestRoot hN) :=
            hsθ_inner x.2.1
          rw [hs1, hs2]; ring
        rw [h1, real_inner_comm (DN_highestRoot hN) x.2.1]
        have hsx1 : (sθ x).1 = x.1 := rfl
        rw [hsx1]; ring
      · ext k
        change (sθ x).2.1.ofLp k + Q2R N (sθ x) (DN_wallRoot hN ⟨N, by omega⟩) * (DN_wallRoot hN ⟨N, by omega⟩).2.1.ofLp k =
          x.2.1.ofLp k + x.2.2 * (DN_highestRoot hN).ofLp k
        rw [hθ_eq]
        have h1 : Q2R N (sθ x) (2, DN_highestRoot hN, 0) = x.2.2 + inner ℝ x.2.1 (DN_highestRoot hN) := by
          simp only [Q2R_apply]
          have hs1 : (sθ x).2.2 = x.2.2 := rfl
          have hs2 : inner ℝ (sθ x).2.1 (DN_highestRoot hN) = -inner ℝ x.2.1 (DN_highestRoot hN) :=
            hsθ_inner x.2.1
          rw [hs1, hs2]; ring
        rw [h1]
        have hinner_val : inner ℝ x.2.1 (DN_highestRoot hN) = x.2.1.ofLp iA + x.2.1.ofLp iB := by
          simp only [DN_highestRoot, inner_add_right, inner_eucBasis_right]; rfl
        rw [hinner_val]
        have hθ_ofLp : (DN_highestRoot hN).ofLp k = (if k = iA then 1 else 0) + (if k = iB then 1 else 0) := by
          simp only [DN_highestRoot, PiLp.add_apply, eucBasis_ofLp]; rfl
        change (if decide (k = iA ∨ k = iB) = true then (-1 : ℝ) else 1) * x.2.1.ofLp (Equiv.swap iA iB k) +
          (x.2.2 + (x.2.1.ofLp iA + x.2.1.ofLp iB)) * (DN_highestRoot hN).ofLp k =
          x.2.1.ofLp k + x.2.2 * (DN_highestRoot hN).ofLp k
        rw [hθ_ofLp]
        by_cases hkA : k = iA
        · subst hkA; simp [hAB]; ring
        · by_cases hkB : k = iB
          · subst hkB; simp [hAB.symm]; ring
          · simp [hkA, hkB, Equiv.swap_apply_of_ne_of_ne hkA hkB]
      · simp [aff, sθ, transHatR, XHatR, HGM.Core.CoxeterTits.rootReflEquiv_apply, hθ_eq, signedPermHat]
    rw [← heq]; exact cs.Δ.mul_mem haff_mem hsθ_mem
  -- Step 2: Find an even-sign-flip signed permutation `(π, ε)` mapping `θ = e_{N-2} + e_{N-1}` to `s₁ e_i + s₂ e_j`!
  let iA : Fin N := ⟨N - 2, by omega⟩
  let iB : Fin N := ⟨N - 1, by omega⟩
  have hAB : iA ≠ iB := by simp [iA, iB, Fin.ext_iff]; omega
  -- Construct `π : Equiv.Perm (Fin N)` with `π i = iA`, `π j = iB`!
  let τ₁ : Equiv.Perm (Fin N) := Equiv.swap i iA
  let j' : Fin N := τ₁ j
  have hj'_ne : j' ≠ iA := by
    intro h; have := τ₁.injective (h.trans (Equiv.swap_apply_left i iA).symm); exact hij this.symm
  let π : Equiv.Perm (Fin N) := Equiv.swap j' iB * τ₁
  have hπi : π i = iA := by
    simp only [π, Equiv.Perm.mul_apply, τ₁, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hj'_ne.symm hAB
  have hπj : π j = iB := by simp [π, j']
  -- Since `N ≥ 3`, pick a third coordinate `k₀ ∉ {i, j}` to adjust sign parity to EVEN!
  have hk0_ex : ∃ k₀ : Fin N, k₀ ≠ i ∧ k₀ ≠ j := by
    have hcard : ({i, j} : Finset (Fin N)).card = 2 := Finset.card_pair hij
    have hlt : ({i, j} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
      rw [hcard, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨k₀, by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk₀; exact hk₀⟩
  obtain ⟨k₀, hk0i, hk0j⟩ := hk0_ex
  let b1 : Bool := decide (s₁ = -1)
  let b2 : Bool := decide (s₂ = -1)
  let ε : Fin N → Bool := fun k =>
    if k = i then b1 else if k = j then b2 else if k = k₀ then xor b1 b2 else false
  have hev : evenSigns ε := by
    unfold evenSigns
    have hS : Finset.univ.filter (fun k : Fin N => ε k = true) =
        (if b1 then {i} else ∅) ∪ (if b2 then {j} else ∅) ∪ (if xor b1 b2 then {k₀} else ∅) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ε]
      by_cases hki : k = i
      · subst hki; cases b1 <;> cases b2 <;> simp [hij, hk0i.symm]
      · by_cases hkj : k = j
        · subst hkj; cases b1 <;> cases b2 <;> simp [hij.symm, hk0j.symm]
        · by_cases hkk : k = k₀
          · subst hkk; cases b1 <;> cases b2 <;> simp [hk0i, hk0j]
          · cases b1 <;> cases b2 <;> simp [hki, hkj, hkk]
    rw [hS]
    cases b1 <;> cases b2
    · simp
    · simp [Finset.card_pair hk0j.symm]
    · simp [Finset.card_pair hk0i.symm]
    · simp [Finset.card_pair hij]
  have himg : (signedPermHat π ε (0, DN_highestRoot hN, 0)).2.1 =
      s₁ • eucBasis i + s₂ • eucBasis j := by
    ext k
    simp only [signedPermHat, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      DN_highestRoot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eucBasis_ofLp, ε]
    have hπk_A : π k = iA ↔ k = i := by rw [← hπi, π.injective.eq_iff]
    have hπk_B : π k = iB ↔ k = j := by rw [← hπj, π.injective.eq_iff]
    change (if (if k = i then b1 else if k = j then b2 else if k = k₀ then xor b1 b2 else false) = true
        then (-1 : ℝ) else 1) * ((if π k = iA then 1 else 0) + (if π k = iB then 1 else 0)) =
      s₁ * (if k = i then 1 else 0) + s₂ * (if k = j then 1 else 0)
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, hπi, hij, hAB]
      rcases hs₁ with rfl | rfl <;> norm_num [b1]
    · by_cases hkj : k = j
      · subst hkj
        simp only [hki, ↓reduceIte, hπj, hAB.symm]
        rcases hs₂ with rfl | rfl <;> norm_num [b2]
      · have h1 : ¬ (π k = iA) := fun h => hki (hπk_A.mp h)
        have h2 : ¬ (π k = iB) := fun h => hkj (hπk_B.mp h)
        simp [hki, hkj, h1, h2]
  have hconj := signedPermHat_conj_transHatR π ε (DN_highestRoot hN)
  rw [himg] at hconj
  rw [← hconj]
  have hw := even_signedPermHat_mem_DN_Δ hN π ε hev
  exact cs.Δ.mul_mem (cs.Δ.mul_mem hw hθ_trans) (cs.Δ.inv_mem hw)

/-- The full hyperoctahedral group `B_N` normalizes `(DN_coxeterStarData hN).Δ` and preserves `DN_C_star N`! -/
theorem hyperoctGroup_normalizes_DN_Δ {N : ℕ} (hN : 3 ≤ N)
    {h : HatR N ≃ₗ[ℝ] HatR N} (hh : h ∈ hyperoctGroup N)
    {δ : HatR N ≃ₗ[ℝ] HatR N} (hδ : δ ∈ (DN_coxeterStarData hN).Δ) :
    h * δ * h⁻¹ ∈ (DN_coxeterStarData hN).Δ := by
  obtain ⟨⟨π, ε⟩, rfl⟩ := hh
  let cs := DN_coxeterStarData hN
  induction hδ using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨idx, rfl⟩ := hg
    -- Helper: `signedPermHat π ε * rootRefl r * (signedPermHat π ε)⁻¹ = rootRefl (signedPermHat π ε r)`!
    have hconj_refl : ∀ (r : HatR N) (hr : Q2R N r r = -2),
        signedPermHat π ε * HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) r hr * (signedPermHat π ε)⁻¹ =
          HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (signedPermHat π ε r)
            (by rw [signedPermHat_isom, hr]) := by
      intro r hr; apply LinearEquiv.ext; intro x
      simp only [LinearEquiv.mul_apply, HGM.Core.CoxeterTits.rootReflEquiv_apply, map_add, map_smul]
      have h1 : signedPermHat π ε ((signedPermHat π ε)⁻¹ x) = x := by
        rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq]
      have h2 : Q2R N ((signedPermHat π ε)⁻¹ x) r = Q2R N x (signedPermHat π ε r) := by
        rw [← signedPermHat_isom π ε, h1]
      rw [h1, h2]
    rw [hconj_refl]
    -- Helper: reflection in `(0, -(s1 e_{i'} + s2 e_{j'}), 0)` (`i' ≠ j'`, `s1, s2 ∈ {±1}`) lies in `Δ`!
    have hrefl_root_mem : ∀ (i' j' : Fin N) (hij' : i' ≠ j') (s1 s2 : ℝ)
        (hs1_or : s1 = 1 ∨ s1 = -1) (hs2_or : s2 = 1 ∨ s2 = -1)
        (u : HatR N) (hu : Q2R N u u = -2),
        u = (0, -(s1 • eucBasis i' + s2 • eucBasis j'), 0) →
        HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) u hu ∈ cs.Δ := by
      intro i' j' hij' s1 s2 hs1_or hs2_or u hu hu_eq
      rcases hs1_or with rfl | rfl <;> rcases hs2_or with rfl | rfl
      · have heq : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) u hu =
            signedPermHat (Equiv.swap i' j') (fun k => decide (k = i' ∨ k = j')) := by
          rw [← rootRefl_add_eq_signedSwap i' j' hij']
          apply LinearEquiv.ext; intro x
          simp [HGM.Core.CoxeterTits.rootReflEquiv_apply, hu_eq]
        rw [heq]; exact even_signedPermHat_mem_DN_Δ hN _ _ (by
          unfold evenSigns; have : Finset.univ.filter (fun k : Fin N => decide (k = i' ∨ k = j') = true) = {i', j'} := by ext k; simp
          rw [this, Finset.card_pair hij']; exact ⟨1, rfl⟩)
      · have heq : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) u hu =
            signedPermHat (Equiv.swap i' j') (fun _ => false) := by
          rw [← rootRefl_sub_eq_swap i' j' hij']
          apply LinearEquiv.ext; intro x
          simp [HGM.Core.CoxeterTits.rootReflEquiv_apply, hu_eq, sub_eq_add_neg]
        rw [heq]; exact even_signedPermHat_mem_DN_Δ hN _ _ (by unfold evenSigns; simp)
      · have heq : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) u hu =
            signedPermHat (Equiv.swap j' i') (fun _ => false) := by
          rw [← rootRefl_sub_eq_swap j' i' hij'.symm]
          apply LinearEquiv.ext; intro x
          simp [HGM.Core.CoxeterTits.rootReflEquiv_apply, hu_eq, sub_eq_add_neg, add_comm]
        rw [heq]; exact even_signedPermHat_mem_DN_Δ hN _ _ (by unfold evenSigns; simp)
      · have heq : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) u hu =
            signedPermHat (Equiv.swap i' j') (fun k => decide (k = i' ∨ k = j')) := by
          rw [← rootRefl_add_eq_signedSwap i' j' hij']
          apply LinearEquiv.ext; intro x
          have hneg : u = -((0 : ℝ), -(eucBasis i' + eucBasis j'), (0 : ℝ)) := by
            rw [hu_eq]; refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
            simp; abel
          simp only [HGM.Core.CoxeterTits.rootReflEquiv_apply]
          rw [hneg, map_neg, smul_neg, neg_smul, neg_neg]
        rw [heq]; exact even_signedPermHat_mem_DN_Δ hN _ _ (by
          unfold evenSigns; have : Finset.univ.filter (fun k : Fin N => decide (k = i' ∨ k = j') = true) = {i', j'} := by ext k; simp
          rw [this, Finset.card_pair hij']; exact ⟨1, rfl⟩)
    -- Split into the three generator types: Euclidean simple root, affine root, hemisphere!
    change HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (signedPermHat π ε (DN_wallRoot hN idx)) _ ∈ cs.Δ
    unfold DN_wallRoot
    split_ifs with h1 h2
    · -- Euclidean simple root `(0, -α_k, 0)`!
      let a : Fin N := if h0 : idx.val = 0 then ⟨0, by omega⟩ else ⟨idx.val, h1⟩
      let b : Fin N := if h0 : idx.val = 0 then ⟨1, by omega⟩ else ⟨idx.val - 1, by omega⟩
      have hab : a ≠ b := by
        dsimp [a, b]; split_ifs with h0
        · simp [Fin.ext_iff]
        · simp [Fin.ext_iff]; omega
      let s_b : ℝ := if idx.val = 0 then 1 else -1
      have hα_eq : DN_simpleRoot hN ⟨idx.val, h1⟩ = eucBasis a + s_b • eucBasis b := by
        dsimp [DN_simpleRoot, a, b, s_b]; split_ifs <;> simp [sub_eq_add_neg]
      let i' : Fin N := π⁻¹ a
      let j' : Fin N := π⁻¹ b
      have hij' : i' ≠ j' := π⁻¹.injective.ne hab
      let s1 : ℝ := if ε i' then -1 else 1
      let s2 : ℝ := s_b * (if ε j' then -1 else 1)
      have himg : signedPermHat π ε (0, -DN_simpleRoot hN ⟨idx.val, h1⟩, 0) =
          (0, -(s1 • eucBasis i' + s2 • eucBasis j'), 0) := by
        rw [hα_eq]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        ext k
        simp only [signedPermHat, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eucBasis_ofLp]
        have hka : π k = a ↔ k = i' := by simp [i', Equiv.eq_symm_apply]
        have hkb : π k = b ↔ k = j' := by simp [j', Equiv.eq_symm_apply]
        by_cases h1' : k = i'
        · subst h1'
          have hπi : π i' = a := Equiv.apply_symm_apply π a
          simp [hπi, hab, hij', s1]
        · by_cases h2' : k = j'
          · subst h2'
            have hπj : π j' = b := Equiv.apply_symm_apply π b
            simp [hπj, hab.symm, hij'.symm, s2]
          · have hna : ¬ (π k = a) := fun h => h1' (hka.mp h)
            have hnb : ¬ (π k = b) := fun h => h2' (hkb.mp h)
            simp [h1', h2', hna, hnb]
      have hs1_or : s1 = 1 ∨ s1 = -1 := by dsimp [s1]; cases ε i' <;> simp
      have hs2_or : s2 = 1 ∨ s2 = -1 := by dsimp [s2, s_b]; split_ifs <;> cases ε j' <;> simp
      exact hrefl_root_mem i' j' hij' s1 s2 hs1_or hs2_or _ _ himg
    · -- Affine wall `(2, θ, 0)`: `aff_{h θ} = transHatR (h θ) * s_{h θ} ∈ Δ`!
      let i' : Fin N := π⁻¹ ⟨N - 2, by omega⟩
      let j' : Fin N := π⁻¹ ⟨N - 1, by omega⟩
      have hij' : i' ≠ j' := π⁻¹.injective.ne (by simp [Fin.ext_iff]; omega)
      let s1 : ℝ := if ε i' then -1 else 1
      let s2 : ℝ := if ε j' then -1 else 1
      have hs1_or : s1 = 1 ∨ s1 = -1 := by dsimp [s1]; cases ε i' <;> simp
      have hs2_or : s2 = 1 ∨ s2 = -1 := by dsimp [s2]; cases ε j' <;> simp
      let θ' : EuclideanSpace ℝ (Fin N) := s1 • eucBasis i' + s2 • eucBasis j'
      have himg : signedPermHat π ε (2, DN_highestRoot hN, 0) = (2, θ', 0) := by
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        ext k
        simp only [signedPermHat, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          DN_highestRoot, θ', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eucBasis_ofLp]
        have hka : π k = ⟨N - 2, by omega⟩ ↔ k = i' := by simp [i', Equiv.eq_symm_apply]
        have hkb : π k = ⟨N - 1, by omega⟩ ↔ k = j' := by simp [j', Equiv.eq_symm_apply]
        have hAB : (⟨N - 2, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
        by_cases h1' : k = i'
        · subst h1'
          have hπi : π i' = ⟨N - 2, by omega⟩ := Equiv.apply_symm_apply π _
          simp [hπi, hAB, hij', s1]
        · by_cases h2' : k = j'
          · subst h2'
            have hπj : π j' = ⟨N - 1, by omega⟩ := Equiv.apply_symm_apply π _
            simp [hπj, hAB.symm, hij'.symm, s2]
          · have hna : ¬ (π k = ⟨N - 2, by omega⟩) := fun h => h1' (hka.mp h)
            have hnb : ¬ (π k = ⟨N - 1, by omega⟩) := fun h => h2' (hkb.mp h)
            simp [h1', h2', hna, hnb]
      have hθ'_norm : inner ℝ θ' θ' = 2 := by
        simp only [θ', inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          inner_eucBasis_eucBasis, ↓reduceIte, hij', hij'.symm]
        have h1 : s1 * s1 = 1 := by rcases hs1_or with h | h <;> rw [h] <;> norm_num
        have h2 : s2 * s2 = 1 := by rcases hs2_or with h | h <;> rw [h] <;> norm_num
        linarith
      have hrθ' : Q2R N (0, -θ', 0) (0, -θ', 0) = -2 := by
        simp only [Q2R_apply, inner_neg_left, inner_neg_right, neg_neg, hθ'_norm]; norm_num
      have hsθ'_mem : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (0, -θ', 0) hrθ' ∈ cs.Δ :=
        hrefl_root_mem i' j' hij' s1 s2 hs1_or hs2_or (0, -θ', 0) hrθ' rfl
      have heq_aff : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N)
          (signedPermHat π ε (2, DN_highestRoot hN, 0))
          (by rw [himg]; simp only [Q2R_apply, hθ'_norm]; norm_num) =
          transHatR θ' * HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (0, -θ', 0) hrθ' := by
        apply LinearEquiv.ext; intro x
        rcases x with ⟨s, u, t⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only [LinearEquiv.mul_apply, HGM.Core.CoxeterTits.rootReflEquiv_apply, himg,
            transHatR, XHatR, LinearEquiv.coe_one, id_eq, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, Q2R_apply, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
            smul_eq_mul, inner_add_right, real_inner_smul_right, inner_neg_right,
            hθ'_norm, real_inner_comm u θ']
          ring
        · ext k
          simp only [LinearEquiv.mul_apply, HGM.Core.CoxeterTits.rootReflEquiv_apply, himg,
            transHatR, XHatR, LinearEquiv.coe_one, id_eq, LinearEquiv.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, Q2R_apply, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
            PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, inner_neg_right]
          ring
        · simp [HGM.Core.CoxeterTits.rootReflEquiv_apply, himg, transHatR, XHatR]
      rw [heq_aff]
      exact cs.Δ.mul_mem (transHatR_DN_root_mem_Δ hN i' j' hij' s1 s2 hs1_or hs2_or) hsθ'_mem
    · -- Hemisphere wall `(-2, 0, 1)`: fixed by `signedPermHat π ε`!
      have hfix : signedPermHat π ε (-2, 0, 1) = (-2, 0, 1) := by
        refine Prod.ext rfl (Prod.ext ?_ rfl); ext k; simp [signedPermHat]
      have heq : HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (signedPermHat π ε (-2, 0, 1))
          (by rw [hfix]; simp [Q2R_apply]) =
          HGM.Core.CoxeterTits.rootReflEquiv (Q2R N) (DN_wallRoot hN ⟨N + 1, by omega⟩)
            (DN_wallRoot_diag hN ⟨N + 1, by omega⟩) := by
        apply LinearEquiv.ext; intro x
        simp [HGM.Core.CoxeterTits.rootReflEquiv_apply, hfix, DN_wallRoot]
      rw [heq]; exact Subgroup.subset_closure ⟨⟨N + 1, by omega⟩, rfl⟩
  | one => simp
  | mul a b _ _ ha hb =>
    have : signedPermHat π ε * (a * b) * (signedPermHat π ε)⁻¹ =
        (signedPermHat π ε * a * (signedPermHat π ε)⁻¹) *
        (signedPermHat π ε * b * (signedPermHat π ε)⁻¹) := by group
    rw [this]; exact cs.Δ.mul_mem ha hb
  | inv a _ ha =>
    have : signedPermHat π ε * a⁻¹ * (signedPermHat π ε)⁻¹ =
        (signedPermHat π ε * a * (signedPermHat π ε)⁻¹)⁻¹ := by group
    rw [this]; exact cs.Δ.inv_mem ha

theorem hyperoctGroup_preserves_DN_C_star {N : ℕ} {h : HatR N ≃ₗ[ℝ] HatR N}
    (hh : h ∈ hyperoctGroup N) {x : HatR N} (hx : x ∈ DN_C_star N) :
    h x ∈ DN_C_star N := by
  obtain ⟨⟨π, ε⟩, rfl⟩ := hh
  obtain ⟨ht, hbd, hs⟩ := hx
  refine ⟨ht, fun i j hij => ?_, hs⟩
  have h1 := hbd (π i) (π j) (π.injective.ne hij)
  change |(if ε i then (-1 : ℝ) else 1) * x.2.1.ofLp (π i)| +
    |(if ε j then (-1 : ℝ) else 1) * x.2.1.ofLp (π j)| < x.2.2
  cases ε i <;> cases ε j <;> simpa using h1

/-- `JHatR N` lies in `Δ''(D_N) = ⟨Δ(D_N), B_N, -I⟩` (`J = Z * S_{√2}`)! -/
theorem JHatR_mem_DN_ext {N : ℕ} (hN : 3 ≤ N) :
    JHatR N ∈ Subgroup.closure
      (((DN_coxeterStarData hN).Δ : Set _) ∪ (hyperoctGroup N : Set _) ∪ {LinearEquiv.neg ℝ}) := by
  let Z := signedPermHat (1 : Equiv.Perm (Fin N)) (fun _ => true)
  let S2 := HGM.Core.CoxeterTits.rootReflEquiv (Q2R N)
    (DN_wallRoot hN ⟨N + 1, by omega⟩) (DN_wallRoot_diag hN ⟨N + 1, by omega⟩)
  have hZ : Z ∈ hyperoctGroup N := ⟨⟨1, fun _ => true⟩, rfl⟩
  have hS2 : S2 ∈ (DN_coxeterStarData hN).Δ := Subgroup.subset_closure ⟨⟨N + 1, by omega⟩, rfl⟩
  have hJeq : JHatR N = Z * S2 := by
    have hwall : DN_wallRoot hN ⟨N + 1, by omega⟩ = (-2, 0, 1) := by simp [DN_wallRoot]
    apply LinearEquiv.ext; intro x
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [JHatR, Z, S2, signedPermHat, HGM.Core.CoxeterTits.rootReflEquiv_apply, hwall, Q2R_apply]; ring
    · ext k; simp [JHatR, Z, S2, signedPermHat, HGM.Core.CoxeterTits.rootReflEquiv_apply, hwall, Q2R_apply]
    · simp [JHatR, Z, S2, signedPermHat, HGM.Core.CoxeterTits.rootReflEquiv_apply, hwall, Q2R_apply]; ring
  rw [hJeq]
  exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl (Or.inr hZ)))
    (Subgroup.subset_closure (Or.inl (Or.inl hS2)))

/-! ### 6. Lemma 3.5 (Cube section bound) and ambient dimension criterion (Theorem 3.6(b)) -/

/-- **Lemma 3.5 (`lem:cube-section`)**: for any subspace `T ≤ EuclideanSpace ℝ (Fin N)` of
dimension `d`, there exists `y ∈ T` in the cube `[-1/2, 1/2]^N` with `‖y‖^2 ≥ d / 4`! -/
theorem cube_section_bound {N : ℕ} (T : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    ∃ y ∈ T, (∀ i : Fin N, |y.ofLp i| ≤ 1 / 2) ∧
      (Module.finrank ℝ T : ℝ) / 4 ≤ inner ℝ y y := by
  classical
  let P : Set (EuclideanSpace ℝ (Fin N)) := {y | y ∈ T ∧ ∀ i : Fin N, |y.ofLp i| ≤ 1 / 2}
  let active (y : EuclideanSpace ℝ (Fin N)) : Finset (Fin N) :=
    Finset.univ.filter (fun i : Fin N => |y.ofLp i| = 1 / 2)
  -- Pick `y ∈ P` maximizing `(active y).card` (finite set of natural numbers `≤ N`)!
  let cards : Set ℕ := (fun y : P => (active y.val).card) '' Set.univ
  have hcards_ne : cards.Nonempty := ⟨(active 0).card, ⟨⟨0, T.zero_mem, fun _ => by norm_num⟩, trivial, rfl⟩⟩
  have hcards_bdd : BddAbove cards := ⟨N, by
    rintro _ ⟨⟨y, _⟩, _, rfl⟩
    exact (Finset.card_le_univ _).trans (by simp)⟩
  let M : ℕ := sSup cards
  have hM_mem : M ∈ cards := Nat.sSup_mem hcards_ne hcards_bdd
  obtain ⟨⟨y, hyT, hy_cube⟩, _, hy_card⟩ := hM_mem
  dsimp only at hy_card
  have hmax : ∀ y' ∈ P, (active y').card ≤ (active y).card := fun y' hy' => by
    rw [hy_card]
    exact le_csSup hcards_bdd ⟨⟨y', hy'⟩, trivial, rfl⟩
  -- Claim: `Module.finrank ℝ T ≤ (active y).card`!
  have hdim_le : Module.finrank ℝ T ≤ (active y).card := by
    by_contra hlt; push_neg at hlt
    let π : T →ₗ[ℝ] (active y → ℝ) :=
      { toFun := fun v i => v.val.ofLp i.val
        map_add' := fun u v => by ext i; simp
        map_smul' := fun a v => by ext i; simp }
    have hnot_inj : ¬ Function.Injective π := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_pi_fintype] at hle
      simp only [Module.finrank_self, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_coe] at hle
      omega
    obtain ⟨v, hv_ker, hv_ne⟩ : ∃ v : T, π v = 0 ∧ v ≠ 0 := by
      by_contra! hall
      apply hnot_inj
      rw [injective_iff_map_eq_zero]
      intro v hv
      exact hall v hv
    have hv_val_ne : v.val ≠ 0 := fun h => hv_ne (Subtype.ext h)
    let J : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => v.val.ofLp i ≠ 0)
    have hJ_ne : J.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      apply hv_val_ne; ext i
      by_contra hne
      have hne' : v.val.ofLp i ≠ 0 := by simpa using hne
      have : i ∈ J := by simp [J, hne']
      rw [hE] at this; exact Finset.notMem_empty _ this
    -- For every `i ∈ J`, `i ∉ active y`, so `|y i| < 1 / 2`!
    have hJ_not_act : ∀ i ∈ J, |y.ofLp i| < 1 / 2 := by
      intro i hi
      have hvi : v.val.ofLp i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hnotA : i ∉ active y := fun hA => hvi (congrFun hv_ker ⟨i, hA⟩)
      have hne : |y.ofLp i| ≠ 1 / 2 := fun heq => hnotA (by simp [active, heq])
      exact lt_of_le_of_ne (hy_cube i) hne
    -- Positive step sizes `step i > 0` to hit `±1/2` in direction `v`:
    let step (i : Fin N) : ℝ :=
      if 0 < v.val.ofLp i then (1 / 2 - y.ofLp i) / v.val.ofLp i
      else (-1 / 2 - y.ofLp i) / v.val.ofLp i
    have hstep_pos : ∀ i ∈ J, 0 < step i := by
      intro i hi
      have hlt := hJ_not_act i hi
      have hvi : v.val.ofLp i ≠ 0 := (Finset.mem_filter.mp hi).2
      have ⟨hlo, hhi⟩ := abs_lt.mp hlt
      dsimp [step]; split_ifs with hpos
      · exact div_pos (by linarith) hpos
      · exact div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (not_lt.mp hpos) hvi)
    obtain ⟨i₀, hi₀J, hi₀_min⟩ := Finset.exists_min_image J step hJ_ne
    let t : ℝ := step i₀
    have ht_pos : 0 < t := hstep_pos i₀ hi₀J
    let y' : EuclideanSpace ℝ (Fin N) := y + t • v.val
    have hy'T : y' ∈ T := T.add_mem hyT (T.smul_mem t v.property)
    have hy'_cube : ∀ i : Fin N, |y'.ofLp i| ≤ 1 / 2 := by
      intro i
      by_cases hiJ : i ∈ J
      · have hle : t ≤ step i := hi₀_min i hiJ
        have hvi : v.val.ofLp i ≠ 0 := (Finset.mem_filter.mp hiJ).2
        have ⟨hlo, hhi⟩ := abs_lt.mp (hJ_not_act i hiJ)
        change |y.ofLp i + t * v.val.ofLp i| ≤ 1 / 2
        rw [abs_le]
        dsimp [step] at hle
        split_ifs at hle with hpos
        · have hmul := (le_div_iff₀ hpos).mp hle
          exact ⟨by nlinarith, by linarith⟩
        · have hneg : v.val.ofLp i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hvi
          have hmul := (le_div_iff_of_neg hneg).mp hle
          exact ⟨by linarith, by nlinarith⟩
      · have hvi : v.val.ofLp i = 0 := by
          by_contra hne; exact hiJ (by simp [J, hne])
        change |y.ofLp i + t * v.val.ofLp i| ≤ 1 / 2
        rw [hvi, mul_zero, add_zero]; exact hy_cube i
    have hact_sub : active y ⊆ active y' := by
      intro i hi
      have hvi : v.val.ofLp i = 0 := congrFun hv_ker ⟨i, hi⟩
      have heq : |y.ofLp i| = 1 / 2 := (Finset.mem_filter.mp hi).2
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
      change |y.ofLp i + t * v.val.ofLp i| = 1 / 2
      rw [hvi, mul_zero, add_zero, heq]
    have hi₀_in : i₀ ∈ active y' := by
      have hvi : v.val.ofLp i₀ ≠ 0 := (Finset.mem_filter.mp hi₀J).2
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
      change |y.ofLp i₀ + step i₀ * v.val.ofLp i₀| = 1 / 2
      dsimp [step]; split_ifs
      · rw [div_mul_cancel₀ _ hvi]; norm_num
      · rw [div_mul_cancel₀ _ hvi]; norm_num
    have hi₀_not : i₀ ∉ active y := fun h => (Finset.mem_filter.mp hi₀J).2 (congrFun hv_ker ⟨i₀, h⟩)
    have hstrict : (active y).card < (active y').card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hact_sub, fun heq => hi₀_not (heq ▸ hi₀_in)⟩)
    have := hmax y' ⟨hy'T, hy'_cube⟩
    omega
  -- Sum squares over `active y`: each contributes `(1/2)^2 = 1/4`!
  refine ⟨y, hyT, hy_cube, ?_⟩
  rw [PiLp.inner_apply]
  have hge : ∑ i ∈ active y, (y.ofLp i) ^ 2 ≤ ∑ i : Fin N, inner ℝ (y.ofLp i) (y.ofLp i) := by
    have h1 : ∀ i : Fin N, inner ℝ (y.ofLp i) (y.ofLp i) = (y.ofLp i) ^ 2 := fun i => by
      simp [sq]
    simp_rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  have hsum : ∑ i ∈ active y, (y.ofLp i) ^ 2 = ((active y).card : ℝ) / 4 := by
    have hterm : ∀ i ∈ active y, (y.ofLp i) ^ 2 = 1 / 4 := fun i hi => by
      have h1 : |y.ofLp i| = 1 / 2 := (Finset.mem_filter.mp hi).2
      rw [← sq_abs, h1]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
  have hdim_leR : (Module.finrank ℝ T : ℝ) ≤ ((active y).card : ℝ) := Nat.cast_le.mpr hdim_le
  linarith

/-- **Ambient dimension witness (supporting Theorem 3.6(b))** for `D_N` (both vertical slice and hemisphere!):
if `dim T ≥ 9`, then `T ∩ K_{D_N}` contains a vector `y` with `‖y‖^2 > 2`! -/
theorem ambient_dimension_witness {N : ℕ} (T : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hdim : 9 ≤ Module.finrank ℝ T) :
    ∃ y ∈ T, y ∈ DN_K N ∧ 2 < inner ℝ y y := by
  obtain ⟨y, hyT, hy_cube, hy_norm⟩ := cube_section_bound T
  refine ⟨y, hyT, fun i j _ => by linarith [hy_cube i, hy_cube j], ?_⟩
  have h9 : (9 : ℝ) ≤ (Module.finrank ℝ T : ℝ) := Nat.cast_le.mpr hdim
  linarith

end HGM.Lorentzian

