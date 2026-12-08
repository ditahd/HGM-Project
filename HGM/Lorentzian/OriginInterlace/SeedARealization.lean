import HGM.Lorentzian.IntrinsicADE.CompanionADE
import HGM.Lorentzian.OriginInterlace.Basic
import HGM.Lorentzian.Classification.Basic
import HGM.Lorentzian.Classification.ScalarShiftRigidity

/-!
# Proposition 7.6 (`prop:omitted-family`): Forward Realization of the Sporadic Seed A Family

Constructs for EVERY integer `ℓ ≥ 1` and sign `ε ∈ {±1}` (`eps : Bool`) the exact
degree-`(4ℓ + 1)` Lorentzian hypergeometric triple `T` realizing the displayed polynomials
`seedA_f ℓ eps` and `seedA_g ℓ` of Proposition 7.6 via `RationalCore.realization_of_interlacing`
and `Classification.FiniteCoreOrigin.interlacingPair_pureAD`, together with its universal ADE
model, Zariski density, sign inequivalence, and exclusion from Table 1 (`FMSParam`) under
interchange or scalar shift.
-/

noncomputable section

namespace HGM.Lorentzian.SeedARealization

open Polynomial HGM.Lorentzian.Classification HGM.Lorentzian.ClassificationBridge
open HGM.Lorentzian.RationalCore HGM.Lorentzian.McKeeSmyth

/-- The `FiniteCoreOrigin` for sporadic seed `A` with sign `ε` (`eps = true` for `+1`,
`eps = false` for `-1`), dilation `ℓ`, and second surgery `Sminus`. -/
def seedAOrigin (ℓ : ℕ) (eps : Bool) : FiniteCoreOrigin :=
  ⟨.inr .A, !eps, ℓ, .Sminus⟩

private theorem seedAOrigin_dilatedPair (ℓ : ℕ) (eps : Bool) :
    (seedAOrigin ℓ eps).dilatedPair.1 = X ^ (4 * ℓ) - X ^ (2 * ℓ) + 1 ∧
    (seedAOrigin ℓ eps).dilatedPair.2 =
      (X ^ (2 * ℓ) - 1) * (X ^ (2 * ℓ) + C (if eps then (1 : ℤ) else -1) * X ^ ℓ + 1) := by
  have hP0 : (seedPolyPair (.inr .A) (!eps)).1 = X ^ 4 - X ^ 2 + 1 := by
    cases eps <;>
      (change CyclotomicTable.polyOfList [1, 0, -1, 0, 1] = _; simp [CyclotomicTable.polyOfList]; ring)
  have hQ0 : (seedPolyPair (.inr .A) (!eps)).2 =
      (X ^ 2 - 1) * (X ^ 2 + C (if eps then (1 : ℤ) else -1) * X + 1) := by
    cases eps
    · change CyclotomicTable.polyOfList [-1, 1, 0, -1, 1] = _
      simp [CyclotomicTable.polyOfList]; ring
    · change CyclotomicTable.polyOfList [-1, -1, 0, 1, 1] = _
      simp [CyclotomicTable.polyOfList]; ring
  constructor
  · change (seedPolyPair (.inr .A) (!eps)).1.comp (X ^ ℓ) = _
    rw [hP0]
    simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.one_comp, ← pow_mul]
    ring_nf
  · change (seedPolyPair (.inr .A) (!eps)).2.comp (X ^ ℓ) = _
    rw [hQ0]
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.C_comp, Polynomial.one_comp, ← pow_mul]
    ring_nf

private theorem seedAOrigin_interlacing {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (eps : Bool) :
    InterlacingPair (X ^ (4 * ℓ) - X ^ (2 * ℓ) + 1)
      ((X ^ (2 * ℓ) - 1) * (X ^ (2 * ℓ) + C (if eps then (1 : ℤ) else -1) * X ^ ℓ + 1)) := by
  have h0 : 0 < (seedAOrigin ℓ eps).dilation := by change 0 < ℓ; omega
  have h := (seedAOrigin ℓ eps).interlacingPair_pureAD trivial h0 rfl
  rcases seedAOrigin_dilatedPair ℓ eps with ⟨h1, h2⟩
  rwa [h1, h2] at h

private lemma coeff_comp_C_mul_X (p : ℂ[X]) (lam : ℂ) (k : ℕ) :
    (p.comp (C lam * X)).coeff k = lam ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp [Polynomial.add_comp, h₁, h₂, mul_add]
  | monomial m a =>
    simp only [Polynomial.monomial_comp, Polynomial.coeff_C_mul, Polynomial.coeff_monomial]
    rw [mul_pow, ← C_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with hmk h2
    · subst hmk; ring
    · omega
    · omega
    · ring

private lemma seedA_g_scalar_shift_pm_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {Q : ℤ[X]} (hQuc : HGM.UnitCircle.UnitCircleRoots (Q.map (Int.castRingHom ℝ)))
    {lam : ℂ} (hlam : lam ≠ 0)
    (hQ : ((seedA_g ℓ).map (Int.castRingHom ℂ)).comp (C lam * X) =
      C (lam ^ (4 * ℓ + 1)) * Q.map (Int.castRingHom ℂ)) :
    lam = 1 ∨ lam = -1 := by
  have ⟨_, _, hg_tr⟩ := seedA_g_deg_and_trace hℓ
  have hc4l := congrArg (fun p : ℂ[X] => p.coeff (4 * ℓ)) hQ
  dsimp only at hc4l
  rw [coeff_comp_C_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map,
    Int.coe_castRingHom, hg_tr] at hc4l
  simp only [Int.cast_one, mul_one] at hc4l
  have htrace : (1 : ℂ) = lam * ((Q.coeff (4 * ℓ) : ℝ) : ℂ) := by
    have hne : lam ^ (4 * ℓ) ≠ 0 := pow_ne_zero _ hlam
    have hmul : lam ^ (4 * ℓ) * (1 : ℂ) = lam ^ (4 * ℓ) * (lam * ((Q.coeff (4 * ℓ) : ℝ) : ℂ)) := by
      rw [mul_one, ← mul_assoc, ← pow_succ]; simpa only [Complex.ofReal_intCast] using hc4l
    exact mul_left_cancel₀ hne hmul
  have hQtr_ne : (Q.coeff (4 * ℓ) : ℝ) ≠ 0 := by
    intro h0
    rw [h0, Complex.ofReal_zero, mul_zero] at htrace
    exact one_ne_zero htrace
  have hev := congrArg (Polynomial.eval (-lam⁻¹)) hQ
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_neg, mul_inv_cancel₀ hlam, Polynomial.eval_mul, Polynomial.eval_C] at hev
  have hg_neg1 : ((seedA_g ℓ).map (Int.castRingHom ℂ)).eval (-1) = 0 := by
    rw [seedA_g]
    simp [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow]
  rw [hg_neg1] at hev
  have hQeval : (Q.map (Int.castRingHom ℂ)).eval (-lam⁻¹) = 0 := by
    rcases mul_eq_zero.mp hev.symm with hpow | h0
    · exact absurd hpow (pow_ne_zero _ hlam)
    · exact h0
  have hQaeval : Polynomial.aeval (-lam⁻¹) (Q.map (Int.castRingHom ℝ)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := by
      ext; simp
    rw [hcomp, ← Polynomial.eval_map]
    exact hQeval
  have hnorm_inv : ‖-lam⁻¹‖ = 1 := hQuc (-lam⁻¹) hQaeval
  have hnorm : ‖lam‖ = 1 := by
    rw [norm_neg, norm_inv] at hnorm_inv
    exact inv_eq_one.mp hnorm_inv
  exact HGM.Lorentzian.scalar_eq_one_or_neg_one_of_real_trace
    (Q.coeff (4 * ℓ) : ℝ) (1 : ℝ) hQtr_ne lam (by simpa using htrace) hnorm

private lemma seedA_f_unitCircle {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (eps : Bool) :
    HGM.UnitCircle.UnitCircleRoots ((seedA_f ℓ eps).map (Int.castRingHom ℝ)) := by
  intro z hz
  have hmul := congrArg (Polynomial.aeval z) (congrArg (Polynomial.map (Int.castRingHom ℝ)) (seedA_surgery_f ℓ eps))
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, map_mul, map_add, map_sub,
    map_pow, Polynomial.aeval_X, map_one, Polynomial.aeval_C, hz, mul_zero] at hmul
  rcases mul_eq_zero.mp hmul.symm with h1 | h23
  · have hz1 : z = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
    simp [hz1]
  · rcases mul_eq_zero.mp h23 with h2 | h3
    · have hpow : z ^ (2 * ℓ) = 1 := sub_eq_zero.mp h2
      have hnp : ‖z‖ ^ (2 * ℓ) = 1 := by rw [← norm_pow, hpow, norm_one]
      have hpos : 0 < 2 * ℓ := by omega
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hpos.ne').mp hnp
    · let s : ℂ := if eps then 1 else -1
      have hquad : z ^ (2 * ℓ) + s * z ^ ℓ + 1 = 0 := by
        cases eps <;> simpa [s] using h3
      have hcube : z ^ (3 * ℓ) = s := by
        have hprod : (z ^ ℓ - s) * (z ^ (2 * ℓ) + s * z ^ ℓ + 1) = z ^ (3 * ℓ) - s ^ 3 := by
          have h3l : z ^ (3 * ℓ) = z ^ ℓ * z ^ (2 * ℓ) := by rw [← pow_add]; congr 1; omega
          have h2l : z ^ (2 * ℓ) = z ^ ℓ * z ^ ℓ := by rw [← pow_add]; congr 1; omega
          have hs2 : s ^ 2 = 1 := by cases eps <;> simp [s]
          calc (z ^ ℓ - s) * (z ^ (2 * ℓ) + s * z ^ ℓ + 1)
              = z ^ ℓ * z ^ (2 * ℓ) + s * (z ^ ℓ * z ^ ℓ) + z ^ ℓ - s * z ^ (2 * ℓ) - s ^ 2 * z ^ ℓ - s := by ring
            _ = z ^ (3 * ℓ) - s := by rw [h3l, ← h2l, hs2]; ring
            _ = z ^ (3 * ℓ) - s ^ 3 := by
                  have hs3 : s ^ 3 = s := by cases eps <;> norm_num [s]
                  rw [hs3]
        rw [hquad, mul_zero] at hprod
        have hs3 : s ^ 3 = s := by cases eps <;> norm_num [s]
        rw [hs3] at hprod
        exact sub_eq_zero.mp hprod.symm
      have hnp : ‖z‖ ^ (3 * ℓ) = 1 := by
        rw [← norm_pow, hcube]
        cases eps <;> simp [s]
      have hpos : 0 < 3 * ℓ := by omega
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hpos.ne').mp hnp

private lemma poly_comp_neg_X_eq_neg_iff {p q : ℤ[X]} :
    (p.map (Int.castRingHom ℂ)).comp (-X) = -(q.map (Int.castRingHom ℂ)) ↔
      p = -(q.comp (-X)) := by
  have hmap_comp : ∀ r : ℤ[X], (r.map (Int.castRingHom ℂ)).comp (-X) = (r.comp (-X)).map (Int.castRingHom ℂ) := by
    intro r
    rw [Polynomial.map_comp]
    simp
  rw [hmap_comp, ← Polynomial.map_neg]
  constructor
  · intro h
    have hZ : p.comp (-X) = -q := Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective h
    have h2 := congrArg (fun r : ℤ[X] => r.comp (-X)) hZ
    simpa [Polynomial.comp_assoc] using h2
  · intro h
    subst h
    simp [Polynomial.map_neg, Polynomial.comp_assoc]

private lemma seedA_f_ne_neg_g_comp_neg {ℓ : ℕ} (eps : Bool) :
    seedA_f ℓ eps ≠ -((seedA_g ℓ).comp (-X)) := by
  intro heq
  have hmul := seedA_surgery_f ℓ eps
  rw [heq] at hmul
  have hderiv := congrArg (fun p : ℤ[X] => (Polynomial.derivative p).eval 1) hmul
  have hlhs : (Polynomial.derivative ((X + 1 : ℤ[X]) * -((seedA_g ℓ).comp (-X)))).eval 1 = 2 := by
    have hgneg : -((seedA_g ℓ).comp (-X)) = (X - 1 : ℤ[X]) * (X ^ (4 * ℓ) - X ^ (2 * ℓ) + 1) := by
      rw [seedA_g]
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
        Polynomial.X_comp, Polynomial.one_comp]
      have h4 : (-X : ℤ[X]) ^ (4 * ℓ) = X ^ (4 * ℓ) := by
        rw [neg_pow, Even.neg_one_pow ⟨2 * ℓ, by ring⟩, one_mul]
      have h2 : (-X : ℤ[X]) ^ (2 * ℓ) = X ^ (2 * ℓ) := by
        rw [neg_pow, Even.neg_one_pow ⟨ℓ, by ring⟩, one_mul]
      rw [h4, h2]; ring
    rw [hgneg]
    simp [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_pow]
  have hrhs : (Polynomial.derivative ((X - 1 : ℤ[X]) ^ 2 * ((X ^ (2 * ℓ) - 1) *
      (X ^ (2 * ℓ) + C (if eps then (1 : ℤ) else -1) * X ^ ℓ + 1)))).eval 1 = 0 := by
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow]
  dsimp only at hderiv
  rw [hlhs, hrhs] at hderiv
  omega

/-- **Proposition 7.6 (`prop:omitted-family`, complete unconditional theorem)**:
For every `ℓ ≥ 1` and `ε ∈ {±1}` (`eps : Bool`):
1. There exists an integral Lorentzian hypergeometric triple `T` of odd degree `4ℓ + 1` whose
   spectral polynomials `(T.f, T.g)` are literally the displayed polynomials
   `(seedA_f ℓ eps, seedA_g ℓ)`, realized by the second surgery `Sminus` on the `ℓ`-fold dilation
   of sporadic seed `A` together with its universal `D_4^ℓ` ADE model (`UniversalConclusion`).
2. The two signs `eps = true` and `eps = false` are spectrally inequivalent under any scalar shift
   `λ ∈ ℂˣ` and interchange, and neither occurs in Table 1 (`FMSParam.Admissible`) under any
   interchange or scalar shift `λ ∈ ℂˣ`. -/
theorem seed_A_family_realization {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∀ eps : Bool,
      ∃ (T : HGM.Triple)
        (D : InterlacingData (X ^ (4 * ℓ) - X ^ (2 * ℓ) + 1)
          ((X ^ (2 * ℓ) - 1) * (X ^ (2 * ℓ) + C (if eps then (1 : ℤ) else -1) * X ^ ℓ + 1))),
        Odd T.d ∧
        T.d = 4 * ℓ + 1 ∧
        T.f = (seedA_f ℓ eps).map (Int.castRingHom ℝ) ∧
        T.g = (seedA_g ℓ).map (Int.castRingHom ℝ) ∧
        T.Lorentzian ∧
        SurgeryRel (X ^ (4 * ℓ) - X ^ (2 * ℓ) + 1)
          ((X ^ (2 * ℓ) - 1) * (X ^ (2 * ℓ) + C (if eps then (1 : ℤ) else -1) * X ^ ℓ + 1))
          .Sminus T ∧
        ∃ M : Model D (firstCore .Sminus) (seed D (firstCore .Sminus)),
          ADEDecomposition D (firstCore .Sminus) (seed D (firstCore .Sminus)) M.form ∧
          UniversalConclusion M T) ∧
    (∀ (lam : ℂ), lam ≠ 0 →
      (((seedA_f ℓ true).map (Int.castRingHom ℂ)).comp (C lam * X) ≠
          C (lam ^ (4 * ℓ + 1)) * (seedA_f ℓ false).map (Int.castRingHom ℂ) ∨
        ((seedA_g ℓ).map (Int.castRingHom ℂ)).comp (C lam * X) ≠
          C (lam ^ (4 * ℓ + 1)) * (seedA_g ℓ).map (Int.castRingHom ℂ)) ∧
      (((seedA_f ℓ true).map (Int.castRingHom ℂ)).comp (C lam * X) ≠
          C (lam ^ (4 * ℓ + 1)) * (seedA_g ℓ).map (Int.castRingHom ℂ) ∨
        ((seedA_g ℓ).map (Int.castRingHom ℂ)).comp (C lam * X) ≠
          C (lam ^ (4 * ℓ + 1)) * (seedA_f ℓ false).map (Int.castRingHom ℂ))) ∧
    (∀ (eps : Bool) (F : FMSParam), F.Admissible →
      ∀ (lam : ℂ), lam ≠ 0 →
        (((seedA_f ℓ eps).map (Int.castRingHom ℂ)).comp (C lam * X) ≠
            C (lam ^ (4 * ℓ + 1)) * F.fInt.map (Int.castRingHom ℂ) ∨
          ((seedA_g ℓ).map (Int.castRingHom ℂ)).comp (C lam * X) ≠
            C (lam ^ (4 * ℓ + 1)) * F.gInt.map (Int.castRingHom ℂ)) ∧
        (((seedA_f ℓ eps).map (Int.castRingHom ℂ)).comp (C lam * X) ≠
            C (lam ^ (4 * ℓ + 1)) * F.gInt.map (Int.castRingHom ℂ) ∨
          ((seedA_g ℓ).map (Int.castRingHom ℂ)).comp (C lam * X) ≠
            C (lam ^ (4 * ℓ + 1)) * F.fInt.map (Int.castRingHom ℂ))) := by
  have hbase := seed_A_family_classification hℓ
  have hodd_pow : (-1 : ℂ) ^ (4 * ℓ + 1) = -1 := by
    rw [pow_succ, Even.neg_one_pow ⟨2 * ℓ, by ring⟩]; ring
  refine ⟨fun eps => ?_, ?_, ?_⟩
  · have hi := seedAOrigin_interlacing hℓ eps
    obtain ⟨D⟩ := data_of_interlacing hi
    have hDm : D.m = 4 * ℓ := by
      have hdeg := D.hPd
      have hPdeg : (X ^ (4 * ℓ) - X ^ (2 * ℓ) + 1 : ℤ[X]).natDegree = 4 * ℓ := by
        have hlt2 : (X ^ (2 * ℓ) : ℤ[X]).natDegree < (X ^ (4 * ℓ) : ℤ[X]).natDegree := by
          simp; omega
        have hsub : (X ^ (4 * ℓ) - X ^ (2 * ℓ) : ℤ[X]).natDegree = 4 * ℓ := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt2]; simp
        have hlt1 : (1 : ℤ[X]).natDegree < (X ^ (4 * ℓ) - X ^ (2 * ℓ) : ℤ[X]).natDegree := by
          rw [hsub]; simp; omega
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt1, hsub]
      omega
    have hperm : permittedSurgery .Sminus D.m := by
      change Even D.m; rw [hDm]; exact ⟨2 * ℓ, by ring⟩
    have hdeg5 : 5 ≤ surgeryDegree .Sminus D.m := by
      change 5 ≤ D.m + 1; rw [hDm]; omega
    obtain ⟨T, ho, hd, hsurg, M, hade, huniv⟩ :=
      realization_of_interlacing D .Sminus (seed D (firstCore .Sminus))
        (seed_ne_zero D _) (seed_exceptional D _) hperm hdeg5
    have hTd : T.d = 4 * ℓ + 1 := by
      rw [hd]; change D.m + 1 = 4 * ℓ + 1; omega
    -- Extract `T.f = (seedA_f ℓ eps).map ℝ` and `T.g = (seedA_g ℓ).map ℝ` from `SurgeryRel .Sminus`!
    rcases hsurg with ⟨hf_eq, hg_eq⟩
    have hTf : T.f = (seedA_f ℓ eps).map (Int.castRingHom ℝ) := by
      have hsf := congrArg (Polynomial.map (Int.castRingHom ℝ)) (seedA_surgery_f ℓ eps)
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, Polynomial.map_C] at hsf
      have hprod : (X + 1 : ℝ[X]) * T.f = (X + 1) * (seedA_f ℓ eps).map (Int.castRingHom ℝ) := by
        rw [hf_eq]
        simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_one, Polynomial.map_C] using hsf.symm
      have hne : (X + 1 : ℝ[X]) ≠ 0 := by
        intro h0; have := congrArg (Polynomial.eval 0) h0; simp at this
      exact mul_left_cancel₀ hne hprod
    have hTg : T.g = (seedA_g ℓ).map (Int.castRingHom ℝ) := by
      rw [hg_eq, seedA_g]
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one]
    exact ⟨T, D, ho, hTd, hTf, hTg, huniv.lorentzian, ⟨hf_eq, hg_eq⟩, M, hade, huniv⟩
  · intro lam hlam
    constructor
    · -- Direct scalar shift `(f_+, g) ↔ (f_-, g)`
      by_contra hboth
      push_neg at hboth
      rcases hboth with ⟨hf_eq, hg_eq⟩
      have ⟨_, _, hg_tr⟩ := seedA_g_deg_and_trace hℓ
      have hc4l := congrArg (fun p : ℂ[X] => p.coeff (4 * ℓ)) hg_eq
      dsimp only at hc4l
      rw [coeff_comp_C_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_map, Int.coe_castRingHom, hg_tr] at hc4l
      simp only [Int.cast_one, mul_one] at hc4l
      have hlam1 : lam = 1 := by
        have hne : lam ^ (4 * ℓ) ≠ 0 := pow_ne_zero _ hlam
        have hmul : lam ^ (4 * ℓ) * 1 = lam ^ (4 * ℓ) * lam := by
          rw [mul_one, ← pow_succ]; exact hc4l
        exact (mul_left_cancel₀ hne hmul).symm
      subst hlam1
      simp only [map_one, one_mul, one_pow, Polynomial.comp_X] at hf_eq
      exact hbase.2.1.1 (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective hf_eq)
    · -- Interchanged scalar shift `(f_+, g) ↔ (g, f_-)`
      by_contra hboth
      push_neg at hboth
      rcases hboth with ⟨hf_eq, hg_eq⟩
      rcases seedA_g_scalar_shift_pm_one hℓ (seedA_f_unitCircle hℓ false) hlam hg_eq with rfl | rfl
      · simp only [map_one, one_mul, one_pow, Polynomial.comp_X] at hf_eq
        have heqZ : seedA_f ℓ true = seedA_g ℓ :=
          Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective hf_eq
        have h1 := congrArg (Polynomial.eval 1) (seedA_surgery_f ℓ true)
        rw [heqZ, seedA_g] at h1
        simp at h1
      · simp only [hodd_pow, map_neg, map_one, neg_mul, one_mul] at hf_eq
        exact seedA_f_ne_neg_g_comp_neg true (poly_comp_neg_X_eq_neg_iff.mp hf_eq)
  · -- Exclusion from Table 1 (`FMSParam.Admissible`) under arbitrary scalar shift `λ ∈ ℂˣ` and interchange
    intro eps F hF lam hlam
    have hF_excl := hbase.2.2 eps F hF
    have hFuc_f : HGM.UnitCircle.UnitCircleRoots (F.fInt.map (Int.castRingHom ℝ)) := by
      rw [← FMSParam.toTriple_f_eq_map hF]
      exact (FMSParam.toTriple hF).f_unitCircle (FMSParam.toTriple_unitCircle hF)
    have hFuc_g : HGM.UnitCircle.UnitCircleRoots (F.gInt.map (Int.castRingHom ℝ)) := by
      rw [← FMSParam.toTriple_g_eq_map hF]
      exact (FMSParam.toTriple hF).g_unitCircle (FMSParam.toTriple_unitCircle hF)
    constructor
    · by_contra hboth
      push_neg at hboth
      rcases hboth with ⟨hf_eq, hg_eq⟩
      rcases seedA_g_scalar_shift_pm_one hℓ hFuc_g hlam hg_eq with rfl | rfl
      · simp only [map_one, one_mul, one_pow, Polynomial.comp_X] at hf_eq hg_eq
        exact hF_excl.1 (Prod.ext
          (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective hf_eq)
          (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective hg_eq))
      · simp only [hodd_pow, map_neg, map_one, neg_mul, one_mul] at hf_eq hg_eq
        exact hF_excl.2.2.1 (Prod.ext
          (poly_comp_neg_X_eq_neg_iff.mp hf_eq)
          (poly_comp_neg_X_eq_neg_iff.mp hg_eq))
    · by_contra hboth
      push_neg at hboth
      rcases hboth with ⟨hf_eq, hg_eq⟩
      rcases seedA_g_scalar_shift_pm_one hℓ hFuc_f hlam hg_eq with rfl | rfl
      · simp only [map_one, one_mul, one_pow, Polynomial.comp_X] at hf_eq hg_eq
        exact hF_excl.2.1 (Prod.ext
          (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective hf_eq)
          (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective hg_eq))
      · simp only [hodd_pow, map_neg, map_one, neg_mul, one_mul] at hf_eq hg_eq
        exact hF_excl.2.2.2 (Prod.ext
          (poly_comp_neg_X_eq_neg_iff.mp hf_eq)
          (poly_comp_neg_X_eq_neg_iff.mp hg_eq))

end HGM.Lorentzian.SeedARealization
