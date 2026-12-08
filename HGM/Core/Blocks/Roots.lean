import HGM.Core.Blocks.Signs
import HGM.Core.Signature.UnitCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # The actual unit-circle roots of a hyperbolic block

Polynomial factorizations with multiplicity, in terms of normalized red and
blue angle lists.  These supply the explicit spectral data needed by the
signature calculation.
-/

noncomputable section
open Polynomial
open scoped BigOperators

namespace HGM.Blocks

/-- The point of the unit circle at a real angle. -/
def circleRoot (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

@[simp] theorem circleRoot_zero : circleRoot 0 = 1 := by simp [circleRoot]

@[simp] theorem circleRoot_pi : circleRoot Real.pi = -1 := by
  simp [circleRoot, Complex.exp_pi_mul_I]

@[simp] theorem norm_circleRoot (θ : ℝ) : ‖circleRoot θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

/-- Circle angles have unique representatives in the half-open full-turn interval. -/
theorem circleRoot_injective_on : Set.InjOn circleRoot (Set.Ico 0 (2 * Real.pi)) := by
  intro θ hθ φ hφ h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_add, add_zero, mul_one] at him
  norm_num at him
  have hnlo : (-1 : ℝ) < n := by nlinarith [Real.pi_pos, hθ.1, hθ.2, hφ.1, hφ.2]
  have hnhi : (n : ℝ) < 1 := by nlinarith [Real.pi_pos, hθ.1, hθ.2, hφ.1, hφ.2]
  have hnlo' : (-1 : ℤ) < n := by exact_mod_cast hnlo
  have hnhi' : n < 1 := by exact_mod_cast hnhi
  have hnzero : n = 0 := by omega
  simpa [hnzero] using him

theorem circleRoot_add_neg (θ : ℝ) :
    circleRoot θ + circleRoot (-θ) = 2 * (Real.cos θ : ℂ) := by
  unfold circleRoot
  rw [Complex.ofReal_neg, Complex.ofReal_cos, Complex.cos]
  ring

theorem circleRoot_mul_neg (θ : ℝ) : circleRoot θ * circleRoot (-θ) = 1 := by
  unfold circleRoot
  rw [Complex.ofReal_neg, ← Complex.exp_add]
  have harg : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
  rw [harg, Complex.exp_zero]

theorem circleRoot_reflected (θ : ℝ) : circleRoot (2 * Real.pi - θ) = circleRoot (-θ) := by
  unfold circleRoot
  have harg : ((2 * Real.pi - θ : ℝ) : ℂ) * Complex.I =
      2 * (Real.pi : ℂ) * Complex.I + (-(θ : ℂ) * Complex.I) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.ofReal_neg]

/-- The real reciprocal quadratic splits into the two conjugate circle roots. -/
theorem rootQuadratic_map_complex (θ : ℝ) :
    (rootQuadratic θ).map Complex.ofRealHom =
      (X - C (circleRoot θ)) * (X - C (circleRoot (-θ))) := by
  symm
  calc
    (X - C (circleRoot θ)) * (X - C (circleRoot (-θ))) =
        X ^ 2 - C (circleRoot θ + circleRoot (-θ)) * X +
          C (circleRoot θ * circleRoot (-θ)) := by
      simp only [map_add, map_mul]
      ring
    _ = (rootQuadratic θ).map Complex.ofRealHom := by
      rw [circleRoot_add_neg, circleRoot_mul_neg]
      simp [rootQuadratic]

namespace AngleBlock

variable {s : ℕ} (B : HGM.Blocks.AngleBlock s)

@[simp] theorem circleRoot_red_none : circleRoot (B.redAngle none) = 1 := circleRoot_zero

@[simp] theorem circleRoot_red_false (i : Fin s) :
    circleRoot (B.redAngle (some (i, false))) = circleRoot (B.a i) := rfl

@[simp] theorem circleRoot_red_true (i : Fin s) :
    circleRoot (B.redAngle (some (i, true))) = circleRoot (-B.a i) := by
  simp only [redAngle]
  split_ifs with hz
  · simp [hz]
  · exact circleRoot_reflected _

@[simp] theorem circleRoot_blue_none : circleRoot (B.blueAngle none) = -1 := circleRoot_pi

@[simp] theorem circleRoot_blue_false (i : Fin s) :
    circleRoot (B.blueAngle (some (i, false))) = circleRoot (B.b i) := rfl

@[simp] theorem circleRoot_blue_true (i : Fin s) :
    circleRoot (B.blueAngle (some (i, true))) = circleRoot (-B.b i) :=
  circleRoot_reflected _

/-- Exact factorization of the first spectral polynomial into the normalized
red root list. Endpoint multiplicities are retained. -/
theorem f_map_complex : B.f.map Complex.ofRealHom =
    ∏ k : RootIndex s, (X - C (circleRoot (B.redAngle k))) := by
  rw [f, Polynomial.map_mul, Polynomial.map_prod]
  simp_rw [rootQuadratic_map_complex]
  rw [Fintype.prod_option, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, circleRoot_red_none, circleRoot_red_false,
    circleRoot_red_true, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, C_1]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  ring

/-- Exact factorization of the second spectral polynomial into the full blue
root list; the optional `π` endpoint has multiplicity three. -/
theorem g_map_complex : B.g.map Complex.ofRealHom =
    ∏ k : RootIndex s, (X - C (circleRoot (B.blueAngle k))) := by
  rw [g, Polynomial.map_mul, Polynomial.map_prod]
  simp_rw [rootQuadratic_map_complex]
  rw [Fintype.prod_option, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, circleRoot_blue_none, circleRoot_blue_false,
    circleRoot_blue_true, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
    C_neg, C_1, sub_neg_eq_add]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  ring

/-- The sorted red angles give the same polynomial factorization. -/
theorem f_map_complex_sorted : B.f.map Complex.ofRealHom =
    ∏ j : Fin (2 * s + 1), (X - C (circleRoot (B.sortedRedAngle j))) := by
  rw [B.f_map_complex, ← B.redOrderEquiv.prod_comp]
  apply Finset.prod_congr rfl
  intro k _
  simp [sortedRedAngle]

/-- The blue roots reindexed by the same dimension type. -/
theorem g_map_complex_list : B.g.map Complex.ofRealHom =
    ∏ j : Fin (2 * s + 1), (X - C (circleRoot (B.blueListAngle j))) := by
  rw [B.g_map_complex, ← B.redOrderEquiv.prod_comp]
  apply Finset.prod_congr rfl
  intro k _
  simp [blueListAngle]

/-- The two spectral angle lists have no common angle. -/
theorem redAngle_ne_blueAngle (r b : RootIndex s) : B.redAngle r ≠ B.blueAngle b := by
  rcases r with _ | ⟨i, ri⟩
  · exact ne_of_lt (B.blueAngle_pos b)
  · rcases b with _ | ⟨j, bj⟩
    · cases ri
      · exact ne_of_lt (B.a_lt_pi i)
      · simp only [redAngle, blueAngle]
        split_ifs with hz
        · exact ne_of_lt Real.pi_pos
        · exact ne_of_gt (by linarith [B.a_lt_pi i])
    · cases ri <;> cases bj
      · exact B.a_ne_b i j
      · change B.a i ≠ 2 * Real.pi - B.b j
        exact ne_of_lt (by linarith [B.a_lt_pi i, B.b_le_pi j])
      · simp only [redAngle, blueAngle]
        split_ifs with hz
        · exact ne_of_lt (B.b_pos j)
        · exact ne_of_gt (by linarith [B.a_lt_pi i, B.b_le_pi j])
      · simp only [redAngle, blueAngle]
        split_ifs with hz
        · exact ne_of_lt (B.blueAngle_pos (some (j, true)))
        · intro heq
          exact B.a_ne_b i j (by linarith)


/-- No red circle root equals a blue circle root. -/
theorem redRoot_ne_blueRoot (r b : RootIndex s) :
    circleRoot (B.redAngle r) ≠ circleRoot (B.blueAngle b) := by
  intro h
  apply B.redAngle_ne_blueAngle r b
  exact circleRoot_injective_on
    ⟨B.redAngle_nonneg r, B.redAngle_lt_two_pi r⟩
    ⟨(B.blueAngle_pos b).le, B.blueAngle_lt_two_pi b⟩ h

/-- Away from the zero endpoint, the red angle list is simple. -/
theorem redAngle_injective (hf : B.a B.first ≠ 0) : Function.Injective B.redAngle := by
  have hneq : ∀ i, B.a i ≠ 0 := fun i hi => hf ((B.a_eq_zero_iff i).mp hi).2
  have hpos : ∀ i, 0 < B.a i := fun i => lt_of_le_of_ne (B.a_nonneg i) (Ne.symm (hneq i))
  intro x y h
  rcases x with _ | ⟨i, bi⟩ <;> rcases y with _ | ⟨j, bj⟩
  · rfl
  · cases bj <;> simp only [redAngle, if_neg (hneq _)] at h
    · linarith [hpos j]
    · linarith [B.a_lt_pi j, Real.pi_pos]
  · cases bi <;> simp only [redAngle, if_neg (hneq _)] at h
    · linarith [hpos i]
    · linarith [B.a_lt_pi i, Real.pi_pos]
  · cases bi <;> cases bj <;> simp only [redAngle, if_neg (hneq _)] at h
    · have heq := B.a_strictMono.injective h
      simp only [heq]
    · linarith [B.a_lt_pi i, B.a_lt_pi j]
    · linarith [B.a_lt_pi i, B.a_lt_pi j]
    · have heq : i = j := B.a_strictMono.injective (by linarith)
      simp only [heq]

/-- Away from the `π` endpoint, the blue angle list is simple. -/
theorem blueAngle_injective (hf : B.b B.last ≠ Real.pi) : Function.Injective B.blueAngle := by
  have hlt : ∀ i, B.b i < Real.pi := by
    intro i
    exact lt_of_le_of_ne (B.b_le_pi i) (fun hi => hf ((B.b_eq_pi_iff i).mp hi).2)
  intro x y h
  rcases x with _ | ⟨i, bi⟩ <;> rcases y with _ | ⟨j, bj⟩
  · rfl
  · cases bj <;> simp only [blueAngle] at h <;> linarith [hlt j]
  · cases bi <;> simp only [blueAngle] at h <;> linarith [hlt i]
  · cases bi <;> cases bj <;> simp only [blueAngle] at h
    · have heq := B.b_strictMono.injective h
      simp only [heq]
    · linarith [hlt i, hlt j]
    · linarith [hlt i, hlt j]
    · have heq : i = j := B.b_strictMono.injective (by linarith)
      simp only [heq]

theorem redRoot_injective (hf : B.a B.first ≠ 0) :
    Function.Injective (fun r : RootIndex s => circleRoot (B.redAngle r)) := by
  intro r r' h
  apply B.redAngle_injective hf
  exact circleRoot_injective_on
    ⟨B.redAngle_nonneg r, B.redAngle_lt_two_pi r⟩
    ⟨B.redAngle_nonneg r', B.redAngle_lt_two_pi r'⟩ h

theorem blueRoot_injective (hf : B.b B.last ≠ Real.pi) :
    Function.Injective (fun r : RootIndex s => circleRoot (B.blueAngle r)) := by
  intro r r' h
  apply B.blueAngle_injective hf
  exact circleRoot_injective_on
    ⟨(B.blueAngle_pos r).le, B.blueAngle_lt_two_pi r⟩
    ⟨(B.blueAngle_pos r').le, B.blueAngle_lt_two_pi r'⟩ h

/-- All roots of the first spectral polynomial lie on the unit circle. -/
theorem f_root_norm {z : ℂ} (hz : (B.f.map Complex.ofRealHom).IsRoot z) : ‖z‖ = 1 := by
  change (B.f.map Complex.ofRealHom).eval z = 0 at hz
  rw [B.f_map_complex, Polynomial.eval_prod] at hz
  obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hz
  simp only [eval_sub, eval_X, eval_C] at hk
  rw [sub_eq_zero.mp hk]
  exact norm_circleRoot _

/-- All roots of the second spectral polynomial lie on the unit circle. -/
theorem g_root_norm {z : ℂ} (hz : (B.g.map Complex.ofRealHom).IsRoot z) : ‖z‖ = 1 := by
  change (B.g.map Complex.ofRealHom).eval z = 0 at hz
  rw [B.g_map_complex, Polynomial.eval_prod] at hz
  obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hz
  simp only [eval_sub, eval_X, eval_C] at hk
  rw [sub_eq_zero.mp hk]
  exact norm_circleRoot _

theorem p_root_norm {T : HGM.Triple} (hf : T.f = B.f) {z : ℂ}
    (hz : (T.p.poly.map Complex.ofRealHom).IsRoot z) : ‖z‖ = 1 := by
  apply B.f_root_norm
  change (B.f.map Complex.ofRealHom).eval z = 0
  change (T.p.poly.map Complex.ofRealHom).eval z = 0 at hz
  rw [← hf, HGM.Triple.f, Polynomial.map_mul, eval_mul, hz, mul_zero]

theorem q_root_norm {T : HGM.Triple} (hg : T.g = B.g) {z : ℂ}
    (hz : (T.q.poly.map Complex.ofRealHom).IsRoot z) : ‖z‖ = 1 := by
  apply B.g_root_norm
  change (B.g.map Complex.ofRealHom).eval z = 0
  change (T.q.poly.map Complex.ofRealHom).eval z = 0 at hz
  rw [← hg, HGM.Triple.g, Polynomial.map_mul, eval_mul, hz, mul_zero]

end AngleBlock

/-- Hyperbolic blocks have first defects with every root on the unit circle. -/
theorem IsHyperbolicBlock.p_unitCircleRoots {T : HGM.Triple} (h : IsHyperbolicBlock T) :
    HGM.UnitCircle.UnitCircleRoots T.p.poly := by
  obtain ⟨s, B, hd, hf, hg⟩ := h
  intro z hz
  apply B.p_root_norm hf
  simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hz

/-- Hyperbolic blocks have second defects with every root on the unit circle. -/
theorem IsHyperbolicBlock.q_unitCircleRoots {T : HGM.Triple} (h : IsHyperbolicBlock T) :
    HGM.UnitCircle.UnitCircleRoots T.q.poly := by
  obtain ⟨s, B, hd, hf, hg⟩ := h
  intro z hz
  apply B.q_root_norm hg
  simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hz

end HGM.Blocks
