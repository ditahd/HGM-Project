import HGM.Monoid.Products.RawLift
import HGM.Monoid.Triples.ProductExamples

/-!
# A nonclosed cone and its lift for (1, Φ₄, 2)

Take the cone consisting of zero and ax + b(x − 1) with a > 0 and b ≥ 0.
Its lift excludes x² − x. Both the closure of the
lift and the lift of the closure include it.
-/

noncomputable section

open Polynomial HGM HGM.ProductExamples HGM.Monoid.PolynomialModelBridge
  HGM.Monoid.ConeSupplements

namespace HGM.Monoid.NonclosedLiftExample

private abbrev S := base4.spectralPair.polySystem
private abbrev V := Polynomial.degreeLT ℝ base4.d
private def x : V := S.e
private def y : V := S.X x

private theorem evenT : Even base4.d := ⟨1, rfl⟩
private theorem antiperiod : S.X.toLinearMap ^ 2 = -LinearMap.id := by
  apply LinearMap.ext
  intro v
  change S.X (S.X v) = -v
  apply base4.polyToModel.injective
  change base4.polyToModel (base4.spectralPair.polyXMap (base4.spectralPair.polyXMap v)) = _
  rw [base4.polyToModel_X, base4.polyToModel_X, map_neg]
  exact DFunLike.congr_fun base4System.antiperiod (base4.polyToModel v)

private theorem X_y : S.X y = -x := DFunLike.congr_fun antiperiod x
private theorem E_x : S.E x = x := by
  have hn : S.ν = 1 := evenT.neg_one_pow
  simp only [x, S.E_e, hn, one_smul]

private theorem E_y : S.E y = -y := by
  have h := S.reverse x
  rw [E_x] at h
  change S.E y = _ at h
  rw [h]
  apply S.X.injective
  rw [LinearEquiv.apply_symm_apply, map_neg, X_y, neg_neg]

private theorem half_poly : (2 : ℝ[X]) * C (2⁻¹ : ℝ) = 1 := by
  rw [← map_ofNat C 2, ← map_mul]
  norm_num

private theorem g_eval_one : base4.g.eval 1 = 2 := by norm_num [base4_g, phi4]
private theorem x_val : (x : ℝ[X]) = X := by
  change (base4.spectralPair.poly_e : ℝ[X]) = _
  rw [SpectralPair.poly_e_val, Triple.spectralPair_g, Triple.spectralPair_f,
    g_eval_one, base4_f, base4_g, phi4]
  linear_combination X * half_poly

private theorem y_val : (y : ℝ[X]) = 1 := by
  change (base4.spectralPair.polyXMap x : ℝ[X]) = _
  rw [SpectralPair.polyXMap_val, Triple.spectralPair_g, x_val, base4_g, phi4,
      show base4.d - 1 = 1 from rfl]
  norm_num
  ring

/-- The coordinates ax + b(x − 1). -/
private def q (a b : ℝ) : V := (a + b) • x - b • y
private theorem c_x : S.c x = 1 := S.c_e
private theorem c_y : S.c y = 1 := by simp [S, y_val]
private theorem phi_x : S.φ x = 0 := by
  change base4.spectralPair.polySystem.φ x = _
  rw [SpectralPair.polySystem_φ_apply, x_val]
  simp

private theorem phi_y : S.φ y = -2 := by
  change base4.spectralPair.polySystem.φ y = _
  rw [SpectralPair.polySystem_φ_apply, y_val, Triple.spectralPair_g, g_eval_one]
  simp

private theorem c_q (a b : ℝ) : S.c (q a b) = a := by
  simp only [q, map_sub, map_smul, c_x, c_y, smul_eq_mul]; ring

private theorem phi_q (a b : ℝ) : S.φ (q a b) = 2 * b := by
  simp only [q, map_sub, map_smul, phi_x, phi_y, smul_eq_mul]; ring

private theorem X_x : S.X x = y := rfl
private theorem U_x : S.U x = x := by rw [S.U_apply, phi_x, zero_smul, add_zero]
private theorem U_y : S.U y = y + (-2 : ℝ) • x := by rw [S.U_apply, phi_y]; rfl
private theorem shift_return (a b : ℝ) : -S.U (S.X (q a b)) = q a (a + b) := by
  simp only [q, map_sub, map_smul, map_neg, X_x, X_y, U_x, U_y]
  module

private theorem reverse_return (a b : ℝ) : -S.U (S.X (S.E (q a b))) = q (a + 2 * b) (a + b) := by
  simp only [q, map_sub, map_smul, map_neg, E_x, E_y, X_x, X_y, U_x, U_y]
  module

private def K : PointedCone ℝ V where
  carrier := {v | v = 0 ∨ ∃ a b, 0 < a ∧ 0 ≤ b ∧ v = q a b}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro v w hv hw
    rcases hv with rfl | ⟨a, b, ha, hb, rfl⟩
    · simpa only [zero_add] using hw
    rcases hw with rfl | ⟨c, d, hc, hd, rfl⟩
    · exact Or.inr ⟨a, b, ha, hb, add_zero _⟩
    right
    refine ⟨a + c, b + d, add_pos ha hc, add_nonneg hb hd, ?_⟩
    unfold q
    module
  smul_mem' := by
    rintro ⟨r, hr⟩ v (rfl | ⟨a, b, ha, hb, rfl⟩)
    · left
      exact smul_zero _
    rcases hr.eq_or_lt with rfl | hr'
    · left
      exact zero_smul ℝ _
    right
    refine ⟨r * a, r * b, mul_pos hr' ha, mul_nonneg hr hb, ?_⟩
    change r • q a b = _
    unfold q
    module

private theorem q_mem {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : q a b ∈ K :=
  Or.inr ⟨a, b, ha, hb, rfl⟩

private def cert : RawEvenFiniteCert S 2 where
  antiperiod_pos := by decide
  antiperiod := antiperiod
  least_antiperiod := fun _ hk ha => poly_antiperiod_two_le base4 evenT hk ha
  C := K
  seed := by
    change x ∈ K
    simpa [q] using q_mem (a := 1) (b := 0) one_pos le_rfl
  c_C := by
    rintro v (rfl | ⟨a, b, ha, hb, rfl⟩)
    · simp
    rw [c_q]; exact ha.le
  phi_C := by
    rintro v (rfl | ⟨a, b, ha, hb, rfl⟩)
    · simp
    rw [phi_q]; linarith
  negU_X_C := by
    rintro k hk hk' v (rfl | ⟨a, b, ha, hb, rfl⟩)
    · simp
    have hk1 : k = 1 := by omega
    rw [hk1, pow_one]
    change -S.U (S.X (q a b)) ∈ K
    rw [shift_return]
    exact q_mem ha (by linarith)
  negU_X_E_C := by
    rintro k hk hk' v (rfl | ⟨a, b, ha, hb, rfl⟩)
    · simp
    have hk1 : k = 1 := by omega
    rw [hk1, pow_one]
    change -S.U (S.X (S.E (q a b))) ∈ K
    rw [reverse_return]
    exact q_mem (by linarith) (by linarith)

/-- Both base tests for the pair (1, u t) give x − 1 + t. -/
private def u (t : ℝ) := q t (1 - t)
private def p (t : ℝ) := unshearedLiftMap base4 (1, u t)
private theorem partner (t : ℝ) : -S.E (u t) + (2 * (1 : ℝ)) • x = u t := by
  simp only [u, q, map_sub, map_smul, E_x, E_y]
  module

private theorem lift_endpoint_val : (p 0 : ℝ[X]) = X ^ 2 - X := by
  have h : u 0 = x - y := by simp [u, q]
  rw [p, unshearedLiftMap_val, h, g_eval_one, base4_f, Submodule.coe_sub, x_val, y_val, mul_one]
  linear_combination (X ^ 2 - X) * half_poly

private theorem p_mem_iff (A : PointedCone ℝ V) (t : ℝ) :
    p t ∈ liftUnshearedCone base4 A ↔ u t ∈ A := by
  constructor
  · rintro ⟨r, hr, hp⟩
    have heq : r = (1, u t) := (unshearedLiftMap base4).injective hp
    subst r
    exact hr.2.1
  · intro hu
    refine ⟨(1, u t), ⟨zero_le_one, hu, ?_⟩, rfl⟩
    change -S.E (u t) + (2 * (1 : ℝ)) • x ∈ A
    rwa [partner t]

private theorem endpoint_not_mem : u 0 ∉ K := by
  rintro (hz | ⟨a, b, ha, hb, hq⟩)
  · have h := congrArg S.φ hz
    rw [u, phi_q, map_zero] at h
    norm_num at h
  · have h := congrArg S.c hq
    rw [u, c_q, c_q] at h
    linarith

private theorem path_mem : Set.MapsTo u (Set.Ioo 0 1) (K : Set V) :=
  fun _ ht => q_mem ht.1 (sub_nonneg.mpr ht.2.le)

private theorem zero_mem_closure : (0 : ℝ) ∈ closure (Set.Ioo 0 1) := by rw [closure_Ioo zero_ne_one]; simp
private theorem continuous_u : Continuous u := by unfold u q; fun_prop
private theorem continuous_p : Continuous p := by
  exact (unshearedLiftMap base4).toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_const.prodMk continuous_u)

private theorem base_endpoint_mem_closure : u 0 ∈ K.closure :=
  continuous_u.continuousWithinAt.mem_closure zero_mem_closure path_mem

private theorem lift_endpoint_mem_closure : p 0 ∈ (liftUnshearedCone base4 K).closure :=
  continuous_p.continuousWithinAt.mem_closure zero_mem_closure (fun t ht => (p_mem_iff K t).mpr (path_mem ht))

/-- Closing the base cone can add a boundary point to the specified first lift.
Both cones below are on the same polynomial space, with the same norm topology. -/
theorem lift_excludes_boundary :
    let he : Even base4.d := ⟨1, rfl⟩
    ∃ (R : RawEvenFiniteCert base4.spectralPair.polySystem 2)
      (v : degreeLT ℝ (1 + base4.d)),
      (v : ℝ[X]) = X ^ 2 - X ∧
      v ∉ (lift_poly_rawOddFiniteCert base4 he R).C ∧
      v ∈ (lift_poly_rawOddFiniteCert base4 he R).C.closure ∧
      v ∈ liftUnshearedCone base4 R.C.closure := by
  refine ⟨cert, p 0, lift_endpoint_val, ?_⟩
  rw [lift_poly_rawOddFiniteCert_C]
  exact ⟨fun h => endpoint_not_mem ((p_mem_iff K 0).mp h), lift_endpoint_mem_closure,
    (p_mem_iff K.closure 0).mpr base_endpoint_mem_closure⟩

end HGM.Monoid.NonclosedLiftExample
