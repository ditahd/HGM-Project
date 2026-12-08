import HGM.Core.Reversible.TripleProduct

/-!
# The canonical cross-cancellation in the observation kernel

For the ordered pair `(T,U)`, the observation cancellation is the common
factor of `U.f` and `T.g`. Endpoint factors cannot contribute to it, so it is
exactly the defect gcd `gcd(U.p,T.q)` occurring as `r₂₁` in
`lem:two-cancellations` of Part I.
-/

noncomputable section

namespace HGM.Triple

open Polynomial

private theorem endpoint_coprime_defect (q : CorePoly) :
    IsCoprime (X - 1 : ℝ[X]) q.poly := by
  rcases (irreducible_X_sub_C (1 : ℝ)).isCoprime_or_dvd q.poly with h | h
  · exact h
  · exact False.elim (q.at_one_ne_zero ((dvd_iff_isRoot).mp (by simpa using h)))

private theorem defect_coprime_endpoint (p : CorePoly) :
    IsCoprime p.poly (X + 1 : ℝ[X]) := by
  rcases (irreducible_X_sub_C (-1 : ℝ)).isCoprime_or_dvd p.poly with h | h
  · simpa using h.symm
  · exact False.elim (p.at_neg_one_ne_zero ((dvd_iff_isRoot).mp (by simpa using h)))

/-- Endpoint roots contribute no common factor to the observation numerator. -/
theorem cross_f_g_gcd (T U : Triple) :
    GCDMonoid.gcd U.f T.g = (U.p.gcd T.q).poly := by
  have hlin : IsCoprime (X - 1 : ℝ[X]) (X + 1) := by
    simpa using (isCoprime_X_sub_C_of_isUnit_sub
      (show IsUnit ((1 : ℝ) - (-1)) from
        (by norm_num : (1 : ℝ) - (-1) ≠ 0).isUnit))
  have hleft : IsCoprime ((X - 1 : ℝ[X]) ^ U.kappa1) T.g :=
    hlin.pow.mul_right (endpoint_coprime_defect T.q).pow_left
  have hright : IsCoprime U.p.poly ((X + 1 : ℝ[X]) ^ T.kappa2) :=
    (defect_coprime_endpoint U.p).pow_right
  let s := GCDMonoid.gcd U.f T.g
  have hsUf : s ∣ U.f := gcd_dvd_left _ _
  have hsTg : s ∣ T.g := gcd_dvd_right _ _
  have hsP : s ∣ U.p.poly :=
    (hleft.symm.of_isCoprime_of_dvd_left hsTg).dvd_of_dvd_mul_left hsUf
  have hsQ : s ∣ T.q.poly :=
    (hright.of_isCoprime_of_dvd_left hsP).dvd_of_dvd_mul_left hsTg
  have hsr : s ∣ (U.p.gcd T.q).poly := dvd_gcd hsP hsQ
  have hrUf : (U.p.gcd T.q).poly ∣ U.f :=
    dvd_mul_of_dvd_right (gcd_dvd_left U.p.poly T.q.poly) _
  have hrTg : (U.p.gcd T.q).poly ∣ T.g :=
    dvd_mul_of_dvd_right (gcd_dvd_right U.p.poly T.q.poly) _
  have hrs : (U.p.gcd T.q).poly ∣ s := dvd_gcd hrUf hrTg
  have he := gcd_eq_normalize hsr hrs
  simpa only [CorePoly.gcd_poly, normalize_gcd] using he

/-- The actual observation-cancellation factor divides the first coefficient. -/
theorem cross_gcd_dvd_f (T U : Triple) : (U.p.gcd T.q).poly ∣ U.f := by
  rw [← cross_f_g_gcd T U]
  exact gcd_dvd_left _ _

/-- The actual observation-cancellation factor divides the second coefficient. -/
theorem cross_gcd_dvd_g (T U : Triple) : (U.p.gcd T.q).poly ∣ T.g := by
  rw [← cross_f_g_gcd T U]
  exact gcd_dvd_right _ _

/-- The reduced first observation coefficient. -/
def crossReducedF (T U : Triple) : ℝ[X] := U.f / (U.p.gcd T.q).poly

/-- The reduced second observation coefficient. -/
def crossReducedG (T U : Triple) : ℝ[X] := T.g / (U.p.gcd T.q).poly

@[simp] theorem cross_gcd_mul_reduced_f (T U : Triple) :
    (U.p.gcd T.q).poly * T.crossReducedF U = U.f :=
  EuclideanDomain.mul_div_cancel' (U.p.gcd T.q).ne_zero (cross_gcd_dvd_f T U)

@[simp] theorem cross_gcd_mul_reduced_g (T U : Triple) :
    (U.p.gcd T.q).poly * T.crossReducedG U = T.g :=
  EuclideanDomain.mul_div_cancel' (U.p.gcd T.q).ne_zero (cross_gcd_dvd_g T U)

/-- The reduced coefficients are coprime without any extra hypothesis. -/
theorem cross_reduced_coprime (T U : Triple) :
    IsCoprime (T.crossReducedF U) (T.crossReducedG U) := by
  unfold crossReducedF crossReducedG
  rw [← cross_f_g_gcd T U]
  exact isCoprime_div_gcd_div_gcd T.g_ne_zero

@[simp] theorem cross_reduced_f_ne_zero (T U : Triple) : T.crossReducedF U ≠ 0 := by
  intro h
  have he := cross_gcd_mul_reduced_f T U
  rw [h, mul_zero] at he
  exact U.f_ne_zero he.symm

@[simp] theorem cross_reduced_g_ne_zero (T U : Triple) : T.crossReducedG U ≠ 0 := by
  intro h
  have he := cross_gcd_mul_reduced_g T U
  rw [h, mul_zero] at he
  exact T.g_ne_zero he.symm

/-- The degree restriction in the second component is exactly the common-factor
parameter restriction. -/
theorem cross_reduced_f_degree_add (T U : Triple) :
    (T.crossReducedF U).natDegree + (U.p.gcd T.q).poly.natDegree = U.d := by
  have he := congrArg Polynomial.natDegree (cross_gcd_mul_reduced_f T U)
  rw [natDegree_mul (U.p.gcd T.q).ne_zero (cross_reduced_f_ne_zero T U),
    U.f_natDegree] at he
  omega

/-- The degree restriction in the first component is exactly the common-factor
parameter restriction. -/
theorem cross_reduced_g_degree_add (T U : Triple) :
    (T.crossReducedG U).natDegree + (U.p.gcd T.q).poly.natDegree = T.d := by
  have he := congrArg Polynomial.natDegree (cross_gcd_mul_reduced_g T U)
  rw [natDegree_mul (U.p.gcd T.q).ne_zero (cross_reduced_g_ne_zero T U),
    T.g_natDegree] at he
  omega

/-- Coprimality survives the manuscript's substitution `t ↦ -t`. -/
theorem cross_reduced_comp_coprime (T U : Triple) :
    IsCoprime ((T.crossReducedF U).comp (-X)) ((T.crossReducedG U).comp (-X)) := by
  simpa only [coe_compRingHom_apply] using
    (cross_reduced_coprime T U).map (compRingHom (-X))

@[simp] theorem cross_comp_mul_reduced_f (T U : Triple) :
    (U.p.gcd T.q).poly.comp (-X) * (T.crossReducedF U).comp (-X) = U.f.comp (-X) := by
  rw [← mul_comp, cross_gcd_mul_reduced_f]

@[simp] theorem cross_comp_mul_reduced_g (T U : Triple) :
    (U.p.gcd T.q).poly.comp (-X) * (T.crossReducedG U).comp (-X) = T.g.comp (-X) := by
  rw [← mul_comp, cross_gcd_mul_reduced_g]

@[simp] theorem cross_reduced_comp_f_ne_zero (T U : Triple) :
    (T.crossReducedF U).comp (-X) ≠ 0 :=
  comp_neg_X_eq_zero_iff.not.mpr (cross_reduced_f_ne_zero T U)

@[simp] theorem cross_reduced_comp_g_ne_zero (T U : Triple) :
    (T.crossReducedG U).comp (-X) ≠ 0 :=
  comp_neg_X_eq_zero_iff.not.mpr (cross_reduced_g_ne_zero T U)

@[simp] theorem cross_comp_gcd_ne_zero (T U : Triple) :
    (U.p.gcd T.q).poly.comp (-X) ≠ 0 :=
  comp_neg_X_eq_zero_iff.not.mpr (U.p.gcd T.q).ne_zero

/-- The substituted first reduced coefficient has the same exact degree. -/
theorem cross_reduced_comp_f_degree_add (T U : Triple) :
    ((T.crossReducedF U).comp (-X)).natDegree + (U.p.gcd T.q).poly.natDegree = U.d := by
  rw [natDegree_eq_of_degree_eq (degree_comp_neg_X (p := T.crossReducedF U))]
  exact cross_reduced_f_degree_add T U

/-- The substituted second reduced coefficient has the same exact degree. -/
theorem cross_reduced_comp_g_degree_add (T U : Triple) :
    ((T.crossReducedG U).comp (-X)).natDegree + (U.p.gcd T.q).poly.natDegree = T.d := by
  rw [natDegree_eq_of_degree_eq (degree_comp_neg_X (p := T.crossReducedG U))]
  exact cross_reduced_g_degree_add T U

/-- The common factor of the second characteristic polynomial and the first
forcing polynomial is precisely the other cross-cancellation. -/
theorem characteristic_cross_gcd (T U : Triple) :
    GCDMonoid.gcd (C U.nu * U.g.comp (-X)) (T.f.comp (-X)) =
      (T.p.gcd U.q).poly.comp (-X) := by
  let s := (T.p.gcd U.q).poly.comp (-X)
  let A := (U.crossReducedF T).comp (-X)
  let B := (U.crossReducedG T).comp (-X)
  have hc : IsCoprime (C U.nu * B) A :=
    (isCoprime_mul_unit_left_left
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr U.nu_ne_zero)) B A).mpr
      (cross_reduced_comp_coprime U T).symm
  have hunit : IsUnit (GCDMonoid.gcd (C U.nu * B) A) :=
    (gcd_isUnit_iff _ _).mpr hc
  have hg : GCDMonoid.gcd (C U.nu * B) A = 1 := by
    simpa only [normalize_gcd] using (normalize_eq_one.mpr hunit)
  have hm : s.Monic := (T.p.gcd U.q).vee.monic
  calc
    GCDMonoid.gcd (C U.nu * U.g.comp (-X)) (T.f.comp (-X)) =
        GCDMonoid.gcd (s * (C U.nu * B)) (s * A) := by
      rw [← cross_comp_mul_reduced_g U T, ← cross_comp_mul_reduced_f U T]
      change GCDMonoid.gcd (C U.nu * (s * B)) (s * A) = _
      congr 1
      ring
    _ = normalize s * GCDMonoid.gcd (C U.nu * B) A := gcd_mul_left _ _ _
    _ = s := by rw [hg, mul_one, hm.normalize_eq_self]

/-- The common-factor degree used in the actual second-state reachability
calculation equals `deg r₁₂`. -/
theorem characteristic_cross_gcd_natDegree (T U : Triple) :
    (GCDMonoid.gcd (C U.nu * U.g.comp (-X)) (T.f.comp (-X))).natDegree =
      (T.p.gcd U.q).poly.natDegree := by
  rw [characteristic_cross_gcd]
  exact natDegree_eq_of_degree_eq (degree_comp_neg_X (p := (T.p.gcd U.q).poly))

/-- The same common factor when the block forcing polynomial includes its
scalar sign `ν₁`. -/
theorem characteristic_cross_gcd_scaled (T U : Triple) :
    GCDMonoid.gcd (C U.nu * U.g.comp (-X)) (C T.nu * T.f.comp (-X)) =
      (T.p.gcd U.q).poly.comp (-X) := by
  rw [(associated_unit_mul_left (T.f.comp (-X)) (C T.nu)
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr T.nu_ne_zero))).gcd_eq_right]
  exact characteristic_cross_gcd T U

/-- The actual signed block forcing polynomial gives the cross-cancellation
codimension `deg r₁₂`. -/
theorem characteristic_cross_gcd_scaled_natDegree (T U : Triple) :
    (GCDMonoid.gcd (C U.nu * U.g.comp (-X))
      (C T.nu * T.f.comp (-X))).natDegree = (T.p.gcd U.q).poly.natDegree := by
  rw [characteristic_cross_gcd_scaled]
  exact natDegree_eq_of_degree_eq (degree_comp_neg_X (p := (T.p.gcd U.q).poly))

end HGM.Triple
