import HGM.Core.Signature.UnitCircle
import Mathlib.NumberTheory.MahlerMeasure

/-! The precise Kronecker assertion in the introduction of Part I:
unit-circle defects are integral exactly when they are finite products of
cyclotomic polynomials of orders at least three. The hard Kronecker theorem
is supplied by mathlib's Mahler-measure theorem. -/

noncomputable section

namespace HGM.CyclotomicCore

open Polynomial

/-- An actual real polynomial has integer coefficients. -/
def IntegralPolynomial (p : ℝ[X]) : Prop :=
  ∃ P : ℤ[X], P.map (Int.castRingHom ℝ) = p

/-- A finite cyclotomic product, allowing repeated orders and the empty product. -/
def CyclotomicProduct (p : ℝ[X]) : Prop :=
  ∃ ms : List ℕ, (∀ m ∈ ms, 3 ≤ m) ∧ p = (ms.map fun m => cyclotomic m ℝ).prod

lemma int_real_complex_map (P : ℤ[X]) :
    (P.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) = P.map (Int.castRingHom ℂ) := by
  have hh : (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  simpa only [Polynomial.map_map] using congrArg (fun f : ℤ →+* ℂ => P.map f) hh

/-- For a monic polynomial whose complex roots all have modulus one, the
Mahler measure is one. -/
lemma mahlerMeasure_eq_one_of_roots_norm_one (P : ℂ[X]) (hP : P.Monic)
    (hroot : ∀ z ∈ P.roots, ‖z‖ = 1) : P.mahlerMeasure = 1 := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hP.leadingCoeff, norm_one, one_mul]
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
  simp [hroot z hz]

/-- Iterated division by the cyclotomic factor supplied by Kronecker. The
endpoint conditions remove orders one and two; the constant case is the
empty product. -/
theorem integer_factorization (P : ℤ[X]) (hP : P.Monic)
    (h0 : P.coeff 0 ≠ 0) (h1 : P.eval 1 ≠ 0) (hm1 : P.eval (-1) ≠ 0)
    (hM : (P.map (Int.castRingHom ℂ)).mahlerMeasure = 1) :
    ∃ ms : List ℕ, (∀ m ∈ ms, 3 ≤ m) ∧ P = (ms.map fun m => cyclotomic m ℤ).prod := by
  classical
  induction hd : P.natDegree using Nat.strong_induction_on generalizing P with
  | h d ih =>
    by_cases hd0 : P.natDegree = 0
    · refine ⟨[], by simp, ?_⟩
      simpa using eq_one_of_monic_natDegree_zero hP hd0
    have hX : ¬ X ∣ P := fun h => h0 (X_dvd_iff.mp h)
    have hdegree : P.degree ≠ 0 := by
      intro heq
      exact hd0 (natDegree_eq_zero_iff_degree_le_zero.mpr heq.le)
    obtain ⟨m, hm, Q, hPQ⟩ := cyclotomic_dvd_of_mahlerMeasure_eq_one hM hX hdegree
    have hm_ne_one : m ≠ 1 := by
      intro heq
      apply h1
      simp [hPQ, heq]
    have hm_ne_two : m ≠ 2 := by
      intro heq
      apply hm1
      simp [hPQ, heq]
    have hm3 : 3 ≤ m := by omega
    have hQ : Q.Monic := (cyclotomic.monic m ℤ).of_mul_monic_left (hPQ ▸ hP)
    have hQ0 : Q.coeff 0 ≠ 0 := by
      intro heq
      apply h0
      rw [hPQ, mul_coeff_zero, heq, mul_zero]
    have hQ1 : Q.eval 1 ≠ 0 := by
      intro heq
      apply h1
      simp [hPQ, heq]
    have hQm1 : Q.eval (-1) ≠ 0 := by
      intro heq
      apply hm1
      simp [hPQ, heq]
    have hPhiM : ((cyclotomic m ℤ).map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
      simpa only [algebraMap_int_eq] using (cyclotomic_mahlerMeasure_eq_one (R := ℤ) m)
    have hQM : (Q.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
      rw [hPQ, Polynomial.map_mul, mahlerMeasure_mul, hPhiM, one_mul] at hM
      exact hM
    have hPhiPos : 0 < (cyclotomic m ℤ).natDegree := by
      rw [natDegree_cyclotomic]
      exact Nat.totient_pos.mpr hm
    have hQlt : Q.natDegree < d := by
      have hh := natDegree_mul (cyclotomic_ne_zero m ℤ) hQ.ne_zero
      rw [← hPQ, hd] at hh
      omega
    obtain ⟨ms, hms, hQs⟩ := ih _ hQlt Q hQ hQ0 hQ1 hQm1 hQM rfl
    refine ⟨m :: ms, ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hm3
      · exact hms k hk
    · simp only [List.map_cons, List.prod_cons]
      rw [hPQ, hQs]

lemma map_cyclotomic_product (ms : List ℕ) :
    ((ms.map fun m => cyclotomic m ℤ).prod).map (Int.castRingHom ℝ) =
      (ms.map fun m => cyclotomic m ℝ).prod := by
  induction ms with
  | nil => simp
  | cons m ms ih => simp [ih]

/-- A positive-order cyclotomic polynomial has only unit-circle roots. -/
theorem cyclotomic_unitCircleRoots (m : ℕ) (hm : 0 < m) :
    HGM.UnitCircle.UnitCircleRoots (cyclotomic m ℝ) := by
  intro z hz
  letI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero (m : ℂ) := inferInstance
  have hz' : (cyclotomic m ℂ).IsRoot z := by
    simpa only [Polynomial.IsRoot.def, ← map_cyclotomic m (algebraMap ℝ ℂ),
      Polynomial.eval_map, Polynomial.aeval_def] using hz
  exact ((isRoot_cyclotomic_iff (R := ℂ)).mp hz').norm'_eq_one hm.ne'

theorem cyclotomicProduct_integral {p : ℝ[X]} (hp : CyclotomicProduct p) :
    IntegralPolynomial p := by
  obtain ⟨ms, hms, rfl⟩ := hp
  exact ⟨(ms.map fun m => cyclotomic m ℤ).prod, map_cyclotomic_product ms⟩

theorem cyclotomicProduct_unitCircleRoots {p : ℝ[X]} (hp : CyclotomicProduct p) :
    HGM.UnitCircle.UnitCircleRoots p := by
  obtain ⟨ms, hms, rfl⟩ := hp
  induction ms with
  | nil => intro z hz; simp at hz
  | cons m ms ih =>
    simp only [List.map_cons, List.prod_cons]
    exact HGM.UnitCircle.roots_mul (cyclotomic_unitCircleRoots m (by have := hms m (by simp); omega))
      (ih (fun k hk => hms k (List.mem_cons_of_mem _ hk)))

/-- The introduction's exact classification for an actual defect. -/
theorem integral_and_unitCircle_iff_cyclotomicProduct (p : HGM.CorePoly) :
    IntegralPolynomial p.poly ∧ HGM.UnitCircle.UnitCircleRoots p.poly ↔ CyclotomicProduct p.poly := by
  constructor
  · rintro ⟨⟨P, hPmap⟩, hroots⟩
    have hP : P.Monic := Polynomial.monic_of_injective (Int.castRingHom ℝ).injective_int
      (by rw [hPmap]; exact p.monic)
    have h0 : P.coeff 0 ≠ 0 := by
      intro heq
      have hh := congrArg (fun q : ℝ[X] => q.coeff 0) hPmap
      simp only [Polynomial.coeff_map, heq, map_zero, p.coeff_zero] at hh
      exact zero_ne_one hh
    have h1 : P.eval 1 ≠ 0 := by
      intro heq
      apply p.at_one_ne_zero
      rw [← hPmap]
      have hh := eval_intCast_map (Int.castRingHom ℝ) P (1 : ℤ)
      simpa only [Int.cast_one, heq, map_zero] using hh
    have hm1 : P.eval (-1) ≠ 0 := by
      intro heq
      apply p.at_neg_one_ne_zero
      rw [← hPmap]
      have hh := eval_intCast_map (Int.castRingHom ℝ) P (-1 : ℤ)
      simpa only [Int.cast_neg, Int.cast_one, heq, map_zero] using hh
    have hCmap : p.poly.map (algebraMap ℝ ℂ) = P.map (Int.castRingHom ℂ) := by
      rw [← hPmap, int_real_complex_map]
    have hM : (P.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
      apply mahlerMeasure_eq_one_of_roots_norm_one _ (hP.map _)
      intro z hz
      apply hroots z
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hCmap]
      exact (Polynomial.mem_roots (hP.map (Int.castRingHom ℂ)).ne_zero).mp hz
    obtain ⟨ms, hms, hprod⟩ := integer_factorization P hP h0 h1 hm1 hM
    refine ⟨ms, hms, ?_⟩
    rw [← hPmap, hprod, map_cyclotomic_product]
  · intro hp
    exact ⟨cyclotomicProduct_integral hp, cyclotomicProduct_unitCircleRoots hp⟩

/-- With the manuscript's unit-circle hypothesis fixed, integrality alone is
therefore equivalent to being a finite product of `Φ_m`, `m ≥ 3`. -/
theorem integral_iff_cyclotomicProduct (p : HGM.CorePoly)
    (hp : HGM.UnitCircle.UnitCircleRoots p.poly) :
    IntegralPolynomial p.poly ↔ CyclotomicProduct p.poly := by
  exact ⟨fun hi => (integral_and_unitCircle_iff_cyclotomicProduct p).mp ⟨hi, hp⟩,
    fun hc => (integral_and_unitCircle_iff_cyclotomicProduct p).mpr hc |>.1⟩

end HGM.CyclotomicCore
