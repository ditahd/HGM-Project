import HGM.Core.FreeGroups.FunctionGroup
import HGM.Core.Reversible.Spectral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finsupp.Multiset

/-!
# Unit-circle defects and their angle factorization

The existence direction in `lem:model-group` is a consequence of actual real
polynomial factorization. No factorization is assumed in the root condition.
-/

noncomputable section
open Polynomial
open UniqueFactorizationMonoid

namespace HGM.UnitCircle

open HGM.FunctionGroup

/-- Every complex zero has modulus one, with multiplicities unrestricted. -/
def UnitCircleRoots (p : ℝ[X]) : Prop := ∀ z : ℂ, aeval z p = 0 → ‖z‖ = 1

/-- The root condition descends to every polynomial divisor. -/
theorem roots_of_dvd {p q : ℝ[X]} (hp : UnitCircleRoots p) (hqp : q ∣ p) :
    UnitCircleRoots q := by
  rcases hqp with ⟨r, rfl⟩
  intro z hz
  apply hp z
  simp [hz]

/-- Excluding the endpoints makes a unit-circle root genuinely nonreal. -/
theorem nonreal_of_unit {z : ℂ} (hz : ‖z‖ = 1) (hzp : z ≠ 1) (hzm : z ≠ -1) :
    z.im ≠ 0 ∧ -1 < z.re ∧ z.re < 1 := by
  have hs : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hh := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at hh
    nlinarith [hh]
  have hi : z.im ≠ 0 := by
    intro hi
    have hr : z.re = 1 ∨ z.re = -1 := by
      have hf : (z.re - 1) * (z.re + 1) = 0 := by rw [hi] at hs; nlinarith
      rcases mul_eq_zero.mp hf with hf | hf
      · left; linarith
      · right; linarith
    rcases hr with hr | hr
    · apply hzp
      exact Complex.ext (by simpa using hr) (by simpa using hi)
    · apply hzm
      exact Complex.ext (by simpa using hr) (by simpa using hi)
  exact ⟨hi, by nlinarith [sq_pos_of_ne_zero hi], by nlinarith [sq_pos_of_ne_zero hi]⟩

/-- A monic irreducible factor is the unique quadratic associated to the angle
of any one of its complex roots. -/
theorem irreducible_eq_defectFactor {p q : ℝ[X]}
    (hp : UnitCircleRoots p) (hp1 : p.eval 1 ≠ 0) (hpm1 : p.eval (-1) ≠ 0)
    (hq : Irreducible q) (hqm : q.Monic) (hqp : q ∣ p) :
    ∃ θ : Angle, q = defectFactor θ := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, aeval z q = 0 :=
    IsAlgClosed.exists_aeval_eq_zero ℂ q (degree_pos_of_irreducible hq).ne'
  have hzp : aeval z p = 0 := by
    rcases hqp with ⟨r, rfl⟩
    simp [hz]
  have hnorm := hp z hzp
  have hne1 : z ≠ 1 := by
    intro heq
    subst z
    exact hp1 (Polynomial.isRoot_of_aeval_algebraMap_eq_zero (R := ℝ) (S := ℂ)
      (by simpa using hzp))
  have hnem1 : z ≠ -1 := by
    intro heq
    subst z
    exact hpm1 (Polynomial.isRoot_of_aeval_algebraMap_eq_zero (R := ℝ) (S := ℂ)
      (by simpa using hzp))
  obtain ⟨him, hrelo, hrehi⟩ := nonreal_of_unit hnorm hne1 hnem1
  let θ : Angle := ⟨Real.arccos z.re, Real.arccos_pos.mpr hrehi, Real.arccos_lt_pi.mpr hrelo⟩
  have hcos : Real.cos θ = z.re := Real.cos_arccos hrelo.le hrehi.le
  have hdiv : defectFactor θ ∣ q := by
    have hd := q.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz him
    simpa [defectFactor, hcos, hnorm] using hd
  exact ⟨θ, (Polynomial.eq_of_monic_of_associated (defectFactor_monic θ) hqm
    ((defectFactor_irreducible θ).associated_of_dvd hq hdiv)).symm⟩

/-- Multiplication of multiplicity data is multiplication of polynomials. -/
theorem defectProduct_add (m n : Angle →₀ ℕ) :
    defectProduct (m + n) = defectProduct m * defectProduct n := by
  classical
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

/-- The multiset and finite-support versions of an angle product coincide. -/
theorem defectProduct_toFinsupp (s : Multiset Angle) :
    defectProduct s.toFinsupp = (s.map defectFactor).prod := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [defectProduct]
  | @cons θ s ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, defectProduct_add,
      Multiset.map_add, Multiset.prod_add, ih]
    simp [defectProduct]

/-- Every real monic polynomial with unit-circle roots and no endpoint zeros
has an angle factorization, counting repeated roots with multiplicity.
This proves the existence direction of `lem:model-group` for its defects. -/
theorem exists_corePolyProduct {p : ℝ[X]} (hpm : p.Monic) (hp : UnitCircleRoots p)
    (hp1 : p.eval 1 ≠ 0) (hpm1 : p.eval (-1) ≠ 0) :
    ∃ n : Angle →₀ ℕ, p = defectProduct n := by
  classical
  let s := normalizedFactors p
  have hf : ∀ q ∈ s, ∃ θ : Angle, q = defectFactor θ := by
    intro q hq
    obtain ⟨hqi, hqm, hqp⟩ := (Polynomial.mem_normalizedFactors_iff hpm.ne_zero).mp hq
    exact irreducible_eq_defectFactor hp hp1 hpm1 hqi hqm hqp
  let f : {q // q ∈ s} → Angle := fun q => Classical.choose (hf q.1 q.2)
  let angles := s.attach.map f
  have hmap : angles.map defectFactor = s := by
    dsimp only [angles]
    rw [Multiset.map_map]
    calc
      _ = s.attach.map Subtype.val := by
        apply Multiset.map_congr rfl
        intro q _
        exact (Classical.choose_spec (hf q.1 q.2)).symm
      _ = s := Multiset.attach_map_val s
  refine ⟨angles.toFinsupp, ?_⟩
  rw [defectProduct_toFinsupp, hmap]
  exact ((prod_normalizedFactors_eq hpm.ne_zero).trans hpm.normalize_eq_self).symm

/-- In particular the actual manuscript defects have the required angle data. -/
theorem CorePoly.exists_angles (p : HGM.CorePoly) (hp : UnitCircleRoots p.poly) :
    ∃ n : Angle →₀ ℕ, p.poly = defectProduct n :=
  exists_corePolyProduct p.monic hp p.at_one_ne_zero p.at_neg_one_ne_zero

/-- Each interior angle quadratic has only unit-circle complex roots. -/
theorem defectFactor_unitCircleRoots (θ : Angle) : UnitCircleRoots (defectFactor θ) := by
  intro z hz
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp [defectFactor, pow_two, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re] at hr hi
  have him : z.im ≠ 0 := by
    intro him
    have hpos := defectFactor_eval_pos θ z.re
    simp [defectFactor, him] at hpos hr
    nlinarith
  have hp : z.im * (z.re - Real.cos θ) = 0 := by nlinarith [hi]
  have hre : z.re = Real.cos θ := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left him)
  have hnorm : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [hr, congrArg (fun x : ℝ => x * z.re) hre]
  nlinarith [norm_nonneg z]

/-- The root condition is closed under polynomial multiplication. -/
theorem roots_mul {p q : ℝ[X]} (hp : UnitCircleRoots p) (hq : UnitCircleRoots q) :
    UnitCircleRoots (p * q) := by
  intro z hz
  rw [map_mul] at hz
  rcases mul_eq_zero.mp hz with hz | hz
  · exact hp z hz
  · exact hq z hz

/-- The root condition is closed under finite multiplicities, including zero. -/
theorem roots_pow {p : ℝ[X]} (hp : UnitCircleRoots p) (n : ℕ) : UnitCircleRoots (p ^ n) := by
  induction n with
  | zero => intro z hz; simp at hz
  | succ n ih => rw [pow_succ]; exact roots_mul ih hp

/-- Products of angle factors satisfy the original unit-circle root condition. -/
theorem defectProduct_unitCircleRoots (n : Angle →₀ ℕ) : UnitCircleRoots (defectProduct n) := by
  classical
  unfold defectProduct Finsupp.prod
  induction n.support using Finset.induction_on with
  | empty => intro z hz; simp at hz
  | @insert θ s hθ ih =>
    rw [Finset.prod_insert hθ]
    exact roots_mul (roots_pow (defectFactor_unitCircleRoots θ) (n θ)) ih

/-- Exact characterization of the defects to which the angle model applies. -/
theorem CorePoly.unitCircleRoots_iff_angles (p : HGM.CorePoly) :
    UnitCircleRoots p.poly ↔ ∃ n : Angle →₀ ℕ, p.poly = defectProduct n := by
  constructor
  · exact CorePoly.exists_angles p
  · rintro ⟨n, hn⟩
    rw [hn]
    exact defectProduct_unitCircleRoots n

/-- A factor occurs whenever its angle has positive multiplicity. -/
theorem defectFactor_dvd_defectProduct (n : Angle →₀ ℕ) (θ : Angle) (hθ : n θ ≠ 0) :
    defectFactor θ ∣ defectProduct n := by
  classical
  exact (dvd_pow_self (defectFactor θ) hθ).trans
    (Finset.dvd_prod_of_mem (fun φ => defectFactor φ ^ n φ)
      (Finsupp.mem_support_iff.mpr hθ))

/-- Coprime defects cannot share any angle, including its multiplicity. -/
theorem multiplicities_disjoint {m n : Angle →₀ ℕ}
    (hcop : IsCoprime (defectProduct m) (defectProduct n)) (θ : Angle) :
    m θ = 0 ∨ n θ = 0 := by
  by_cases hm : m θ = 0
  · exact Or.inl hm
  · right
    by_contra hn
    exact (defectFactor_irreducible θ).not_isUnit
      (hcop.isUnit_of_dvd' (defectFactor_dvd_defectProduct m θ hm)
        (defectFactor_dvd_defectProduct n θ hn))

/-- Natural angle multiplicities regarded as integer exponents. -/
def angleCast (n : Angle →₀ ℕ) : Angle →₀ ℤ := n.mapRange (fun j : ℕ => (j : ℤ)) (by simp)

@[simp] theorem angleCast_apply (n : Angle →₀ ℕ) (θ : Angle) : angleCast n θ = n θ := rfl

/-- Summing commutes with the cast of multiplicities. -/
theorem angleCast_sum (n : Angle →₀ ℕ) :
    (angleCast n).sum (fun _ j => j) = ((n.sum (fun _ j => j) : ℕ) : ℤ) := by
  rw [Nat.cast_finsupp_sum]
  exact Finsupp.sum_mapRange_index (fun _ => rfl)

/-- Coprimality means that taking the positive part recovers the numerator multiplicities. -/
theorem positive_signedAngles {m n : Angle →₀ ℕ}
    (hsep : ∀ θ, m θ = 0 ∨ n θ = 0) :
    (angleCast m - angleCast n).mapRange Int.toNat (by simp) = m := by
  ext θ
  simp only [Finsupp.mapRange_apply, Finsupp.sub_apply, angleCast_apply]
  rcases hsep θ with hm | hn
  · simp [hm]
  · simp [hn]

/-- Taking the negative part recovers denominator multiplicities. -/
theorem negative_signedAngles {m n : Angle →₀ ℕ}
    (hsep : ∀ θ, m θ = 0 ∨ n θ = 0) :
    (angleCast m - angleCast n).mapRange (fun j => (-j).toNat) (by simp) = n := by
  ext θ
  simp only [Finsupp.mapRange_apply, Finsupp.sub_apply, angleCast_apply]
  rcases hsep θ with hm | hn
  · simp [hm]
  · simp [hn]

/-- A choice of the uniquely determined angle multiplicities of an actual defect. -/
def angleMultiplicity (p : HGM.CorePoly) (hp : UnitCircleRoots p.poly) : Angle →₀ ℕ :=
  Classical.choose (CorePoly.exists_angles p hp)

@[simp] theorem angleMultiplicity_factorization (p : HGM.CorePoly) (hp : UnitCircleRoots p.poly) :
    p.poly = defectProduct (angleMultiplicity p hp) :=
  Classical.choose_spec (CorePoly.exists_angles p hp)

/-- Actual spectral triples determine the balanced exponent data of `def:group`. -/
def tripleData (T : HGM.Triple) (hp : UnitCircleRoots T.p.poly)
    (hq : UnitCircleRoots T.q.poly) : Data where
  kappa1 := T.kappa1
  kappa2 := T.kappa2
  angles := angleCast (angleMultiplicity T.p hp) - angleCast (angleMultiplicity T.q hq)
  balance := by
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), angleCast_sum, angleCast_sum]
    have hdp : T.p.poly.natDegree = 2 * (angleMultiplicity T.p hp).sum (fun _ j => j) := by
      rw [angleMultiplicity_factorization T.p hp, defectProduct_natDegree]
    have hdq : T.q.poly.natDegree = 2 * (angleMultiplicity T.q hq).sum (fun _ j => j) := by
      rw [angleMultiplicity_factorization T.q hq, defectProduct_natDegree]
    have h₁ := T.kappa1_add_degree
    have h₂ := T.kappa2_add_degree
    omega

@[simp] theorem tripleData_kappa1 (T : HGM.Triple) (hp hq) :
    (tripleData T hp hq).kappa1 = T.kappa1 := rfl

@[simp] theorem tripleData_kappa2 (T : HGM.Triple) (hp hq) :
    (tripleData T hp hq).kappa2 = T.kappa2 := rfl

/-- Recovering the numerator core polynomial from the balanced exponent data. -/
@[simp] theorem tripleData_p (T : HGM.Triple) (hp hq) : (tripleData T hp hq).p = T.p.poly := by
  have hcop : IsCoprime (defectProduct (angleMultiplicity T.p hp))
      (defectProduct (angleMultiplicity T.q hq)) := by
    rw [← angleMultiplicity_factorization T.p hp, ← angleMultiplicity_factorization T.q hq]
    exact T.coprime
  change defectProduct ((angleCast (angleMultiplicity T.p hp) -
    angleCast (angleMultiplicity T.q hq)).mapRange Int.toNat (by simp)) = T.p.poly
  rw [positive_signedAngles (multiplicities_disjoint hcop)]
  exact (angleMultiplicity_factorization T.p hp).symm

/-- Recovering the denominator core polynomial from the balanced exponent data. -/
@[simp] theorem tripleData_q (T : HGM.Triple) (hp hq) : (tripleData T hp hq).q = T.q.poly := by
  have hcop : IsCoprime (defectProduct (angleMultiplicity T.p hp))
      (defectProduct (angleMultiplicity T.q hq)) := by
    rw [← angleMultiplicity_factorization T.p hp, ← angleMultiplicity_factorization T.q hq]
    exact T.coprime
  change defectProduct ((angleCast (angleMultiplicity T.p hp) -
    angleCast (angleMultiplicity T.q hq)).mapRange (fun j => (-j).toNat) (by simp)) = T.q.poly
  rw [negative_signedAngles (multiplicities_disjoint hcop)]
  exact (angleMultiplicity_factorization T.q hq).symm

/-- Recovering the manuscript dimension as well. -/
@[simp] theorem tripleData_dimension (T : HGM.Triple) (hp hq) :
    (tripleData T hp hq).dimension = T.d := by
  rw [Data.dimension, tripleData_p, tripleData_kappa1, ← Nat.cast_add, T.kappa1_add_degree]

/-- The angle data recover the exact rational function of the original triple. -/
@[simp] theorem tripleData_function (T : HGM.Triple) (hp hq) :
    (tripleData T hp hq).function = T.W := by
  rw [Data.function_formula, HGM.Triple.W_factor_formula, tripleData_kappa1,
    tripleData_kappa2, tripleData_p, tripleData_q]

/-- Both defects of the triple constructed from exponent data have unit-circle roots. -/
theorem toTriple_unitCircleRoots (a : Data) (h1 h2) :
    UnitCircleRoots (a.toTriple h1 h2).p.poly ∧
      UnitCircleRoots (a.toTriple h1 h2).q.poly := by
  constructor
  · exact defectProduct_unitCircleRoots _
  · exact defectProduct_unitCircleRoots _

/-- Admissibility gives the two positive endpoint exponents. -/
theorem tripleData_codefects_positive (T : HGM.Triple) (hp hq) (hadm : T.Admissible) :
    1 ≤ (tripleData T hp hq).kappa1 ∧ 1 ≤ (tripleData T hp hq).kappa2 := by
  rw [tripleData_kappa1, tripleData_kappa2]
  have h1 := T.kappa1_pos
  change 0 < T.kappa2 at hadm
  omega

/-- Exact existence and uniqueness in `lem:model-group(b)`: exponent data with
positive endpoint multiplicities correspond to actual admissible unit-circle spectral triples.
The equality is equality of rational functions, and uniqueness is of the triple. -/
theorem model_group_b (a : Data) :
    (1 ≤ a.kappa1 ∧ 1 ≤ a.kappa2) ↔
      ∃! T : HGM.Triple, T.Admissible ∧ UnitCircleRoots T.p.poly ∧
        UnitCircleRoots T.q.poly ∧ T.W = a.function := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨a.toTriple h1 h2, ?_, ?_⟩
    · exact ⟨a.toTriple_admissible h1 h2, (toTriple_unitCircleRoots a h1 h2).1,
        (toTriple_unitCircleRoots a h1 h2).2, a.toTriple_W h1 h2⟩
    · intro T hT
      apply HGM.Triple.W_injective
      exact hT.2.2.2.trans (a.toTriple_W h1 h2).symm
  · rintro ⟨T, ⟨hadm, hp, hq, hW⟩, _⟩
    have heq : tripleData T hp hq = a := Data.function_injective
      ((tripleData_function T hp hq).trans hW)
    rw [← heq]
    exact tripleData_codefects_positive T hp hq hadm

/-- The two constructions are inverse on every admissible spectral triple. -/
theorem tripleData_toTriple (T : HGM.Triple) (hp hq) (hadm : T.Admissible) :
    let hpos := tripleData_codefects_positive T hp hq hadm
    (tripleData T hp hq).toTriple hpos.1 hpos.2 = T := by
  dsimp
  apply HGM.Triple.W_injective
  rw [Data.toTriple_W, tripleData_function]

/-- The constructions are inverse on positive exponent data as well. -/
theorem toTriple_tripleData (a : Data) (h1 h2) :
    let hroots := toTriple_unitCircleRoots a h1 h2
    tripleData (a.toTriple h1 h2) hroots.1 hroots.2 = a := by
  dsimp
  apply Data.function_injective
  rw [tripleData_function, Data.toTriple_W]

end HGM.UnitCircle
