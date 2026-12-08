import HGM.Core.Signature.Split
import HGM.Core.Signature.Signs
import HGM.Core.Signature.RootPhases

/-!
# Splitting unit-circle angle lists without changing cross-color counts

An ordered list of angles in `[0,1)` may have repetitions.  Moving it a
positive amount toward the canonical strictly ordered interior list splits
all repetitions.  Every comparison with a fixed disjoint second list is
unchanged sufficiently near zero, including when that second list has
repetitions.  Thus the alternating sum in the complex BH formula is
unchanged by this deformation.
-/

noncomputable section

open scoped BigOperators
open Filter Topology

namespace HGM.Core.ComplexSignaturePerturb

/-- A canonical strictly ordered list inside the full turn interval. -/
def target (d : ℕ) (i : Fin d) : ℝ :=
  ((i.val + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)

theorem target_strictMono (d : ℕ) : StrictMono (target d) := by
  intro i j hij
  apply (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ))).mpr
  exact_mod_cast Nat.add_lt_add_right hij 1

theorem target_mem_Ioo (d : ℕ) (i : Fin d) :
    0 < target d i ∧ target d i < 1 := by
  have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hi : (((i.val + 1 : ℕ) : ℝ)) < ((d + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_lt_add_right i.isLt 1
  constructor
  · unfold target
    positivity
  · exact (div_lt_one hd).mpr hi

/-- The affine splitting of the complete angle list. -/
def split {d : ℕ} (α : Fin d → ℝ) (ε : ℝ) : Fin d → ℝ :=
  HGM.Core.SignatureSplit.splitAngle α (target d) ε

@[simp] theorem split_zero {d : ℕ} (α : Fin d → ℝ) : split α 0 = α := by
  funext i
  simp [split]

@[simp] theorem split_one {d : ℕ} (α : Fin d → ℝ) : split α 1 = target d := by
  funext i
  simp [split, HGM.Core.SignatureSplit.splitAngle]

theorem continuous_split {d : ℕ} (α : Fin d → ℝ) : Continuous (split α) := by
  apply continuous_pi
  exact HGM.Core.SignatureSplit.continuous_splitAngle α (target d)

theorem tendsto_split {d : ℕ} (α : Fin d → ℝ) :
    Tendsto (split α) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 α) := by
  have h : ContinuousAt (split α) 0 := (continuous_split α).continuousAt
  simpa only [split_zero] using h.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0)

/-- A positive interpolation parameter separates all ties, even at the
target endpoint `ε=1`. -/
theorem split_strictMono {d : ℕ} (α : Fin d → ℝ) (hα : Monotone α)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : StrictMono (split α ε) := by
  intro i j hij
  have h₁ := mul_nonneg (sub_nonneg.mpr hε1) (sub_nonneg.mpr (hα hij.le))
  have h₂ := mul_pos hε (sub_pos.mpr (target_strictMono d hij))
  unfold split HGM.Core.SignatureSplit.splitAngle
  nlinarith

/-- Every perturbed angle lies in the interior, including an original angle
at zero.  No cyclic reindexing is required. -/
theorem split_mem_Ioo {d : ℕ} (α : Fin d → ℝ)
    (hα : ∀ i, 0 ≤ α i ∧ α i < 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (i : Fin d) :
    0 < split α ε i ∧ split α ε i < 1 := by
  have ht := target_mem_Ioo d i
  have h₁ := mul_nonneg (sub_nonneg.mpr hε1) (hα i).1
  have h₂ := mul_pos hε ht.1
  have h₃ := mul_nonneg (sub_nonneg.mpr hε1) (sub_nonneg.mpr (hα i).2.le)
  have h₄ := mul_pos hε (sub_pos.mpr ht.2)
  unfold split HGM.Core.SignatureSplit.splitAngle
  constructor <;> nlinarith

/-- One common neighborhood preserves all red/blue comparisons. -/
theorem eventually_comparisons {d m : ℕ} (α : Fin d → ℝ) (β : Fin m → ℝ)
    (hdisjoint : ∀ i k, β k ≠ α i) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i k,
      (β k < split α ε i ↔ β k < α i) ∧
      (split α ε i < β k ↔ α i < β k) ∧ β k ≠ split α ε i := by
  have h := HGM.Core.SignatureSplit.eventually_finite_comparisons (split α)
    (fun i => ((continuous_apply i).comp (continuous_split α)).continuousAt)
    β (by simpa using fun i k => (hdisjoint i k).symm)
  filter_upwards [h] with ε hε i k
  simpa only [split_zero, ne_eq, eq_comm] using hε i k

/-- Every blue multiplicity count is unchanged near zero; repeated blue
angles are included in the finite filter defining the count. -/
theorem eventually_countBelow {d m : ℕ} (α : Fin d → ℝ) (β : Fin m → ℝ)
    (hdisjoint : ∀ i k, β k ≠ α i) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i,
      Blocks.countBelow β (split α ε i) = Blocks.countBelow β (α i) := by
  simpa only [split, HGM.Core.SignatureSplit.splitAngle_zero] using
    HGM.Core.SignatureSplit.eventually_split_countBelow α (target d) β
      (fun i k => (hdisjoint i k).symm)

theorem eventually_disjoint {d m : ℕ} (α : Fin d → ℝ) (β : Fin m → ℝ)
    (hdisjoint : ∀ i k, β k ≠ α i) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i k, β k ≠ split α ε i := by
  filter_upwards [eventually_comparisons α β hdisjoint] with ε hε i k
  exact (hε i k).2.2

/-- The signed sum appearing in the signature formula is constant on the
same common neighborhood. -/
theorem eventually_signature_sum {d : ℕ} (α β : Fin d → ℝ)
    (hdisjoint : ∀ i k, β k ≠ α i) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∑ i, Blocks.rootSign (i.val + 1) (Blocks.countBelow β (split α ε i))) =
        ∑ i, Blocks.rootSign (i.val + 1) (Blocks.countBelow β (α i)) := by
  filter_upwards [eventually_countBelow α β hdisjoint] with ε hε
  simp only [hε]

/-- All hypotheses needed for the simple-red-spectrum signature calculation
hold on one punctured right neighborhood, with exactly the original counts. -/
theorem eventually_simple {d m : ℕ} (α : Fin d → ℝ) (β : Fin m → ℝ)
    (hmono : Monotone α) (hα : ∀ i, 0 ≤ α i ∧ α i < 1)
    (hdisjoint : ∀ i k, β k ≠ α i) :
    ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0,
      StrictMono (split α ε) ∧
      (∀ i, 0 ≤ split α ε i ∧ split α ε i < 1) ∧
      (∀ i k, β k ≠ split α ε i) ∧
      (∀ i, Blocks.countBelow β (split α ε i) = Blocks.countBelow β (α i)) := by
  have hpos : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < ε := self_mem_nhdsWithin
  have hlt : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0, ε < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hd : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0, ∀ i k, β k ≠ split α ε i :=
    (eventually_disjoint α β hdisjoint).filter_mono nhdsWithin_le_nhds
  have hc : ∀ᶠ ε in 𝓝[Set.Ioi (0 : ℝ)] 0, ∀ i,
      Blocks.countBelow β (split α ε i) = Blocks.countBelow β (α i) :=
    (eventually_countBelow α β hdisjoint).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hlt, hd, hc] with ε hε hε1 hd hc
  exact ⟨split_strictMono α hmono hε hε1.le,
    fun i => ⟨(split_mem_Ioo α hα hε hε1.le i).1.le,
      (split_mem_Ioo α hα hε hε1.le i).2⟩, hd, hc⟩

section Polynomials

open Polynomial

variable {S : Type*} [TopologicalSpace S]

theorem continuous_rootExp : Continuous SignaturePhases.rootExp := by
  unfold SignaturePhases.rootExp SignaturePhases.circleRoot SignaturePhases.phase
  fun_prop

/-- The monic spectral polynomial with its complete complex root list. -/
def rootPolynomial {d : ℕ} (α : Fin d → ℝ) : ℂ[X] :=
  ∏ i, (X - C (SignaturePhases.rootExp (α i)))

theorem continuous_complex_coeff_mul (p q : S → ℂ[X])
    (hp : ∀ k, Continuous (fun s => (p s).coeff k))
    (hq : ∀ k, Continuous (fun s => (q s).coeff k)) (k : ℕ) :
    Continuous (fun s => (p s * q s).coeff k) := by
  simp only [Polynomial.coeff_mul]
  exact continuous_finset_sum _ (fun j _ => (hp j.1).mul (hq j.2))

theorem continuous_complex_coeff_prod {ι : Type*} (s : Finset ι) (p : S → ι → ℂ[X])
    (hp : ∀ i ∈ s, ∀ k, Continuous (fun t => (p t i).coeff k)) (k : ℕ) :
    Continuous (fun t => (∏ i ∈ s, p t i).coeff k) := by
  classical
  revert hp k
  induction s using Finset.induction_on with
  | empty =>
    intro hp k
    simpa using (continuous_const : Continuous (fun _t : S => (1 : ℂ[X]).coeff k))
  | @insert i s hi ih =>
    intro hp k
    simp only [Finset.prod_insert hi]
    exact continuous_complex_coeff_mul _ _ (hp i (Finset.mem_insert_self i s))
      (fun j => ih (fun l hl => hp l (Finset.mem_insert_of_mem hl)) j) k

/-- The full complex characteristic-polynomial coefficients vary
continuously under any continuous variation of the angles. -/
theorem continuous_rootPolynomial_coeff {d : ℕ} (α : S → Fin d → ℝ)
    (hα : ∀ i, Continuous (fun s => α s i)) (k : ℕ) :
    Continuous (fun s => (rootPolynomial (α s)).coeff k) := by
  apply continuous_complex_coeff_prod Finset.univ
    (fun s i => X - C (SignaturePhases.rootExp (α s i)))
  intro i _ k
  have hr : Continuous (fun s => SignaturePhases.rootExp (α s i)) :=
    continuous_rootExp.comp (hα i)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs <;> fun_prop

theorem continuous_splitPolynomial_coeff {d : ℕ} (α : Fin d → ℝ) (k : ℕ) :
    Continuous (fun ε => (rootPolynomial (split α ε)).coeff k) :=
  continuous_rootPolynomial_coeff (split α)
    (fun i => (continuous_apply i).comp (continuous_split α)) k

end Polynomials

end HGM.Core.ComplexSignaturePerturb
