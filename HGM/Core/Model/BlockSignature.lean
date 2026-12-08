import HGM.Core.Model.SignatureGram
import Mathlib.Topology.Order.Lattice

/-!
# The canonical signature of every hyperbolic block

A block whose first angle is zero is approached by actual blocks with simple
first roots. The canonical cyclic Gram family is continuous, so its actual
inertia is locally constant. This narrow block deformation includes endpoint
multiplicities and does not assert the general repeated-root signature lemma.
-/

noncomputable section

open Polynomial Filter Topology

namespace HGM.Blocks.AngleBlock

variable {s : ℕ} (B : HGM.Blocks.AngleBlock s)

/-- A bounded perturbation of the first angle, defined for every real
parameter so that its canonical Gram matrix varies in one fixed space. -/
def splitFirst (t : ℝ) : HGM.Blocks.AngleBlock s where
  nonempty := B.nonempty
  a i := if i = B.first then min |t| (B.b B.first / 2) else B.a i
  b := B.b
  a_nonneg i := by
    split_ifs
    · exact le_min (abs_nonneg _) (half_pos (B.b_pos B.first)).le
    · exact B.a_nonneg i
  a_lt_b i := by
    split_ifs with hi
    · subst i
      exact (min_le_right _ _).trans_lt (half_lt_self (B.b_pos B.first))
    · exact B.a_lt_b i
  b_le_pi := B.b_le_pi
  alternating i j hij := by
    have hj : j ≠ B.first := by
      intro hj
      have h0 : j.val = 0 := by rw [hj]; rfl
      have hi : i.val < j.val := hij
      omega
    simpa only [if_neg hj] using B.alternating i j hij

theorem splitFirst_a (t : ℝ) (i : Fin s) :
    (B.splitFirst t).a i =
      if i = B.first then min |t| (B.b B.first / 2) else B.a i := rfl

theorem splitFirst_first_ne_zero {t : ℝ} (ht : t ≠ 0) :
    (B.splitFirst t).a (B.splitFirst t).first ≠ 0 := by
  change (if B.first = B.first then min |t| (B.b B.first / 2) else B.a B.first) ≠ 0
  rw [if_pos rfl]
  exact ne_of_gt (lt_min (abs_pos.mpr ht) (half_pos (B.b_pos B.first)))

/-- At the zero parameter this is exactly the original endpoint triple,
including its actual defect/endpoint multiplicity decomposition. -/
theorem splitFirst_zero_toTriple (hfirst : B.a B.first = 0) :
    (B.splitFirst 0).toTriple = B.toTriple := by
  have ha (i : Fin s) : (B.splitFirst 0).a i = B.a i := by
    rw [splitFirst_a]
    by_cases hi : i = B.first
    · subst i
      simp [hfirst, le_of_lt (half_pos (B.b_pos B.first))]
    · rw [if_neg hi]
  apply HGM.Triple.ext_of_f_g
  · simp only [toTriple_f, AngleBlock.f, ha]
  · rfl

private theorem continuous_coeff_mul {S : Type*} [TopologicalSpace S]
    (P Q : S → ℝ[X])
    (hP : ∀ n, Continuous (fun t => (P t).coeff n))
    (hQ : ∀ n, Continuous (fun t => (Q t).coeff n)) (n : ℕ) :
    Continuous (fun t => (P t * Q t).coeff n) := by
  simp only [Polynomial.coeff_mul]
  apply continuous_finset_sum
  intro k _
  exact (hP k.1).mul (hQ k.2)

private theorem continuous_coeff_prod {S ι : Type*} [TopologicalSpace S]
    (u : Finset ι) (P : S → ι → ℝ[X])
    (hP : ∀ i n, Continuous (fun t => (P t i).coeff n)) (n : ℕ) :
    Continuous (fun t => (∏ i ∈ u, P t i).coeff n) := by
  classical
  induction u using Finset.induction_on generalizing n with
  | empty => simpa only [Finset.prod_empty] using
      (continuous_const : Continuous (fun _ : S => (1 : ℝ[X]).coeff n))
  | @insert i u hi ih =>
    simp only [Finset.prod_insert hi]
    exact continuous_coeff_mul (fun t => P t i) (fun t => ∏ j ∈ u, P t j)
      (hP i) (fun k => ih k) n

theorem continuous_splitFirst_a (i : Fin s) :
    Continuous (fun t => (B.splitFirst t).a i) := by
  by_cases hi : i = B.first
  · simp only [splitFirst_a, if_pos hi]
    exact continuous_abs.min continuous_const
  · simp only [splitFirst_a, if_neg hi]
    exact continuous_const

private theorem continuous_rootQuadratic_coeff {S : Type*} [TopologicalSpace S]
    (a : S → ℝ) (ha : Continuous a) (n : ℕ) :
    Continuous (fun t => (HGM.Blocks.rootQuadratic (a t)).coeff n) := by
  simp only [HGM.Blocks.rootQuadratic, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul]
  exact (continuous_const.sub
    ((continuous_const.mul (Real.continuous_cos.comp ha)).mul continuous_const)).add
      continuous_const

/-- Continuity uses the literal complete block product, so it remains valid
while its endpoint factor is transferred into or out of the defect. -/
theorem continuous_splitFirst_f_coeff (n : ℕ) :
    Continuous (fun t => (B.splitFirst t).toTriple.f.coeff n) := by
  simp only [toTriple_f, AngleBlock.f]
  exact continuous_coeff_mul (fun _ : ℝ => X - 1)
    (fun t => ∏ i, HGM.Blocks.rootQuadratic ((B.splitFirst t).a i))
    (fun _ => continuous_const)
    (continuous_coeff_prod Finset.univ _ (fun i k =>
      continuous_rootQuadratic_coeff _ (B.continuous_splitFirst_a i) k)) n

theorem continuous_splitFirst_g_coeff (n : ℕ) :
    Continuous (fun t => (B.splitFirst t).toTriple.g.coeff n) := by
  simp only [toTriple_g]
  change Continuous (fun _ : ℝ => B.g.coeff n)
  exact continuous_const

/-- Every actual block, with either endpoint multiplicity permitted, has
absolute canonical complex inertia difference `d-2`. -/
theorem signature_difference :
    |(HGM.SignatureInertia.positiveIndex B.toTriple.signatureForm : ℤ) -
        HGM.SignatureInertia.negativeIndex B.toTriple.signatureForm| =
      (B.toTriple.d : ℤ) - 2 := by
  by_cases hfirst : B.a B.first = 0
  · let T : ℝ → HGM.Triple := fun t => (B.splitFirst t).toTriple
    have hodd : Odd (T 0).d := by
      change Odd (2 * s + 1)
      exact ⟨s, by omega⟩
    have hd (t : ℝ) : (T t).d = 2 * s + 1 := rfl
    have he := HGM.Triple.signatureForm_inertia_locally_constant_of_spectral_coeff
      T (2 * s + 1) hd B.continuous_splitFirst_f_coeff
      B.continuous_splitFirst_g_coeff 0 hodd
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp he
    have ht : ε / 2 ≠ 0 := ne_of_gt (half_pos hε)
    have hdist : dist (ε / 2) (0 : ℝ) < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    obtain ⟨hp, hn⟩ := hball hdist
    have hs := (B.splitFirst (ε / 2)).simple_signature_difference
      (B.splitFirst_first_ne_zero ht)
    have hzero : T 0 = B.toTriple := B.splitFirst_zero_toTriple hfirst
    change |(HGM.SignatureInertia.positiveIndex (T (ε / 2)).signatureForm : ℤ) -
      HGM.SignatureInertia.negativeIndex (T (ε / 2)).signatureForm| = _ at hs
    rw [hp, hn, hzero] at hs
    exact hs
  · exact B.simple_signature_difference hfirst

end HGM.Blocks.AngleBlock

namespace HGM.Blocks.IsHyperbolicBlock

/-- The endpoint-inclusive result applies to the original central triple,
using equality of its literal spectral polynomials. -/
theorem signature_difference {T : HGM.Triple} (h : HGM.Blocks.IsHyperbolicBlock T) :
    |(HGM.SignatureInertia.positiveIndex T.signatureForm : ℤ) -
        HGM.SignatureInertia.negativeIndex T.signatureForm| = (T.d : ℤ) - 2 := by
  obtain ⟨s, B, _, hf, hg⟩ := h
  have hT : T = B.toTriple := HGM.Triple.ext_of_f_g
    (hf.trans B.toTriple_f.symm) (hg.trans B.toTriple_g.symm)
  subst T
  exact B.signature_difference

end HGM.Blocks.IsHyperbolicBlock
