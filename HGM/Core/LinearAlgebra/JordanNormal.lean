import HGM.Core.LinearAlgebra.JordanChain
import HGM.Core.LinearAlgebra.JordanDecomposition
import HGM.Core.LinearAlgebra.CyclicBasic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Cyclicity and one actual Jordan chain per eigenvalue

`SingleJordanBlock T μ` includes a basis of the entire maximal generalized
`μ`-eigenspace, consisting of consecutive shifted powers of one generator.
It is not a condition on ordinary eigenspace dimensions.  The main
equivalence works whenever the characteristic polynomial splits.  The
primary bases are also assembled into a global basis over that splitting
field, with the explicit Jordan-block transition equations.
-/

noncomputable section

namespace HGM.Core.JordanChains

open Module Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- A genuine single Jordan chain spanning the entire primary space.
The chain is empty for a scalar that is not an eigenvalue. -/
structure SingleJordanBlock (T : Module.End K V) (μ : K) where
  generator : V
  basis : Basis (Fin (T.charpoly.rootMultiplicity μ)) K (T.maxGenEigenspace μ)
  basis_eq_pow : ∀ i, (basis i : V) = ((T - μ • 1) ^ (i : ℕ)) generator
  power_eq_zero : ((T - μ • 1) ^ T.charpoly.rootMultiplicity μ) generator = 0

/-- Every eigenvalue has exactly one Jordan block, expressed through actual
chain bases of the primary spaces. -/
def HasSingleJordanBlocks (T : Module.End K V) : Prop :=
  ∀ μ, Nonempty (SingleJordanBlock T μ)

/-- In the single-chain basis, the shifted operator sends a vector to the
next one and sends the final vector to zero. -/
theorem SingleJordanBlock.shift_apply {T : Module.End K V} {μ : K}
    (b : SingleJordanBlock T μ) (i : Fin (T.charpoly.rootMultiplicity μ)) :
    (T - μ • 1) (b.basis i : V) =
      if h : i.val + 1 < T.charpoly.rootMultiplicity μ then
        (b.basis ⟨i.val + 1, h⟩ : V) else 0 := by
  rw [b.basis_eq_pow, ← Module.End.mul_apply, ← pow_succ']
  split_ifs with h
  · rw [b.basis_eq_pow]
  · have hi : i.val + 1 = T.charpoly.rootMultiplicity μ := by omega
    rw [hi, b.power_eq_zero]

/-- The explicit Jordan-block equation for the original operator. -/
theorem SingleJordanBlock.apply {T : Module.End K V} {μ : K}
    (b : SingleJordanBlock T μ) (i : Fin (T.charpoly.rootMultiplicity μ)) :
    T (b.basis i : V) = μ • (b.basis i : V) +
      if h : i.val + 1 < T.charpoly.rootMultiplicity μ then
        (b.basis ⟨i.val + 1, h⟩ : V) else 0 := by
  have hs := b.shift_apply i
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at hs
  simpa only [add_comm] using (sub_eq_iff_eq_add.mp hs)

/-- A cyclic operator supplies one whole chain basis in every primary
space, without a simple-spectrum hypothesis. -/
theorem hasSingleJordanBlocks_of_cyclic (T : Module.End K V) (v : V)
    (hcyc : Companion.Cyclic T v) : HasSingleJordanBlocks T := by
  have hpoly := Companion.minpoly_eq_charpoly_of_cyclic T v hcyc
  intro μ
  have hdim := LinearMap.finrank_maxGenEigenspace_eq T μ
  by_cases hm : 0 < T.charpoly.rootMultiplicity μ
  · obtain ⟨w, hw, hlast⟩ := HGM.Core.VandergraftJordan.exists_exact_order_vector T μ
      (by simpa only [hpoly] using hm)
    rw [hpoly] at hw hlast
    obtain ⟨b, hb⟩ := exists_chain_basis T μ (T.charpoly.rootMultiplicity μ) hdim w hw
      (chain_lower_ne_zero (T - μ • 1) _ w hlast)
    exact ⟨⟨w, b, hb, hw⟩⟩
  · have hz : T.charpoly.rootMultiplicity μ = 0 := by omega
    have hw : ((T - μ • 1) ^ T.charpoly.rootMultiplicity μ) (0 : V) = 0 := map_zero _
    obtain ⟨b, hb⟩ := exists_chain_basis T μ (T.charpoly.rootMultiplicity μ) hdim 0 hw
      (by intro k hk; omega)
    exact ⟨⟨0, b, hb, hw⟩⟩

/-- A chain basis of the whole primary space forces equality of algebraic
and maximal-chain multiplicities at that eigenvalue. -/
theorem rootMultiplicity_minpoly_eq_of_singleJordanBlock (T : Module.End K V) (μ : K)
    (b : SingleJordanBlock T μ) :
    (minpoly K T).rootMultiplicity μ = T.charpoly.rootMultiplicity μ := by
  have hle := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd
    T.charpoly_monic.ne_zero (LinearMap.minpoly_dvd_charpoly T) μ
  apply le_antisymm hle
  by_cases hm : 0 < T.charpoly.rootMultiplicity μ
  · have hw : b.generator ∈ T.maxGenEigenspace μ := by
      have hmem := (b.basis ⟨0, hm⟩).property
      rw [b.basis_eq_pow] at hmem
      simpa only [Fin.val_zero, pow_zero, Module.End.one_apply] using hmem
    have hlast : ((T - μ • 1) ^ (T.charpoly.rootMultiplicity μ - 1)) b.generator ≠ 0 := by
      let i : Fin (T.charpoly.rootMultiplicity μ) :=
        ⟨T.charpoly.rootMultiplicity μ - 1, by omega⟩
      have hne : (b.basis i : V) ≠ 0 := by
        intro hz
        exact b.basis.ne_zero i (Subtype.ext hz)
      simpa only [b.basis_eq_pow, i] using hne
    by_contra hn
    have hkill := HGM.Core.VandergraftJordan.pow_rootMultiplicity_apply_eq_zero T μ hw
    exact hlast (Module.End.pow_map_zero_of_le (by omega) hkill)
  · omega

/-- Over a splitting field, the actual single-chain condition is equivalent
to equality of minimal and characteristic polynomials. -/
theorem minpoly_eq_charpoly_of_hasSingleJordanBlocks (T : Module.End K V)
    (hsplit : T.charpoly.Splits) (h : HasSingleJordanBlocks T) :
    minpoly K T = T.charpoly := by
  classical
  have hroots : (minpoly K T).roots = T.charpoly.roots := by
    apply Multiset.ext.mpr
    intro μ
    rw [Polynomial.count_roots, Polynomial.count_roots]
    exact rootMultiplicity_minpoly_eq_of_singleJordanBlock T μ (Classical.choice (h μ))
  have hminsplit : (minpoly K T).Splits :=
    hsplit.of_dvd T.charpoly_monic.ne_zero (LinearMap.minpoly_dvd_charpoly T)
  rw [hminsplit.eq_prod_roots_of_monic (minpoly.monic (Algebra.IsIntegral.isIntegral T)),
    hsplit.eq_prod_roots_of_monic T.charpoly_monic, hroots]

/-- The background Jordan-block characterization, with an actual chain
basis in each primary space and arbitrary eigenvalue multiplicities. -/
theorem cyclic_iff_singleJordanBlocks (T : Module.End K V) (hsplit : T.charpoly.Splits) :
    (∃ v, Companion.Cyclic T v) ↔ HasSingleJordanBlocks T := by
  constructor
  · rintro ⟨v, hv⟩
    exact hasSingleJordanBlocks_of_cyclic T v hv
  · intro h
    exact HGM.Core.CyclicTheory.exists_cyclic_of_minpoly_eq_charpoly T
      (minpoly_eq_charpoly_of_hasSingleJordanBlocks T hsplit h)

/-- In particular the characterization applies directly over the complex
numbers or any other algebraically closed field. -/
theorem cyclic_iff_singleJordanBlocks_of_isAlgClosed [IsAlgClosed K]
    (T : Module.End K V) :
    (∃ v, Companion.Cyclic T v) ↔ HasSingleJordanBlocks T :=
  cyclic_iff_singleJordanBlocks T (IsAlgClosed.splits T.charpoly)

/-- The disjoint union of the single primary chains is a global Jordan
basis, with one block for each eigenvalue. -/
def jordanBasis (T : Module.End K V) (hsplit : T.charpoly.Splits)
    (h : HasSingleJordanBlocks T) :
    Basis (Σ μ : K, Fin (T.charpoly.rootMultiplicity μ)) K V := by
  classical
  exact (primaryDecomposition T hsplit).collectedBasis (fun μ => (Classical.choice (h μ)).basis)

@[simp] theorem jordanBasis_apply (T : Module.End K V) (hsplit : T.charpoly.Splits)
    (h : HasSingleJordanBlocks T) (μ : K) (i : Fin (T.charpoly.rootMultiplicity μ)) :
    jordanBasis T hsplit h ⟨μ, i⟩ = ((Classical.choice (h μ)).basis i : V) := by
  classical
  simp only [jordanBasis, DirectSum.IsInternal.collectedBasis_coe]

/-- In the global basis, the operator has exactly the Jordan-block
transition rule; no generalized eigenvectors outside those chains remain. -/
theorem jordanBasis_operator_apply (T : Module.End K V) (hsplit : T.charpoly.Splits)
    (h : HasSingleJordanBlocks T) (μ : K) (i : Fin (T.charpoly.rootMultiplicity μ)) :
    T (jordanBasis T hsplit h ⟨μ, i⟩) = μ • jordanBasis T hsplit h ⟨μ, i⟩ +
      if hi : i.val + 1 < T.charpoly.rootMultiplicity μ then
        jordanBasis T hsplit h ⟨μ, ⟨i.val + 1, hi⟩⟩ else 0 := by
  simpa only [jordanBasis_apply] using (Classical.choice (h μ)).apply i

end HGM.Core.JordanChains
