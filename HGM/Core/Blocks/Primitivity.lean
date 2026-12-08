import HGM.Core.Blocks.Systems
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# Block primitivity from a rank-one difference and a trace gap

The blocks here are actual submodules in an internal direct sum.  Their
dimensions are initially arbitrary.  Irreducibility forces every
dimension level set to be either all blocks or none, so equal dimension
is proved rather than included in the block-system definition.

If the two generators send a block to different summands, restricting the
rank-one covector to that block is injective.  Such a block has dimension
at most one.  Consequently the permutations agree on every block of
dimension at least two.  They have no fixed block by irreducibility, and
both traces vanish.  The remaining line-block case is excluded by the
unit-circle monomial trace bound.
-/

noncomputable section

namespace HGM.BlockSystems

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If two maps whose difference factors through one scalar send a
subspace into disjoint subspaces, injectivity of the first map bounds the
dimension of that subspace by one. -/
theorem finrank_le_one_of_disjoint_rankOne_images
    (A : V ≃ₗ[ℂ] V) (B : V →ₗ[ℂ] V) (e : V) (φ : V →ₗ[ℂ] ℂ)
    (hfactor : ∀ x, A x - B x = φ x • e)
    (W U Z : Submodule ℂ V) (hUZ : Disjoint U Z)
    (hA : ∀ x ∈ W, A x ∈ U) (hB : ∀ x ∈ W, B x ∈ Z) :
    Module.finrank ℂ W ≤ 1 := by
  let ψ : W →ₗ[ℂ] ℂ := φ.domRestrict W
  have hψ : Function.Injective ψ := by
    intro x y hxy
    apply Subtype.ext
    have hφ : φ ((x : V) - (y : V)) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hxy
    have hmem : (x : V) - (y : V) ∈ W := W.sub_mem x.property y.property
    have heq : A ((x : V) - (y : V)) = B ((x : V) - (y : V)) := by
      apply sub_eq_zero.mp
      rw [hfactor, hφ, zero_smul]
    have hAzero : A ((x : V) - (y : V)) = 0 :=
      Submodule.disjoint_def.mp hUZ _ (hA _ hmem) (by rw [heq]; exact hB _ hmem)
    have hzero : (x : V) - (y : V) = 0 :=
      A.injective (by simpa only [map_zero] using hAzero)
    exact sub_eq_zero.mp hzero
  simpa only [CommSemiring.finrank_self] using
    (LinearMap.finrank_le_finrank_of_injective hψ)

namespace BasisBlockSystem

variable {A B : V ≃ₗ[ℂ] V} (S : BasisBlockSystem A B)

/-- Any finite internal direct sum of nonzero actual submodules, with
the two actual image permutations, supplies a `BasisBlockSystem`.
Choosing component bases imposes no additional mathematical hypothesis. -/
noncomputable def ofInternal [FiniteDimensional ℂ V] {r : ℕ} (hr : 2 ≤ r)
    (W : Fin r → Submodule ℂ V) (hW : DirectSum.IsInternal W)
    (hWne : ∀ i, W i ≠ ⊥) (pA pB : Equiv.Perm (Fin r))
    (hA : ∀ i, (W i).map A.toLinearMap = W (pA i))
    (hB : ∀ i, (W i).map B.toLinearMap = W (pB i)) : BasisBlockSystem A B where
  blockCount := r
  blockCount_ge_two := hr
  block := W
  internal := hW
  blockDim := fun i => Module.finrank ℂ (W i)
  blockDim_pos := fun i => lt_of_lt_of_le Nat.zero_lt_one
    (Submodule.one_le_finrank_iff.mpr (hWne i))
  basis := fun i => Module.finBasis ℂ (W i)
  permA := pA
  permB := pB
  mapA := hA
  mapB := hB

theorem finrank_block (i : Fin S.blockCount) :
    Module.finrank ℂ (S.block i) = S.blockDim i := by
  simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis (S.basis i)

theorem block_ne_bot (i : Fin S.blockCount) : S.block i ≠ ⊥ := by
  intro h
  haveI : Module.Finite ℂ (S.block i) := Module.Finite.of_basis (S.basis i)
  have hzero : S.blockDim i = 0 :=
    (S.finrank_block i).symm.trans (Submodule.finrank_eq_zero.mpr h)
  exact (ne_of_gt (S.blockDim_pos i)) hzero

theorem block_ne_top (i : Fin S.blockCount) : S.block i ≠ ⊤ := by
  letI : Nontrivial (Fin S.blockCount) := Fin.nontrivial_iff_two_le.mpr S.blockCount_ge_two
  obtain ⟨j, hji⟩ := exists_ne i
  intro hi
  have hd : Disjoint (S.block i) (S.block j) :=
    S.internal.submodule_iSupIndep.pairwiseDisjoint hji.symm
  rw [hi] at hd
  exact S.block_ne_bot j (top_disjoint.mp hd)

theorem blockDim_permA (i : Fin S.blockCount) : S.blockDim (S.permA i) = S.blockDim i := by
  rw [← S.finrank_block (S.permA i), ← S.finrank_block i, ← S.mapA i]
  exact LinearEquiv.finrank_map_eq A (S.block i)

theorem blockDim_permB (i : Fin S.blockCount) : S.blockDim (S.permB i) = S.blockDim i := by
  rw [← S.finrank_block (S.permB i), ← S.finrank_block i, ← S.mapB i]
  exact LinearEquiv.finrank_map_eq B (S.block i)

/-- Irreducibility forces any predicate on the blocks preserved by both
actual block permutations to hold for every block or for no block. -/
theorem block_predicate_all_or_none (hIrr : IrreduciblePair A B)
    (P : Fin S.blockCount → Prop)
    (hPA : ∀ i, P i → P (S.permA i))
    (hPB : ∀ i, P i → P (S.permB i)) :
    (∀ i, P i) ∨ (∀ i, ¬ P i) := by
  classical
  let W : Submodule ℂ V := ⨆ i, ⨆ (_ : P i), S.block i
  have hAW : W.map A.toLinearMap ≤ W := by
    dsimp only [W]
    simp_rw [Submodule.map_iSup]
    refine iSup_le fun i => iSup_le fun hi => ?_
    rw [S.mapA i]
    exact le_iSup_of_le (S.permA i) (le_iSup_of_le (hPA i hi) le_rfl)
  have hBW : W.map B.toLinearMap ≤ W := by
    dsimp only [W]
    simp_rw [Submodule.map_iSup]
    refine iSup_le fun i => iSup_le fun hi => ?_
    rw [S.mapB i]
    exact le_iSup_of_le (S.permB i) (le_iSup_of_le (hPB i hi) le_rfl)
  rcases hIrr W
      (fun x hx => hAW (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))
      (fun x hx => hBW (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)) with hbot | htop
  · right
    intro i hi
    have hle : S.block i ≤ W := le_iSup_of_le i (le_iSup_of_le hi le_rfl)
    exact S.block_ne_bot i (le_bot_iff.mp (hbot ▸ hle))
  · left
    intro j
    by_contra hj
    have hle : W ≤ ⨆ i, ⨆ (_ : i ≠ j), S.block i := by
      refine iSup_le fun i => iSup_le fun hi => ?_
      have hij : i ≠ j := by rintro rfl; exact hj hi
      exact le_iSup_of_le i (le_iSup_of_le hij le_rfl)
    have hd : Disjoint (S.block j) W :=
      (S.internal.submodule_iSupIndep j).mono_right hle
    rw [htop] at hd
    exact S.block_ne_bot j (disjoint_top.mp hd)

/-- Uniform block dimension is a consequence of irreducibility. -/
theorem blockDim_eq (hIrr : IrreduciblePair A B) (i j : Fin S.blockCount) :
    S.blockDim i = S.blockDim j := by
  have h := S.block_predicate_all_or_none hIrr (fun k => S.blockDim k = S.blockDim j)
    (fun k hk => (S.blockDim_permA k).trans hk)
    (fun k hk => (S.blockDim_permB k).trans hk)
  rcases h with hall | hnone
  · exact hall i
  · exact False.elim (hnone j rfl)

/-- Different image blocks force the original block to be a line. -/
theorem blockDim_le_one_of_perm_ne
    (e : V) (φ : V →ₗ[ℂ] ℂ) (hfactor : ∀ x, A x - B x = φ x • e)
    (i : Fin S.blockCount) (hi : S.permA i ≠ S.permB i) :
    S.blockDim i ≤ 1 := by
  rw [← S.finrank_block i]
  exact finrank_le_one_of_disjoint_rankOne_images A B.toLinearMap e φ hfactor
    (S.block i) (S.block (S.permA i)) (S.block (S.permB i))
    (S.internal.submodule_iSupIndep.pairwiseDisjoint hi)
    (fun _ hx => S.mapA_mem hx) (fun _ hx => S.mapB_mem hx)

/-- For higher-dimensional blocks, a rank-one difference forces the two
actual induced block permutations to agree. -/
theorem permA_eq_permB_of_blocks_ge_two
    (e : V) (φ : V →ₗ[ℂ] ℂ) (hfactor : ∀ x, A x - B x = φ x • e)
    (hbig : ∀ i, 2 ≤ S.blockDim i) (i : Fin S.blockCount) :
    S.permA i = S.permB i := by
  by_contra hi
  have hsmall := S.blockDim_le_one_of_perm_ne e φ hfactor i hi
  have hlarge := hbig i
  omega

/-- An irreducible pair with equal block permutations has no fixed block. -/
theorem permA_ne_self_of_eq_permB (hIrr : IrreduciblePair A B)
    (hperm : ∀ i, S.permA i = S.permB i) (i : Fin S.blockCount) : S.permA i ≠ i := by
  intro hi
  have hiB : S.permB i = i := (hperm i).symm.trans hi
  rcases hIrr (S.block i)
      (fun x hx => by simpa only [hi] using S.mapA_mem hx)
      (fun x hx => by simpa only [hiB] using S.mapB_mem hx) with hbot | htop
  · exact S.block_ne_bot i hbot
  · exact S.block_ne_top i htop

/-- In the higher-dimensional block case both actual generator traces
vanish, contradicting any nonzero trace difference. -/
theorem trace_eq_zero_of_blocks_ge_two [FiniteDimensional ℂ V] (hIrr : IrreduciblePair A B)
    (e : V) (φ : V →ₗ[ℂ] ℂ) (hfactor : ∀ x, A x - B x = φ x • e)
    (hbig : ∀ i, 2 ≤ S.blockDim i) :
    LinearMap.trace ℂ V A.toLinearMap = 0 ∧ LinearMap.trace ℂ V B.toLinearMap = 0 := by
  have hperm := S.permA_eq_permB_of_blocks_ge_two e φ hfactor hbig
  have hAfix := S.permA_ne_self_of_eq_permB hIrr hperm
  have hBfix (i : Fin S.blockCount) : S.permB i ≠ i := by
    rw [← hperm i]
    exact hAfix i
  exact ⟨LinearMap.trace_eq_zero_of_mapsTo_ne S.internal S.permA hAfix
      (fun _ _ hx => S.mapA_mem hx),
    LinearMap.trace_eq_zero_of_mapsTo_ne S.internal S.permB hBfix
      (fun _ _ hx => S.mapB_mem hx)⟩

end BasisBlockSystem

/-- Genuine complex block primitivity of an irreducible pair follows
from a rank-one difference, unit-circle spectra, and a trace gap greater
than two.  No block-dimension or polynomial-primitivity hypothesis is
assumed. -/
theorem primitivePair_of_rankOne_unitCircle_trace_gap [FiniteDimensional ℂ V]
    (A B : V ≃ₗ[ℂ] V) (hIrr : IrreduciblePair A B)
    (hAunit : ∀ z : ℂ, A.toLinearMap.charpoly.IsRoot z → ‖z‖ = 1)
    (hBunit : ∀ z : ℂ, B.toLinearMap.charpoly.IsRoot z → ‖z‖ = 1)
    (e : V) (φ : V →ₗ[ℂ] ℂ) (hfactor : ∀ x, A x - B x = φ x • e)
    (hgap : 2 < ‖LinearMap.trace ℂ V A.toLinearMap -
      LinearMap.trace ℂ V B.toLinearMap‖) : PrimitivePair A B := by
  classical
  have he : e ≠ 0 := by
    intro he
    have hAB : A.toLinearMap = B.toLinearMap := by
      ext x
      apply sub_eq_zero.mp
      change A x - B x = 0
      rw [hfactor, he, smul_zero]
    rw [hAB, sub_self, norm_zero] at hgap
    norm_num at hgap
  refine ⟨⟨e, he⟩, hIrr, ?_⟩
  rintro ⟨S⟩
  have hnot := S.not_all_lines_of_trace_gap hAunit hBunit e φ hfactor hgap
  push_neg at hnot
  obtain ⟨i, hi⟩ := hnot
  have hbig (j : Fin S.blockCount) : 2 ≤ S.blockDim j := by
    have heq := S.blockDim_eq hIrr j i
    have hpos := S.blockDim_pos i
    omega
  obtain ⟨hA, hB⟩ := S.trace_eq_zero_of_blocks_ge_two hIrr e φ hfactor hbig
  rw [hA, hB, sub_self, norm_zero] at hgap
  norm_num at hgap

/-- The primitive-pair result excludes arbitrary finite internal direct
sums of actual nonzero submodules; no component bases or dimensions are
assumed in this formulation. -/
theorem no_internal_block_system_of_primitive [FiniteDimensional ℂ V]
    {A B : V ≃ₗ[ℂ] V} (hprim : PrimitivePair A B)
    {r : ℕ} (hr : 2 ≤ r) (W : Fin r → Submodule ℂ V)
    (hW : DirectSum.IsInternal W) (hWne : ∀ i, W i ≠ ⊥)
    (pA pB : Equiv.Perm (Fin r))
    (hA : ∀ i, (W i).map A.toLinearMap = W (pA i))
    (hB : ∀ i, (W i).map B.toLinearMap = W (pB i)) : False :=
  hprim.2.2 ⟨BasisBlockSystem.ofInternal hr W hW hWne pA pB hA hB⟩

end HGM.BlockSystems
