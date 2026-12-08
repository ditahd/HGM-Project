import HGM.Core.Reversible.RankOne
import HGM.Core.Reversible.DualityCharpoly
import HGM.Core.Reversible.ConeSystems
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Duality: algebraic and cone-transport ingredients

This file records the abstract linear-algebra arguments in `lem:dual-data`
and the transport construction in `thm:duality` of Part I.
The Perron--Frobenius existence assertion `lem:PF` is a separate obligation;
none of the results below assumes that assertion as an axiom.
-/

namespace HGM.Duality

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- An invariant linear observation is constant along a forward orbit. -/
theorem invariant_on_powers (X : Module.End 𝕜 V) (l : V →ₗ[𝕜] 𝕜)
    (hinv : l.comp X = l) (v : V) (n : ℕ) : l ((X ^ n) v) = l v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    calc
      l (X ((X ^ n) v)) = l ((X ^ n) v) := LinearMap.congr_fun hinv _
      _ = l v := ih

/-- `lem:dual-data` (a), uniqueness part: a cyclic vector determines every
invariant observation from its value on that vector. -/
theorem invariant_observation_unique (X : Module.End 𝕜 V) (e : V)
    (hc : Submodule.span 𝕜 (Set.range fun n : ℕ => (X ^ n) e) = ⊤)
    (c l : V →ₗ[𝕜] 𝕜) (hce : c e = 1)
    (hcinv : c.comp X = c) (hlinv : l.comp X = l) :
    l = (l e) • c := by
  apply LinearMap.ext
  intro v
  have hv : v ∈ Submodule.span 𝕜 (Set.range fun n : ℕ => (X ^ n) e) := by
    rw [hc]
    trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨n, rfl⟩ := hv
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [invariant_on_powers X l hlinv, invariant_on_powers X c hcinv, hce, mul_one]
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | smul a x _ hx => simpa [map_smul, mul_comm, mul_left_comm] using congrArg (a • ·) hx

/-- The sign step in the proof of `thm:duality`: a nonzero invariant
observation nonnegative on a cone containing `X e` has positive coefficient
against the normalized invariant observation. -/
theorem invariant_observation_coefficient_pos [Module ℝ V] (X : Module.End ℝ V) (e : V)
    (hc : Submodule.span ℝ (Set.range fun n : ℕ => (X ^ n) e) = ⊤)
    (c l : V →ₗ[ℝ] ℝ) (hce : c e = 1)
    (hcinv : c.comp X = c) (hlinv : l.comp X = l)
    (hl : l ≠ 0) (hle : 0 ≤ l (X e)) : 0 < l e := by
  have heq := invariant_observation_unique X e hc c l hce hcinv hlinv
  have hnonneg : 0 ≤ l e := by
    have hi : l (X e) = l e := LinearMap.congr_fun hlinv e
    rw [← hi]
    exact hle
  apply lt_of_le_of_ne hnonneg
  intro hz
  apply hl
  rw [heq, ← hz, zero_smul]

end HGM.Duality


namespace HGM.Duality

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The reversing operator `E* = νUE` in `lem:dual-data`. -/
def dualReversal (S : RankOneSystem V) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofInvolutive (S.ν • S.iota.toLinearMap) (by
    intro v
    simp only [LinearMap.smul_apply, LinearEquiv.coe_coe, map_smul,
      S.iota_involutive, smul_smul, S.ν_sq, one_smul])

@[simp] theorem dualReversal_apply (S : RankOneSystem V) (v : V) :
    dualReversal S v = S.ν • S.iota v := rfl

@[simp] theorem dualReversal_involutive (S : RankOneSystem V) (v : V) :
    dualReversal S (dualReversal S v) = v := by
  simp only [dualReversal_apply, map_smul, S.iota_involutive,
    smul_smul, S.ν_sq, one_smul]

@[simp] theorem dualReversal_e (S : RankOneSystem V) :
    dualReversal S S.e = S.ν • S.e := by
  simp only [dualReversal_apply, S.iota_e]

/-- Reversal of `X*=A` by `E*`, the operator identity in `lem:dual-data` (b). -/
theorem dualReversal_A (S : RankOneSystem V) (v : V) :
    dualReversal S (S.A (dualReversal S v)) = S.A.symm v := by
  simp only [dualReversal_apply, map_smul, S.iota_A_iota,
    smul_smul, S.ν_sq, one_smul]

variable (S : RankOneSystem V) (cstar : Module.Dual ℝ V)
    (hX : ∀ v, cstar (S.X v) = cstar v)
    (he : cstar S.e = 1)
    (hE : ∀ v, cstar (S.E v) = S.ν * cstar v)

include hX in
 theorem invariant_X_symm (v : V) : cstar (S.X.symm v) = cstar v := by
  simpa only [S.X.apply_symm_apply] using (hX (S.X.symm v)).symm

include he in
 theorem observation_U_symm (v : V) :
    cstar (S.U.symm v) = cstar v - S.ν * S.φ v := by
  simp [S.U_symm_apply, he]

include he hE in
 theorem observation_dualReversal (v : V) :
    cstar (dualReversal S v) = cstar v - S.ν * S.φ v := by
  simp only [dualReversal_apply, map_smul, smul_eq_mul, RankOneSystem.iota_apply,
    RankOneSystem.U_apply, map_add, he, mul_one, hE, S.φ_E]
  rw [mul_add, ← mul_assoc, S.ν_sq, one_mul]
  ring

/-- Abstract dual data. The three hypotheses on `cstar` are precisely the
normalized invariant observation identities proved in `lem:dual-data` (a).
No positivity or spectral assumption is needed for this construction. -/
def dualSystem (S : RankOneSystem V) (cstar : Module.Dual ℝ V)
    (hX : ∀ v, cstar (S.X v) = cstar v)
    (he : cstar S.e = 1)
    (hE : ∀ v, cstar (S.E v) = S.ν * cstar v) : RankOneSystem V where
  ν := S.ν
  ν_sq := S.ν_sq
  X := S.A
  E := dualReversal S
  e := S.e
  c := cstar
  E_involutive := dualReversal_involutive S
  reverse := dualReversal_A S
  c_E := by
    intro v
    rw [observation_dualReversal S cstar he hE]
    change _ = -cstar (S.X.symm (S.U.symm (-v)))
    rw [invariant_X_symm S cstar hX]
    simp only [map_neg, neg_neg]
    exact (observation_U_symm S cstar he v).symm
  c_e := he
  E_e := dualReversal_e S

@[simp] theorem dualSystem_φ (v : V) :
    (dualSystem S cstar hX he hE).φ v = -S.ν * S.φ v := by
  let D := dualSystem S cstar hX he hE
  have hobs : D.c (D.E v) = cstar v - S.ν * S.φ v :=
    observation_dualReversal S cstar he hE v
  have hrel := D.h_eq_neg_c_E v
  change -(cstar v + D.h v) = -S.ν * S.φ v
  rw [hrel, hobs]
  ring

@[simp] theorem dualSystem_U (v : V) :
    (dualSystem S cstar hX he hE).U v = S.U.symm v := by
  rw [RankOneSystem.U_apply, dualSystem_φ, RankOneSystem.U_symm_apply]
  simp only [dualSystem, neg_mul, neg_smul, sub_eq_add_neg]

@[simp] theorem dualSystem_A (v : V) :
    (dualSystem S cstar hX he hE).A v = S.X v := by
  rw [RankOneSystem.A_apply, dualSystem_U]
  change -S.U.symm (S.A v) = S.X v
  rw [S.A_apply, map_neg, S.U.symm_apply_apply, neg_neg]

end HGM.Duality

namespace HGM.Duality

open HGM.ConeSystems

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The cone cut out by a nonnegative observation. -/
def nonnegativeCone (l : V →ₗ[ℝ] ℝ) : PointedCone ℝ V :=
  (PointedCone.positive ℝ ℝ).comap l

@[simp] theorem mem_nonnegativeCone (l : V →ₗ[ℝ] ℝ) (v : V) :
    v ∈ nonnegativeCone l ↔ 0 ≤ l v := Iff.rfl

/-- A linear condition with a conic target extends from generators to their cone. -/
theorem map_span_mem {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (s : Set V) (C : PointedCone ℝ W)
    (h : ∀ v ∈ s, f v ∈ C) : ∀ v ∈ PointedCone.span ℝ s, f v ∈ C := by
  exact (Submodule.span_le.mpr h : PointedCone.span ℝ s ≤ C.comap f)

/-- A nonnegative observation on generators is nonnegative on their cone. -/
theorem nonnegative_on_span (l : V →ₗ[ℝ] ℝ) (s : Set V)
    (h : ∀ v ∈ s, 0 ≤ l v) : ∀ v ∈ PointedCone.span ℝ s, 0 ≤ l v :=
  map_span_mem l s (PointedCone.positive ℝ ℝ) h

/-- The first dual cone `cone(Y ∪ EC)` in the proof of `thm:duality`. -/
def dualEvenC (S : RankOneSystem V)
    (P : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ) :
    PointedCone ℝ V := P.Y ⊔ P.C.map S.E.toLinearMap

/-- The generators of the second dual cone; indexing by `n+1` expresses
exactly the positive powers used in the manuscript. -/
def dualEvenYGenerators (S : RankOneSystem V)
    (P : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ) :
    Set V :=
  {v | ∃ n : ℕ, ∃ w ∈ dualEvenC S P ⊔
    (dualEvenC S P).map (dualReversal S).toLinearMap,
    (S.A.toLinearMap ^ (n + 1)) w = v}

/-- The second dual cone in the proof of `thm:duality`. -/
def dualEvenY (S : RankOneSystem V)
    (P : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ) :
    PointedCone ℝ V := PointedCone.span ℝ (dualEvenYGenerators S P)

/-- The even cone-transport argument in `thm:duality`. The nonnegativity of
`cstar` on `Y` is the separate spectral step of the manuscript, supplied by
`lem:PF`; all transport and sign checks themselves are established here. -/
def dualEvenPaired (S : RankOneSystem V) (hν : S.ν = 1)
    (cstar : Module.Dual ℝ V)
    (hX : ∀ v, cstar (S.X v) = cstar v)
    (he : cstar S.e = 1)
    (hE : ∀ v, cstar (S.E v) = S.ν * cstar v)
    (P : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ)
    (hnonneg : ∀ v ∈ P.Y, 0 ≤ cstar v) :
    EvenPaired (dualSystem S cstar hX he hE).X.toLinearMap
      (dualSystem S cstar hX he hE).U.toLinearMap
      (dualSystem S cstar hX he hE).E.toLinearMap S.e
      cstar (dualSystem S cstar hX he hE).h (dualSystem S cstar hX he hE).φ := by
  let Cstar := dualEvenC S P
  let Estar := (dualReversal S).toLinearMap
  let base : PointedCone ℝ V := Cstar ⊔ Cstar.map Estar
  let Ystar := dualEvenY S P
  let D := dualSystem S cstar hX he hE
  have hEstar (v : V) : Estar v = S.U (S.E v) := by
    simp [Estar, dualReversal_apply, hν]
  have hXCstar : ∀ v ∈ Cstar, S.X v ∈ P.Y := by
    change Cstar ≤ P.Y.comap S.X.toLinearMap
    exact sup_le P.X_Y (by
      rintro _ ⟨v, hv, rfl⟩
      exact P.XE_C v hv)
  have hEstarCstar : ∀ v ∈ Cstar, Estar v ∈ P.C := by
    change Cstar ≤ P.C.comap Estar
    refine sup_le ?_ ?_
    · intro v hv
      rw [PointedCone.mem_comap, hEstar]
      exact P.UE_Y v hv
    · rintro _ ⟨v, hv, rfl⟩
      change Estar (S.E v) ∈ P.C
      rw [hEstar, S.E_involutive]
      exact P.U_C v hv
  have hAC : ∀ v ∈ P.C, S.A v ∈ P.C := by
    intro v hv
    exact P.negU_Y _ (P.X_C v hv)
  have hACstar : ∀ v ∈ Cstar, S.A v ∈ P.C := by
    intro v hv
    exact P.negU_Y _ (hXCstar v hv)
  have hAbase : ∀ v ∈ base, S.A v ∈ P.C := by
    change base ≤ P.C.comap S.A.toLinearMap
    refine sup_le hACstar ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hAC _ (hEstarCstar v hv)
  have hXbase : ∀ v ∈ base, S.X v ∈ P.Y := by
    change base ≤ P.Y.comap S.X.toLinearMap
    refine sup_le hXCstar ?_
    rintro _ ⟨v, hv, rfl⟩
    exact P.X_C _ (hEstarCstar v hv)
  have hApowbase : ∀ n : ℕ, ∀ v ∈ base,
      (S.A.toLinearMap ^ (n + 1)) v ∈ P.C := by
    intro n v hv
    induction n with
    | zero => simpa using hAbase v hv
    | succ n ih =>
      rw [show n + 1 + 1 = (n + 1) + 1 by omega, pow_succ', Module.End.mul_apply]
      exact hAC _ ih
  have hYstarC : ∀ v ∈ Ystar, v ∈ P.C := by
    change Ystar ≤ P.C
    apply Submodule.span_le.mpr
    rintro _ ⟨n, v, hv, rfl⟩
    exact hApowbase n v hv
  have hcC : ∀ v ∈ P.C, 0 ≤ cstar v := by
    intro v hv
    rw [← hX v]
    exact hnonneg _ (P.X_C v hv)
  have hcCstar : ∀ v ∈ Cstar, 0 ≤ cstar v := by
    change Cstar ≤ nonnegativeCone cstar
    refine sup_le hnonneg ?_
    rintro _ ⟨v, hv, rfl⟩
    change 0 ≤ cstar (S.E v)
    simpa [hE, hν] using hcC v hv
  have hcbase : ∀ v ∈ base, 0 ≤ cstar v := by
    change base ≤ nonnegativeCone cstar
    refine sup_le hcCstar ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hcC _ (hEstarCstar v hv)
  have hphiCstar : ∀ v ∈ Cstar, 0 ≤ D.φ v := by
    change Cstar ≤ nonnegativeCone D.φ
    refine sup_le ?_ ?_
    · intro v hv
      change 0 ≤ D.φ v
      rw [dualSystem_φ, hν]
      have hc := P.c_Y v hv
      have hh := P.h_Y v hv
      simp only [RankOneSystem.φ_apply]
      linarith
    · rintro _ ⟨v, hv, rfl⟩
      change 0 ≤ D.φ (S.E v)
      rw [dualSystem_φ, hν, S.φ_E]
      simpa using P.phi_C v hv
  have hseed : S.e ∈ Cstar := by
    apply (le_sup_right : P.C.map S.E.toLinearMap ≤ Cstar)
    refine ⟨S.e, P.seed, ?_⟩
    simp [S.E_e, hν]
  have hhA (v : V) : D.h (S.A v) = cstar v := by
    rw [D.h_eq_neg_c_E]
    change -cstar (dualReversal S (S.A v)) = cstar v
    rw [observation_dualReversal S cstar he hE]
    simp only [RankOneSystem.A_apply, map_neg, RankOneSystem.U_apply, map_add,
      map_smul, smul_eq_mul, he, mul_one, hX, S.φ_e, hν, one_mul]
    ring
  have hhY : ∀ v ∈ Ystar, 0 ≤ D.h v := by
    apply nonnegative_on_span
    rintro _ ⟨n, v, hv, rfl⟩
    cases n with
    | zero => simpa only [Nat.zero_add, pow_one, LinearEquiv.coe_coe, hhA] using hcbase v hv
    | succ n =>
      rw [show n + 1 + 1 = (n + 1) + 1 by omega, pow_succ', Module.End.mul_apply]
      change 0 ≤ D.h (S.A ((S.A.toLinearMap ^ (n + 1)) v))
      rw [hhA]
      exact hcC _ (hApowbase n v hv)
  have hAY : ∀ v ∈ Ystar, S.A v ∈ Ystar := by
    apply map_span_mem S.A.toLinearMap (dualEvenYGenerators S P) Ystar
    rintro _ ⟨n, v, hv, rfl⟩
    apply PointedCone.subset_span
    refine ⟨n + 1, v, hv, ?_⟩
    rw [pow_succ', Module.End.mul_apply]
  have hAseed : ∀ v ∈ base, S.A v ∈ Ystar := by
    intro v hv
    apply PointedCone.subset_span
    exact ⟨0, v, hv, by simp⟩
  have hnegUY : ∀ v ∈ Ystar, -(S.U.symm v) ∈ Cstar := by
    apply map_span_mem (-S.U.symm.toLinearMap) (dualEvenYGenerators S P) Cstar
    rintro _ ⟨n, v, hv, rfl⟩
    change -(S.U.symm ((S.A.toLinearMap ^ (n + 1)) v)) ∈ Cstar
    rw [pow_succ', Module.End.mul_apply]
    have hcancel (w : V) : -(S.U.symm (S.A w)) = S.X w := by
      rw [S.A_apply, map_neg, S.U.symm_apply_apply, neg_neg]
    change -(S.U.symm (S.A ((S.A.toLinearMap ^ n) v))) ∈ Cstar
    rw [hcancel]
    apply (le_sup_left : P.Y ≤ Cstar)
    cases n with
    | zero => simpa using hXbase v hv
    | succ n => exact P.X_C _ (hApowbase n v hv)
  refine
    { C := Cstar
      Y := Ystar
      seed := hseed
      c_C := hcCstar
      phi_C := hphiCstar
      c_Y := fun v hv => hcC v (hYstarC v hv)
      h_Y := hhY
      U_C := ?_
      X_C := ?_
      XE_C := ?_
      X_Y := hAY
      negU_Y := ?_
      UE_Y := ?_ }
  · intro v hv
    change D.U v ∈ Cstar
    rw [RankOneSystem.U_apply]
    exact Cstar.add_mem hv (PointedCone.smul_mem Cstar (hphiCstar v hv) hseed)
  · intro v hv
    exact hAseed v ((le_sup_left : Cstar ≤ base) hv)
  · intro v hv
    exact hAseed (Estar v) ((le_sup_right : Cstar.map Estar ≤ base) ⟨v, hv, rfl⟩)
  · intro v hv
    change -D.U v ∈ Cstar
    rw [dualSystem_U]
    exact hnegUY v hv
  · intro v hv
    change D.U (Estar v) ∈ Cstar
    rw [dualSystem_U, hEstar, S.U.symm_apply_apply]
    exact (le_sup_right : P.C.map S.E.toLinearMap ≤ Cstar) ⟨v, hYstarC v hv, rfl⟩

end HGM.Duality

namespace HGM.Duality

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The complete sign reduction in `thm:duality`: once the Perron
observation exists, cyclicity and normalization force `cstar` to be
nonnegative on the whole invariant cone. -/
theorem normalized_invariant_nonnegative (X : Module.End ℝ V) (e : V)
    (hc : Submodule.span ℝ (Set.range fun n : ℕ => (X ^ n) e) = ⊤)
    (cstar l : V →ₗ[ℝ] ℝ) (hce : cstar e = 1)
    (hcinv : cstar.comp X = cstar) (hlinv : l.comp X = l)
    (hl : l ≠ 0) (K : Set V) (hXe : X e ∈ K)
    (hlK : ∀ v ∈ K, 0 ≤ l v) : ∀ v ∈ K, 0 ≤ cstar v := by
  have hpos : 0 < l e :=
    invariant_observation_coefficient_pos X e hc cstar l hce hcinv hlinv hl (hlK _ hXe)
  have heq := invariant_observation_unique X e hc cstar l hce hcinv hlinv
  intro v hv
  have h := hlK v hv
  rw [heq, LinearMap.smul_apply, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h hpos

/-- Replacing one generator by its product with the other leaves the
generated subgroup unchanged. This is the group argument in
`lem:dual-data` (c), valid without finite dimensionality. -/
theorem closure_pair_mul {G : Type*} [Group G] (a b : G) :
    Subgroup.closure ({a, b} : Set G) = Subgroup.closure ({b * a, b} : Set G) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    have hb : b ∈ Subgroup.closure ({b * a, b} : Set G) :=
      Subgroup.subset_closure (by simp)
    have hba : b * a ∈ Subgroup.closure ({b * a, b} : Set G) :=
      Subgroup.subset_closure (by simp)
    rcases Set.mem_insert_iff.mp hg with hga | hg
    · rw [hga]
      simpa only [inv_mul_cancel_left] using
        (Subgroup.closure ({b * a, b} : Set G)).mul_mem
          ((Subgroup.closure ({b * a, b} : Set G)).inv_mem hb) hba
    · have hgb : g = b := Set.mem_singleton_iff.mp hg
      exact hgb ▸ hb
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    have ha : a ∈ Subgroup.closure ({a, b} : Set G) :=
      Subgroup.subset_closure (by simp)
    have hb : b ∈ Subgroup.closure ({a, b} : Set G) :=
      Subgroup.subset_closure (by simp)
    rcases Set.mem_insert_iff.mp hg with hga | hg
    · rw [hga]
      exact (Subgroup.closure ({a, b} : Set G)).mul_mem hb ha
    · have hgb : g = b := Set.mem_singleton_iff.mp hg
      exact hgb ▸ hb

/-- The signed rank-one generator `-U`. -/
def signedU (S : RankOneSystem V) : V ≃ₗ[ℝ] V :=
  S.U.trans (LinearEquiv.neg ℝ)

@[simp] theorem signedU_apply (S : RankOneSystem V) (v : V) :
    signedU S v = -S.U v := rfl

/-- The signed group of Definition `def:data`. -/
def signedGroup (S : RankOneSystem V) : Subgroup (V ≃ₗ[ℝ] V) :=
  Subgroup.closure ({S.X, signedU S} : Set (V ≃ₗ[ℝ] V))

/-- `lem:dual-data` (c), odd case: original and starred signed groups
act on the same space and are equal. -/
theorem dualSystem_signedGroup (S : RankOneSystem V) (hν : S.ν = -1)
    (cstar : Module.Dual ℝ V)
    (hX : ∀ v, cstar (S.X v) = cstar v)
    (he : cstar S.e = 1)
    (hE : ∀ v, cstar (S.E v) = S.ν * cstar v) :
    signedGroup (dualSystem S cstar hX he hE) = signedGroup S := by
  have hU : (dualSystem S cstar hX he hE).U = S.U := by
    apply LinearEquiv.ext
    intro v
    rw [dualSystem_U, S.U_symm_apply, S.U_apply, hν]
    simp only [neg_one_mul, neg_smul, sub_neg_eq_add]
  have hsign : signedU (dualSystem S cstar hX he hE) = signedU S := by
    simp only [signedU, hU]
  have hA : signedU S * S.X = S.A := by
    apply LinearEquiv.ext
    intro v
    rfl
  unfold signedGroup
  rw [hsign]
  change Subgroup.closure ({S.A, signedU S} : Set (V ≃ₗ[ℝ] V)) = _
  rw [← hA, ← closure_pair_mul]

end HGM.Duality

namespace HGM.Duality

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

@[simp] theorem dualSystem_h (S : RankOneSystem V) (cstar : Module.Dual ℝ V)
    (hX : ∀ v, cstar (S.X v) = cstar v) (he : cstar S.e = 1)
    (hE : ∀ v, cstar (S.E v) = S.ν * cstar v) (v : V) :
    (dualSystem S cstar hX he hE).h v = -cstar v + S.ν * S.φ v := by
  rw [RankOneSystem.h_eq_neg_c_E]
  change -cstar (dualReversal S v) = _
  rw [observation_dualReversal S cstar he hE]
  ring

/-- The characteristic polynomial of `A*=X=-B`, before specializing to a triple. -/
theorem dualSystem_A_charpoly [FiniteDimensional ℝ V]
    (S : RankOneSystem V) (cstar : Module.Dual ℝ V)
    (hX : ∀ v, cstar (S.X v) = cstar v) (he : cstar S.e = 1)
    (hE : ∀ v, cstar (S.E v) = S.ν * cstar v) :
    (dualSystem S cstar hX he hE).A.toLinearMap.charpoly =
      Polynomial.C ((-1 : ℝ) ^ Module.finrank ℝ V) *
        S.B.toLinearMap.charpoly.comp (-Polynomial.X) := by
  have heq : (dualSystem S cstar hX he hE).A.toLinearMap = -S.B.toLinearMap := by
    ext v
    rw [LinearEquiv.coe_coe, dualSystem_A]
    change S.X v = -S.B v
    rw [S.B_apply, neg_neg]
  rw [heq, charpoly_neg]

/-- The characteristic polynomial of `B*=-X*=-A`. -/
theorem dualSystem_B_charpoly [FiniteDimensional ℝ V]
    (S : RankOneSystem V) (cstar : Module.Dual ℝ V)
    (hX : ∀ v, cstar (S.X v) = cstar v) (he : cstar S.e = 1)
    (hE : ∀ v, cstar (S.E v) = S.ν * cstar v) :
    (dualSystem S cstar hX he hE).B.toLinearMap.charpoly =
      Polynomial.C ((-1 : ℝ) ^ Module.finrank ℝ V) *
        S.A.toLinearMap.charpoly.comp (-Polynomial.X) := by
  have heq : (dualSystem S cstar hX he hE).B.toLinearMap = -S.A.toLinearMap := by
    ext v
    rfl
  rw [heq, charpoly_neg]

end HGM.Duality
