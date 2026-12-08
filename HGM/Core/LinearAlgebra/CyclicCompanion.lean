import HGM.Core.LinearAlgebra.CyclicBasis
import HGM.Core.Companion.LeveltCompanion
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! Companion coordinates furnished by an arbitrary cyclic vector. -/

noncomputable section

namespace HGM.Core.CyclicTheory

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- In the Krylov basis, an arbitrary cyclic operator is the companion map
of its characteristic polynomial. -/
theorem exists_cyclic_companion_basis (T : Module.End K V) (v : V)
    (hv : Companion.Cyclic T v) {n : ℕ} (hd : Module.finrank K V = n + 1) :
    ∃ b : Module.Basis (Fin (n + 1)) K V,
      (∀ i, b i = (T ^ (i : ℕ)) v) ∧
      b.equivFun.conj T = LeveltTheorem.companion
        (LeveltTheorem.coefficients T.charpoly n) := by
  let b := (Companion.cyclicBasis T v hv).reindex (finCongr hd)
  have hb (i : Fin (n + 1)) : b i = (T ^ (i : ℕ)) v := by
    simp [b, Companion.cyclicBasis_apply]
  have he (i : Fin (n + 1)) : b.equivFun (b i) = LeveltTheorem.epsilon i := by
    ext j
    simp [LeveltTheorem.epsilon_apply, eq_comm]
  have hsi (i : Fin (n + 1)) : b.equivFun.symm (LeveltTheorem.epsilon i) = b i := by
    rw [← he, LinearEquiv.symm_apply_apply]
  have hstep (i : Fin n) : T (b i.castSucc) = b i.succ := by
    rw [hb, hb]
    exact (congrArg (fun f : Module.End K V => f v)
      (pow_succ' T (i : ℕ))).symm
  refine ⟨b, hb, ?_⟩
  have hh := LeveltTheorem.companion_determined_by_shift (b.equivFun.conj T) (fun i => by
    rw [LinearEquiv.conj_apply_apply, hsi, hstep, he])
  simpa only [LinearEquiv.charpoly_conj] using hh

/-- A standard companion map is cyclic at its first coordinate vector. -/
theorem companion_cyclic {n : ℕ} (a : LeveltTheorem.Coordinates K n) :
    Companion.Cyclic (LeveltTheorem.companion a) (LeveltTheorem.epsilon 0) := by
  change Companion.cyclicSpan (LeveltTheorem.companion a) (LeveltTheorem.epsilon 0) = ⊤
  apply top_unique
  rw [← (Pi.basisFun K (Fin (n + 1))).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have h := Companion.mem_cyclicSpan (LeveltTheorem.companion a)
    (LeveltTheorem.epsilon 0) (i : ℕ)
  rw [LeveltTheorem.companion_pow_epsilon_zero a _ i.isLt] at h
  simpa only [Pi.basisFun_apply, LeveltTheorem.epsilon] using h

end HGM.Core.CyclicTheory
