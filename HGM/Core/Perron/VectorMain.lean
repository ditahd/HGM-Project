import HGM.Core.Perron.Vector
import HGM.Core.Perron.Main
import HGM.Core.Perron.DualSpan

noncomputable section

namespace HGM.Perron

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The primal form of `lem:PF`: a unit-circle operator preserving a proper
cone has a nonzero fixed vector in that cone. -/
theorem exists_fixed_vector [Nontrivial E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (T : E →L[ℝ] E)
    (hT : ∀ z ∈ spectrum ℂ (complexMatrix b T), ‖z‖ = 1)
    (K : ProperCone ℝ E)
    (hsalient : ∀ x : E, x ∈ K → -x ∈ K → x = 0)
    (hsolid : (interior (K : Set E)).Nonempty)
    (hTK : ∀ x ∈ K, T x ∈ K) :
    ∃ v : E, v ∈ K ∧ v ≠ 0 ∧ T v = v := by
  have hspan : Submodule.span ℝ (K : Set E) = ⊤ := by
    have ha := K.convex.interior_nonempty_iff_affineSpan_eq_top.mp hsolid
    have hs := affineSpan_insert_zero (k := ℝ) (K : Set E)
    have hzero : (0 : E) ∈ (K : Set E) := K.zero_mem
    rw [Set.insert_eq_of_mem hzero, ha] at hs
    exact SetLike.coe_injective hs.symm
  obtain ⟨l₀, hl₀0, _⟩ := exists_nonzero_nonnegative K hsalient
  letI : Nontrivial (StrongDual ℝ E) := nontrivial_of_ne l₀ 0 hl₀0
  let Kdual := properNonnegativeDual (K : Set E)
  have hdual : ∀ z ∈ spectrum ℂ (complexMatrix (continuousDualBasis b) (pullback T)),
      ‖z‖ = 1 := by
    intro z hz
    rw [spectrum_complexMatrix_pullback b T (pullback T) (fun _ _ => rfl)] at hz
    exact hT z hz
  obtain ⟨L, hL0, hLpos, hLT⟩ := exists_nonnegative_invariant_observation
    (continuousDualBasis b) (pullback T) hdual Kdual
    (nonnegativeDual_salient (K : Set E) hspan)
    (nonnegativeDual_interior_nonempty K hsalient)
    (fun l hl => comp_mem_nonnegativeDual (K : Set E) T hTK hl)
  exact exists_fixed_vector_of_bidually_invariant K T L hL0 hLpos hLT

end HGM.Perron
