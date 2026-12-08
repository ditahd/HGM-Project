import HGM.Core.Reversible.ConeSystems
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith

/-!
# Separation by an observation functional

The elementary separation argument used in `thm:products` (a), (b): a
nonzero linear form nonnegative on a set is strictly positive at every
interior point.  Continuity of the functional is not needed.
-/

namespace HGM.Separation

open Set Filter Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- A nonzero real linear form takes a negative value. -/
theorem exists_negative (l : Module.Dual ℝ V) (hl : l ≠ 0) : ∃ v, l v < 0 := by
  classical
  have he : ∃ v, l v ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hl
    ext v
    exact hn v
  rcases he with ⟨v,hv⟩
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · exact ⟨v,hneg⟩
  · exact ⟨-v, by simpa using neg_neg_of_pos hpos⟩

/-- Interior points of a nonnegative region of a nonzero linear form
have strictly positive value. -/
theorem positive_on_interior (l : Module.Dual ℝ V) (hl : l ≠ 0)
    {C : Set V} (hC : ∀ v ∈ C, 0 ≤ l v) {x : V} (hx : x ∈ interior C) :
    0 < l x := by
  have hx0 := hC x (interior_subset hx)
  by_contra hnot
  have hzero : l x = 0 := le_antisymm (le_of_not_gt hnot) hx0
  obtain ⟨v,hv⟩ := exists_negative l hl
  have hc : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hn : C ∈ 𝓝 x := mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
  have hp : (fun t : ℝ => x + t • v) ⁻¹' C ∈ 𝓝 (0 : ℝ) := by
    apply hc.continuousAt.preimage_mem_nhds
    simpa using hn
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hp
  have ht : x + (ε/2) • v ∈ C := by
    apply hball
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
    rw [abs_of_pos (by linarith)]
    linarith
  have hi := hC _ ht
  simp only [map_add, map_smul, smul_eq_mul, hzero, zero_add] at hi
  nlinarith

/-- Opposite weak signs of a nonzero form separate interiors. -/
theorem disjoint_interiors (l : Module.Dual ℝ V) (hl : l ≠ 0)
    {C Y : Set V} (hC : ∀ v ∈ C, 0 ≤ l v) (hY : ∀ v ∈ Y, l v ≤ 0) :
    Disjoint (interior C) (interior Y) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hp := positive_on_interior l hl hC hx
  have hn := hY x (interior_subset hy)
  linarith

/-- The cyclic-seed interior argument used after product observation.
Only the single return map preserving C is needed. -/
theorem interior_nonempty_of_cyclic {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (C : PointedCone ℝ W) (A : Module.End ℝ W) (e : W) (he : e ∈ C)
    (hA : ∀ v ∈ C, A v ∈ C)
    (hcyclic : Submodule.span ℝ (Set.range (fun n : ℕ => (A ^ n) e)) = ⊤) :
    (interior (C : Set W)).Nonempty := by
  have hn : ∀ n : ℕ, (A ^ n) e ∈ C := by
    intro n
    induction n with
    | zero => simpa using he
    | succ n ih => simpa [pow_succ', Module.End.mul_apply] using hA _ ih
  apply HGM.ConeSystems.cone_interior_nonempty
  apply top_unique
  rw [← hcyclic]
  apply Submodule.span_mono
  rintro _ ⟨n,rfl⟩
  exact hn n

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- A cone separated from all its intermediate phases rules out every
smaller positive identity power. -/
theorem period_lower_bound_of_separation (X : V ≃ₗ[ℝ] V) (D : Set V) (m : ℕ)
    (hInt : (interior D).Nonempty)
    (hsep : ∀ k, 0 < k → k < m →
      Disjoint (interior D) (interior ((fun v => (X ^ k) v) '' D)))
    (k : ℕ) (hk : 0 < k) (hXk : X ^ k = 1) : m ≤ k := by
  by_contra hnot
  have hd := hsep k hk (lt_of_not_ge hnot)
  have hid : (fun v => (X ^ k) v) = id := by
    funext v
    rw [hXk]
    rfl
  have hd' : Disjoint (interior D) (interior D) := by
    simpa only [hid, Set.image_id] using hd
  obtain ⟨v,hv⟩ := hInt
  exact Set.disjoint_left.mp hd' hv hv

end HGM.Separation
