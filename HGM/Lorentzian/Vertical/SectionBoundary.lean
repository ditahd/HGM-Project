import HGM.Lorentzian.Vertical.HalfSpace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The induced metric and finite ideal boundary of a linear section

The boundary is taken in the Euclidean closure of the upper half-space.
At last coordinate one, the chord from a null vector to the pole gives
an explicit approach from inside the section.
-/

noncomputable section

namespace HGM.Lorentzian.HalfSpace

variable {N : ℕ}

/-- The pullback of the negative ambient form along the unit chart has line
element `(‖dy‖² + dh²) / h²`. We evaluate it on arbitrary curve velocities. -/
theorem chart_speed {y : ℝ → EuclideanSpace ℝ (Fin N)} {h : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N)} {b r : ℝ}
    (hy : HasDerivAt y u r) (hh : HasDerivAt h b r) (hp : 0 < h r) :
    ∃ w : HatR N, HasDerivAt (fun t => (h t)⁻¹ • ray (y t, h t)) w r ∧
      -Q2R N w w = (‖u‖ ^ 2 + b ^ 2) / h r ^ 2 := by
  have hr := ((hy.inner ℝ hy).add (hh.pow 2)).prodMk
    (hy.prodMk (hasDerivAt_const r (1 : ℝ)))
  refine ⟨_, (hh.inv hp.ne').smul hr, ?_⟩
  rw [← real_inner_self_eq_norm_sq, Q2R_apply]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    Pi.inv_apply, ray, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hp.ne']
  ring

/-- Points of the Euclidean closure at height zero. This excludes the point at infinity. -/
def finiteBoundary (V : Submodule ℝ (HatR N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | (y, 0) ∈ closure (Subtype.val '' slice V)}

theorem mem_finiteBoundary (V : Submodule ℝ (HatR N)) (he : eHatR N ∈ V)
    (y : EuclideanSpace ℝ (Fin N)) :
    y ∈ finiteBoundary V ↔ bdryHat y ∈ V := by
  constructor
  · have hc : IsClosed (ray ⁻¹' (V : Set (HatR N))) :=
      V.closed_of_finiteDimensional.preimage (by unfold ray; fun_prop)
    have hs : Subtype.val '' slice V ⊆ ray ⁻¹' (V : Set (HatR N)) := by
      rintro _ ⟨p, hp, rfl⟩
      exact (mem_slice V p).mp hp
    intro hy
    have h : ray (y, 0) ∈ V := closure_minimal hs hc hy
    rwa [ray_zero] at h
  · intro hy
    let f : ℝ → EuclideanSpace ℝ (Fin N) × ℝ := fun t =>
      ((1 - t) • y, Real.sqrt ((1 - t) * t * inner ℝ y y + 2 * t))
    have hf : Continuous f := by unfold f; fun_prop
    have hs : Set.Ioo (0 : ℝ) 1 ⊆ f ⁻¹' closure (Subtype.val '' slice V) := by
      intro t ht
      have ht' : 0 < (1 - t) * t * inner ℝ y y + 2 * t :=
        add_pos_of_nonneg_of_pos
          (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) ht.1.le) real_inner_self_nonneg)
          (mul_pos (by norm_num) ht.1)
      let p : Upper N := ⟨f t, Real.sqrt_pos.mpr ht'⟩
      have hr : ray p.val = (1 - t) • bdryHat y + t • eHatR N := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change inner ℝ ((1 - t) • y) ((1 - t) • y) +
            Real.sqrt ((1 - t) * t * inner ℝ y y + 2 * t) ^ 2 =
            (1 - t) * inner ℝ y y + t * 2
          rw [real_inner_smul_left, real_inner_smul_right, Real.sq_sqrt ht'.le]
          ring
        · simp [ray, p, f, bdryHat, eHatR]
        · simp [ray, bdryHat, eHatR]
      apply subset_closure
      refine ⟨p, (mem_slice V p).mpr ?_, rfl⟩
      rw [hr]
      exact V.add_mem (V.smul_mem _ hy) (V.smul_mem _ he)
    have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    have h : f 0 ∈ closure (Subtype.val '' slice V) :=
      closure_minimal hs (isClosed_closure.preimage hf) h0
    simpa [finiteBoundary, f] using h

end HGM.Lorentzian.HalfSpace
