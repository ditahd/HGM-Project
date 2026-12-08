import HGM.Monoid.Systems.Paths

/-! # Even path positivity and the paired table

The extra `φ` sign is proved from arbitrarily many legal `U` loops.
It is not an additional path observation or a hypothesis of positivity.
-/

namespace HGM.Reversible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def PathState.toBool : PathState → Bool
  | .C => false
  | .Y => true

theorem pathReached_iff_evenGenerated (S : System V) (hν : S.ν = 1)
    (s : PathState) (v : V) :
    PathReached S s v ↔ ConeSystems.EvenGenerated S.X.toLinearMap S.U.toLinearMap
      S.E.toLinearMap S.e s.toBool v := by
  constructor
  · intro hv
    induction hv with
    | seed => exact .seed
    | edge a hv ih =>
        cases a with
        | loopC => simpa [PathEdge.operator, hν, PathState.toBool] using
            ConeSystems.EvenGenerated.U_C ih
        | shiftC => exact .X_C ih
        | reverseShiftC => simpa [PathEdge.operator, hν, PathState.toBool] using
            ConeSystems.EvenGenerated.XE_C ih
        | shiftY => exact .X_Y ih
        | returnY => exact .negU_Y ih
        | reverseReturnY => exact .UE_Y ih
  · intro hv
    have aux : ∀ b w, ConeSystems.EvenGenerated S.X.toLinearMap S.U.toLinearMap
        S.E.toLinearMap S.e b w → PathReached S (if b then .Y else .C) w := by
      intro b w hw
      induction hw with
      | seed => exact .seed
      | U_C hw ih => simpa [hν] using ih.loopC
      | X_C hw ih => exact ih.shiftC
      | XE_C hw ih => simpa [hν] using ih.reverseShiftC
      | X_Y hw ih => exact ih.shiftY
      | negU_Y hw ih => exact ih.returnY
      | UE_Y hw ih => exact ih.reverseReturnY
    cases s <;> exact aux _ _ hv

theorem PathReached.U_iterate_of_even {S : System V} (hν : S.ν = 1)
    {v : V} (hv : PathReached S .C v) (n : ℕ) :
    PathReached S .C ((S.U^[n]) v) := by
  induction n with
  | zero => simpa using hv
  | succ n ih => simpa only [Function.iterate_succ_apply', hν, one_smul] using ih.loopC

theorem phi_U_iterate_of_even (S : System V) (hν : S.ν = 1) (n : ℕ) (v : V) :
    S.φ ((S.U^[n]) v) = S.φ v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', S.φ_U, hν, one_mul, ih]

theorem c_U_iterate_of_even (S : System V) (hν : S.ν = 1) (n : ℕ) (v : V) :
    S.c ((S.U^[n]) v) = S.c v + (n : ℝ) * S.φ v := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', S.U_apply, map_add, map_smul,
        S.c_e, phi_U_iterate_of_even S hν n v, ih]
      simp only [smul_eq_mul]
      push_cast
      ring

/-- The source's missing even sign follows from all finite legal loops. -/
theorem PathPositive.phi_nonneg_of_even {S : System V} (hpos : PathPositive S)
    (hν : S.ν = 1) {v : V} (hv : PathReached S .C v) : 0 ≤ S.φ v := by
  by_contra hn
  have hp : 0 < -S.φ v := neg_pos.mpr (lt_of_not_ge hn)
  obtain ⟨n, hn⟩ := exists_nat_gt (S.c v / (-S.φ v))
  have hm : S.c v < (n : ℝ) * (-S.φ v) := (div_lt_iff₀ hp).mp hn
  have hc := hpos .C _ (hv.U_iterate_of_even hν n)
  rw [c_U_iterate_of_even S hν] at hc
  nlinarith

theorem PathPositive.h_nonneg_Y {S : System V} (hpos : PathPositive S)
    {v : V} (hv : PathReached S .Y v) : 0 ≤ S.h v := by
  have hc := hpos .C _ hv.returnY
  simpa only [map_neg, S.c_U, neg_neg] using hc

section FiniteDimensional

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- The canonical even certificate uses precisely the two uniform reached sets. -/
noncomputable def evenPathCertificate (S : System W) (hν : S.ν = 1)
    (hpos : PathPositive S) :
    ConeSystems.EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ where
  C := ConeSystems.closedHull {v | PathReached S .C v}
  Y := ConeSystems.closedHull {v | PathReached S .Y v}
  seed := ConeSystems.subset_closedHull .seed
  c_C := ConeSystems.closedHull_nonneg S.c S.c.continuous_of_finiteDimensional
    (hpos .C)
  phi_C := ConeSystems.closedHull_nonneg S.φ S.φ.continuous_of_finiteDimensional
    (fun _ hv => hpos.phi_nonneg_of_even hν hv)
  c_Y := ConeSystems.closedHull_nonneg S.c S.c.continuous_of_finiteDimensional
    (hpos .Y)
  h_Y := ConeSystems.closedHull_nonneg S.h S.h.continuous_of_finiteDimensional
    (fun _ hv => hpos.h_nonneg_Y hv)
  U_C := ConeSystems.closedHull_transition S.U.toLinearMap
    S.U.toLinearMap.continuous_of_finiteDimensional
    (fun _ hv => by simpa [hν] using hv.loopC)
  X_C := ConeSystems.closedHull_transition S.X.toLinearMap
    S.X.toLinearMap.continuous_of_finiteDimensional (fun _ hv => hv.shiftC)
  XE_C := ConeSystems.closedHull_transition (S.X.toLinearMap.comp S.E.toLinearMap)
    (S.X.toLinearMap.comp S.E.toLinearMap).continuous_of_finiteDimensional
    (fun _ hv => by simpa [hν] using hv.reverseShiftC)
  X_Y := ConeSystems.closedHull_transition S.X.toLinearMap
    S.X.toLinearMap.continuous_of_finiteDimensional (fun _ hv => hv.shiftY)
  negU_Y := ConeSystems.closedHull_transition (-S.U.toLinearMap)
    (-S.U.toLinearMap).continuous_of_finiteDimensional (fun _ hv => hv.returnY)
  UE_Y := ConeSystems.closedHull_transition (S.U.toLinearMap.comp S.E.toLinearMap)
    (S.U.toLinearMap.comp S.E.toLinearMap).continuous_of_finiteDimensional
    (fun _ hv => hv.reverseReturnY)

theorem pathPositive_iff_evenPaired (S : System W) (hν : S.ν = 1) :
    PathPositive S ↔ Nonempty (ConeSystems.EvenPaired S.X.toLinearMap
      S.U.toLinearMap S.E.toLinearMap S.e S.c S.h S.φ) := by
  constructor
  · exact fun hpos => ⟨evenPathCertificate S hν hpos⟩
  · rintro ⟨P⟩ s v hv
    have hg := (pathReached_iff_evenGenerated S hν s v).mp hv
    have hm := ConeSystems.even_generated_minimal P hg
    cases s with
    | C => exact P.c_C v hm
    | Y => exact P.c_Y v hm

end FiniteDimensional

end HGM.Reversible
