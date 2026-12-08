import HGM.Core.FreeGroups.PingPongLinear
import HGM.Core.Reversible.RankOnePositivity
import HGM.Core.Model.NoZTwo
import HGM.Core.Model.MeyerThinness

/-! # Odd-period linear amalgam and arbitrary-period density/thinness

Supplies the odd-period linear amalgamated product structure of Theorem 6.2(d)
and the density/thinness conclusions of Corollary 6.7 without requiring an
even shift period.
-/

noncomputable section

open Polynomial Monoid HGM.PingPong

namespace HGM.PingPong

/-- The two standard factors in the odd-period branch of Theorem 6.2(d):
`(C₂ × C₂)` and `C_{2m}`. -/
abbrev OrthAmalgamFactors (m : ℕ) :=
  Factors (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) (Multiplicative (ZMod (2 * m)))

/-- The common `C₂` maps to the second factor on the left and to the order-2
element `evenHalf m` on the right. -/
def oddAmalgamMaps (m : ℕ) : ∀ i, Multiplicative (ZMod 2) →* OrthAmalgamFactors m i
  | false => MonoidHom.inr _ _
  | true => cyclicPowerHom (evenHalf m) 2 (evenHalf_sq m)

theorem oddAmalgamMaps_injective (m : ℕ) (hm : m ≠ 0) :
    ∀ i, Function.Injective (oddAmalgamMaps m i) := by
  intro i
  cases i
  · intro a b hab
    exact congrArg Prod.snd hab
  · apply cyclicPowerHom_injective (evenHalf m) 2 (evenHalf_sq m)
    apply orderOf_eq_prime (evenHalf_sq m)
    intro he
    have he0 : (m : ZMod (2 * m)) = 0 := congrArg Multiplicative.toAdd he
    have hd : 2 * m ∣ m := (ZMod.natCast_eq_zero_iff m (2 * m)).mp he0
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd
    omega

/-- The standard central amalgam `(C₂ × C₂) *_{C₂} C_{2m}`. -/
abbrev OrthAmalgam (m : ℕ) := PushoutI (oddAmalgamMaps m)

/-- Odd-period branch of the abstract linear lift of a projective free product
`C₂ * C_m` where `u² = 1` and `b^m = z` is a central nontrivial involution. -/
def oddPeriod_linearEquiv
    {G P : Type*} [Group G] [Group P] (π : G →* P) (u b z : G) (m : ℕ)
    (hfree : IsFreePair (π u) (π b))
    (hu : orderOf (π u) = 2) (hu2 : u ^ 2 = 1)
    (hb : orderOf (π b) = m) (hbm : b ^ m = z)
    (hz2 : z ^ 2 = 1) (hz : z ≠ 1) (hzc : z ∈ Subgroup.center G) :
    OrthAmalgam m ≃* ↥(Subgroup.zpowers u ⊔ Subgroup.zpowers b) := by
  have hb2m : b ^ (2 * m) = 1 := by
    rw [mul_comm 2 m, pow_mul, hbm, hz2]
  have hπz : π z = 1 := by
    rw [← hbm, map_pow, ← hb, pow_orderOf_eq_one]
  let α : Subgroup.zpowers (π u) := ⟨π u, Subgroup.mem_zpowers _⟩
  have hα2 : α ^ 2 = 1 := Subtype.ext (by
    change (π u) ^ 2 = 1
    rw [← map_pow, hu2, map_one])
  have hα_ord : orderOf α = 2 := by
    rw [Subgroup.orderOf_mk]
    exact hu
  let β : Subgroup.zpowers (π b) := ⟨π b, Subgroup.mem_zpowers _⟩
  have hβ2m : β ^ (2 * m) = 1 := Subtype.ext (by
    change (π b) ^ (2 * m) = 1
    rw [← map_pow, hb2m, map_one])
  let C := Multiplicative (ZMod 2)
  let Q := Factors (Subgroup.zpowers (π u)) (Subgroup.zpowers (π b))
  let qU : C × C →* Subgroup.zpowers (π u) :=
    (cyclicPowerHom α 2 hα2).comp (MonoidHom.fst _ _)
  let qB : Multiplicative (ZMod (2 * m)) →* Subgroup.zpowers (π b) :=
    cyclicPowerHom β (2 * m) hβ2m
  let q : ∀ i, OrthAmalgamFactors m i →* Q i := fun i => match i with
    | false => qU
    | true => qB
  have hqU_inj : Function.Injective (cyclicPowerHom α 2 hα2) :=
    cyclicPowerHom_injective α 2 hα2 hα_ord
  have hqsurj : ∀ i, Function.Surjective (q i) := by
    intro i
    cases i
    · rintro ⟨x, k, rfl⟩
      refine ⟨(Multiplicative.ofAdd (k : ZMod 2), 1), ?_⟩
      apply Subtype.ext
      change ((cyclicPowerHom α 2 hα2) (Multiplicative.ofAdd (k : ZMod 2)) : P) = (π u) ^ k
      have he := congrArg Subtype.val (cyclicPowerHom_int α 2 hα2 k)
      simpa only [Subgroup.coe_zpow, α] using he
    · rintro ⟨x, k, rfl⟩
      refine ⟨Multiplicative.ofAdd (k : ZMod (2 * m)), ?_⟩
      apply Subtype.ext
      change (qB (Multiplicative.ofAdd (k : ZMod (2 * m))) : P) = (π b) ^ k
      have he := congrArg Subtype.val (cyclicPowerHom_int β (2 * m) hβ2m k)
      simpa only [Subgroup.coe_zpow, β] using he
  have hqker : ∀ i, (q i).ker = (oddAmalgamMaps m i).range := by
    intro i
    cases i
    · ext x
      constructor
      · intro hx
        have hx1 : x.1 = 1 := hqU_inj (by simpa only [qU, MonoidHom.comp_apply, map_one] using hx)
        refine ⟨x.2, ?_⟩
        exact Prod.ext hx1.symm rfl
      · rintro ⟨c, rfl⟩
        change cyclicPowerHom α 2 hα2 1 = 1
        exact map_one _
    · apply Subgroup.ext
      intro x
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
      have hxk : x = Multiplicative.ofAdd (k : ZMod (2 * m)) :=
        congrArg Multiplicative.ofAdd hk.symm
      rw [hxk]
      constructor
      · intro hx
        have hp : (π b) ^ k = 1 := by
          have he := congrArg Subtype.val (cyclicPowerHom_int β (2 * m) hβ2m k)
          calc
            (π b) ^ k = (qB (Multiplicative.ofAdd (k : ZMod (2 * m))) : P) := by
              simpa only [Subgroup.coe_zpow, β] using he.symm
            _ = 1 := congrArg Subtype.val hx
        have hd : (m : ℤ) ∣ k := by
          simpa only [hb] using orderOf_dvd_iff_zpow_eq_one.mpr hp
        obtain ⟨t, ht⟩ := hd
        refine ⟨Multiplicative.ofAdd (t : ZMod 2), ?_⟩
        change cyclicPowerHom (evenHalf m) 2 (evenHalf_sq m)
          (Multiplicative.ofAdd (t : ZMod 2)) = Multiplicative.ofAdd (k : ZMod (2 * m))
        rw [cyclicPowerHom_int]
        apply Multiplicative.toAdd.injective
        change t • (m : ZMod (2 * m)) = (k : ZMod (2 * m))
        simp only [ht, Int.cast_mul, Int.cast_natCast, zsmul_eq_mul]
        exact mul_comm _ _
      · rintro ⟨c, hc⟩
        obtain ⟨t, ht⟩ := ZMod.intCast_surjective c.toAdd
        have hct : c = Multiplicative.ofAdd (t : ZMod 2) :=
          congrArg Multiplicative.ofAdd ht.symm
        rw [← hc, hct]
        change qB (cyclicPowerHom (evenHalf m) 2 (evenHalf_sq m)
          (Multiplicative.ofAdd (t : ZMod 2))) = 1
        rw [cyclicPowerHom_int, map_zpow]
        have hhalf : qB (evenHalf m) = 1 := by
          apply Subtype.ext
          change ((cyclicPowerHom β (2 * m) hβ2m)
            (Multiplicative.ofAdd (m : ZMod (2 * m))) : P) = 1
          rw [cyclicPowerHom_nat]
          change (π b) ^ m = 1
          rw [← hb, pow_orderOf_eq_one]
        simp [hhalf]
  have hcentral : ∀ i c, oddAmalgamMaps m i c ∈ Subgroup.center (OrthAmalgamFactors m i) := by
    intro i c
    rw [Subgroup.mem_center_iff]
    intro x
    cases i
    · exact @mul_comm (C × C) _ x (oddAmalgamMaps m false c)
    · exact @mul_comm (Multiplicative (ZMod (2 * m))) _ x (oddAmalgamMaps m true c)
  let k : C →* G := cyclicPowerHom z 2 hz2
  let fU : C × C →* G := (cyclicPowerHom u 2 hu2).noncommCoprod k (by
    intro a c
    have hkc : k c ∈ Subgroup.center G := by
      obtain ⟨t, ht⟩ := ZMod.intCast_surjective c.toAdd
      have hc : c = Multiplicative.ofAdd (t : ZMod 2) :=
        congrArg Multiplicative.ofAdd ht.symm
      rw [hc]
      change cyclicPowerHom z 2 hz2 (Multiplicative.ofAdd (t : ZMod 2)) ∈ Subgroup.center G
      rw [cyclicPowerHom_int]
      exact (Subgroup.center G).zpow_mem hzc t
    exact Subgroup.mem_center_iff.mp hkc _)
  let fB : Multiplicative (ZMod (2 * m)) →* G := cyclicPowerHom b (2 * m) hb2m
  let f : ∀ i, OrthAmalgamFactors m i →* G := factorMaps fU fB
  have hf : ∀ i, (f i).comp (oddAmalgamMaps m i) = k := by
    intro i
    cases i
    · apply MonoidHom.ext
      intro c
      change cyclicPowerHom u 2 hu2 1 * k c = k c
      simp
    · apply MonoidHom.ext
      intro c
      obtain ⟨t, ht⟩ := ZMod.intCast_surjective c.toAdd
      have hc : c = Multiplicative.ofAdd (t : ZMod 2) :=
        congrArg Multiplicative.ofAdd ht.symm
      rw [hc]
      change fB (cyclicPowerHom (evenHalf m) 2 (evenHalf_sq m)
        (Multiplicative.ofAdd (t : ZMod 2))) = k (Multiplicative.ofAdd (t : ZMod 2))
      rw [cyclicPowerHom_int, map_zpow]
      have hfBm : fB (evenHalf m) = z := by
        change cyclicPowerHom b (2 * m) hb2m (Multiplicative.ofAdd (m : ZMod (2 * m))) = z
        rw [cyclicPowerHom_nat, hbm]
      rw [hfBm]
      exact (cyclicPowerHom_int z 2 hz2 t).symm
  let r : ∀ i, Q i →* P :=
    factorMaps (Subgroup.zpowers (π u)).subtype (Subgroup.zpowers (π b)).subtype
  have hproj : ∀ i, π.comp (f i) = (r i).comp (q i) := by
    intro i
    cases i
    · apply MonoidHom.ext
      intro x
      obtain ⟨t₁, ht₁⟩ := ZMod.intCast_surjective x.1.toAdd
      obtain ⟨t₂, ht₂⟩ := ZMod.intCast_surjective x.2.toAdd
      have hx1 : x.1 = Multiplicative.ofAdd (t₁ : ZMod 2) :=
        congrArg Multiplicative.ofAdd ht₁.symm
      have hx2 : x.2 = Multiplicative.ofAdd (t₂ : ZMod 2) :=
        congrArg Multiplicative.ofAdd ht₂.symm
      change π (cyclicPowerHom u 2 hu2 x.1 * k x.2) =
        ((cyclicPowerHom α 2 hα2 x.1) : P)
      rw [hx1, hx2, cyclicPowerHom_int]
      change π (u ^ t₁ * cyclicPowerHom z 2 hz2 (Multiplicative.ofAdd (t₂ : ZMod 2))) =
        ((cyclicPowerHom α 2 hα2 (Multiplicative.ofAdd (t₁ : ZMod 2))) : P)
      rw [cyclicPowerHom_int, cyclicPowerHom_int, map_mul, map_zpow, map_zpow, hπz,
        one_zpow, mul_one]
      rfl
    · apply MonoidHom.ext
      intro x
      obtain ⟨t, ht⟩ := ZMod.intCast_surjective x.toAdd
      have hx : x = Multiplicative.ofAdd (t : ZMod (2 * m)) :=
        congrArg Multiplicative.ofAdd ht.symm
      change π (fB x) = (qB x : P)
      rw [hx]
      change π (cyclicPowerHom b (2 * m) hb2m (Multiplicative.ofAdd (t : ZMod (2 * m)))) =
        ((cyclicPowerHom β (2 * m) hβ2m) (Multiplicative.ofAdd (t : ZMod (2 * m))) : P)
      rw [cyclicPowerHom_int, cyclicPowerHom_int]
      simp only [map_zpow, Subgroup.coe_zpow, β]
  let ψ : OrthAmalgam m →* G := PushoutI.lift f k hf
  have hinj : Function.Injective ψ := centralPushoutLift_injective (oddAmalgamMaps m) q
    hqker hcentral hqsurj f k hf π r hproj hfree
    (cyclicPowerHom_injective z 2 hz2 (orderOf_eq_prime hz2 hz))
  let S := Subgroup.zpowers u ⊔ Subgroup.zpowers b
  have hzS : z ∈ S := by
    rw [← hbm]
    exact (show Subgroup.zpowers b ≤ S from le_sup_right) (Subgroup.npow_mem_zpowers b m)
  have hkS : ∀ c, k c ∈ S := by
    intro c
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective c.toAdd
    have hc : c = Multiplicative.ofAdd (t : ZMod 2) :=
      congrArg Multiplicative.ofAdd ht.symm
    rw [hc]
    change cyclicPowerHom z 2 hz2 (Multiplicative.ofAdd (t : ZMod 2)) ∈ S
    rw [cyclicPowerHom_int]
    exact S.zpow_mem hzS t
  have hrange : ψ.range = S := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      induction x using PushoutI.induction_on with
      | of i x =>
        simp only [ψ, PushoutI.lift_of]
        cases i
        · obtain ⟨t, ht⟩ := ZMod.intCast_surjective x.1.toAdd
          have hx1 : x.1 = Multiplicative.ofAdd (t : ZMod 2) :=
            congrArg Multiplicative.ofAdd ht.symm
          change cyclicPowerHom u 2 hu2 x.1 * k x.2 ∈ S
          rw [hx1, cyclicPowerHom_int]
          exact S.mul_mem ((show Subgroup.zpowers u ≤ S from le_sup_left)
            (Subgroup.zpow_mem_zpowers u t)) (hkS _)
        · obtain ⟨t, ht⟩ := ZMod.intCast_surjective x.toAdd
          have hc : x = Multiplicative.ofAdd (t : ZMod (2 * m)) :=
            congrArg Multiplicative.ofAdd ht.symm
          change fB x ∈ S
          rw [hc]
          change cyclicPowerHom b (2 * m) hb2m (Multiplicative.ofAdd (t : ZMod (2 * m))) ∈ S
          rw [cyclicPowerHom_int]
          exact (show Subgroup.zpowers b ≤ S from le_sup_right) (Subgroup.zpow_mem_zpowers b t)
      | base c => simpa [ψ] using hkS c
      | mul x y hx hy => simpa only [map_mul] using S.mul_mem hx hy
    · apply sup_le
      · apply Subgroup.zpowers_le.mpr
        refine ⟨PushoutI.of false (Multiplicative.ofAdd (1 : ZMod 2), 1), ?_⟩
        change ψ (PushoutI.of false (Multiplicative.ofAdd (1 : ZMod 2), 1)) = u
        simp only [ψ, PushoutI.lift_of]
        change cyclicPowerHom u 2 hu2 (Multiplicative.ofAdd (1 : ZMod 2)) * k 1 = u
        rw [cyclicPowerHom_one, map_one, mul_one]
      · apply Subgroup.zpowers_le.mpr
        refine ⟨PushoutI.of true (Multiplicative.ofAdd (1 : ZMod (2 * m))), ?_⟩
        simp only [ψ, PushoutI.lift_of]
        exact cyclicPowerHom_one b (2 * m) hb2m
  exact (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)

@[simp] theorem oddPeriod_linearEquiv_scalar
    {G P : Type*} [Group G] [Group P] (π : G →* P) (u b z : G) (m : ℕ)
    (hfree : IsFreePair (π u) (π b))
    (hu : orderOf (π u) = 2) (hu2 : u ^ 2 = 1)
    (hb : orderOf (π b) = m) (hbm : b ^ m = z)
    (hz2 : z ^ 2 = 1) (hz : z ≠ 1) (hzc : z ∈ Subgroup.center G) :
    ((oddPeriod_linearEquiv π u b z m hfree hu hu2 hb hbm hz2 hz hzc
      (PushoutI.base (oddAmalgamMaps m) (Multiplicative.ofAdd (1 : ZMod 2))) :
      ↥(Subgroup.zpowers u ⊔ Subgroup.zpowers b)) : G) = z := by
  simpa only [oddPeriod_linearEquiv, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply, PushoutI.lift_base] using
      cyclicPowerHom_one z 2 hz2

end HGM.PingPong

namespace HGM.Triple

open HGM.SignedPowers

private def oddPeriod_linear_certified (T : Triple) {m : ℕ}
    (C : ConeSystems.OddFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.d m)
    (hsep : C.Separated) (hm : Odd m) :
    { E : OrthAmalgam m ≃* ↥(Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B) //
      ((E (Monoid.PushoutI.base (oddAmalgamMaps m)
        (Multiplicative.ofAdd (1 : ZMod 2)))) :
        (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)) = LinearEquiv.neg ℝ } := by
  have hp := T.oddFiniteOrder_projective_pingpong C hsep
  have hν : T.system.ν = -1 := by simpa [Triple.nu] using C.dimension_odd.neg_one_pow (α := ℝ)
  have hu2 : T.system.U ^ 2 = 1 := by
    apply LinearEquiv.ext
    intro v
    change T.system.U (T.system.U v) = v
    exact T.system.U_involutive_of_odd hν v
  have hXpow : T.system.X ^ m = 1 := pow_eq_one_of_linearMap T.system.X C.period
  have hBpow : T.system.B ^ m = LinearEquiv.neg ℝ := by
    rw [T.system.B_pow_eq_neg_pow_mul_X_pow m,
      pow_eq_self_of_odd (LinearEquiv.neg ℝ) negEquiv_sq hm, hXpow, mul_one]
  let z : T.ModelSpace ≃ₗ[ℝ] T.ModelSpace := LinearEquiv.neg ℝ
  have hz2 : z ^ 2 = 1 := negEquiv_sq
  have hz : z ≠ 1 := negEquiv_ne_one_of_observation T.system.e T.system.c T.system.c_e
  have hzc : z ∈ Subgroup.center (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace) := negEquiv_mem_center
  refine ⟨(oddPeriod_linearEquiv projectiveAction T.system.U T.system.B z m
    hp.1 hp.2.1 hu2 hp.2.2 hBpow hz2 hz hzc).trans
      (MulEquiv.subgroupCongr (generated_A_B_eq_generated_U_B T.system).symm), ?_⟩
  change ((oddPeriod_linearEquiv projectiveAction T.system.U T.system.B z m
    hp.1 hp.2.1 hu2 hp.2.2 hBpow hz2 hz hzc
      (Monoid.PushoutI.base (oddAmalgamMaps m) (Multiplicative.ofAdd (1 : ZMod 2)))) :
      (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)) = z
  exact oddPeriod_linearEquiv_scalar projectiveAction T.system.U T.system.B z m
    hp.1 hp.2.1 hu2 hp.2.2 hBpow hz2 hz hzc

/-- Theorem 6.2(d), odd-period linear group presentation: when an orthogonal
finite-order cone certificate has odd least period `m ≥ 3`, the linear group
`⟨A, B⟩` is isomorphic to `(C₂ × C₂) *_{C₂} C_{2m}` with common central element `-I`. -/
def oddFiniteOrder_odd_period_linear_group (T : Triple) {m : ℕ}
    (C : ConeSystems.OddFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.d m)
    (hsep : C.Separated) (hm : Odd m) :
    OrthAmalgam m ≃* ↥(Subgroup.zpowers T.system.A ⊔ Subgroup.zpowers T.system.B) :=
  (T.oddPeriod_linear_certified C hsep hm).val

@[simp] theorem oddPhased_odd_period_linear_group_scalar (T : Triple) {m : ℕ}
    (C : ConeSystems.OddFiniteOrder T.system.X.toLinearMap T.system.U.toLinearMap
      T.system.E.toLinearMap T.system.e T.system.c T.system.h T.d m)
    (hsep : C.Separated) (hm : Odd m) :
    ((T.oddFiniteOrder_odd_period_linear_group C hsep hm
      (Monoid.PushoutI.base (oddAmalgamMaps m) (Multiplicative.ofAdd (1 : ZMod 2)))) :
      (T.ModelSpace ≃ₗ[ℝ] T.ModelSpace)) = LinearEquiv.neg ℝ :=
  (T.oddPeriod_linear_certified C hsep hm).property

/-- Both parities of `m`: any separated `OddFiniteOrder` certificate produces positivity
in odd dimension. -/
theorem oddPhased_positiveAdmissible (T : Triple) (ho : Odd T.d) {m : ℕ}
    (C : T.OddPhasedSystem m) : T.PositiveAdmissible := by
  refine ⟨T.admissible_of_odd_dimension ho, Or.inr ⟨ho, ?_⟩⟩
  exact T.system.positiveOdd_of_oddPhased (T.system_sign_odd ho) C

/-- Corollary 6.7 (arbitrary period): Zariski density in `O(Ω)` follows from any
finite-order orthogonal cone certificate in odd dimension `≥ 3`. -/
theorem oddPhased_model_density (T : Triple) (ho : Odd T.d) (hd3 : 3 ≤ T.d) {m : ℕ}
    (C : T.OddPhasedSystem m) :
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexOmega :=
  T.model_positive_density_odd (Or.inl (T.oddPhased_positiveAdmissible ho C)) ho hd3

/-- Corollary 6.7 (arbitrary period, non-Lorentzian / isotropic): a separated finite-order
orthogonal cone certificate in odd dimension `≥ 5` gives infinite index, Zariski density,
and thinness whenever the rational form has a nonzero isotropic vector (with no evenness
restriction on the period `m`). -/
theorem oddPhased_thin_of_isotropic (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (ho : Odd T.d) (hd5 : 5 ≤ T.d) {m : ℕ}
    (C : T.OddPhasedSystem m) (hsep : C.Separated)
    (u : T.rationalStates) (hu : u ≠ 0)
    (hiso : T.integralOrthogonalForm P Q hP hQ u u = 0) :
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexOmega ∧
    T.ModelThin P Q hP hQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  have hdens := T.oddPhased_model_density ho (by omega) C
  have hno : ∀ f : Multiplicative (ℤ × ℤ) →* T.modelGeneratedGroup, ¬ Function.Injective f :=
    T.model_no_zTwo_of_projective_isFreePair (T.oddFiniteOrder_projective_pingpong C hsep).1
  have hisoO : T.integralOmegaForm P Q hP hQ u u = 0 := by
    change -T.integralOmegaForm P Q hP hQ u u = 0 at hiso
    linarith
  have hidx := T.model_orthogonal_integral_index_eq_zero_of_isotropic P Q hP hQ ho (by omega)
    u hu hisoO hno
  have hsymp : HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.SymplecticGeneration.symplecticGroup T.complexOmega := by
    rw [hdens]
    ext g
    rfl
  have hm := (T.modelThin_iff_integral_index_eq_zero P Q hP hQ hsymp).mpr hidx
  exact ⟨hdens, hm, (HGM.CompanionCoordinates.thin_iff_modelThin T P Q hP hQ).mpr hm⟩

/-- Corollary 6.7 (arbitrary period, odd degree `≥ 5`): Meyer supplies the rational
isotropic vector automatically for any integral triple of odd degree `≥ 5` admitting a
separated finite-order cone certificate (whether Lorentzian or not). -/
theorem oddPhased_thin_of_separated (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (ho : Odd T.d) (hd5 : 5 ≤ T.d) {m : ℕ}
    (C : T.OddPhasedSystem m) (hsep : C.Separated) :
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexOmega ∧
    T.ModelThin P Q hP hQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ := by
  have hp := T.oddPhased_positiveAdmissible ho C
  obtain ⟨u, hu, hiso⟩ := T.positive_odd_rational_isotropic P Q hP hQ hp ho (by omega)
  exact T.oddPhased_thin_of_isotropic P Q hP hQ ho hd5 C hsep u hu hiso

/-- Compatibility wrapper for `oddPhased_thin_of_separated` retaining the non-Lorentzian
hypothesis when called in a non-Lorentzian context. -/
theorem oddPhased_thin_of_nonLorentzian (T : Triple) (P Q : ℤ[X])
    (hP : P.map (Int.castRingHom ℝ) = T.p.poly)
    (hQ : Q.map (Int.castRingHom ℝ) = T.q.poly)
    (ho : Odd T.d) (hd5 : 5 ≤ T.d) (_hnot : ¬ T.Lorentzian) {m : ℕ}
    (C : T.OddPhasedSystem m) (hsep : C.Separated) :
    HGM.Zariski.linearClosure T.modelComplexBasis T.complexGeneratedGroup =
      HGM.OrthogonalGeneration.orthogonalGroup T.complexOmega ∧
    T.ModelThin P Q hP hQ ∧
    HGM.CompanionCoordinates.Thin T P Q hP hQ :=
  T.oddPhased_thin_of_separated P Q hP hQ ho hd5 C hsep

end HGM.Triple
