import HGM.Core.FreeGroups.PingPongOdd
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Projective ping-pong with finitely many phases

The finite cyclic domain argument in `prop:pingpong` (b), (d).  The
rank-one abstraction does not encode the characteristic polynomial.  The
source dimension bound on the least odd period is stated explicitly;
separation itself proves the exact projective period.
-/

noncomputable section

namespace HGM.PingPong

open scoped Pointwise

/-- The union of the nonzero cyclic phases of a central domain. -/
def phaseDomain {G Ω : Type*} [Group G] [MulAction G Ω]
    (b : G) (C : Set Ω) (n : ℕ) : Set Ω :=
  {p | ∃ k : ℕ, 0 < k ∧ k < n ∧ ∃ x ∈ C, b ^ k • x = p}

/-- Every nonidentity integral power of an element of exact order `n`
is represented by one of the intermediate phases. -/
theorem exists_phase_of_zpow_ne_one {G : Type*} [Group G]
    (b : G) (n : ℕ) (hn : 0 < n) (ho : orderOf b = n)
    (k : ℤ) (hk : b ^ k ≠ 1) :
    ∃ j : ℕ, 0 < j ∧ j < n ∧ b ^ k = b ^ j := by
  let j := (k % (n : ℤ)).toNat
  have hmod0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg _ (by omega)
  have hmodn : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hjcast : (j : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hmod0
  have heq : b ^ k = b ^ j := by
    rw [← zpow_natCast, hjcast, ← ho, zpow_mod_orderOf]
  refine ⟨j, ?_, by omega, heq⟩
  by_contra hj
  have hz : j = 0 := by omega
  exact hk (by simpa [hz] using heq)

/-- Exact order at least three supplies the cardinality condition of the
ping-pong lemma. -/
theorem three_le_card_zpowers_of_orderOf {G : Type*} [Group G]
    (b : G) (hn : 3 ≤ orderOf b) :
    3 ≤ Cardinal.mk (Subgroup.zpowers b) := by
  let f : ULift (Fin 3) → Subgroup.zpowers b := fun i =>
    ⟨b ^ (i.down : ℕ), Subgroup.npow_mem_zpowers b i.down⟩
  have hf : Function.Injective f := by
    intro i j he
    apply ULift.ext
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := b)
    · exact lt_of_lt_of_le i.down.isLt hn
    · exact lt_of_lt_of_le j.down.isLt hn
    · exact congrArg Subtype.val he
  simpa using Cardinal.mk_le_of_injective hf

/-- Finite shift phases and an involutive return map give the odd phased
free product, with the exact orders retained. -/
theorem odd_phase_domains_isFreePair {G Ω : Type*} [Group G] [MulAction G Ω]
    (u b : G) (C : Set Ω) (m : ℕ) (hm : 3 ≤ m)
    (hC : C.Nonempty) (hdis : Disjoint C (phaseDomain b C m))
    (hu2 : u ^ 2 = 1) (hb : orderOf b = m)
    (hreturn : ∀ k : ℕ, 0 < k → k < m → ∀ x ∈ C, u • (b ^ k • x) ∈ C) :
    IsFreePair u b ∧ orderOf u = 2 ∧ orderOf b = m := by
  let Y := phaseDomain b C m
  have hY : Y.Nonempty := by
    obtain ⟨x, hx⟩ := hC
    exact ⟨b • x, 1, by omega, by omega, x, hx, by simp⟩
  have huY : ∀ y ∈ Y, u • y ∈ C := by
    rintro _ ⟨k, hk, hkm, x, hx, rfl⟩
    exact hreturn k hk hkm x hx
  have hune : u ≠ 1 := by
    intro he
    obtain ⟨y, hy⟩ := hY
    have hc := huY y hy
    rw [he, one_smul] at hc
    exact Set.disjoint_left.mp hdis hc hy
  refine ⟨?_, ?_, hb⟩
  · apply isFreePair_of_zpow_domains u b C Y hC hY hdis
      (Or.inr (three_le_card_zpowers_of_orderOf b (by omega)))
    · intro k hk y hy
      rcases zpow_eq_one_or_self_of_square_one u hu2 k with he | he
      · exact (hk he).elim
      · rw [he]
        exact huY y hy
    · intro k hk x hx
      obtain ⟨j, hj, hjm, he⟩ := exists_phase_of_zpow_ne_one b m (by omega) hb k hk
      exact ⟨j, hj, hjm, x, hx, by rw [he]⟩
  · apply (orderOf_eq_iff (by decide : 0 < 2)).mpr
    refine ⟨hu2, ?_⟩
    intro k hk hk0
    have hk1 : k = 1 := by omega
    simpa [hk1] using hune

/-- Reversal preserves the union of all nontrivial finite phases. -/
theorem reversal_preserves_phaseDomain {G Ω : Type*} [Group G] [MulAction G Ω]
    (b e : G) (C : Set Ω) (n : ℕ) (hn : 0 < n) (ho : orderOf b = n)
    (hee : ∀ x : Ω, e • (e • x) = x)
    (heC : ∀ x ∈ C, e • x ∈ C)
    (hrb : ∀ x : Ω, e • (b • (e • x)) = b⁻¹ • x) :
    ∀ y ∈ phaseDomain b C n, e • y ∈ phaseDomain b C n := by
  have hstep : ∀ x : Ω, e • (b • x) = b⁻¹ • (e • x) := by
    intro x
    simpa only [hee] using hrb (e • x)
  have hpow : ∀ k : ℕ, ∀ x : Ω,
      e • (b ^ k • x) = (b⁻¹) ^ k • (e • x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x
      rw [pow_succ', mul_smul, hstep, ih, pow_succ', mul_smul]
  rintro _ ⟨k, hk, hkn, x, hx, rfl⟩
  have hbkn : b ^ k ≠ 1 := ((orderOf_eq_iff hn).mp ho).2 k hkn hk
  have hinv : b ^ (-(k : ℤ)) ≠ 1 := by simpa using hbkn
  obtain ⟨j, hj, hjn, he⟩ := exists_phase_of_zpow_ne_one b n hn ho (-(k : ℤ)) hinv
  refine ⟨j, hj, hjn, e • x, heC x hx, ?_⟩
  rw [hpow]
  have he' : b ^ j = (b⁻¹) ^ k := by simpa using he.symm
  rw [he']

/-- Finite shift phases and a return map preserving its central core give
an infinite return factor. Negative powers land in the reversed core. -/
theorem even_phase_domains_isFreePair {G Ω : Type*} [Group G] [MulAction G Ω]
    (u b e : G) (C₀ : Set Ω) (n : ℕ) (hn : 1 < n)
    (hC : C₀.Nonempty)
    (hdis : Disjoint (C₀ ∪ e • C₀) (phaseDomain b (C₀ ∪ e • C₀) n))
    (hb : orderOf b = n)
    (hee : ∀ x : Ω, e • (e • x) = x)
    (hru : ∀ x : Ω, e • (u • (e • x)) = u⁻¹ • x)
    (hrb : ∀ x : Ω, e • (b • (e • x)) = b⁻¹ • x)
    (huC : ∀ x ∈ C₀, u • x ∈ C₀)
    (hreturn : ∀ k : ℕ, 0 < k → k < n →
      ∀ x ∈ C₀ ∪ e • C₀, u • (b ^ k • x) ∈ C₀) :
    IsFreePair u b ∧ ¬ IsOfFinOrder u ∧ orderOf b = n := by
  let C := C₀ ∪ e • C₀
  let Y := phaseDomain b C n
  have heC : ∀ x ∈ C, e • x ∈ C := by
    intro x hx
    rcases hx with hx | ⟨z, hz, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
    · exact Or.inl (by simpa only [hee] using hz)
  have hY : Y.Nonempty := by
    obtain ⟨x, hx⟩ := hC
    exact ⟨b • x, 1, by omega, hn, x, Or.inl hx, by simp⟩
  have huY : ∀ y ∈ Y, u • y ∈ C₀ := by
    rintro _ ⟨k, hk, hkn, x, hx, rfl⟩
    exact hreturn k hk hkn x hx
  have heY : ∀ y ∈ Y, e • y ∈ Y :=
    reversal_preserves_phaseDomain b e C n (by omega) hb hee heC hrb
  have hdis₀ : Disjoint C₀ Y := hdis.mono_left Set.subset_union_left
  have huinf := not_isOfFinOrder_of_positive_transfers u hY hdis₀.symm huY huC
  refine ⟨?_, huinf, hb⟩
  apply isFreePair_of_zpow_domains u b C Y
    (hC.mono Set.subset_union_left) hY hdis
    (Or.inl (three_le_card_zpowers_of_infinite_order u huinf))
  · intro k hk
    apply reversible_split_zpow_transfer u e hee heY hru huY huC k
    intro he
    exact hk (by simp [he])
  · intro k hk x hx
    obtain ⟨j, hj, hjn, he⟩ := exists_phase_of_zpow_ne_one b n (by omega) hb k hk
    exact ⟨j, hj, hjn, x, hx, by rw [he]⟩

section LinearOrder

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Powers of a scalar linear automorphism act by scalar powers. -/
theorem pow_apply_of_scalar (T : V ≃ₗ[ℝ] V) (r : ℝ)
    (hT : T.toLinearMap = r • LinearMap.id) (k : ℕ) (v : V) :
    (T ^ k) v = r ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, map_smul]
    have ht : T v = r • v := congrArg (fun L : V →ₗ[ℝ] V => L v) hT
    rw [ht, smul_smul, pow_succ]

/-- A finite-order real scalar automorphism is either the identity or its
negative. This derives the scalar restriction used in the antiperiod proof. -/
theorem scalar_of_finite_order (T : V ≃ₗ[ℝ] V) (e : V) (c : V →ₗ[ℝ] ℝ)
    (hce : c e = 1) (N : ℕ) (hN : 0 < N) (hTN : T ^ N = 1)
    (r : ℝ) (hT : T.toLinearMap = r • LinearMap.id) : r = 1 ∨ r = -1 := by
  have hp := congrArg (fun L : V ≃ₗ[ℝ] V => c (L e)) hTN
  change c ((T ^ N) e) = c e at hp
  rw [pow_apply_of_scalar T r hT, map_smul, hce] at hp
  change r ^ N * 1 = 1 at hp
  have hr := (pow_eq_one_iff_of_ne_zero (by omega : N ≠ 0)).mp (by simpa using hp)
  exact hr.imp_right And.left

/-- A nonzero fixed vector forces every scalar power to equal the identity. -/
theorem scalar_power_eq_one_of_fixed (X : V ≃ₗ[ℝ] V) (w : V) (hw : w ≠ 0)
    (hXw : X w = w) (k : ℕ) (r : ℝ)
    (hscalar : (X ^ k).toLinearMap = r • LinearMap.id) : r = 1 := by
  have hpow : ∀ j : ℕ, (X ^ j) w = w := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', LinearEquiv.mul_apply, ih, hXw]
  have he : r • w = (1 : ℝ) • w := by
    rw [one_smul]
    calc
      r • w = (X ^ k) w := (congrArg (fun L : V →ₗ[ℝ] V => L w) hscalar).symm
      _ = w := hpow k
  exact (smul_left_injective ℝ hw) he

/-- The least period remains the exact projective order when `X` has a
nonzero fixed vector. -/
theorem projective_order_of_fixed (X : V ≃ₗ[ℝ] V) (w : V) (hw : w ≠ 0)
    (hXw : X w = w) (m : ℕ) (hm : 0 < m) (hperiod : X ^ m = 1)
    (hmin : ∀ k, 0 < k → X ^ k = 1 → m ≤ k) :
    orderOf (projectiveAction X) = m := by
  apply (orderOf_eq_iff hm).mpr
  refine ⟨by rw [← map_pow, hperiod, map_one], ?_⟩
  intro k hkm hk he
  obtain ⟨r, hr⟩ := scalar_of_projectiveAction_eq_one (X ^ k) (by rwa [map_pow])
  have hr1 := scalar_power_eq_one_of_fixed X w hw hXw k r hr
  have hxk : X ^ k = 1 := by
    ext v
    have hp := congrArg (fun L : V →ₗ[ℝ] V => L v) hr
    simpa [hr1] using hp
  exact (not_le_of_gt hkm) (hmin k hk hxk)

/-- A least antiperiod is exactly the order of the projective action.
The scalar-power restriction is proved over the reals, rather than assumed. -/
theorem projective_order_of_antiperiod (X : V ≃ₗ[ℝ] V)
    (e : V) (c : V →ₗ[ℝ] ℝ) (hce : c e = 1)
    (n : ℕ) (hn : 0 < n) (hanti : X ^ n = LinearEquiv.neg ℝ)
    (hmin : ∀ k, 0 < k → X ^ k = LinearEquiv.neg ℝ → n ≤ k) :
    orderOf (projectiveAction X) = n := by
  have hneg2 : (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) ^ 2 = 1 := by
    ext v
    simp [pow_two]
  have hXN : X ^ (2 * n) = 1 := by
    rw [Nat.mul_comm, pow_mul, hanti, hneg2]
  have hz : (LinearEquiv.neg ℝ : V ≃ₗ[ℝ] V) ≠ 1 := by
    intro he
    have hc := congrArg (fun L : V ≃ₗ[ℝ] V => c (L e)) he
    norm_num [hce] at hc
  apply (orderOf_eq_iff hn).mpr
  refine ⟨?_, ?_⟩
  · rw [← map_pow, hanti]
    exact projectiveAction_eq_one_of_scalar _ (-1) (by ext v; simp)
  · intro k hkn hk he
    obtain ⟨r, hr⟩ := scalar_of_projectiveAction_eq_one (X ^ k) (by rwa [map_pow])
    have hT : (X ^ k) ^ (2 * n) = 1 := by
      rw [← pow_mul, Nat.mul_comm k, pow_mul, hXN, one_pow]
    rcases scalar_of_finite_order (X ^ k) e c hce (2 * n) (by omega) hT r hr with hr1 | hrneg
    · have hxk : X ^ k = 1 := by
        ext v
        have hp := congrArg (fun L : V →ₗ[ℝ] V => L v) hr
        simpa [hr1] using hp
      exact no_small_identity_power_of_least_antiperiod X (LinearEquiv.neg ℝ)
        hz n hanti hmin hk hkn hxk
    · have hxk : X ^ k = LinearEquiv.neg ℝ := by
        ext v
        have hp := congrArg (fun L : V →ₗ[ℝ] V => L v) hr
        simpa [hrneg] using hp
      exact (not_le_of_gt hkn) (hmin k hk hxk)

end LinearOrder

section OddRealization

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- `prop:pingpong` (d), with the source dimension consequence `3 ≤ m`
exposed. Separation proves the exact projective order directly, without
requiring a separate spectral hypothesis. -/
theorem oddPhased_isFreePair (S : RankOneSystem V) (hν : S.ν = -1)
    {d m : ℕ}
    (T : ConeSystems.OddFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h d m) (hsep : T.Separated)
    (hm : 3 ≤ m) :
    IsFreePair (projectiveAction S.U) (projectiveAction S.B) ∧
      orderOf (projectiveAction S.U) = 2 ∧ orderOf (projectiveAction S.B) = m := by
  have hB : projectiveAction S.B = projectiveAction S.X := projectiveAction_neg S.X
  rw [hB]
  have hpow : ∀ k : ℕ, (S.X ^ k).toLinearMap = S.X.toLinearMap ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', LinearEquiv.coe_toLinearMap_mul, ih]
  have hperiod : S.X ^ m = 1 := by
    apply LinearEquiv.toLinearMap_injective
    rw [hpow, T.period]
    rfl
  let C := projectivize (interior (T.C : Set V))
  have hC : C.Nonempty := projectivize_interior_nonempty T.C S.c
    (observation_ne_zero S) T.c_C hsep.1
  have hphase : ∀ k : ℕ, 0 < k → k < m →
      ∀ p ∈ C, (projectiveAction S.X) ^ k • p ∈
        projectivize (interior (ConeSystems.oddPhase S.X.toLinearMap T.C k)) := by
    intro k hk hkm
    rw [← map_pow]
    apply projectiveAction_interior_transfer
    intro v hv
    exact ⟨v, hv, by rw [← hpow]; rfl⟩
  have hdis : Disjoint C (phaseDomain (projectiveAction S.X) C m) := by
    rw [Set.disjoint_left]
    rintro _ hp ⟨k, hk, hkm, q, hq, rfl⟩
    have hpk := hphase k hk hkm q hq
    have hpd : Disjoint C
        (projectivize (interior (ConeSystems.oddPhase S.X.toLinearMap T.C k))) := by
      apply projectivize_disjoint_of_positive_form S.c
      · exact fun _ hv => Separation.positive_on_interior S.c (observation_ne_zero S) T.c_C hv
      · exact fun _ hv => Separation.positive_on_interior S.c (observation_ne_zero S)
          (T.c_Y k hk hkm) hv
      · intro r hr p hp
        have hscale : r • ConeSystems.oddPhase S.X.toLinearMap (T.C : Set V) k ⊆
            ConeSystems.oddPhase S.X.toLinearMap T.C k := by
          rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨r • v, T.C.smul_mem (le_of_lt hr) hv, by simp⟩
        apply interior_mono hscale
        rw [interior_smul₀ (ne_of_gt hr)]
        exact ⟨p, hp, rfl⟩
      · exact hsep.2 k hk hkm
    exact Set.disjoint_left.mp hpd hp hpk
  have hb : orderOf (projectiveAction S.X) = m := by
    apply (orderOf_eq_iff T.period_pos).mpr
    refine ⟨by rw [← map_pow, hperiod, map_one], ?_⟩
    intro k hkm hk he
    obtain ⟨p, hp⟩ := hC
    have hy : p ∈ phaseDomain (projectiveAction S.X) C m :=
      ⟨k, hk, hkm, p, hp, by rw [he, one_smul]⟩
    exact Set.disjoint_left.mp hdis hp hy
  refine odd_phase_domains_isFreePair (projectiveAction S.U) (projectiveAction S.X)
    C m hm hC hdis ?_ hb ?_
  · rw [← map_pow]
    have hu : S.U ^ 2 = 1 := by
      ext v
      change S.U (S.U v) = v
      exact S.U_involutive_of_odd hν v
    rw [hu, map_one]
  · intro k hk hkm p hp
    exact projectiveAction_interior_transfer_neg S.U (T.negU_Y k hk hkm) _
      (hphase k hk hkm p hp)

end OddRealization

section EvenRealization

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The central sign argument applies to the finite-order cone without any
additional geometric assumption. -/
theorem evenPhased_sign_central (S : RankOneSystem V) {n : ℕ}
    (T : ConeSystems.EvenFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ n) :
    ∀ v ∈ reversedInterior S T.C, 0 < separationSign S v := by
  have hp : ∀ v ∈ interior (T.C : Set V), 0 < separationSign S v := by
    intro v hv
    have hc := Separation.positive_on_interior S.c (observation_ne_zero S) T.c_C hv
    have hh : 0 < (-S.h) v := by
      apply Separation.positive_on_interior (-S.h) (neg_previous_observation_ne_zero S)
        (C := (T.C : Set V)) ?_ hv
      intro w hw
      have hc' := T.c_C w hw
      have hphi := T.phi_C w hw
      simp only [RankOneSystem.φ_apply, LinearMap.neg_apply] at *
      linarith
    simpa only [separationSign, LinearMap.neg_apply, mul_neg] using mul_pos hc hh
  intro v hv
  rcases hv with hv | ⟨w, hw, rfl⟩
  · exact hp v hv
  · simpa using hp w hw

/-- `prop:pingpong` (b) for a phased rank-one realization. The source
base condition supplies `1 < n`; the exact projective order is proved
from the least antiperiod, with no scalar-power hypothesis. -/
theorem evenPhased_isFreePair (S : RankOneSystem V) {n : ℕ}
    (T : ConeSystems.EvenFiniteOrder S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
      S.e S.c S.h S.φ n) (hn : 1 < n) :
    IsFreePair (projectiveAction S.U) (projectiveAction S.B) ∧
      ¬ IsOfFinOrder (projectiveAction S.U) ∧ orderOf (projectiveAction S.B) = n := by
  have hB : projectiveAction S.B = projectiveAction S.X := projectiveAction_neg S.X
  rw [hB]
  have hpow : ∀ k : ℕ, (S.X ^ k).toLinearMap = S.X.toLinearMap ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', LinearEquiv.coe_toLinearMap_mul, ih]
  have hanti : S.X ^ n = LinearEquiv.neg ℝ := by
    apply LinearEquiv.toLinearMap_injective
    rw [hpow, T.antiperiod]
    rfl
  have hb : orderOf (projectiveAction S.X) = n :=
    projective_order_of_antiperiod S.X S.e S.c S.c_e n T.antiperiod_pos hanti (by
      intro k hk he
      apply T.least_antiperiod k hk
      rw [← hpow, he]
      rfl)
  let C₀ := projectivize (interior (T.C : Set V))
  let C := C₀ ∪ projectiveAction S.E • C₀
  have hC : C₀.Nonempty := projectivize_interior_nonempty T.C S.c
    (observation_ne_zero S) T.c_C T.interior_C
  have hcentral : C ⊆ projectivize (reversedInterior S T.C) := by
    intro p hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · rcases hp with ⟨v, hv0, hv, rfl⟩
      exact ⟨v, hv0, Or.inl hv, rfl⟩
    · rcases hq with ⟨v, hv0, hv, rfl⟩
      exact ⟨S.E v, S.E.map_ne_zero_iff.mpr hv0, Or.inr ⟨v, hv, rfl⟩, rfl⟩
  have hphase : ∀ k : ℕ, 0 < k → k < n → ∀ p ∈ C,
      (projectiveAction S.X) ^ k • p ∈
        projectivize (interior (ConeSystems.evenPhase S.X.toLinearMap
          S.E.toLinearMap T.C k)) := by
    intro k hk hkn p hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · rw [← map_pow]
      apply projectiveAction_interior_transfer (S.X ^ k) ?_ p hp
      intro v hv
      exact Or.inl ⟨v, hv, by rw [← hpow]; rfl⟩
    · have ht : ∀ v ∈ (T.C : Set V), ((S.X ^ k) * S.E) v ∈
          ConeSystems.evenPhase S.X.toLinearMap S.E.toLinearMap T.C k := by
        intro v hv
        exact Or.inr ⟨v, hv, by rw [← hpow]; rfl⟩
      simpa only [map_mul, map_pow, mul_smul] using
        projectiveAction_interior_transfer ((S.X ^ k) * S.E) ht q hq
  have hdis : Disjoint C (phaseDomain (projectiveAction S.X) C n) := by
    rw [Set.disjoint_left]
    rintro _ hp ⟨k, hk, hkn, q, hq, rfl⟩
    have hpd : Disjoint (projectivize (reversedInterior S T.C))
        (projectivize (interior (ConeSystems.evenPhase S.X.toLinearMap
          S.E.toLinearMap T.C k))) := by
      apply projectivize_disjoint_of_quadratic_sign (separationSign S)
        (separationSign_smul S) (evenPhased_sign_central S T)
      intro v hv
      exact neg_neg_of_pos (mul_pos
        (Separation.positive_on_interior S.c (observation_ne_zero S) (T.c_Y k hk hkn) hv)
        (Separation.positive_on_interior S.h (previous_observation_ne_zero S)
          (T.h_Y k hk hkn) hv))
    exact Set.disjoint_left.mp hpd (hcentral hp) (hphase k hk hkn q hq)
  have hee : ∀ p : Projectivization ℝ V,
      projectiveAction S.E • (projectiveAction S.E • p) = p := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk ℝ (S.E (S.E v)) _ = Projectivization.mk ℝ v hv
      simp only [S.E_involutive]
  have hru : ∀ p : Projectivization ℝ V,
      projectiveAction S.E • (projectiveAction S.U • (projectiveAction S.E • p)) =
        (projectiveAction S.U)⁻¹ • p := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk ℝ (S.E (S.U (S.E v))) _ =
        Projectivization.mk ℝ (S.U.symm v) _
      simp only [S.E_U_E]
  have hrb : ∀ p : Projectivization ℝ V,
      projectiveAction S.E • (projectiveAction S.X • (projectiveAction S.E • p)) =
        (projectiveAction S.X)⁻¹ • p := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      change Projectivization.mk ℝ (S.E (S.X (S.E v))) _ =
        Projectivization.mk ℝ (S.X.symm v) _
      simp only [S.reverse]
  apply even_phase_domains_isFreePair (projectiveAction S.U) (projectiveAction S.X)
    (projectiveAction S.E) C₀ n hn hC hdis hb hee hru hrb
    (projectiveAction_interior_transfer S.U T.U_C)
  intro k hk hkn p hp
  exact projectiveAction_interior_transfer_neg S.U (T.negU_Y k hk hkn) _
    (hphase k hk hkn p hp)

end EvenRealization

end HGM.PingPong
