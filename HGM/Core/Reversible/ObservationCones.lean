import HGM.Core.Reversible.Observation
import HGM.Core.Reversible.ConeSystems
import HGM.Core.Reversible.Separation

/-!
# Cone systems under observation and reachable reduction

The cones in Corollary `cor:table-descent` are actual restrictions and linear
images. Neither closedness nor separation is built into this transport.
-/

noncomputable section

namespace HGM.ObservationCones

open HGM.ConeSystems

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- A map of primitive rank-one realizations. The other observations and the
rank-one operator intertwine as consequences of these primitive identities. -/
structure SystemHom (S : RankOneSystem V) (T : RankOneSystem W) where
  toLinearMap : V →ₗ[ℝ] W
  map_X : ∀ v, toLinearMap (S.X v) = T.X (toLinearMap v)
  map_E : ∀ v, toLinearMap (S.E v) = T.E (toLinearMap v)
  map_e : toLinearMap S.e = T.e
  pull_c : ∀ v, T.c (toLinearMap v) = S.c v

namespace SystemHom

variable {S : RankOneSystem V} {T : RankOneSystem W} (F : SystemHom S T)

 theorem map_X_symm (v : V) : F.toLinearMap (S.X.symm v) = T.X.symm (F.toLinearMap v) := by
  apply T.X.injective
  rw [← F.map_X, S.X.apply_symm_apply, T.X.apply_symm_apply]

 theorem map_X_zpow (n : ℤ) (v : V) :
    F.toLinearMap ((S.X ^ n) v) = (T.X ^ n) (F.toLinearMap v) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by omega]
    simp only [zpow_add, LinearEquiv.mul_apply, zpow_one, F.map_X, ih]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by omega]
    simp only [zpow_add, LinearEquiv.mul_apply, zpow_neg_one]
    change F.toLinearMap (S.X.symm ((S.X ^ (-(n : ℤ))) v)) =
      T.X.symm ((T.X ^ (-(n : ℤ))) (F.toLinearMap v))
    rw [F.map_X_symm, ih]

 theorem pull_h (v : V) : T.h (F.toLinearMap v) = S.h v := by
  rw [T.h_apply, ← F.map_X_symm, F.pull_c, S.h_apply]

 theorem pull_mu (v : V) : T.μ (F.toLinearMap v) = S.μ v := by
  simp only [RankOneSystem.μ_apply, F.pull_c, F.pull_h]

 theorem pull_phi (v : V) : T.φ (F.toLinearMap v) = S.φ v := by
  simp only [RankOneSystem.φ_apply, F.pull_c, F.pull_h]

 theorem map_U (v : V) : F.toLinearMap (S.U v) = T.U (F.toLinearMap v) := by
  simp only [RankOneSystem.U_apply, map_add, map_smul, F.map_e, F.pull_phi]

 include F in
 theorem sign_eq : S.ν = T.ν := by
  have h := F.map_E S.e
  rw [S.E_e, map_smul, F.map_e, T.E_e] at h
  have hc := congrArg T.c h
  simpa only [map_smul, T.c_e, smul_eq_mul, mul_one] using hc

/-- Linear images preserve every even paired sign and transition. -/
def evenMap (P : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
    S.e S.c S.h S.φ) :
    EvenPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h T.φ where
  C := P.C.map F.toLinearMap
  Y := P.Y.map F.toLinearMap
  seed := ⟨S.e, P.seed, F.map_e⟩
  c_C := by rintro _ ⟨v, hv, rfl⟩; change 0 ≤ T.c (F.toLinearMap v); rw [F.pull_c]; exact P.c_C v hv
  phi_C := by rintro _ ⟨v, hv, rfl⟩; change 0 ≤ T.φ (F.toLinearMap v); rw [F.pull_phi]; exact P.phi_C v hv
  c_Y := by rintro _ ⟨v, hv, rfl⟩; change 0 ≤ T.c (F.toLinearMap v); rw [F.pull_c]; exact P.c_Y v hv
  h_Y := by rintro _ ⟨v, hv, rfl⟩; change 0 ≤ T.h (F.toLinearMap v); rw [F.pull_h]; exact P.h_Y v hv
  U_C := by rintro _ ⟨v, hv, rfl⟩; exact ⟨S.U v, P.U_C v hv, F.map_U v⟩
  X_C := by rintro _ ⟨v, hv, rfl⟩; exact ⟨S.X v, P.X_C v hv, F.map_X v⟩
  XE_C := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨S.X (S.E v), P.XE_C v hv, by change F.toLinearMap (S.X (S.E v)) = T.X (T.E (F.toLinearMap v)); rw [F.map_X, F.map_E]⟩
  X_Y := by rintro _ ⟨v, hv, rfl⟩; exact ⟨S.X v, P.X_Y v hv, F.map_X v⟩
  negU_Y := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨-(S.U v), P.negU_Y v hv, by change F.toLinearMap (-(S.U v)) = -(T.U (F.toLinearMap v)); rw [map_neg, F.map_U]⟩
  UE_Y := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨S.U (S.E v), P.UE_Y v hv, by change F.toLinearMap (S.U (S.E v)) = T.U (T.E (F.toLinearMap v)); rw [F.map_U, F.map_E]⟩

/-- The odd paired reversal equality survives an arbitrary linear image. -/
def oddMap (P : OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
    S.e S.c S.h) :
    OddPaired T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h where
  C := P.C.map F.toLinearMap
  Y := P.Y.map F.toLinearMap
  seed := ⟨S.e, P.seed, F.map_e⟩
  c_C := by rintro _ ⟨v, hv, rfl⟩; change 0 ≤ T.c (F.toLinearMap v); rw [F.pull_c]; exact P.c_C v hv
  h_C := by rintro _ ⟨v, hv, rfl⟩; change 0 ≤ T.h (F.toLinearMap v); rw [F.pull_h]; exact P.h_C v hv
  c_Y := by rintro _ ⟨v, hv, rfl⟩; change 0 ≤ T.c (F.toLinearMap v); rw [F.pull_c]; exact P.c_Y v hv
  h_Y := by rintro _ ⟨v, hv, rfl⟩; change 0 ≤ T.h (F.toLinearMap v); rw [F.pull_h]; exact P.h_Y v hv
  negE_C_eq := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨-(S.E v), P.negE_C hv, by change F.toLinearMap (-(S.E v)) = -(T.E (F.toLinearMap v)); rw [map_neg, F.map_E]⟩
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨F.toLinearMap (-(S.E v)), ⟨-(S.E v), P.negE_C hv, rfl⟩, ?_⟩
      change -(T.E (F.toLinearMap (-(S.E v)))) = F.toLinearMap v
      rw [map_neg, F.map_E, map_neg, neg_neg, T.E_involutive]
  X_C := by rintro _ ⟨v, hv, rfl⟩; exact ⟨S.X v, P.X_C v hv, F.map_X v⟩
  X_Y := by rintro _ ⟨v, hv, rfl⟩; exact ⟨S.X v, P.X_Y v hv, F.map_X v⟩
  negU_Y := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨-(S.U v), P.negU_Y v hv, by change F.toLinearMap (-(S.U v)) = -(T.U (F.toLinearMap v)); rw [map_neg, F.map_U]⟩

/-- The same genuine image construction applies to an odd invariant cone. -/
def oddInvariantMap (P : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
    S.e S.c S.h) :
    OddInvariant T.X.toLinearMap T.U.toLinearMap T.E.toLinearMap T.e T.c T.h where
  Z := P.Z.map F.toLinearMap
  seed := ⟨S.e, P.seed, F.map_e⟩
  c_Z := by rintro _ ⟨v, hv, rfl⟩; change 0 ≤ T.c (F.toLinearMap v); rw [F.pull_c]; exact P.c_Z v hv
  h_Z := by rintro _ ⟨v, hv, rfl⟩; change 0 ≤ T.h (F.toLinearMap v); rw [F.pull_h]; exact P.h_Z v hv
  X_Z := by rintro _ ⟨v, hv, rfl⟩; exact ⟨S.X v, P.X_Z v hv, F.map_X v⟩
  negU_Z := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨-(S.U v), P.negU_Z v hv, by change F.toLinearMap (-(S.U v)) = -(T.U (F.toLinearMap v)); rw [map_neg, F.map_U]⟩
  negE_Z := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨-(S.E v), P.negE_Z v hv, by change F.toLinearMap (-(S.E v)) = -(T.E (F.toLinearMap v)); rw [map_neg, F.map_E]⟩

end SystemHom

variable (S : RankOneSystem V)

/-- Shift restricted to the reachable states. -/
def reachableX : S.reachable ≃ₗ[ℝ] S.reachable where
  toFun v := ⟨S.X v, S.X_mem_reachable v.property⟩
  invFun v := ⟨S.X.symm v, S.X_symm_mem_reachable v.property⟩
  left_inv v := by ext; exact S.X.symm_apply_apply v
  right_inv v := by ext; exact S.X.apply_symm_apply v
  map_add' v w := by ext; exact S.X.map_add v w
  map_smul' a v := by ext; exact S.X.map_smul a v

/-- Reversal restricted to the reachable states. -/
def reachableE : S.reachable ≃ₗ[ℝ] S.reachable where
  toFun v := ⟨S.E v, S.E_mem_reachable v.property⟩
  invFun v := ⟨S.E v, S.E_mem_reachable v.property⟩
  left_inv v := by ext; exact S.E_involutive v
  right_inv v := by ext; exact S.E_involutive v
  map_add' v w := by ext; exact S.E.map_add v w
  map_smul' a v := by ext; exact S.E.map_smul a v

/-- The primitive rank-one system on `V_e`. -/
def reachableSystem : RankOneSystem S.reachable where
  ν := S.ν
  ν_sq := S.ν_sq
  X := reachableX S
  E := reachableE S
  e := ⟨S.e, S.e_mem_reachable⟩
  c := S.c.comp S.reachable.subtype
  E_involutive v := by ext; exact S.E_involutive v
  reverse v := by ext; exact S.reverse v
  c_E v := S.c_E v
  c_e := S.c_e
  E_e := by ext; exact S.E_e

/-- The reachable inclusion is a map of primitive realizations. -/
def reachableInclusion : SystemHom (reachableSystem S) S where
  toLinearMap := S.reachable.subtype
  map_X _ := rfl
  map_E _ := rfl
  map_e := rfl
  pull_c _ := rfl

@[simp] theorem reachableU_coe (v : S.reachable) :
    ((reachableSystem S).U v : V) = S.U v :=
  (reachableInclusion S).map_U v

/-- Reachability becomes full after restricting to the reachable states. -/
 theorem reachableSystem_reachable : (reachableSystem S).reachable = ⊤ := by
  apply top_unique
  intro v _
  have hgen : ∀ w (hw : w ∈ S.reachable), (⟨w,hw⟩ : S.reachable) ∈ (reachableSystem S).reachable := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨n,rfl⟩ := hw
      have hi := (reachableInclusion S).map_X_zpow n (reachableSystem S).e
      have heq : (⟨(S.X ^ n) S.e, Observation.zpow_e_mem_reachable S.X S.e n⟩ : S.reachable) =
          ((reachableSystem S).X ^ n) (reachableSystem S).e := Subtype.ext hi.symm
      simpa only [heq] using Observation.zpow_e_mem_reachable
        (reachableSystem S).X (reachableSystem S).e n
    | zero => exact (reachableSystem S).reachable.zero_mem
    | add x y hx hy hix hiy => exact (reachableSystem S).reachable.add_mem hix hiy
    | smul a x hx hix => exact (reachableSystem S).reachable.smul_mem a hix
  exact hgen v v.property

/-- The forward `A` orbit spans any finite-dimensional fully reachable
rank-one realization. This is an elementary rank-one change-of-generator
argument and does not require coprime characteristic polynomials. -/
 theorem A_cyclic_of_reachable_top [FiniteDimensional ℝ V]
    (hreach : S.reachable = ⊤) :
    Submodule.span ℝ (Set.range (fun n : ℕ => (S.A.toLinearMap ^ n) S.e)) = ⊤ := by
  let P := Submodule.span ℝ (Set.range (fun n : ℕ => (S.A.toLinearMap ^ n) S.e))
  have he : S.e ∈ P := by
    simpa only [pow_zero, Module.End.one_apply] using (Submodule.subset_span
      (Set.mem_range_self 0) : (S.A.toLinearMap ^ 0) S.e ∈ P)
  have hA : ∀ v ∈ P, S.A v ∈ P := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨n,rfl⟩ := hv
      simpa only [pow_succ', Module.End.mul_apply] using
        (Submodule.subset_span (Set.mem_range_self (n+1)) : (S.A.toLinearMap ^ (n+1)) S.e ∈ P)
    | zero => simpa only [map_zero] using P.zero_mem
    | add v w hv hw hiv hiw => simpa only [map_add] using P.add_mem hiv hiw
    | smul a v hv hiv => simpa only [map_smul] using P.smul_mem a hiv
  have hX : ∀ v ∈ P, S.X v ∈ P := by
    intro v hv
    have heq : S.X v = -(S.A v) - S.φ (S.X v) • S.e := by
      simp only [S.A_apply, S.U_apply, neg_neg]
      abel
    rw [heq]
    exact P.sub_mem (P.neg_mem (hA v hv)) (P.smul_mem _ he)
  have hU : ∀ v ∈ P, S.U v ∈ P := by
    intro v hv
    rw [S.U_apply]
    exact P.add_mem hv (P.smul_mem _ he)
  apply top_unique
  rw [← hreach]
  exact S.reachable_minimal P he hX hU

/-- Restrict both even cones to the reachable subspace. -/
def evenRestrict (P : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
    S.e S.c S.h S.φ) :
    EvenPaired (reachableSystem S).X.toLinearMap (reachableSystem S).U.toLinearMap
      (reachableSystem S).E.toLinearMap (reachableSystem S).e
      (reachableSystem S).c (reachableSystem S).h (reachableSystem S).φ where
  C := P.C.comap S.reachable.subtype
  Y := P.Y.comap S.reachable.subtype
  seed := P.seed
  c_C v hv := P.c_C v hv
  phi_C v hv := by rw [← (reachableInclusion S).pull_phi]; exact P.phi_C v hv
  c_Y v hv := P.c_Y v hv
  h_Y v hv := by rw [← (reachableInclusion S).pull_h]; exact P.h_Y v hv
  U_C v hv := by change ((reachableSystem S).U v : V) ∈ P.C; rw [reachableU_coe]; exact P.U_C v hv
  X_C v hv := P.X_C v hv
  XE_C v hv := P.XE_C v hv
  X_Y v hv := P.X_Y v hv
  negU_Y v hv := by change -((reachableSystem S).U v : V) ∈ P.C; rw [reachableU_coe]; exact P.negU_Y v hv
  UE_Y v hv := by change ((reachableSystem S).U ((reachableSystem S).E v) : V) ∈ P.C; rw [reachableU_coe]; exact P.UE_Y v hv

/-- Restrict the odd paired cones to `V_e`. -/
def oddRestrict (P : OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
    S.e S.c S.h) :
    OddPaired (reachableSystem S).X.toLinearMap (reachableSystem S).U.toLinearMap
      (reachableSystem S).E.toLinearMap (reachableSystem S).e
      (reachableSystem S).c (reachableSystem S).h where
  C := P.C.comap S.reachable.subtype
  Y := P.Y.comap S.reachable.subtype
  seed := P.seed
  c_C v hv := P.c_C v hv
  h_C v hv := by rw [← (reachableInclusion S).pull_h]; exact P.h_C v hv
  c_Y v hv := P.c_Y v hv
  h_Y v hv := by rw [← (reachableInclusion S).pull_h]; exact P.h_Y v hv
  negE_C_eq := by
    apply Set.Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact P.negE_C hv
    · intro v hv
      refine ⟨-((reachableSystem S).E v), P.negE_C hv, ?_⟩
      ext
      change -(S.E (-(S.E v))) = (v : V)
      rw [map_neg, neg_neg, S.E_involutive]
  X_C v hv := P.X_C v hv
  X_Y v hv := P.X_Y v hv
  negU_Y v hv := by change -((reachableSystem S).U v : V) ∈ P.C; rw [reachableU_coe]; exact P.negU_Y v hv

/-- Restrict an invariant odd cone to `V_e`. -/
def oddInvariantRestrict (P : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
    S.e S.c S.h) :
    OddInvariant (reachableSystem S).X.toLinearMap (reachableSystem S).U.toLinearMap
      (reachableSystem S).E.toLinearMap (reachableSystem S).e
      (reachableSystem S).c (reachableSystem S).h where
  Z := P.Z.comap S.reachable.subtype
  seed := P.seed
  c_Z v hv := P.c_Z v hv
  h_Z v hv := by rw [← (reachableInclusion S).pull_h]; exact P.h_Z v hv
  X_Z v hv := P.X_Z v hv
  negU_Z v hv := by change -((reachableSystem S).U v : V) ∈ P.Z; rw [reachableU_coe]; exact P.negU_Z v hv
  negE_Z v hv := P.negE_Z v hv

/-- The observation quotient intertwines the primitive data. -/
def observationHom : SystemHom (reachableSystem S) S.reduced where
  toLinearMap := S.toReduced
  map_X v := by ext n; exact S.observation_X v n
  map_E v := by ext n; exact S.observation_E v n
  map_e := by ext n; rfl
  pull_c _ := rfl

/-- Corollary `cor:table-descent`, even design. -/
def evenDescent (P : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
    S.e S.c S.h S.φ) :
    EvenPaired S.reduced.X.toLinearMap S.reduced.U.toLinearMap S.reduced.E.toLinearMap
      S.reduced.e S.reduced.c S.reduced.h S.reduced.φ :=
  (observationHom S).evenMap (evenRestrict S P)

/-- Corollary `cor:table-descent`, odd design. -/
def oddDescent (P : OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
    S.e S.c S.h) :
    OddPaired S.reduced.X.toLinearMap S.reduced.U.toLinearMap S.reduced.E.toLinearMap
      S.reduced.e S.reduced.c S.reduced.h :=
  (observationHom S).oddMap (oddRestrict S P)

/-- Odd invariant cones descend by the same restriction and quotient image. -/
def oddInvariantDescent (P : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
    S.e S.c S.h) :
    OddInvariant S.reduced.X.toLinearMap S.reduced.U.toLinearMap S.reduced.E.toLinearMap
      S.reduced.e S.reduced.c S.reduced.h :=
  (observationHom S).oddInvariantMap (oddInvariantRestrict S P)

/-- The reduced cone is literally `σ(C ∩ V_e)`, with no closure added. -/
 theorem mem_evenDescent_C (P : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
    S.e S.c S.h S.φ) (a : S.observedReachable) :
    a ∈ (evenDescent S P).C ↔ ∃ v, ∃ hv : v ∈ S.reachable, v ∈ P.C ∧ S.toReduced ⟨v,hv⟩ = a := by
  constructor
  · rintro ⟨v,hv,ha⟩
    exact ⟨v,v.property,hv,ha⟩
  · rintro ⟨v,hv,hC,ha⟩
    exact ⟨⟨v,hv⟩,hC,ha⟩

 theorem mem_evenDescent_Y (P : EvenPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
    S.e S.c S.h S.φ) (a : S.observedReachable) :
    a ∈ (evenDescent S P).Y ↔ ∃ v, ∃ hv : v ∈ S.reachable, v ∈ P.Y ∧ S.toReduced ⟨v,hv⟩ = a := by
  constructor
  · rintro ⟨v,hv,ha⟩
    exact ⟨v,v.property,hv,ha⟩
  · rintro ⟨v,hv,hY,ha⟩
    exact ⟨⟨v,hv⟩,hY,ha⟩

 theorem mem_oddDescent_C (P : OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
    S.e S.c S.h) (a : S.observedReachable) :
    a ∈ (oddDescent S P).C ↔ ∃ v, ∃ hv : v ∈ S.reachable, v ∈ P.C ∧ S.toReduced ⟨v,hv⟩ = a := by
  constructor
  · rintro ⟨v,hv,ha⟩
    exact ⟨v,v.property,hv,ha⟩
  · rintro ⟨v,hv,hC,ha⟩
    exact ⟨⟨v,hv⟩,hC,ha⟩

 theorem mem_oddDescent_Y (P : OddPaired S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
    S.e S.c S.h) (a : S.observedReachable) :
    a ∈ (oddDescent S P).Y ↔ ∃ v, ∃ hv : v ∈ S.reachable, v ∈ P.Y ∧ S.toReduced ⟨v,hv⟩ = a := by
  constructor
  · rintro ⟨v,hv,ha⟩
    exact ⟨v,v.property,hv,ha⟩
  · rintro ⟨v,hv,hY,ha⟩
    exact ⟨⟨v,hv⟩,hY,ha⟩

 theorem mem_oddInvariantDescent (P : OddInvariant S.X.toLinearMap S.U.toLinearMap S.E.toLinearMap
    S.e S.c S.h) (a : S.observedReachable) :
    a ∈ (oddInvariantDescent S P).Z ↔ ∃ v, ∃ hv : v ∈ S.reachable, v ∈ P.Z ∧ S.toReduced ⟨v,hv⟩ = a := by
  constructor
  · rintro ⟨v,hv,ha⟩
    exact ⟨v,v.property,hv,ha⟩
  · rintro ⟨v,hv,hZ,ha⟩
    exact ⟨⟨v,hv⟩,hZ,ha⟩

/-- An injective linear map preserves the manuscript's no-line condition. -/
 theorem salient_map (L : V →ₗ[ℝ] W) (hinj : Function.Injective L)
    (C : PointedCone ℝ V) (hC : Salient (C : Set V)) : Salient (C.map L : Set W) := by
  rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,hneg⟩
  have heq : w = -v := hinj (by simpa only [map_neg] using hneg)
  have hz := hC v hv (heq ▸ hw)
  simp only [hz, map_zero]

/-- Restriction to a subspace always preserves the no-line condition. -/
 theorem salient_comap_subtype (P : Submodule ℝ V) (C : PointedCone ℝ V)
    (hC : Salient (C : Set V)) : Salient (C.comap P.subtype : Set P) := by
  intro v hv hn
  apply Subtype.ext
  exact hC v hv hn

section TopologicalTransport

variable [TopologicalSpace V] [TopologicalSpace W]

/-- Interiors transport under a linear equivalence when both directions are
continuous. These conditions hold for finite-dimensional coordinate changes. -/
 theorem interior_map_equiv (L : V ≃ₗ[ℝ] W) (hc : Continuous L)
    (hi : Continuous L.symm) (C : PointedCone ℝ V) :
    interior (C.map L.toLinearMap : Set W) = L '' interior (C : Set V) := by
  let H : V ≃ₜ W := { L.toEquiv with continuous_toFun := hc, continuous_invFun := hi }
  change interior (H '' (C : Set V)) = H '' interior (C : Set V)
  exact (H.image_interior _).symm

 theorem interior_nonempty_map_equiv (L : V ≃ₗ[ℝ] W) (hc : Continuous L)
    (hi : Continuous L.symm) (C : PointedCone ℝ V)
    (hC : (interior (C : Set V)).Nonempty) :
    (interior (C.map L.toLinearMap : Set W)).Nonempty := by
  rw [interior_map_equiv L hc hi C]
  exact hC.image L

/-- Separation is preserved by a genuine coordinate isomorphism. Arbitrary
quotient images are deliberately excluded from this assertion. -/
 theorem disjoint_interiors_map_equiv (L : V ≃ₗ[ℝ] W) (hc : Continuous L)
    (hi : Continuous L.symm) (C Y : PointedCone ℝ V)
    (hCY : Disjoint (interior (C : Set V)) (interior (Y : Set V))) :
    Disjoint (interior (C.map L.toLinearMap : Set W))
      (interior (Y.map L.toLinearMap : Set W)) := by
  rw [interior_map_equiv L hc hi C, interior_map_equiv L hc hi Y]
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,hu,heu⟩ ⟨v,hv,hev⟩
  have huv : u = v := L.injective (heu.trans hev.symm)
  subst v
  exact Set.disjoint_left.mp hCY hu hv

 theorem interior_nonempty_map_of_open (L : V →ₗ[ℝ] W) (hopen : IsOpenMap L)
    (C : PointedCone ℝ V) (hC : (interior (C : Set V)).Nonempty) :
    (interior (C.map L : Set W)).Nonempty := by
  obtain ⟨v,hv⟩ := hC
  exact ⟨L v, hopen.image_interior_subset (C : Set V) ⟨v,hv,rfl⟩⟩

end TopologicalTransport

/-- The actual quotient kernel is precisely the invisible states inside
`V_e`, as in the manuscript. -/
 theorem toReduced_ker : LinearMap.ker S.toReduced = S.invisible.comap S.reachable.subtype := by
  ext v
  change S.toReduced v = 0 ↔ S.observation v = 0
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

 theorem toReduced_injective_iff : Function.Injective S.toReduced ↔
    S.invisible.comap S.reachable.subtype = ⊥ := by
  rw [← LinearMap.ker_eq_bot, toReduced_ker]

section FiniteDimensionalInterior

variable {Vn : Type*} [NormedAddCommGroup Vn] [NormedSpace ℝ Vn]
  [FiniteDimensional ℝ Vn] (Sn : RankOneSystem Vn)

/-- The actual even descended cones have nonempty interior. Surjective
observation is an open map; no claim about closedness is used. -/
 theorem evenDescent_interior_nonempty
    (P : EvenPaired Sn.X.toLinearMap Sn.U.toLinearMap Sn.E.toLinearMap Sn.e Sn.c Sn.h Sn.φ) :
    (interior ((evenDescent Sn P).C : Set Sn.observedReachable)).Nonempty ∧
      (interior ((evenDescent Sn P).Y : Set Sn.observedReachable)).Nonempty := by
  let R := reachableSystem Sn
  let P0 := evenRestrict Sn P
  have hcyc : Submodule.span ℝ (Set.range (fun n : ℕ => (R.A.toLinearMap ^ n) R.e)) = ⊤ :=
    A_cyclic_of_reachable_top R (reachableSystem_reachable Sn)
  have hcyc' : Submodule.span ℝ (Set.range (fun n : ℕ =>
      ((-R.U.toLinearMap.comp R.X.toLinearMap) ^ n) R.e)) = ⊤ := hcyc
  have hXopen : IsOpenMap R.X := R.X.toLinearMap.isOpenMap_of_finiteDimensional R.X.surjective
  obtain ⟨hC,hY⟩ := P0.interior_nonempty hXopen hcyc'
  have hsurj : Function.Surjective Sn.toReduced := by
    intro a
    obtain ⟨v,hv⟩ := a.property
    exact ⟨v, Subtype.ext hv⟩
  letI : FiniteDimensional ℝ Sn.observedReachable :=
    FiniteDimensional.of_surjective Sn.toReduced hsurj
  have hopen : IsOpenMap Sn.toReduced := Sn.toReduced.isOpenMap_of_finiteDimensional hsurj
  exact ⟨interior_nonempty_map_of_open Sn.toReduced hopen P0.C hC,
    interior_nonempty_map_of_open Sn.toReduced hopen P0.Y hY⟩

 theorem oddDescent_interior_nonempty
    (P : OddPaired Sn.X.toLinearMap Sn.U.toLinearMap Sn.E.toLinearMap Sn.e Sn.c Sn.h) :
    (interior ((oddDescent Sn P).C : Set Sn.observedReachable)).Nonempty ∧
      (interior ((oddDescent Sn P).Y : Set Sn.observedReachable)).Nonempty := by
  let R := reachableSystem Sn
  let P0 := oddRestrict Sn P
  have hcyc : Submodule.span ℝ (Set.range (fun n : ℕ => (R.A.toLinearMap ^ n) R.e)) = ⊤ :=
    A_cyclic_of_reachable_top R (reachableSystem_reachable Sn)
  have hC : (interior (P0.C : Set Sn.reachable)).Nonempty :=
    HGM.Separation.interior_nonempty_of_cyclic P0.C R.A.toLinearMap R.e P0.seed
      (fun v hv => P0.negU_Y _ (P0.X_C v hv)) hcyc
  have hXopen : IsOpenMap R.X := R.X.toLinearMap.isOpenMap_of_finiteDimensional R.X.surjective
  have hY := HGM.ConeSystems.cone_image_interior_nonempty hXopen hC P0.X_C
  have hsurj : Function.Surjective Sn.toReduced := by
    intro a
    obtain ⟨v,hv⟩ := a.property
    exact ⟨v, Subtype.ext hv⟩
  letI : FiniteDimensional ℝ Sn.observedReachable :=
    FiniteDimensional.of_surjective Sn.toReduced hsurj
  have hopen : IsOpenMap Sn.toReduced := Sn.toReduced.isOpenMap_of_finiteDimensional hsurj
  exact ⟨interior_nonempty_map_of_open Sn.toReduced hopen P0.C hC,
    interior_nonempty_map_of_open Sn.toReduced hopen P0.Y hY⟩

end FiniteDimensionalInterior

/-- A scalar functional descends through reachable observation exactly when
it vanishes on the actual observation kernel. This is the additional check
for a separating form described after Corollary `cor:table-descent`. -/
 theorem functional_descends_iff (ell : S.reachable →ₗ[ℝ] ℝ) :
    (∃ reducedEll : S.observedReachable →ₗ[ℝ] ℝ, reducedEll.comp S.toReduced = ell) ↔
      LinearMap.ker S.toReduced ≤ LinearMap.ker ell := by
  constructor
  · rintro ⟨reducedEll, heq⟩ v hv
    rw [← heq, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp hv, map_zero]
  · intro hker
    let red : S.observedReachable →ₗ[ℝ] ℝ :=
      ((LinearMap.ker S.toReduced).liftQ ell hker).comp
        (S.toReduced.quotKerEquivOfSurjective
          (by intro a; obtain ⟨v,hv⟩ := a.property; exact ⟨v, Subtype.ext hv⟩)).symm.toLinearMap
    refine ⟨red, ?_⟩
    ext v
    simp only [red, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

/-- The descended scalar form, constructed by the quotient universal
property rather than by selecting representatives. -/
def descendedFunctional (ell : S.reachable →ₗ[ℝ] ℝ)
    (hker : LinearMap.ker S.toReduced ≤ LinearMap.ker ell) :
    S.observedReachable →ₗ[ℝ] ℝ :=
  ((LinearMap.ker S.toReduced).liftQ ell hker).comp
    (S.toReduced.quotKerEquivOfSurjective
      (by intro a; obtain ⟨v,hv⟩ := a.property; exact ⟨v, Subtype.ext hv⟩)).symm.toLinearMap

@[simp] theorem descendedFunctional_apply (ell : S.reachable →ₗ[ℝ] ℝ)
    (hker : LinearMap.ker S.toReduced ≤ LinearMap.ker ell) (v : S.reachable) :
    descendedFunctional S ell hker (S.toReduced v) = ell v := by
  simp only [descendedFunctional, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

 theorem descendedFunctional_ne_zero (ell : S.reachable →ₗ[ℝ] ℝ)
    (hker : LinearMap.ker S.toReduced ≤ LinearMap.ker ell) (hne : ell ≠ 0) :
    descendedFunctional S ell hker ≠ 0 := by
  intro hz
  apply hne
  ext v
  have h := descendedFunctional_apply S ell hker v
  rw [hz, LinearMap.zero_apply] at h
  exact h.symm

/-- Opposite signs of a nonzero form survive observation once the form
vanishes on the observation kernel. This proves separation of the actual
image interiors without assuming that a general quotient preserves it. -/
 theorem observation_images_disjoint_interiors (C Y : PointedCone ℝ S.reachable)
    (ell : S.reachable →ₗ[ℝ] ℝ)
    (hker : LinearMap.ker S.toReduced ≤ LinearMap.ker ell) (hne : ell ≠ 0)
    (hC : ∀ v ∈ C, 0 ≤ ell v) (hY : ∀ v ∈ Y, ell v ≤ 0) :
    Disjoint (interior (C.map S.toReduced : Set S.observedReachable))
      (interior (Y.map S.toReduced : Set S.observedReachable)) := by
  apply HGM.Separation.disjoint_interiors (descendedFunctional S ell hker)
    (descendedFunctional_ne_zero S ell hker hne)
  · rintro _ ⟨v,hv,rfl⟩
    change 0 ≤ descendedFunctional S ell hker (S.toReduced v)
    rw [descendedFunctional_apply]
    exact hC v hv
  · rintro _ ⟨v,hv,rfl⟩
    change descendedFunctional S ell hker (S.toReduced v) ≤ 0
    rw [descendedFunctional_apply]
    exact hY v hv

/-- Injectivity is sufficient for every scalar separator to descend. -/
 theorem observation_images_disjoint_interiors_of_injective
    (hinj : Function.Injective S.toReduced) (C Y : PointedCone ℝ S.reachable)
    (ell : S.reachable →ₗ[ℝ] ℝ) (hne : ell ≠ 0)
    (hC : ∀ v ∈ C, 0 ≤ ell v) (hY : ∀ v ∈ Y, ell v ≤ 0) :
    Disjoint (interior (C.map S.toReduced : Set S.observedReachable))
      (interior (Y.map S.toReduced : Set S.observedReachable)) := by
  apply observation_images_disjoint_interiors S C Y ell _ hne hC hY
  rw [LinearMap.ker_eq_bot.mpr hinj]
  exact bot_le

end HGM.ObservationCones
