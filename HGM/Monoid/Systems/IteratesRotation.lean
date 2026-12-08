import HGM.Monoid.Systems.Iterates

/-! # The explicit two-dimensional phased rotation table

This is Example `ex:phased-rotation` of Part I, in its displayed
coordinates rather than an abstract isomorphic realization.
-/

noncomputable section

namespace HGM.Reversible.FiniteOrderRotation

def shift : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun a := (a.2, -a.1)
  invFun a := (-a.2, a.1)
  left_inv := by intro a; ext <;> simp
  right_inv := by intro a; ext <;> simp
  map_add' := by intros; ext <;> simp [add_comm]
  map_smul' := by intros; ext <;> simp

def reversal : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := LinearEquiv.prodComm ℝ ℝ ℝ

/-- The primitive data displayed in the paper. -/
def system : System (ℝ × ℝ) where
  ν := 1
  ν_sq := by norm_num
  X := shift
  E := reversal
  e := (1, 1)
  c := LinearMap.fst ℝ ℝ ℝ
  E_involutive := by intro a; rfl
  reverse := by intro a; ext <;> rfl
  c_E := by intro a; change a.2 = -(-a.2); simp
  c_e := rfl
  E_e := by simp [reversal]

@[simp] theorem shift_apply (a : ℝ × ℝ) : system.X a = (a.2, -a.1) := rfl
@[simp] theorem reversal_apply (a : ℝ × ℝ) : system.E a = (a.2, a.1) := rfl
@[simp] theorem c_apply (a : ℝ × ℝ) : system.c a = a.1 := rfl
@[simp] theorem h_apply (a : ℝ × ℝ) : system.h a = -a.2 := rfl
@[simp] theorem phi_apply (a : ℝ × ℝ) : system.φ a = a.2 - a.1 := by
  simp only [RankOneSystem.φ_apply, c_apply, h_apply]
  ring
@[simp] theorem U_apply (a : ℝ × ℝ) : system.U a = (a.2, 2 * a.2 - a.1) := by
  rw [RankOneSystem.U_apply, phi_apply]
  ext <;> simp [system]; ring
@[simp] theorem A_apply (a : ℝ × ℝ) : system.A a = (a.1, 2 * a.1 + a.2) := by
  rw [RankOneSystem.A_apply, shift_apply, U_apply]
  ext <;> simp; ring

/-- The first displayed phased return in the example. -/
theorem negUX_apply (a : ℝ × ℝ) : -system.U (system.X a) = (a.1, 2 * a.1 + a.2) :=
  A_apply a

/-- The second displayed phased return in the example. -/
theorem negUXE_apply (a : ℝ × ℝ) :
    -system.U (system.X (system.E a)) = (a.2, a.1 + 2 * a.2) := by
  rw [reversal_apply, shift_apply, U_apply]
  ext <;> simp

theorem negUX_eq_UEXE (a : ℝ × ℝ) :
    -system.U (system.X a) = system.U (system.E (system.X (system.E a))) := by
  simp only [shift_apply, reversal_apply, U_apply]
  ext <;> simp; ring

theorem negUXE_eq_UEX (a : ℝ × ℝ) :
    -system.U (system.X (system.E a)) = system.U (system.E (system.X a)) := by
  simp only [shift_apply, reversal_apply, U_apply]
  ext <;> simp; ring

theorem reduced : Reduced system := by
  constructor
  · apply top_unique
    intro a _
    have he := system.e_mem_reachable
    have hx := system.X_mem_reachable he
    have hv := system.reachable.add_mem
      (system.reachable.smul_mem ((a.1 + a.2) / 2) he)
      (system.reachable.smul_mem ((a.1 - a.2) / 2) hx)
    convert hv using 1; ext <;> simp [system, shift] <;> ring
  · apply le_antisymm
    · intro a ha
      change a = 0
      have h0 := congrFun ha (0 : ℤ)
      have h1 := congrFun ha (1 : ℤ)
      have ha0 : a.1 = 0 := by simpa [RankOneSystem.observation_apply] using h0
      have ha1 : a.2 = 0 := by simpa [RankOneSystem.observation_apply] using h1
      exact Prod.ext ha0 ha1
    · exact bot_le

theorem standing : Standing system := by
  refine ⟨reduced, ?_, ?_⟩
  · constructor
    · intro a b hab
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg Prod.snd hab
      simp only [Prod.fst_add, Prod.snd_add, shift_apply] at h1 h2
      exact Prod.ext (by linarith) (by linarith)
    · intro a
      refine ⟨((a.1 - a.2) / 2, (a.1 + a.2) / 2), ?_⟩
      ext <;> simp <;> ring
  · constructor
    · intro a b hab
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg Prod.snd hab
      simp only [Prod.fst_add, Prod.snd_add, A_apply] at h1 h2
      exact Prod.ext (by linarith) (by linarith)
    · intro a
      refine ⟨(a.1 / 2, (a.2 - a.1) / 2), ?_⟩
      change (a.1 / 2, (a.2 - a.1) / 2) +
        system.A (a.1 / 2, (a.2 - a.1) / 2) = a
      rw [A_apply]
      ext <;> dsimp <;> ring

/-- The table's actual cone is `0 ≤ a₀ ≤ a₁`. -/
def cone : PointedCone ℝ (ℝ × ℝ) where
  carrier := {a | 0 ≤ a.1 ∧ a.1 ≤ a.2}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact ⟨add_nonneg ha.1 hb.1, add_le_add ha.2 hb.2⟩
  smul_mem' := by
    intro r a ha
    exact ⟨mul_nonneg r.property ha.1, mul_le_mul_of_nonneg_left ha.2 r.property⟩

@[simp] theorem mem_cone (a : ℝ × ℝ) : a ∈ cone ↔ 0 ≤ a.1 ∧ a.1 ≤ a.2 := Iff.rfl

theorem antiperiod : system.X.toLinearMap ^ 2 = -LinearMap.id := by
  ext <;> simp [pow_succ, Module.End.mul_apply]

theorem least_antiperiod (k : ℕ) (hk : 0 < k)
    (ha : system.X.toLinearMap ^ k = -LinearMap.id) : 2 ≤ k := by
  by_contra h
  have hk1 : k = 1 := by omega
  subst k
  have hh := congrArg (fun f : Module.End ℝ (ℝ × ℝ) => (f (1, 0)).1) ha
  norm_num at hh

theorem cone_closed : IsClosed (cone : Set (ℝ × ℝ)) :=
  (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_snd)

theorem cone_interior : (interior (cone : Set (ℝ × ℝ))).Nonempty := by
  have ho : IsOpen {a : ℝ × ℝ | 0 < a.1 ∧ a.1 < a.2} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_snd)
  have hs : {a : ℝ × ℝ | 0 < a.1 ∧ a.1 < a.2} ⊆ (cone : Set (ℝ × ℝ)) :=
    fun _ ha => ⟨ha.1.le, ha.2.le⟩
  exact ⟨(1, 2), (interior_maximal hs ho) (by norm_num)⟩

/-- The closed cone with the displayed coordinates is a genuine least-antiperiod table. -/
def table : SymplecticPhasedTable system 2 where
  antiperiod_pos := by norm_num
  antiperiod := antiperiod
  least_antiperiod := least_antiperiod
  C := cone
  closed_C := cone_closed
  interior_C := cone_interior
  seed := by change 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1; norm_num
  c_C := by intro a ha; exact ha.1
  phi_C := by intro a ha; rw [phi_apply]; linarith [ha.2]
  c_Y := by
    intro k hk hkn y hy
    have hk1 : k = 1 := by omega
    subst k
    rcases hy with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · change 0 ≤ a.2
      linarith [ha.1, ha.2]
    · exact ha.1
  h_Y := by
    intro k hk hkn y hy
    have hk1 : k = 1 := by omega
    subst k
    rcases hy with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · change 0 ≤ -(-a.1)
      linarith [ha.1]
    · change 0 ≤ -(-a.2)
      linarith [ha.1, ha.2]
  U_C := by
    intro a ha
    change system.U a ∈ cone
    rw [U_apply, mem_cone]
    constructor <;> dsimp <;> linarith [ha.1, ha.2]
  negU_Y := by
    intro k hk hkn y hy
    have hk1 : k = 1 := by omega
    subst k
    rcases hy with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · change -system.U (system.X a) ∈ cone
      rw [shift_apply, U_apply, mem_cone]
      constructor <;> dsimp <;> linarith [ha.1, ha.2]
    · change -system.U (system.X (system.E a)) ∈ cone
      rw [reversal_apply, shift_apply, U_apply, mem_cone]
      constructor <;> dsimp <;> linarith [ha.1, ha.2]

theorem phasedPositive : PhasedPositive system := ⟨rfl, 2, ⟨table⟩⟩

end HGM.Reversible.FiniteOrderRotation
