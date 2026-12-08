import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Data.Finite.Prod
import Mathlib.Algebra.Order.BigOperators.Group.List
import Lean.Elab.Tactic.Omega

/-! # Finite height profiles and block cost

This file supplies the finite-range extrema arguments in `lem:psi` and the
cost inequality used by `prop:lower-bound` in Part I.  The bridge from
spectral model elements to their height profiles is kept separate.
-/

noncomputable section

namespace HGM.HeightCost

/-- An integer height function with finitely many values.  Its domain can be
an interval of angles, or the finite set of positions in a root word. -/
structure Profile (α : Type*) where
  value : α → ℤ
  finite_range : (Set.range value).Finite

namespace Profile

variable {α β : Type*}

instance : CoeFun (Profile α) (fun _ => α → ℤ) := ⟨Profile.value⟩

/-- The profile of a finite word can be packaged without enumerating its values. -/
def ofFinite [Finite α] (f : α → ℤ) : Profile α := ⟨f, Set.finite_range f⟩

/-- A constant height profile.  In particular, lifts have constant height zero. -/
def const (c : ℤ) : Profile α := ⟨fun _ => c, Set.finite_range_const⟩

/-- Pointwise addition of height functions. -/
def add (H K : Profile α) : Profile α where
  value x := H x + K x
  finite_range := by
    apply (Set.Finite.image2 (· + ·) H.finite_range K.finite_range).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨H x, ⟨x, rfl⟩, K x, ⟨x, rfl⟩, rfl⟩

/-- Subtract a constant from every height. -/
def translate (H : Profile α) (c : ℤ) : Profile α where
  value x := H x - c
  finite_range := by
    apply (H.finite_range.image (fun z => z - c)).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨H x, ⟨x, rfl⟩, rfl⟩

/-- Reindexing covers reflection of the angle interval or reversal of positions. -/
def reindex (H : Profile α) (r : β → α) : Profile β where
  value x := H (r x)
  finite_range := H.finite_range.subset (by rintro _ ⟨x, rfl⟩; exact ⟨r x, rfl⟩)

@[simp] theorem const_apply (c : ℤ) (x : α) : const c x = c := rfl
@[simp] theorem add_apply (H K : Profile α) (x : α) : H.add K x = H x + K x := rfl
@[simp] theorem translate_apply (H : Profile α) (c : ℤ) (x : α) :
    H.translate c x = H x - c := rfl
@[simp] theorem reindex_apply (H : Profile α) (r : β → α) (x : β) :
    H.reindex r x = H (r x) := rfl

/-- The largest height, denoted `H⁺` in the manuscript. -/
def upper (H : Profile α) : ℤ := sSup (Set.range H.value)

/-- The smallest height; the manuscript's `H⁻` is its negative. -/
def lower (H : Profile α) : ℤ := sInf (Set.range H.value)

/-- The block cost `max H - 3 min H - κ₁`. -/
def psi (H : Profile α) (kappa1 : ℤ) : ℤ := H.upper - 3 * H.lower - kappa1

variable [Nonempty α]

omit [Nonempty α] in
theorem value_le_upper (H : Profile α) (x : α) : H x ≤ H.upper :=
  le_csSup H.finite_range.bddAbove ⟨x, rfl⟩

omit [Nonempty α] in
theorem lower_le_value (H : Profile α) (x : α) : H.lower ≤ H x :=
  csInf_le H.finite_range.bddBelow ⟨x, rfl⟩

theorem exists_upper (H : Profile α) : ∃ x, H x = H.upper :=
  (Set.range_nonempty H.value).csSup_mem H.finite_range

theorem exists_lower (H : Profile α) : ∃ x, H x = H.lower :=
  (Set.range_nonempty H.value).csInf_mem H.finite_range

theorem upper_le (H : Profile α) (c : ℤ) (h : ∀ x, H x ≤ c) : H.upper ≤ c :=
  csSup_le (Set.range_nonempty H.value) (by rintro _ ⟨x, rfl⟩; exact h x)

theorem le_lower (H : Profile α) (c : ℤ) (h : ∀ x, c ≤ H x) : c ≤ H.lower :=
  le_csInf (Set.range_nonempty H.value) (by rintro _ ⟨x, rfl⟩; exact h x)

@[simp] theorem upper_const (c : ℤ) : (const (α := α) c).upper = c := by
  apply le_antisymm (upper_le _ _ (fun _ => le_rfl))
  exact value_le_upper (const c) (Classical.choice inferInstance)

@[simp] theorem lower_const (c : ℤ) : (const (α := α) c).lower = c := by
  apply le_antisymm (lower_le_value (const c) (Classical.choice inferInstance))
  exact le_lower _ _ (fun _ => le_rfl)

/-- `H⁺` is subadditive under pointwise addition (`lem:psi(a)`). -/
theorem upper_add_le (H K : Profile α) : (H.add K).upper ≤ H.upper + K.upper := by
  apply upper_le
  intro x
  exact add_le_add (H.value_le_upper x) (K.value_le_upper x)

/-- The negative minimum is subadditive (`lem:psi(a)`). -/
theorem lower_add_ge (H K : Profile α) : H.lower + K.lower ≤ (H.add K).lower := by
  apply le_lower
  intro x
  exact add_le_add (H.lower_le_value x) (K.lower_le_value x)

theorem neg_lower_add_le (H K : Profile α) :
    -(H.add K).lower ≤ -H.lower + -K.lower := by
  have := lower_add_ge H K
  omega

/-- The block cost is subadditive (`lem:psi(a)`). -/
theorem psi_add_le (H K : Profile α) (k l : ℤ) :
    (H.add K).psi (k + l) ≤ H.psi k + K.psi l := by
  have := upper_add_le H K
  have := lower_add_ge H K
  unfold psi
  omega

@[simp] theorem upper_translate (H : Profile α) (c : ℤ) :
    (H.translate c).upper = H.upper - c := by
  apply le_antisymm
  · apply upper_le
    intro x
    exact sub_le_sub_right (H.value_le_upper x) c
  · obtain ⟨x, hx⟩ := H.exists_upper
    simpa [hx] using (H.translate c).value_le_upper x

@[simp] theorem lower_translate (H : Profile α) (c : ℤ) :
    (H.translate c).lower = H.lower - c := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := H.exists_lower
    simpa [hx] using (H.translate c).lower_le_value x
  · apply le_lower
    intro x
    exact sub_le_sub_right (H.lower_le_value x) c

theorem psi_translate (H : Profile α) (c k : ℤ) :
    (H.translate c).psi k = H.psi k + 2 * c := by
  simp only [psi, upper_translate, lower_translate]
  omega

/-- A zero-height lift has cost `-k` (`lem:psi(a)`). -/
@[simp] theorem psi_zero (k : ℤ) : (const (α := α) 0).psi k = -k := by
  simp [psi]

omit [Nonempty α] in
/-- Multiplying by a lift shifts the first endpoint multiplicity and lowers cost by its exponent. -/
theorem psi_lift (H : Profile α) (k n : ℤ) : H.psi (k + n) = H.psi k - n := by
  unfold psi
  omega

omit [Nonempty α] in
/-- Cost depends only on the range of the height function and the first endpoint multiplicity. -/
theorem psi_eq_of_range_eq (H : Profile α) (K : Profile β)
    (h : Set.range H.value = Set.range K.value) (k : ℤ) : H.psi k = K.psi k := by
  simp only [psi, upper, lower, h]

variable [Nonempty β]

@[simp] theorem upper_reindex (H : Profile α) (r : β → α) (hr : Function.Surjective r) :
    (H.reindex r).upper = H.upper := by
  apply le_antisymm
  · exact upper_le _ _ (fun x => H.value_le_upper (r x))
  · obtain ⟨x, hx⟩ := H.exists_upper
    obtain ⟨y, rfl⟩ := hr x
    simpa [hx] using (H.reindex r).value_le_upper y

@[simp] theorem lower_reindex (H : Profile α) (r : β → α) (hr : Function.Surjective r) :
    (H.reindex r).lower = H.lower := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := H.exists_lower
    obtain ⟨y, rfl⟩ := hr x
    simpa [hx] using (H.reindex r).lower_le_value y
  · exact le_lower _ _ (fun x => H.lower_le_value (r x))

/-- The exact extrema calculation in the duality part of `lem:psi(a)`.
The reflection may use a different index type, provided it covers all heights. -/
theorem psi_reflected_translate (H : Profile α) (r : β → α)
    (hr : Function.Surjective r) (final kappa1 kappa2 : ℤ)
    (balance : kappa2 - kappa1 = 2 * final) :
    ((H.reindex r).translate final).psi kappa2 = H.psi kappa1 := by
  simp only [psi, upper_translate, lower_translate, upper_reindex H r hr,
    lower_reindex H r hr]
  omega

omit [Nonempty β] in
/-- A range version accommodates the left-limit profile occurring at reflected
root angles. -/
theorem psi_dual_range (H : Profile α) (K : Profile β)
    (final kappa1 kappa2 : ℤ)
    (hrange : Set.range K.value = Set.range (H.translate final).value)
    (balance : kappa2 - kappa1 = 2 * final) : K.psi kappa2 = H.psi kappa1 := by
  rw [psi_eq_of_range_eq K (H.translate final) hrange kappa2, psi_translate]
  unfold psi
  omega

end Profile

/-- Spectral height data sufficient to calculate block cost. -/
structure Datum (α : Type*) where
  height : Profile α
  kappa1 : ℤ

namespace Datum

variable {α : Type*}

def psi (W : Datum α) : ℤ := W.height.psi W.kappa1

def add (W V : Datum α) : Datum α := ⟨W.height.add V.height, W.kappa1 + V.kappa1⟩

def lift (k : ℤ) : Datum α := ⟨Profile.const 0, k⟩

def sum : List (Datum α) → Datum α
  | [] => lift 0
  | W :: Ws => W.add (sum Ws)

variable [Nonempty α]

@[simp] theorem psi_lift (k : ℤ) : (lift (α := α) k).psi = -k := Profile.psi_zero k

theorem psi_add_le (W V : Datum α) : (W.add V).psi ≤ W.psi + V.psi :=
  Profile.psi_add_le _ _ _ _

/-- The cost of a finite product is at most the sum of its factors' costs. -/
theorem psi_sum_le (Ws : List (Datum α)) :
    (sum Ws).psi ≤ (Ws.map psi).sum := by
  induction Ws with
  | nil => simp [sum]
  | cons W Ws ih =>
    simpa only [sum, List.map_cons, List.sum_cons] using
      (psi_add_le W (sum Ws)).trans (add_le_add le_rfl ih)

/-- The numerical conclusion used for block products: factors of nonpositive
cost and a nonnegative lift give nonpositive total cost. -/
theorem psi_product_nonpos (Ws : List (Datum α))
    (hWs : ∀ W ∈ Ws, W.psi ≤ 0) (k : ℤ) (hk : 0 ≤ k) :
    ((sum Ws).add (lift k)).psi ≤ 0 := by
  have hsum : (Ws.map psi).sum ≤ 0 := by
    induction Ws with
    | nil => simp
    | cons W Ws ih =>
      have hW := hWs W (by simp)
      have htail := ih (fun V hV => hWs V (by simp [hV]))
      simp only [List.map_cons, List.sum_cons]
      omega
  have hadd := psi_add_le (sum Ws) (lift k)
  have hcost := psi_sum_le Ws
  simp only [psi_lift] at hadd
  omega

omit [Nonempty α] in
/-- Convert the cost identity `ψ(W) = D(p,q) - d` into the manuscript's lower
bound on dimension. -/
theorem dimension_ge_threshold_of_cost (W : Datum α) (D d : ℤ)
    (hcost : W.psi ≤ 0) (hidentity : W.psi = D - d) : D ≤ d := by
  omega

end Datum
end HGM.HeightCost
