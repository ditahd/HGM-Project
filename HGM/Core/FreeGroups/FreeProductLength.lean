import Mathlib.GroupTheory.CoprodI

/-! Syllable length and reduced concatenation for free products. -/

namespace HGM.Core.FreeProduct

open Monoid.CoprodI

variable {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]

namespace Word

/-- Append two reduced words when the concatenation remains reduced. -/
def appendReduced (u v : Monoid.CoprodI.Word M)
    (hchain : (u.toList ++ v.toList).IsChain (fun a b => a.1 ≠ b.1)) :
    Monoid.CoprodI.Word M where
  toList := u.toList ++ v.toList
  ne_one := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact u.ne_one a h
    · exact v.ne_one a h
  chain_ne := hchain

@[simp] theorem appendReduced_toList (u v : Monoid.CoprodI.Word M) (h) :
    (appendReduced u v h).toList = u.toList ++ v.toList := rfl

@[simp] theorem appendReduced_prod (u v : Monoid.CoprodI.Word M) (h) :
    (appendReduced u v h).prod = u.prod * v.prod := by
  simp [appendReduced, Monoid.CoprodI.Word.prod, List.map_append, List.prod_append]

end Word

noncomputable section

local instance : DecidableEq ι := Classical.decEq ι
local instance (i : ι) : DecidableEq (M i) := Classical.decEq (M i)

/-- The number of nonidentity syllables in the unique reduced word. -/
def syllableLength (g : Monoid.CoprodI M) : ℕ := by
  classical
  exact (Monoid.CoprodI.Word.equiv g).toList.length

@[simp] theorem equiv_prod (w : Monoid.CoprodI.Word M) :
    Monoid.CoprodI.Word.equiv w.prod = w := by
  classical
  exact (Monoid.CoprodI.Word.equiv).apply_symm_apply w

@[simp] theorem prod_equiv (g : Monoid.CoprodI M) :
    (Monoid.CoprodI.Word.equiv g).prod = g := by
  classical
  exact (Monoid.CoprodI.Word.equiv).symm_apply_apply g

@[simp] theorem syllableLength_prod (w : Monoid.CoprodI.Word M) :
    syllableLength w.prod = w.toList.length := by
  classical
  simp [syllableLength]

@[simp] theorem syllableLength_one : syllableLength (1 : Monoid.CoprodI M) = 0 := by
  classical
  have h : (Monoid.CoprodI.Word.equiv (1 : Monoid.CoprodI M)) = .empty := by
    apply (Monoid.CoprodI.Word.equiv).symm.injective
    change (Monoid.CoprodI.Word.equiv (1 : Monoid.CoprodI M)).prod =
      (Monoid.CoprodI.Word.empty : Monoid.CoprodI.Word M).prod
    rw [prod_equiv, Monoid.CoprodI.Word.prod_empty]
  simp [syllableLength, h]

@[simp] theorem syllableLength_eq_zero_iff (g : Monoid.CoprodI M) :
    syllableLength g = 0 ↔ g = 1 := by
  classical
  constructor
  · intro h
    have he : (Monoid.CoprodI.Word.equiv g).toList = [] := List.length_eq_zero_iff.mp h
    have hw : Monoid.CoprodI.Word.equiv g = .empty := Monoid.CoprodI.Word.ext he
    calc
      g = (Monoid.CoprodI.Word.equiv g).prod := (prod_equiv g).symm
      _ = (Monoid.CoprodI.Word.empty : Monoid.CoprodI.Word M).prod := congrArg _ hw
      _ = 1 := rfl
  · rintro rfl
    exact syllableLength_one

@[simp] theorem syllableLength_appendReduced (u v : Monoid.CoprodI.Word M)
    (h : (u.toList ++ v.toList).IsChain (fun a b => a.1 ≠ b.1)) :
    syllableLength (u.prod * v.prod) = u.toList.length + v.toList.length := by
  rw [← Word.appendReduced_prod u v h, syllableLength_prod]
  simp

/-- The concatenation is the unique reduced representative of the product. -/
theorem equiv_mul_appendReduced (u v : Monoid.CoprodI.Word M)
    (h : (u.toList ++ v.toList).IsChain (fun a b => a.1 ≠ b.1)) :
    Monoid.CoprodI.Word.equiv (u.prod * v.prod) = Word.appendReduced u v h := by
  rw [← Word.appendReduced_prod u v h, equiv_prod]

private theorem length_rcons_le [∀ i, DecidableEq (M i)] {i} (p : Monoid.CoprodI.Word.Pair M i) :
    (Monoid.CoprodI.Word.rcons p).toList.length ≤ p.tail.toList.length + 1 := by
  unfold Monoid.CoprodI.Word.rcons
  split_ifs <;> simp [Monoid.CoprodI.Word.cons]

private theorem length_equivPair_tail_le [DecidableEq ι] [∀ i, DecidableEq (M i)]
    (i) (w : Monoid.CoprodI.Word M) :
    (Monoid.CoprodI.Word.equivPair i w).tail.toList.length ≤ w.toList.length := by
  have he : Monoid.CoprodI.Word.rcons (Monoid.CoprodI.Word.equivPair i w) = w :=
    (Monoid.CoprodI.Word.equivPair i).symm_apply_apply w
  conv_rhs => rw [← he]
  generalize Monoid.CoprodI.Word.equivPair i w = p
  unfold Monoid.CoprodI.Word.rcons
  split_ifs <;> simp [Monoid.CoprodI.Word.cons]

private theorem length_of_smul_le [DecidableEq ι] [∀ i, DecidableEq (M i)]
    {i} (m : M i) (w : Monoid.CoprodI.Word M) :
    (Monoid.CoprodI.of m • w).toList.length ≤ w.toList.length + 1 := by
  rw [Monoid.CoprodI.Word.of_smul_def]
  exact (length_rcons_le _).trans (Nat.add_le_add_right (length_equivPair_tail_le i w) 1)

/-- Any unreduced list bounds the length of the element it evaluates to. -/
theorem syllableLength_list_prod_le (l : List (Σ i, M i)) :
    syllableLength (l.map (fun a => Monoid.CoprodI.of a.2)).prod ≤ l.length := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := length_of_smul_le a.2
      (Monoid.CoprodI.Word.equiv (l.map (fun a => Monoid.CoprodI.of a.2)).prod)
    have he : Monoid.CoprodI.Word.equiv
        (Monoid.CoprodI.of a.2 * (l.map (fun a => Monoid.CoprodI.of a.2)).prod) =
        Monoid.CoprodI.of a.2 • Monoid.CoprodI.Word.equiv
          (l.map (fun a => Monoid.CoprodI.of a.2)).prod := by
      change (Monoid.CoprodI.of a.2 * (l.map (fun a => Monoid.CoprodI.of a.2)).prod) •
        (Monoid.CoprodI.Word.empty : Monoid.CoprodI.Word M) =
        Monoid.CoprodI.of a.2 • ((l.map (fun a => Monoid.CoprodI.of a.2)).prod •
          (Monoid.CoprodI.Word.empty : Monoid.CoprodI.Word M))
      exact mul_smul _ _ _
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    unfold syllableLength at *
    rw [he]
    exact h.trans (Nat.add_le_add_right ih 1)

/-- Syllable length is subadditive. -/
theorem syllableLength_mul_le (g h : Monoid.CoprodI M) :
    syllableLength (g * h) ≤ syllableLength g + syllableLength h := by
  classical
  have hb := syllableLength_list_prod_le
    ((Monoid.CoprodI.Word.equiv g).toList ++ (Monoid.CoprodI.Word.equiv h).toList)
  simp only [List.map_append, List.prod_append, List.length_append] at hb
  change syllableLength ((Monoid.CoprodI.Word.equiv g).prod *
    (Monoid.CoprodI.Word.equiv h).prod) ≤ _ at hb
  simpa only [prod_equiv] using hb

/-- A single factor contributes at most one syllable. -/
theorem syllableLength_of_le_one {i} (m : M i) :
    syllableLength (Monoid.CoprodI.of m) ≤ 1 := by
  simpa using syllableLength_list_prod_le [⟨i, m⟩]

/-- A nonidentity factor element has exactly one syllable. -/
theorem syllableLength_of {i} (m : M i) (hm : m ≠ 1) :
    syllableLength (Monoid.CoprodI.of m) = 1 := by
  have hn : Monoid.CoprodI.of m ≠ (1 : Monoid.CoprodI M) := by
    intro h
    apply hm
    exact (Monoid.CoprodI.of_injective i) (by simpa using h)
  have hp : syllableLength (Monoid.CoprodI.of m) ≠ 0 := by simpa using hn
  have hl := syllableLength_of_le_one m
  omega

/-- Multiplication loses a syllable if the two boundary letters belong to the same factor. -/
theorem syllableLength_mul_lt_of_boundary {i} (m n : M i)
    (u v : Monoid.CoprodI.Word M) (l r : List (Σ i, M i))
    (hu : u.toList = l ++ [⟨i, m⟩]) (hv : v.toList = ⟨i, n⟩ :: r) :
    syllableLength (u.prod * v.prod) < u.toList.length + v.toList.length := by
  have hrepr : u.prod * v.prod =
      ((l ++ [(⟨i, m * n⟩ : Σ i, M i)] ++ r).map (fun a : Σ i, M i => Monoid.CoprodI.of a.2)).prod := by
    simp only [Monoid.CoprodI.Word.prod, hu, hv, List.map_append, List.map_cons,
      List.prod_append, List.prod_cons]
    simp [map_mul, mul_assoc]
  rw [hrepr]
  have h := syllableLength_list_prod_le (l ++ [(⟨i, m * n⟩ : Σ i, M i)] ++ r)
  simp only [List.length_append, hu, hv, List.length_cons] at *
  omega

/-- Distinct boundary factors give exact addition of syllable lengths. -/
theorem syllableLength_mul_eq_of_boundary_ne (u v : Monoid.CoprodI.Word M)
    (h : ∀ a ∈ u.toList.getLast?, ∀ b ∈ v.toList.head?, a.1 ≠ b.1) :
    syllableLength (u.prod * v.prod) = u.toList.length + v.toList.length := by
  exact syllableLength_appendReduced u v (u.chain_ne.append v.chain_ne h)

/-- Matching factor indices at the two nonempty boundaries force strict subadditivity. -/
theorem syllableLength_mul_lt_of_boundary_eq (u v : Monoid.CoprodI.Word M)
    (a b : Σ i, M i) (hu : u.toList.getLast? = some a)
    (hv : v.toList.head? = some b) (hab : a.1 = b.1) :
    syllableLength (u.prod * v.prod) < u.toList.length + v.toList.length := by
  rcases a with ⟨i, m⟩
  rcases b with ⟨j, n⟩
  dsimp only at hab
  subst j
  rcases List.getLast?_eq_some_iff.mp hu with ⟨l, hl⟩
  rcases List.head?_eq_some_iff.mp hv with ⟨r, hr⟩
  exact syllableLength_mul_lt_of_boundary m n u v l r hl hr

end

section Group

variable {G : ι → Type*} [∀ i, Group (G i)]

namespace Word

/-- Reverse the reduced word and invert every syllable. -/
def inverse (w : Monoid.CoprodI.Word G) : Monoid.CoprodI.Word G where
  toList := w.toList.reverse.map (fun a => ⟨a.1, a.2⁻¹⟩)
  ne_one := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
    exact inv_ne_one.mpr (w.ne_one b (List.mem_reverse.mp hb))
  chain_ne := by
    rw [List.isChain_map, List.isChain_reverse]
    simpa only [ne_comm] using w.chain_ne

@[simp] theorem inverse_toList (w : Monoid.CoprodI.Word G) :
    (inverse w).toList = w.toList.reverse.map (fun a => ⟨a.1, a.2⁻¹⟩) := rfl

@[simp] theorem inverse_prod (w : Monoid.CoprodI.Word G) :
    (inverse w).prod = w.prod⁻¹ := by
  simp [inverse, Monoid.CoprodI.Word.prod, List.prod_inv_reverse,
    List.map_reverse, List.map_map, Function.comp_def]

@[simp] theorem inverse_length (w : Monoid.CoprodI.Word G) :
    (inverse w).toList.length = w.toList.length := by simp [inverse]

@[simp] theorem inverse_first_index (w : Monoid.CoprodI.Word G) :
    (inverse w).toList.head?.map Sigma.fst = w.toList.getLast?.map Sigma.fst := by
  simp [inverse, Option.map_map, Function.comp_def]

@[simp] theorem inverse_last_index (w : Monoid.CoprodI.Word G) :
    (inverse w).toList.getLast?.map Sigma.fst = w.toList.head?.map Sigma.fst := by
  simp [inverse, Option.map_map, Function.comp_def]

end Word

@[simp] theorem syllableLength_inv (g : Monoid.CoprodI G) :
    syllableLength g⁻¹ = syllableLength g := by
  classical
  calc
    syllableLength g⁻¹ =
        syllableLength (Word.inverse (Monoid.CoprodI.Word.equiv g)).prod := by
      rw [Word.inverse_prod, prod_equiv]
    _ = (Monoid.CoprodI.Word.equiv g).toList.length := by
      rw [syllableLength_prod, Word.inverse_length]
    _ = syllableLength g := rfl

end Group

end HGM.Core.FreeProduct
