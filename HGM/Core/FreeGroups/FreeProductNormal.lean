import HGM.Core.FreeGroups.FreeProductLength
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Group

/-! Cyclically reduced words and commuting elements in binary free products. -/

noncomputable section

namespace HGM.Core.FreeProduct

open Monoid.CoprodI

/-- Commuting lists give a nontrivial power relation after evaluation in a
group. The exponents are their lengths, so neither vanishes for nonempty lists. -/
theorem list_prod_pow_length_eq {A G : Type*} [Group G] (f : A → G)
    (u v : List A) (h : u ++ v = v ++ u) :
    (u.map f).prod ^ v.length = (v.map f).prod ^ u.length := by
  classical
  by_cases hu : u = []
  · subst u; simp
  by_cases hv : v = []
  · subst v; simp
  rcases List.append_eq_append_iff.mp h with ⟨w, hvw, hvw'⟩ | ⟨w, huw, huw'⟩
  · have hw : u ++ w = w ++ u := hvw.symm.trans hvw'
    have ih := list_prod_pow_length_eq f u w hw
    have hc : Commute (u.map f).prod (w.map f).prod := by
      simpa only [Commute, SemiconjBy, List.map_append, List.prod_append] using
        congrArg (fun l => (l.map f).prod) hw
    rw [hvw, List.length_append, List.map_append, List.prod_append, hc.mul_pow,
      ← ih, pow_add]
  · have hw : v ++ w = w ++ v := huw.symm.trans huw'
    have ih := list_prod_pow_length_eq f v w hw
    have hc : Commute (v.map f).prod (w.map f).prod := by
      simpa only [Commute, SemiconjBy, List.map_append, List.prod_append] using
        congrArg (fun l => (l.map f).prod) hw
    rw [huw, List.length_append, List.map_append, List.prod_append, hc.mul_pow,
      ← ih, pow_add]
termination_by u.length + v.length
decreasing_by
  · have hvlen := congrArg List.length hvw
    simp only [List.length_append] at hvlen
    have := List.length_pos_iff.mpr hu
    omega
  · have hulen := congrArg List.length huw
    simp only [List.length_append] at hulen
    have := List.length_pos_iff.mpr hv
    omega

variable {M : Bool → Type*} [∀ i, Group (M i)]

private theorem power_relation_same_orientation {i j : Bool} (hij : i ≠ j)
    (u v : NeWord M i j) (hc : Commute u.prod v.prod) :
    ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ u.prod ^ m = v.prod ^ n := by
  classical
  have hw : u.toList ++ v.toList = v.toList ++ u.toList := by
    have he : (NeWord.append u hij.symm v).toWord.prod =
        (NeWord.append v hij.symm u).toWord.prod := by
      change (NeWord.append u hij.symm v).prod = (NeWord.append v hij.symm u).prod
      simpa only [NeWord.append_prod] using hc.eq
    have hwords : (NeWord.append u hij.symm v).toWord =
        (NeWord.append v hij.symm u).toWord :=
      (Monoid.CoprodI.Word.equiv).symm.injective he
    exact congrArg Monoid.CoprodI.Word.toList hwords
  have hp := list_prod_pow_length_eq
    (fun a : Σ i, M i => Monoid.CoprodI.of a.2) u.toList v.toList hw
  refine ⟨v.toList.length, u.toList.length, ?_, ?_, ?_⟩
  · have := List.length_pos_iff.mpr v.toList_ne_nil
    omega
  · have := List.length_pos_iff.mpr u.toList_ne_nil
    omega
  · simpa [zpow_natCast, NeWord.prod, Monoid.CoprodI.Word.prod,
      NeWord.toWord] using hp

/-- An element with different first and last factors has only power-dependent
commuting partners. This is the hyperbolic centralizer input, stated without
constructing a Bass--Serre tree. -/
theorem power_relation_of_commute_cyclically_reduced
    {i j k l : Bool} (u : NeWord M i j) (hij : i ≠ j)
    (v : NeWord M k l) (hc : Commute u.prod v.prod) :
    ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ u.prod ^ m = v.prod ^ n := by
  classical
  have hcases : (k = i ∧ l = j) ∨ (k = j ∧ l = i) ∨
      (k = i ∧ l = i) ∨ (k = j ∧ l = j) := by
    cases i <;> cases j <;> cases k <;> cases l <;> simp_all
  rcases hcases with h | h | h | h
  · rcases h with ⟨hk, hl⟩
    subst k; subst l
    exact power_relation_same_orientation hij u v hc
  · rcases h with ⟨hk, hl⟩
    subst k; subst l
    obtain ⟨m, n, hm, hn, he⟩ :=
      power_relation_same_orientation hij u v.inv (by simpa using hc.inv_right)
    refine ⟨m, -n, hm, neg_ne_zero.mpr hn, ?_⟩
    simpa only [NeWord.inv_prod, inv_zpow, zpow_neg] using he
  · rcases h with ⟨hk, hl⟩
    subst k; subst l
    have hexact := syllableLength_mul_eq_of_boundary_ne u.toWord v.toWord (by
      intro a ha b hb
      simp only [NeWord.toWord, NeWord.toList_getLast?, Option.mem_some_iff] at ha
      simp only [NeWord.toWord, NeWord.toList_head?, Option.mem_some_iff] at hb
      subst a; subst b
      exact hij.symm)
    have hstrict := syllableLength_mul_lt_of_boundary_eq v.toWord u.toWord
      ⟨i, v.last⟩ ⟨i, u.head⟩ v.toList_getLast? u.toList_head? rfl
    change syllableLength (u.prod * v.prod) = _ at hexact
    change syllableLength (v.prod * u.prod) < _ at hstrict
    rw [← hc.eq, hexact] at hstrict
    omega
  · rcases h with ⟨hk, hl⟩
    subst k; subst l
    have hexact := syllableLength_mul_eq_of_boundary_ne v.toWord u.toWord (by
      intro a ha b hb
      simp only [NeWord.toWord, NeWord.toList_getLast?, Option.mem_some_iff] at ha
      simp only [NeWord.toWord, NeWord.toList_head?, Option.mem_some_iff] at hb
      subst a; subst b
      exact hij.symm)
    have hstrict := syllableLength_mul_lt_of_boundary_eq u.toWord v.toWord
      ⟨j, u.last⟩ ⟨j, v.head⟩ u.toList_getLast? v.toList_head? rfl
    change syllableLength (v.prod * u.prod) = _ at hexact
    change syllableLength (u.prod * v.prod) < _ at hstrict
    rw [hc.eq, hexact] at hstrict
    omega

/-- A shortest conjugate is either contained in one factor or has different
initial and terminal factors. -/
theorem exists_conjugate_normal (g : Monoid.CoprodI M) (hg : g ≠ 1) :
    ∃ c : Monoid.CoprodI M,
      (∃ (i : Bool) (a : M i), a ≠ 1 ∧ c * g * c⁻¹ = Monoid.CoprodI.of a) ∨
      (∃ (i j : Bool) (w : NeWord M i j), i ≠ j ∧ c * g * c⁻¹ = w.prod) := by
  classical
  let P : ℕ → Prop := fun n => ∃ c : Monoid.CoprodI M,
    syllableLength (c * g * c⁻¹) = n
  have hP : ∃ n, P n := ⟨syllableLength g, 1, by simp⟩
  obtain ⟨c, hc⟩ := Nat.find_spec hP
  have hmin (d : Monoid.CoprodI M) :
      syllableLength (c * g * c⁻¹) ≤ syllableLength (d * g * d⁻¹) := by
    rw [hc]
    exact Nat.find_min' hP ⟨d, rfl⟩
  have hne : c * g * c⁻¹ ≠ 1 := by
    intro h
    apply hg
    have := congrArg (fun x => c⁻¹ * x * c) h
    simpa [mul_assoc] using this
  let w : Monoid.CoprodI.Word M := Monoid.CoprodI.Word.equiv (c * g * c⁻¹)
  have hwprod : w.prod = c * g * c⁻¹ := (Monoid.CoprodI.Word.equiv).symm_apply_apply _
  have hwne : w ≠ .empty := by
    intro h
    apply hne
    rw [← hwprod, h, Monoid.CoprodI.Word.prod_empty]
  obtain ⟨i, j, nw, hnw⟩ := NeWord.of_word w hwne
  by_cases hij : i ≠ j
  · refine ⟨c, Or.inr ⟨i, j, nw, hij, ?_⟩⟩
    rw [← hwprod, ← hnw]
    rfl
  have hij' : i = j := not_not.mp hij
  subst j
  revert hwprod hwne hnw
  induction w using Monoid.CoprodI.Word.consRecOn with
  | empty =>
    intro hwprod hwne hnw
    exact (hwne rfl).elim
  | cons k a tail htail ha _ =>
    intro hwprod hwne hnw
    have hki : k = i := by
      have hh := congrArg (fun z : Monoid.CoprodI.Word M => z.toList.head?.map Sigma.fst) hnw
      simpa [NeWord.toWord, NeWord.toList_head?] using hh.symm
    subst k
    by_cases ht : tail = .empty
    · refine ⟨c, Or.inl ⟨i, a, ha, ?_⟩⟩
      rw [← hwprod, Monoid.CoprodI.Word.prod_cons, ht]
      simp
    · obtain ⟨l, r, nt, hnt⟩ := NeWord.of_word tail ht
      have hr : r = i := by
        have hh := congrArg (fun z : Monoid.CoprodI.Word M => z.toList.getLast?.map Sigma.fst) hnw
        have htlast : tail.toList.getLast? = some ⟨r, nt.last⟩ := by
          rw [← hnt]
          exact nt.toList_getLast?
        simp [Monoid.CoprodI.Word.cons_toList, List.getLast?_cons,
          htlast, NeWord.toWord, NeWord.toList_getLast?] at hh
        exact hh.symm
      subst r
      let oneA : Monoid.CoprodI.Word M := (NeWord.singleton a ha).toWord
      have honeprod : oneA.prod = Monoid.CoprodI.of a := NeWord.prod_singleton a ha
      have honelen : oneA.toList.length = 1 := rfl
      have hshort : syllableLength (tail.prod * Monoid.CoprodI.of a) <
          syllableLength ((Monoid.CoprodI.Word.cons a tail htail ha).prod) := by
        have hh := syllableLength_mul_lt_of_boundary_eq tail oneA
          ⟨i, nt.last⟩ ⟨i, a⟩ (by rw [← hnt]; exact nt.toList_getLast?) rfl rfl
        simpa only [honeprod, honelen, syllableLength_prod,
          Monoid.CoprodI.Word.cons_toList, List.length_cons] using hh
      have hcontra := hmin ((Monoid.CoprodI.of a)⁻¹ * c)
      have heq :
          ((Monoid.CoprodI.of a)⁻¹ * c) * g *
            ((Monoid.CoprodI.of a)⁻¹ * c)⁻¹ =
          tail.prod * Monoid.CoprodI.of a := by
        rw [mul_inv_rev]
        calc
          _ = (Monoid.CoprodI.of a)⁻¹ * (c * g * c⁻¹) *
            Monoid.CoprodI.of a := by group
          _ = tail.prod * Monoid.CoprodI.of a := by
            rw [← hwprod, Monoid.CoprodI.Word.prod_cons]
            group
      rw [heq, ← hwprod] at hcontra
      exact (Nat.not_lt_of_ge hcontra hshort).elim

end HGM.Core.FreeProduct
